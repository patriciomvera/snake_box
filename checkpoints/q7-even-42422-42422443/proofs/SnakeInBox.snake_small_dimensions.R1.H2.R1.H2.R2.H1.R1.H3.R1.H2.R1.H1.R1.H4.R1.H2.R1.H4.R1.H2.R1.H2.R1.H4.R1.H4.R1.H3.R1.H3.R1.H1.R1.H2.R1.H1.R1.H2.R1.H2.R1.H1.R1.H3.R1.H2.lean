import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31485 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666437472284) (lf 8560136017098110894116) (lf 90117)) (node (lf 7046897705) (lf 918829986595848220) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 8855473078959908634670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085497268139327664) (lf 1022431477776384068) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1384593) (lf 9060384812) (lf 118759872987196) (lf 1384593)) (node (lf 62125695672337) (lf 136354475212828) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 1026922976333430842) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915598835820) (lf 7010510422517748121612) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1812111379) (lf 113262180999226) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 125358151286884) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003074085041039229124) (lf 1035953265466703956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 738671705165398036) (lf 3408175) (lf 3408175))) (node (node (lf 18143888236557) (lf 138547391594580) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736542807803314182) (lf 1117004865827602476) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941731) (lf 1022435872601735188) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 127553416003606) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 9060384796) (lf 7010591501604692099110) (lf 1335431)) (node (lf 3959808043) (lf 125351036878876) (lf 3959808043) (lf 3959808043)) (node (lf 62127843418129) (lf 1026932871938015284) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023603) (lf 16846094424) (lf 2023603) (lf 2023603))) (node (node (lf 13624270987) (lf 95666437521454) (lf 14765719640) (lf 13624270987)) (node (lf 12550824099) (lf 10603888684) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509721) (lf 8855473085556978401338) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 7231979437793722482700) (lf 3162371) (lf 3162371))) (node (node (lf 46732801155093) (lf 1116994971229945914) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661785629) (lf 125359359246436) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870068535266394278) (lf 1135039061855010928) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211577) (lf 90169885884436) (lf 3211577) (lf 3211577))) (node (node (lf 104464276209814) (lf 1035953265466703877) (lf 104464276209814) (lf 104464276209814)) (node (lf 7047028807) (lf 136353804124204) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 124809334964250) (lf 8389533805) (lf 8389533805)) (node (lf 3441003) (lf 127553684439066) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1351813) (lf 95668115193863) (lf 990896383437815856) (lf 1351813)) (node (lf 90671650296583557193433100) (lf 112155823800348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132505178579089) (lf 126458199326772) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852564565) (lf 666609712812425228) (lf 7852564565) (lf 7852564565))) (node (node (lf 1215980696489771014) (lf 1135002772535476270) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 4228325415) (lf 1116988375703683118) (lf 4228325415) (lf 4228325415)) (node (lf 138553499295948) (lf 1026943874033811532) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244301) (lf 82472901722126) (lf 3244301) (lf 3244301))) (node (node (lf 963853893275631750) (lf 1135019265209892940) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819341497) (lf 918829986595848236) (lf 12819341497) (lf 12819341497)) (node (lf 136904835916005) (lf 666609717308719116) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162439) (lf 7674692292762348781588) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 1135039056419192944) (lf 12013887651) (lf 12013887651)) (node (lf 15638143177) (lf 95663149187118) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 1022418281489170468) (lf 7584211047) (lf 7584211047)) (node (lf 3375481) (lf 846777889042399264) (lf 3375481) (lf 3375481)))) (node (node (node (lf 335877) (lf 136350046027781) (lf 7674701319752812838968) (lf 335877)) (node (lf 97318524477583) (lf 14361985052) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 1135039055815114804) (lf 14430134419) (lf 14430134419)) (node (lf 136905775456473) (lf 990876589812301836) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473615) (lf 125353251864628) (lf 3288473615) (lf 3288473615)) (node (lf 66524279119897) (lf 123157785854010) (lf 66524279119897) (lf 66524279119897)) (node (lf 811075) (lf 136353804828792) (lf 811075) (lf 811075)) (node (lf 3440925) (lf 103363622961166) (lf 3440925) (lf 3440925))) (node (node (lf 12416393365) (lf 138552290541573) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 918836583665713196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8855486620552901755048) (lf 15234859020) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375445) (lf 127553281785876) (lf 3375445) (lf 3375445))) (node (node (lf 127005338427555) (lf 138549069316124) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531337228) (lf 117659421802542) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856716849) (lf 15235153968) (lf 62129856716849) (lf 62129856716849)) (node (lf 3383707) (lf 14496235552) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 8925904924) (lf 990896382632509476) (lf 155655)) (node (lf 15637749927) (lf 123156979630108) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 113262180384820) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 16845930564) (lf 811091) (lf 811091))) (node (node (lf 1646761) (lf 125351036813317) (lf 14765506622) (lf 1646761)) (node (lf 132503030849705) (lf 1117018059967332380) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076770979996205891734) (lf 123159665131578) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585663037500) (lf 7674638245168773726220) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10134659219) (lf 102263641767994) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 14362591316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074083391570215076) (lf 1117019159478976596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260721) (lf 855765297221861396) (lf 3260721) (lf 3260721))) (node (node (lf 33537051025421) (lf 126458199597158) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393151171) (lf 125358150811692) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958115) (lf 16845537300) (lf 1958115) (lf 1958115)) (node (lf 3424613) (lf 6789140494130157486106) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 125353251864604) (lf 7231979452087373643814) (lf 1597579)) (node (lf 12550791339) (lf 138546787024924) (lf 12550791339) (lf 12550791339)) (node (lf 114912858317001) (lf 15034073140) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 2056412) (lf 1859795) (lf 1859795))) (node (node (lf 24740957921293) (lf 95666437783598) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140480991253) (lf 131951999451180) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930329) (lf 9298239979323086733370) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326211) (lf 8560145011103226118156) (lf 3326211) (lf 3326211))) (node (node (lf 83418980840616371656237060) (lf 113263388491781) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16980091067) (lf 138553498779772) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243941) (lf 1117018066946818148) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 990883187419037716) (lf 3359035) (lf 3359035))) (node (node (lf 1297054836503805968) (lf 1117018060839911524) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5973352521) (lf 131956428636204) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 124806918242336) (lf 7315693645) (lf 7315693645)) (node (lf 3375473) (lf 846766893925957664) (lf 3375473) (lf 3375473)))) (node (node (node (lf 319495) (lf 10603888645) (lf 107763951239216) (lf 319495)) (node (lf 90673421238059478307602444) (lf 1035940071326973980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8265082710607389065360) (lf 125359358771252) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712114405) (lf 6936642381429482881036) (lf 16712114405) (lf 16712114405))) (node (node (lf 113810124972175) (lf 112155286732805) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228177943) (lf 13825720372) (lf 4228177943) (lf 4228177943)) (node (lf 16913244364) (lf 1135030265090900044) (lf 16913244364) (lf 16913244364)) (node (lf 3244303) (lf 9529720846) (lf 3244303) (lf 3244303))) (node (node (lf 2214797335) (lf 14362984581) (lf 2214797335) (lf 2214797335)) (node (lf 104466222612656) (lf 1026916379263352876) (lf 104466222612656) (lf 104466222612656)) (node (lf 132506789404841) (lf 124803965255692) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342663) (lf 7231979442191768993812) (lf 3342663) (lf 3342663))) (node (node (lf 55528894341157) (lf 95668115193884) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 1080959575597154350) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 1044959919126413348) (lf 7449927727) (lf 7449927727)) (node (lf 3473785) (lf 882808885621522464) (lf 3473785) (lf 3473785)))) (node (node (node (lf 598057) (lf 3490021381) (lf 114361557975096) (lf 598057)) (node (lf 105015105904783) (lf 131948912214044) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 1008918479199895610) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641238713) (lf 855760899175350284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5435957261) (lf 126452763508788) (lf 5435957261) (lf 5435957261)) (node (lf 136351858360472) (lf 1116994972773449786) (lf 136351858360472) (lf 136351858360472)) (node (lf 1859779) (lf 136354475917432) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 108861181181966) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 15033073669) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 123157785034796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909421) (lf 15234875406) (lf 909421) (lf 909421)) (node (lf 3539285) (lf 972859988789952534) (lf 3539285) (lf 3539285))) (node (node (lf 1035923583082487942) (lf 112155286667292) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793849541) (lf 1135002771931168814) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510795824) (lf 882806688678707256) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3506559) (lf 8560036937906308562980) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286739) (lf 102263507337244) (lf 107763145932836) (lf 286739)) (node (lf 12416589993) (lf 1116988373152940060) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074416656582) (lf 1026922976333217844) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023669) (lf 16845946950) (lf 2023669) (lf 2023669))) (node (node (lf 1812045835) (lf 126452763508780) (lf 14765555780) (lf 1812045835)) (node (lf 16174686353) (lf 1135033558256893980) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865737) (lf 1117010367815286842) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104127525053) (lf 7231952416195958210572) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 131951999451220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13208364209916567371814) (lf 125359359705188) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3424565) (lf 1044916484389994516) (lf 3424565) (lf 3424565))) (node (node (lf 33537050976269) (lf 136353804230776) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 126450682986540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 15234940950) (lf 1859787) (lf 1859787)) (node (lf 3359079) (lf 96767358402586) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 136348368306204) (lf 114360350015526) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 117660226895900) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085573321) (lf 14361985076) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 639588115048153100) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017446539126980612) (lf 123156979630085) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 837765198806204462) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117012018962432152) (lf 1026933978429161548) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3383707) (lf 108861046964236) (lf 3383707) (lf 3383707))) (node (node (lf 10201768068) (lf 112159246417996) (lf 10201768068) (lf 10201768068)) (node (lf 516155) (lf 1135032461027147876) (lf 516155) (lf 516155)) (node (lf 62129454243881) (lf 1135033564967960678) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 96766955749396) (lf 3506491) (lf 3506491))) (node (node (lf 158331889188880) (lf 1080990363332509798) (lf 158331889188880) (lf 158331889188880)) (node (lf 14027399367) (lf 1080989262411497516) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 124808529051680) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 855775192826560544) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 14362591239) (lf 114361021104176) (lf 1368199)) (node (lf 26941189316623) (lf 13825114140) (lf 26941189316623) (lf 26941189316623)) (node (lf 8855446076609772716176) (lf 138553498501172) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712130775) (lf 990873291277369356) (lf 16712130775) (lf 16712130775))) (node (node (lf 113811198697611) (lf 5637570565) (lf 113811198697611) (lf 113811198697611)) (node (lf 1396149972701069334) (lf 125354929586228) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 123709823844560) (lf 14362984532) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195157) (lf 7010510423617259749390) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 15034073095) (lf 3825410069) (lf 3825410069)) (node (lf 12617973936) (lf 13824852012) (lf 12617973936) (lf 12617973936)) (node (lf 132506789388489) (lf 1022420478901846028) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457357) (lf 104463537258516) (lf 3457357) (lf 3457357))) (node (node (lf 92370051022980) (lf 13825720348) (lf 92370051022980) (lf 92370051022980)) (node (lf 1679437) (lf 8412553062806469427246) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 1022413883576811558) (lf 16175194287) (lf 16175194287)) (node (lf 3375485) (lf 882809985133166624) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1253511) (lf 102263507337260) (lf 8560145037491505184828) (lf 1253511)) (node (lf 8781442908838841073806) (lf 125358687682588) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308434414017740820) (lf 113262180597818) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1121531563521933496) (lf 1044912086343483404) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9731956877) (lf 136347495333893) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487963) (lf 117661435674700) (lf 33539064487963) (lf 33539064487963)) (node (lf 107598678076773038304280644) (lf 15034138708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326241) (lf 675621310113693716) (lf 3326241) (lf 3326241))) (node (node (lf 10404224881745549475850) (lf 126450682986501) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 125907840344261) (lf 1135009369000722476) (lf 125907840344261) (lf 125907840344261)) (node (lf 909411) (lf 124804502126612) (lf 909411) (lf 909411)) (node (lf 3277145) (lf 96767089967126) (lf 3277145) (lf 3277145))) (node (node (lf 3288670247) (lf 15032746012) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301325) (lf 1117010367009980462) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856689) (lf 124809335242812) (lf 132507057856689) (lf 132507057856689)) (node (lf 136348502523909) (lf 96768029491236) (lf 136348502523909) (lf 136348502523909))))) (node (node (node (node (lf 1204357) (lf 112159112134684) (lf 127554355527716) (lf 1204357)) (node (lf 3154485291) (lf 13824851996) (lf 3154485291) (lf 3154485291)) (node (lf 1071971074416623758) (lf 113263388491828) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007219) (lf 16846028880) (lf 2007219) (lf 2007219))) (node (node (lf 11476770955) (lf 136348368306220) (lf 14765572166) (lf 11476770955)) (node (lf 3959857203) (lf 95668115193900) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248486395928) (lf 1080987068354396218) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1139548160517701820) (lf 7674692288364302270476) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14161240211) (lf 1080966174076698682) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 125358688157796) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608413863) (lf 1080989269256700004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408183) (lf 6936714443421567451156) (lf 3408183) (lf 3408183))) (node (node (lf 105014032031887) (lf 136354475319416) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 15034138668) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 846761398985261082) (lf 1663147) (lf 1663147)) (node (lf 3228009) (lf 104463939911706) (lf 3228009) (lf 3228009)))) (node (node (node (lf 303109) (lf 138547525812252) (lf 7231952435987167510576) (lf 303109)) (node (lf 33538393350181) (lf 1080966172666970140) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556937) (lf 131948912214068) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121131061) (lf 7674485122781442850828) (lf 8121131061) (lf 8121131061))) (node (node (lf 112159649513604) (lf 1035923580733145134) (lf 112159649513604) (lf 112159649513604)) (node (lf 93091568025196665124454420) (lf 123156980547630) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 679963) (lf 1026932871938080844) (lf 679963) (lf 679963)) (node (lf 3260681) (lf 127552744914956) (lf 3260681) (lf 3260681))) (node (node (lf 118208171548823) (lf 1080976068271767557) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325087) (lf 1135039058096914544) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642281) (lf 9298194966416557129828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 990893083023835156) (lf 3178821) (lf 3178821))) (node (node (lf 11476967587) (lf 1135033558995271782) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1117019159478976556) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 811040) (lf 16980484325) (lf 16980484325)) (node (lf 3473779) (lf 846773490995822624) (lf 3473779) (lf 3473779)))) (node (node (node (lf 335879) (lf 125354929856612) (lf 7231970454783723536440) (lf 335879)) (node (lf 91277957943849737030778894) (lf 126457662455836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933395) (lf 1135032458745249844) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988130267224) (lf 82472767504396) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7600842263877932630150) (lf 15032811525) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639541) (lf 138549069316148) (lf 8120639541) (lf 8120639541)) (node (lf 123709823844560) (lf 15034138830) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277079) (lf 96766553096206) (lf 3277079) (lf 3277079))) (node (node (lf 5973155865) (lf 131955220848752) (lf 5973155865) (lf 5973155865)) (node (lf 13624713411) (lf 125351036878892) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803273) (lf 1022431474018287628) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244369) (lf 107762072190996) (lf 3244369) (lf 3244369))) (node (node (lf 125355601207428) (lf 125354929586204) (lf 125355601207428) (lf 125355601207428)) (node (lf 12249124497688531386436) (lf 918829987132964910) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080995317645164718) (lf 15235072038) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3473789) (lf 12751192096) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1253509) (lf 13825515564) (lf 7674737350748855124028) (lf 1253509)) (node (lf 1450033) (lf 138552827412508) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 1035941176475959354) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121530463204868280) (lf 6936714439023520940044) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14026940557) (lf 138547391594548) (lf 14026940557) (lf 14026940557)) (node (lf 11584834534455803985946) (lf 1135019266887614540) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 130307766132933) (lf 125359358771284) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440941) (lf 693635708623208468) (lf 3440941) (lf 3440941))) (node (node (lf 102265185853586) (lf 136347495596037) (lf 102265185853586) (lf 102265185853586)) (node (lf 1026932878448541828) (lf 123158993141804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 1022420479438716948) (lf 811051) (lf 811051)) (node (lf 3440987) (lf 104463671476246) (lf 3440987) (lf 3440987))) (node (node (lf 3825541157) (lf 136347495268380) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 1117015864568119342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587504) (lf 882809987213590590) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 10604306460) (lf 101166076067876) (lf 10604306460) (lf 10604306460)))))) (node (node (node (node (node (lf 155653) (lf 95660598853639) (lf 103365099356196) (lf 155653)) (node (lf 11342766245) (lf 113261374980124) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 9298194936729743179822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 124809335308356) (lf 958563) (lf 958563))) (node (node (lf 1646737) (lf 14361657351) (lf 14765490236) (lf 1646737)) (node (lf 11216124826914795094032) (lf 138553498501148) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004270019068102) (lf 1035930175722389562) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436585663037500) (lf 990883186882166796) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3422724115) (lf 113262181015610) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 131955221053552) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003074085041039229092) (lf 1080989262411497556) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 792714901499150356) (lf 3440943) (lf 3440943))) (node (node (lf 33537319477275) (lf 15034138757) (lf 33537319477275) (lf 33537319477275)) (node (lf 1468229558448218118) (lf 13825114156) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 2056429) (lf 124809334915092) (lf 2056429) (lf 2056429)) (node (lf 3514795) (lf 846761396367786010) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 14362402844) (lf 101166210285606) (lf 1597575)) (node (lf 3959775267) (lf 126450682724380) (lf 3959775267) (lf 3959775267)) (node (lf 1513254010118275088) (lf 1080976068271767604) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2056419) (lf 127558584336488) (lf 2056419) (lf 2056419))) (node (node (lf 11476885643) (lf 837765197128482862) (lf 127557845188696) (lf 11476885643)) (node (lf 12550824083) (lf 14362591276) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 9150620990736868098106) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195139) (lf 7674701295563557027852) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 1135009369000722437) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570810925) (lf 126458870874214) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076843046387410583718) (lf 1135043459901522040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227961) (lf 6936723450620822208532) (lf 3227961) (lf 3227961))) (node (node (lf 104464276209806) (lf 1035953267547095140) (lf 104464276209806) (lf 104464276209806)) (node (lf 5436416069) (lf 138552827412524) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 15234973722) (lf 7584194637) (lf 7584194637)) (node (lf 3457387) (lf 747687700647411744) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1613957) (lf 10604290100) (lf 8560145030894435418160) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 117661435002908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353737) (lf 131955757547572) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852564533) (lf 6051198665889813790732) (lf 7852564533) (lf 7852564533))) (node (node (lf 9961448974183116652550) (lf 102258474123269) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4228325399) (lf 1135002774213197870) (lf 4228325399) (lf 4228325399)) (node (lf 15034196172) (lf 1035951073288568908) (lf 15034196172) (lf 15034196172)) (node (lf 3326221) (lf 792711602964267022) (lf 3326221) (lf 3326221))) (node (node (lf 963857191877664902) (lf 1135019265344110668) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819341489) (lf 95663149137964) (lf 12819341489) (lf 12819341489)) (node (lf 128108608659657) (lf 1022398488668962828) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211591) (lf 990895282047123476) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 1135043453861691397) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 117659421540398) (lf 1663051) (lf 1663051)) (node (lf 925807) (lf 1022420480512458788) (lf 925807) (lf 925807)) (node (lf 3408249) (lf 972878680487821344) (lf 3408249) (lf 3408249)))) (node (node (node (lf 598021) (lf 136350046134392) (lf 8560145035292481929272) (lf 598021)) (node (lf 105015240155279) (lf 15033073692) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369477) (lf 927853685907226682) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775456441) (lf 84671790792716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5435957263) (lf 125351036878855) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289616048152) (lf 1026922980225876026) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811043) (lf 138552828084348) (lf 811043) (lf 811043)) (node (lf 3490077) (lf 8560145012202737745934) (lf 3490077) (lf 3490077))) (node (node (lf 14563877013) (lf 138552290615420) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 113262180384812) (lf 1613893) (lf 1613893)) (node (lf 9150634525732254580904) (lf 16845471756) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424597) (lf 693636808134836246) (lf 3424597) (lf 3424597))) (node (node (lf 783718705347707014) (lf 95660598984732) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082885) (lf 123156979941422) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 16845766704) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408255) (lf 1802272) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548871) (lf 3489890311) (lf 8560145024297365651492) (lf 548871)) (node (lf 11879653541) (lf 1026916379263352860) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967695) (lf 102260219002932) (lf 131405666967695) (lf 131405666967695)) (node (lf 811059) (lf 1022431477910601798) (lf 811059) (lf 811059))) (node (node (lf 7379454317793767374980) (lf 125353251864620) (lf 990900782826569796) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 1135032458745249820) (lf 11879702673) (lf 11879702673)) (node (lf 1108004270018969750) (lf 1026938375267713082) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104664527069) (lf 990888684440387596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10403094675) (lf 117660227526714) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 15033679956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 1135033558256894036) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 882786895388737556) (lf 3309873) (lf 3309873))) (node (node (lf 18143888187405) (lf 131955757547525) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486173379) (lf 14361985068) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056431) (lf 124804636344342) (lf 2056431) (lf 2056431)) (node (lf 3457381) (lf 6936714446720102334490) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 125353386082332) (lf 8560145025396877279270) (lf 1335443)) (node (lf 11745452171) (lf 918836583665713180) (lf 11745452171) (lf 11745452171)) (node (lf 123709085573325) (lf 126457662455860) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 15570108515) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 117659421491205) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286629) (lf 136350046027820) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117015867454570696) (lf 113263388557388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3416479) (lf 104463000387596) (lf 3416479) (lf 3416479))) (node (node (lf 83572884127876) (lf 113263388958796) (lf 83572884127876) (lf 83572884127876)) (node (lf 16912982202) (lf 1035953269224816740) (lf 16912982202) (lf 16912982202)) (node (lf 66527500755045) (lf 1135032465456332900) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 91269397528596) (lf 3391803) (lf 3391803))) (node (node (lf 1297054836503805968) (lf 1135032458745249797) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047094345) (lf 136354475212844) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 124807186710560) (lf 7315693613) (lf 7315693613)) (node (lf 3408241) (lf 855774093314916384) (lf 3408241) (lf 3408241)))) (node (node (node (lf 581639) (lf 10603888647) (lf 8560181059691454447664) (lf 581639)) (node (lf 1433647) (lf 1080976068271767580) (lf 1433647) (lf 1433647)) (node (lf 8855378520966094717072) (lf 126458870415412) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549861) (lf 7010429357724455305228) (lf 16980549861) (lf 16980549861))) (node (node (lf 113811198713999) (lf 112159112134708) (lf 113811198713999) (lf 113811198713999)) (node (lf 1396149973103820838) (lf 10603888692) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 138553499295948) (lf 8486529206778466173004) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260687) (lf 6936714440123032567822) (lf 3260687) (lf 3260687))) (node (node (lf 3825410071) (lf 14362984583) (lf 3825410071) (lf 3825410071)) (node (lf 12752224440) (lf 1035923578652311596) (lf 12752224440) (lf 12752224440)) (node (lf 136904835915977) (lf 1022407284762116108) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375437) (lf 7969849205141493235732) (lf 3375437) (lf 3375437))) (node (node (lf 88253503491431971867082756) (lf 10603626524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 837765193840148526) (lf 13758980235) (lf 13758980235)) (node (lf 909359) (lf 11006664740) (lf 909359) (lf 909359)) (node (lf 3539321) (lf 120958896013344) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760605869320014184452) (lf 8925904940) (lf 14765457464) (lf 79791760605869320014184452)) (node (lf 131403384938639) (lf 136347495596060) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623812) (lf 8412634134196832010298) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905641107641) (lf 936825693675978764) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3288604689) (lf 126452897726516) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 1135009371282964538) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 138553499172988) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 118756785979406) (lf 3244321) (lf 3244321))) (node (node (lf 3959660571) (lf 125351037140997) (lf 3959660571) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 1026922976333217836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893027) (lf 16845488142) (lf 893027) (lf 893027)) (node (lf 3178841) (lf 10066591766) (lf 3178841) (lf 3178841))) (node (node (lf 1035923583015338118) (lf 13824786460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 123159665033262) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192074417) (lf 1022435875017654328) (lf 132507192074417) (lf 132507192074417)) (node (lf 3539327) (lf 91270471270436) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548883) (lf 102258473926663) (lf 108862657576996) (lf 548883)) (node (lf 15637815465) (lf 1135002771930857500) (lf 15637815465) (lf 15637815465)) (node (lf 936862535504150670) (lf 1035930175722176564) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056437) (lf 1044959922079203408) (lf 2056437) (lf 2056437))) (node (node (lf 1812062219) (lf 126452897726508) (lf 127556503011396) (lf 1812062219)) (node (lf 1080961229026295952) (lf 1117024657037197340) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426865689) (lf 1135024766324801594) (lf 66526426865689) (lf 66526426865689)) (node (lf 1139548161054703836) (lf 7969822179145682452492) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013723795) (lf 1026922978682372154) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 136350046027860) (lf 1548349) (lf 1548349)) (node (lf 13208364209366475784230) (lf 131956429471856) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3473717) (lf 9932374036) (lf 3473717) (lf 3473717))) (node (node (lf 10478020865789331144716) (lf 136353804124167) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486430125394151096454) (lf 131948912214060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 16845553686) (lf 1859755) (lf 1859755)) (node (lf 3408231) (lf 101165404979226) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1089541) (lf 138546786828293) (lf 118758396592166) (lf 1089541)) (node (lf 26941055131661) (lf 123157785034780) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595529) (lf 15033073716) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389599349) (lf 6051171644292049518604) (lf 8389599349) (lf 8389599349))) (node (node (lf 81000834017453136398098436) (lf 123156980342830) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 93091568025198314593337380) (lf 918829992099020846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9150593986187843141784) (lf 1080977173957705804) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3178761) (lf 114358605185036) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 123158993608780) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 1117019162029260902) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642341) (lf 1117024664016584816) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 7231952420594004721684) (lf 3522875) (lf 3522875))) (node (node (lf 1297054836503805968) (lf 1117019160351539302) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14564270279) (lf 1117018059967332396) (lf 14564270279) (lf 14564270279)) (node (lf 16175177957) (lf 124809065988128) (lf 16175177957) (lf 16175177957)) (node (lf 3359091) (lf 120957419438112) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 14362591367) (lf 118759067680816) (lf 1630343)) (node (lf 34637904994319) (lf 14362984476) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 1035953265466703924) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 8559955859918876213260) (lf 16577781975) (lf 16577781975))) (node (node (lf 113811198828687) (lf 8926167092) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515577) (lf 126454441230388) (lf 1515577) (lf 1515577)) (node (lf 15101296856) (lf 15034073172) (lf 15101296856) (lf 15101296856)) (node (lf 3162391) (lf 7969741115451901263886) (lf 3162391) (lf 3162391))) (node (node (lf 5972893717) (lf 15034073223) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 5637570604) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 1022421578413490188) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490125) (lf 7305793440084505690132) (lf 3490125) (lf 3490125))) (node (node (lf 1026913085091496068) (lf 10603888668) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 8486340039101441851438) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 1022425978204897318) (lf 16040911055) (lf 16040911055)) (node (lf 3391869) (lf 972881979022753824) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1384583) (lf 102263641554988) (lf 104466221613116) (lf 1384583)) (node (lf 8781505959783715651726) (lf 126458199326748) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486509076) (lf 117661570121786) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1121531563521802424) (lf 9395503116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456911) (lf 136348368306228) (lf 11879456911) (lf 11879456911)) (node (lf 34638576050203) (lf 123158993813580) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076773038304280612) (lf 125358687682644) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 6789077440436839301140) (lf 3195173) (lf 3195173))) (node (node (lf 102815008776339) (lf 126452763508820) (lf 102815008776339) (lf 102815008776339)) (node (lf 918844288368394372) (lf 113263388491820) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909387) (lf 1022407285298987028) (lf 909387) (lf 909387)) (node (lf 3342681) (lf 101165136543766) (lf 3342681) (lf 3342681))) (node (node (lf 3825541159) (lf 125351036813340) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 1135024765519495214) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 12617277500) (lf 132507057660081) (lf 132507057660081)) (node (lf 138547525812229) (lf 6936804524210208047140) (lf 138547525812229) (lf 138547525812229))))) (node (node (node (node (lf 1335429) (lf 112159246352412) (lf 7010555472807673069606) (lf 1335429)) (node (lf 3020251171) (lf 5637570588) (lf 3020251171) (lf 3020251171)) (node (lf 1071970524325265550) (lf 112155823800372) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056439) (lf 124809335472216) (lf 2056439) (lf 2056439))) (node (node (lf 13624254603) (lf 138546786959365) (lf 127556637229126) (lf 13624254603)) (node (lf 3557187603) (lf 10603626540) (lf 3557187603) (lf 3557187603)) (node (lf 12691900403601361141784) (lf 1117015865373425722) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 9335178535360133824700) (lf 990895281510252556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220629) (lf 1080966174210916410) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 131955757924464) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143297191) (lf 1080990368768327782) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424567) (lf 7010501419716539875348) (lf 3424567) (lf 3424567))) (node (node (lf 105014031999119) (lf 136354475335800) (lf 105014031999119) (lf 105014031999119)) (node (lf 4899528773) (lf 125358687682604) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 1022420479841370138) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3309929) (lf 114359544709146) (lf 3309929) (lf 3309929)))) (node (node (node (lf 565253) (lf 10604290092) (lf 101166881374256) (lf 565253)) (node (lf 26941055082509) (lf 1116994970222805020) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579145) (lf 136347495596084) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566565) (lf 7969633027961332547596) (lf 8389566565) (lf 8389566565))) (node (node (lf 112159850864772) (lf 1080959577006932014) (lf 112159850864772) (lf 112159850864772)) (node (lf 93091568025198314593222676) (lf 1026916383156109358) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 614427) (lf 1135019264605585484) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 7969660050658608447502) (lf 3293449) (lf 3293449))) (node (node (lf 118208171532435) (lf 1080976069681348684) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 1135043456143425656) (lf 12819226783) (lf 12819226783)) (node (lf 108807751456828358694338600) (lf 9150666049822886068324) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227973) (lf 101165002326036) (lf 3227973) (lf 3227973))) (node (node (lf 12013838499) (lf 1117024657909678192) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 1117024657037197356) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 1859616) (lf 15906676941) (lf 15906676941)) (node (lf 3506547) (lf 936845484885409824) (lf 3506547) (lf 3506547)))) (node (node (node (lf 598023) (lf 126454441230341) (lf 7674692312553558081592) (lf 598023)) (node (lf 97318524510375) (lf 131955220676636) (lf 97318524510375) (lf 97318524510375)) (node (lf 680003) (lf 1080990361923141684) (lf 680003) (lf 680003)) (node (lf 1693419988130267192) (lf 693631310576697356) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1187857) (lf 15033475124) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 113262181204026) (lf 8120639529) (lf 8120639529)) (node (lf 1859683) (lf 125358688551012) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 8560117990604973473806) (lf 3326231) (lf 3326231))) (node (node (lf 10268893333) (lf 136353267253253) (lf 10268893333) (lf 10268893333)) (node (lf 14161584323) (lf 126450682724396) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803241) (lf 124809334849548) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260753) (lf 108861583835156) (lf 3260753) (lf 3260753))) (node (node (lf 1368103) (lf 126454441230364) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 117661570023470) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974385) (lf 16845684774) (lf 1974385) (lf 1974385)) (node (lf 3506557) (lf 13153894432) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1384581) (lf 5637505029) (lf 108864268189756) (lf 1384581)) (node (lf 26941189365777) (lf 125359358771228) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441649815) (lf 1080977172749746234) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 7231862344203410636812) (lf 2072827) (lf 2072827))) (node (node (lf 14027202705) (lf 918836583665713157) (lf 14027202705) (lf 14027202705)) (node (lf 11584825526706189451290) (lf 13825720404) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 134705812644037) (lf 131956428636244) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457325) (lf 6936669407425293664276) (lf 3457325) (lf 3457325))) (node (node (lf 102265185853578) (lf 136348368306260) (lf 102265185853578) (lf 102265185853578)) (node (lf 1026932878649892996) (lf 1026932871938015276) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 614443) (lf 1022421578950361108) (lf 614443) (lf 614443)) (node (lf 3473755) (lf 990900779739562006) (lf 3473755) (lf 3473755))) (node (node (lf 7046766629) (lf 138546786959388) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 1135030263077634094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8892402629997261095088) (lf 120959030550590) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 2953019397) (lf 7010609514903689986084) (lf 2953019397) (lf 2953019397)))))) (node (node (node (node (node (lf 548869) (lf 95666571690012) (lf 7231979450987862016036) (lf 548869)) (node (lf 11879653543) (lf 95663149137948) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 9150666020136072118318) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 1044959921273897028) (lf 958547) (lf 958547))) (node (node (lf 1384601) (lf 15032745989) (lf 127555966140476) (lf 1384601)) (node (lf 11216124826914660876304) (lf 1035953265466703900) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 972895731106496662) (lf 1080966172667183162) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 208915598835772) (lf 6789194529629104635916) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 5570207763) (lf 102260219002885) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 136353267564664) (lf 103916399583387) (lf 103916399583387)) (node (lf 8707908163813707907236) (lf 1117018059967332436) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 828743699054985236) (lf 3457327) (lf 3457327))) (node (node (lf 15944730714125) (lf 125358687682565) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 14362984492) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941707) (lf 9932922900) (lf 1941707) (lf 1941707)) (node (lf 3375461) (lf 120956614082586) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 15032614917) (lf 7010609516003201613862) (lf 1204363)) (node (lf 3959775243) (lf 131948911951900) (lf 3959775243) (lf 3959775243)) (node (lf 1513271052884049936) (lf 13825114164) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2056403) (lf 1802339) (lf 2056403) (lf 2056403))) (node (node (lf 13624369291) (lf 918829990421299246) (lf 15571058792) (lf 13624369291)) (node (lf 102266595197074) (lf 15033679916) (lf 102266595197074) (lf 102266595197074)) (node (lf 136903762043033) (lf 9298194943326812946490) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260675) (lf 7969849200743446724620) (lf 3260675) (lf 3260675))) (node (node (lf 83417800140907063963435012) (lf 1135009369605242938) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570810909) (lf 131956429013104) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 1035953273654001764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277113) (lf 7010510426915794632724) (lf 3277113) (lf 3277113))) (node (node (lf 104464276177038) (lf 1080989263820882020) (lf 104464276177038) (lf 104464276177038)) (node (lf 5973286981) (lf 125359358771244) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 124805575901216) (lf 7584194605) (lf 7584194605)) (node (lf 3539307) (lf 792723697592205344) (lf 3539307) (lf 3539307)))) (node (node (node (lf 122887) (lf 102265185673274) (lf 104465416306736) (lf 122887)) (node (lf 90673421238059478307651596) (lf 123158993141788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353681) (lf 136353804124212) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852433461) (lf 6493920523659648335884) (lf 7852433461) (lf 7852433461))) (node (node (lf 96216999387275) (lf 102263507337268) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825524759) (lf 102265185058868) (lf 3825524759) (lf 3825524759)) (node (lf 16913268957) (lf 1080987069562355788) (lf 16913268957) (lf 16913268957)) (node (lf 3162383) (lf 936826793187606542) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 13825114117) (lf 1253401) (lf 1253401)) (node (lf 12819308721) (lf 117659421491244) (lf 12819308721) (lf 12819308721)) (node (lf 136905372803303) (lf 1022399588180606988) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227975) (lf 8560136008302017871892) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 1135043454465704056) (lf 1351717) (lf 1351717)) (node (lf 630859) (lf 123156979679278) (lf 630859) (lf 630859)) (node (lf 7584210991) (lf 1130511269615927332) (lf 7584210991) (lf 7584210991)) (node (lf 3424633) (lf 12348489760) (lf 3424633) (lf 3424633)))) (node (node (node (lf 204817) (lf 136350046027783) (lf 104465953177656) (lf 204817)) (node (lf 131403519221903) (lf 125351037141020) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369429) (lf 918836584202731578) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775325369) (lf 792710503452639244) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 125353386082356) (lf 2214731789) (lf 2214731789)) (node (lf 16711622825) (lf 1035930179480633402) (lf 16711622825) (lf 16711622825)) (node (lf 1876195) (lf 125359359639652) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 104463134605326) (lf 3522845) (lf 3522845))) (node (node (lf 14564139161) (lf 14362386516) (lf 14564139161) (lf 14564139161)) (node (lf 55531042054213) (lf 102260219002924) (lf 55531042054213) (lf 55531042054213)) (node (lf 9150666052579047833768) (lf 1022408384407977998) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473749) (lf 84672461881366) (lf 3473749) (lf 3473749))) (node (node (lf 8486285992611741450374) (lf 3490021404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301387) (lf 1026916379263664174) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510992464) (lf 1022420481854636088) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3441023) (lf 15570108448) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 9060122652) (lf 104464611000356) (lf 155659)) (node (lf 12416524453) (lf 1035923578652311580) (lf 12416524453) (lf 12416524453)) (node (lf 113813078204559) (lf 117660226895924) (lf 113813078204559) (lf 113813078204559)) (node (lf 679987) (lf 1022435875957178438) (lf 679987) (lf 679987))) (node (node (lf 1138699) (lf 125351036813319) (lf 8560181070686570725444) (lf 1138699)) (node (lf 16174686383) (lf 1080990361923141660) (lf 16174686383) (lf 16174686383)) (node (lf 1108003719927611542) (lf 1035945574522470458) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664527037) (lf 96766418878476) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013707411) (lf 123157785034757) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 125354929586260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731273252903) (lf 1117024657037197396) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 972858889278324756) (lf 3375413) (lf 3375413))) (node (node (lf 33537319477269) (lf 131955757719664) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023044291) (lf 15033073708) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 1022418280549646358) (lf 1958091) (lf 1958091)) (node (lf 3506533) (lf 90170288537626) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 126450682527749) (lf 104464745218086) (lf 1597587)) (node (lf 12550758563) (lf 113262180384796) (lf 12550758563) (lf 12550758563)) (node (lf 132505178595533) (lf 131955220676660) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 15571116136) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 117659422203950) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538930286613) (lf 138549069316140) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008925627905540248) (lf 117661570269260) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 8560172032700990390284) (lf 3449251) (lf 3449251))) (node (node (lf 83572884127876) (lf 112155823800325) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 1080989265498603620) (lf 1564735) (lf 1564735)) (node (lf 57731273498697) (lf 1080990369439416422) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440955) (lf 6936768486617095995412) (lf 3440955) (lf 3440955))) (node (node (lf 158331889221656) (lf 1135032459349426276) (lf 158331889221656) (lf 158331889221656)) (node (lf 7047159881) (lf 138553498501164) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 124807320944672) (lf 8389501005) (lf 8389501005)) (node (lf 3441009) (lf 11006148640) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1171591) (lf 14362591237) (lf 108863462883376) (lf 1171591)) (node (lf 34637904994347) (lf 1117004865827602460) (lf 34637904994347) (lf 34637904994347)) (node (lf 8855446076609906966672) (lf 131956428636212) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 138555110105316) (lf 7231790286609372577804) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 96217938911371) (lf 112159246352436) (lf 96217938911371) (lf 96217938911371)) (node (lf 1396149973103820822) (lf 14362591284) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 123709890961617) (lf 9150611993433217990732) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293455) (lf 7010501416418004992014) (lf 3293455) (lf 3293455))) (node (node (lf 5972893719) (lf 15034073093) (lf 5972893719) (lf 5972893719)) (node (lf 12752224432) (lf 102258474123308) (lf 12752224432) (lf 12752224432)) (node (lf 136904835915945) (lf 1022408384273760268) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391821) (lf 990896381558767636) (lf 3391821) (lf 3391821))) (node (node (lf 88255274378863047984037892) (lf 102265185058844) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 963872586516086830) (lf 13893198019) (lf 13893198019)) (node (lf 16175194343) (lf 15235055652) (lf 16175194343) (lf 16175194343)) (node (lf 3187075) (lf 1044938474622779424) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1106053) (lf 9060122668) (lf 7674701321951836094524) (lf 1106053)) (node (lf 7010555477762724118670) (lf 138546787287068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544182333624451366932) (lf 8486421110491804434490) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136904835801273) (lf 972854491231813644) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5436088337) (lf 131948911951877) (lf 5436088337) (lf 5436088337)) (node (lf 34638710399019) (lf 113263389163596) (lf 34638710399019) (lf 34638710399019)) (node (lf 1876069) (lf 1080989268719829092) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 14765113358) (lf 3277089) (lf 3277089))) (node (node (lf 3959644179) (lf 125353251864660) (lf 3959644179) (lf 3959644179)) (node (lf 97926681115941660810297348) (lf 1035930175722176556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893003) (lf 1022399588717477908) (lf 893003) (lf 893003)) (node (lf 3211609) (lf 7305658333195195957270) (lf 3211609) (lf 3211609))) (node (node (lf 1384489) (lf 5637505052) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1035945573717164078) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 15235219512) (lf 132507191877809) (lf 132507191877809)) (node (lf 8925708295) (lf 6789194542823244169252) (lf 8925708295) (lf 8925708295))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641554972) (lf 114360215797796) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 102258474123292) (lf 15637881001) (lf 15637881001)) (node (lf 8781587041621250719886) (lf 1080966172666970164) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 13959454800) (lf 2007267) (lf 2007267))) (node (node (lf 9597722763) (lf 131950321729580) (lf 114362497499206) (lf 9597722763)) (node (lf 1466419) (lf 1135039055815114780) (lf 1466419) (lf 1466419)) (node (lf 1549287205720621080) (lf 1026943872825851962) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1139548161054703804) (lf 101164465455116) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14161207443) (lf 1035930177802911802) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 138549069316180) (lf 33539064504365) (lf 33539064504365)) (node (lf 131407277777095) (lf 136354475982968) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506485) (lf 6125057704176870785044) (lf 3506485) (lf 3506485))) (node (node (lf 87421577519247) (lf 138552827412485) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486466154191170060422) (lf 136347495596076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 124804904779802) (lf 2056395) (lf 2056395)) (node (lf 3424615) (lf 990895282449776666) (lf 3424615) (lf 3424615)))) (node (node (node (lf 106501) (lf 138547391594524) (lf 14765309990) (lf 106501)) (node (lf 24741897609229) (lf 1026922976333217820) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 125351037141044) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121131109) (lf 6493893502061884063756) (lf 8121131109) (lf 8121131109))) (node (node (lf 79174300680324) (lf 123156980359214) (lf 79174300680324) (lf 79174300680324)) (node (lf 93091568025198314593337364) (lf 95668115505198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454455960) (lf 117661435068492) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211529) (lf 118756651761676) (lf 3211529) (lf 3211529))) (node (node (lf 1252013892092182534) (lf 1026932871938015237) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 516143) (lf 1135033560538775654) (lf 516143) (lf 516143)) (node (lf 66527500738633) (lf 1135039062526099568) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 7674674278363839266836) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1135033558256893957) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1135032458745249836) (lf 15638012103) (lf 15638012103)) (node (lf 16980517101) (lf 15235514400) (lf 16980517101) (lf 16980517101)) (node (lf 3391859) (lf 11140382752) (lf 3391859) (lf 3391859)))) (node (node (node (lf 139271) (lf 15033680005) (lf 14765391920) (lf 139271)) (node (lf 91277957943850287122169894) (lf 15034073116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 696403) (lf 1080989262411497524) (lf 696403) (lf 696403)) (node (lf 2039929) (lf 81373255860236) (lf 2039929) (lf 2039929))) (node (node (lf 6420178585566483398790) (lf 5637570567) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825639465) (lf 131951999451188) (lf 3825639465) (lf 3825639465)) (node (lf 15101296848) (lf 131955220676692) (lf 15101296848) (lf 15101296848)) (node (lf 3211543) (lf 91268994875406) (lf 3211543) (lf 3211543))) (node (node (lf 3825475609) (lf 125358150811653) (lf 3825475609) (lf 3825475609)) (node (lf 4765294659) (lf 14361722924) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899593) (lf 1130511268005314572) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178833) (lf 990899680093700116) (lf 3178833) (lf 3178833))) (node (node (lf 1026913085091496068) (lf 14362591260) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 8855274920576303972398) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1022435873809694758) (lf 16040911023) (lf 16040911023)) (node (lf 3416479) (lf 120959030247456) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646727) (lf 112155286667269) (lf 8560172059089269456956) (lf 1646727)) (node (lf 8781505959783715618958) (lf 131955757547548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748167) (lf 123159128260666) (lf 119311441748167) (lf 119311441748167)) (node (lf 9187586568371679461560) (lf 6125057699778824273932) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14026940559) (lf 136347495333895) (lf 14026940559) (lf 14026940559)) (node (lf 11584834534455804051498) (lf 1026932875830526028) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 107598382910851810972958756) (lf 131955757547604) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3309861) (lf 7969669061156398088212) (lf 3309861) (lf 3309861))) (node (node (lf 102815008776331) (lf 131948912214021) (lf 102815008776331) (lf 102815008776331)) (node (lf 8412634141899923931268) (lf 112155823800364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 1022413882368851988) (lf 909355) (lf 909355)) (node (lf 3359067) (lf 7674692293861860409366) (lf 3359067) (lf 3359067))) (node (node (lf 7046766631) (lf 126450682658844) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 1026943872020545582) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789224625) (lf 15235252284) (lf 132506789224625) (lf 132506789224625)) (node (lf 138547391594503) (lf 7231952429390097743908) (lf 138547391594503) (lf 138547391594503))))) (node (node (node (node (lf 1138823) (lf 5637373957) (lf 96768163708966) (lf 1138823)) (node (lf 3959791659) (lf 14361722908) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 117661435002932) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1044959922616074328) (lf 2023651) (lf 2023651))) (node (node (lf 10403045515) (lf 138547391594540) (lf 14765654096) (lf 10403045515)) (node (lf 483379) (lf 112160789856300) (lf 483379) (lf 483379)) (node (lf 123709622509769) (lf 1135030263882940474) (lf 123709622509769) (lf 123709622509769)) (node (lf 909375) (lf 8560136003903971360780) (lf 909375) (lf 909375))) (node (node (lf 29139004465171) (lf 1116994970222804997) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723570860077) (lf 136353804435576) (lf 68723570860077) (lf 68723570860077)) (node (lf 135805189808295) (lf 1117019165787357286) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473719) (lf 7231862348601457147924) (lf 3473719) (lf 3473719))) (node (node (lf 855771350710796430) (lf 138553498501125) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5436416071) (lf 126458199326764) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 1022421579353014298) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 118757591285786) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1155205) (lf 95668115193861) (lf 103365904662576) (lf 1155205)) (node (lf 33538393350157) (lf 1135009369000722460) (lf 33538393350157) (lf 33538393350157)) (node (lf 132506252353741) (lf 15034138676) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389566549) (lf 78074720927756) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 1116988374025961518) (lf 1171471) (lf 1171471)) (node (lf 4228325427) (lf 1035923582410866734) (lf 4228325427) (lf 4228325427)) (node (lf 190221015138330) (lf 123159665279052) (lf 190221015138330) (lf 190221015138330)) (node (lf 3326217) (lf 81373390077966) (lf 3326217) (lf 3326217))) (node (node (lf 711652314142883974) (lf 1117004865827602437) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911243935) (lf 95661001654316) (lf 105015911243935) (lf 105015911243935)) (node (lf 108807751488355205353373736) (lf 9298276037806919712880) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260741) (lf 7010609506107596963860) (lf 3260741) (lf 3260741))) (node (node (lf 11476983971) (lf 1117024658043895920) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 837765192095268910) (lf 14564335817) (lf 14564335817)) (node (lf 16980484301) (lf 2056224) (lf 16980484301) (lf 16980484301)) (node (lf 3539315) (lf 120958090608672) (lf 3539315) (lf 3539315)))) (node (node (node (lf 139269) (lf 126454441484390) (lf 103366441533496) (lf 139269)) (node (lf 97318524510351) (lf 136353267253276) (lf 97318524510351) (lf 97318524510351)) (node (lf 679955) (lf 1117019159478976564) (lf 679955) (lf 679955)) (node (lf 1693419988130136120) (lf 6936669403027247153164) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 1140973581) (lf 15033491508) (lf 1140973581) (lf 1140973581)) (node (lf 8120639513) (lf 102265185271866) (lf 8120639513) (lf 8120639513)) (node (lf 827491) (lf 126458200178790) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 101164599672846) (lf 3277083) (lf 3277083))) (node (node (lf 12416393367) (lf 136353267359864) (lf 12416393367) (lf 12416393367)) (node (lf 13624729795) (lf 131948911951916) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579048063176) (lf 1044959917515800588) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293521) (lf 114359142055956) (lf 3293521) (lf 3293521))) (node (node (lf 6912598055) (lf 131951999451164) (lf 6912598055) (lf 6912598055)) (node (lf 12249124497688531386380) (lf 123159128162350) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913489) (lf 124809335144496) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539325) (lf 13288128544) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1646725) (lf 8926167084) (lf 8560226102284798001212) (lf 1646725)) (node (lf 62125695688749) (lf 126458870415388) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 117660227108922) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056379) (lf 90169349013516) (lf 2056379) (lf 2056379))) (node (node (lf 936845489248256140) (lf 918836587491065914) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11584834533905444192282) (lf 14362984606) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 128108474179749) (lf 136354475212884) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 990876590349172756) (lf 3522861) (lf 3522861))) (node (node (lf 102264984453258) (lf 136347495596039) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 1035940071326973996) (lf 1630279) (lf 1630279)) (node (lf 13355938164704931299370) (lf 1130511268542185492) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3490139) (lf 114359276273686) (lf 3490139) (lf 3490139))) (node (node (lf 3825606697) (lf 95661001654300) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 8486529190285791756334) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919390896) (lf 12751495230) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 8925839388) (lf 7231970443788607258660) (lf 8925839388) (lf 8925839388)))))) (node (node (node (node (node (lf 90119) (lf 3489890309) (lf 7674701308757696561188) (lf 90119)) (node (lf 12416524455) (lf 117659421491228) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 918836583665713204) (lf 131405666967751) (lf 131405666967751)) (node (lf 958515) (lf 15235317828) (lf 958515) (lf 958515))) (node (node (lf 1646745) (lf 15033475116) (lf 7969876249829001691198) (lf 1646745)) (node (lf 11879702697) (lf 1080989262411497500) (lf 11879702697) (lf 11879702697)) (node (lf 1108004270019068054) (lf 1116994970223018042) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 208915598770236) (lf 6936768482219049484300) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1812127763) (lf 102263507550266) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 138552290820220) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003056068993060733092) (lf 1080990361923141716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178801) (lf 846758097832902676) (lf 3178801) (lf 3178801))) (node (node (lf 33537051025429) (lf 125358687682567) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023060679) (lf 15034073132) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 15234924564) (lf 1941675) (lf 1941675)) (node (lf 3391845) (lf 10335027226) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 15032614919) (lf 103365233573926) (lf 1335435)) (node (lf 11745452195) (lf 136347495333916) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226405969936) (lf 14362984500) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056371) (lf 1859804) (lf 2056371) (lf 2056371))) (node (node (lf 42334217674763) (lf 113261375692846) (lf 42334217674763) (lf 42334217674763)) (node (lf 31339638579237) (lf 125354929586220) (lf 31339638579237) (lf 31339638579237)) (node (lf 136904298930377) (lf 9150666026733141884986) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293443) (lf 990896381021896716) (lf 3293443) (lf 3293443))) (node (node (lf 83418980732527781374738436) (lf 1135009369739460666) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570745373) (lf 136354475524216) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 1080989269927788644) (lf 1908841) (lf 1908841)) (node (lf 3309881) (lf 7231871355800711905300) (lf 3309881) (lf 3309881))) (node (node (lf 855771350710796430) (lf 1117018059967332357) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047028805) (lf 126458870415404) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 124806381305888) (lf 8389501029) (lf 8389501029)) (node (lf 3285391) (lf 828752495148040224) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 13825720455) (lf 7969876242132420296752) (lf 188423)) (node (lf 90673421238057828838834188) (lf 1026932871938015260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8855446076609906966728) (lf 138552827412532) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16980582645) (lf 6789068428839538032652) (lf 16980582645) (lf 16980582645))) (node (node (lf 96217938927759) (lf 102263641554996) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228276263) (lf 112160789856308) (lf 4228276263) (lf 4228276263)) (node (lf 138553499295948) (lf 1117015866581385292) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211535) (lf 972855590743441422) (lf 3211535) (lf 3211535))) (node (node (lf 1677910037) (lf 14362984453) (lf 1677910037) (lf 1677910037)) (node (lf 12685090993) (lf 123156979630124) (lf 12685090993) (lf 12685090993)) (node (lf 132506789404873) (lf 1022401787203895308) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260743) (lf 103364025614356) (lf 3260743) (lf 3260743))) (node (node (lf 55528894308389) (lf 10603560988) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893214411) (lf 1026916379263402030) (lf 13893214411) (lf 13893214411)) (node (lf 909415) (lf 124809335046180) (lf 909415) (lf 909415)) (node (lf 3449251) (lf 855787287454646304) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598033) (lf 95666437472300) (lf 107764488110136) (lf 598033)) (node (lf 96218744414351) (lf 126450682986524) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 963882482926190650) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641238745) (lf 846753699786391564) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3288473613) (lf 126450682724357) (lf 3288473613) (lf 3288473613)) (node (lf 16711622809) (lf 1080966175754420282) (lf 16711622809) (lf 16711622809)) (node (lf 1892579) (lf 131956429406320) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 107761669537806) (lf 3178785) (lf 3178785))) (node (node (lf 972878684850667668) (lf 14362402900) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 55531042086981) (lf 117660226895916) (lf 55531042086981) (lf 55531042086981)) (node (lf 9150666052578913616040) (lf 1022425976594284558) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490133) (lf 828744798566613014) (lf 3490133) (lf 3490133))) (node (node (lf 1035920284480454790) (lf 102258474057756) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 1080959575597416494) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 855785090914435128) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3473791) (lf 7010510435711887654948) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548875) (lf 102258473926661) (lf 990899681167441956) (lf 548875)) (node (lf 15637749925) (lf 1080959575597105180) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 123157785034804) (lf 131405532684431) (lf 131405532684431)) (node (lf 1666395640378834994) (lf 15235334214) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1006739467) (lf 126450682658821) (lf 108864805060676) (lf 1006739467)) (node (lf 16174686377) (lf 1117019159478976540) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 1080981570796257338) (lf 1777753) (lf 1777753)) (node (lf 139104664395965) (lf 6936804511016068513804) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161191059) (lf 123157785665594) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 126454441230420) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208364209916567371846) (lf 1135039055815114836) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3391797) (lf 120956211429396) (lf 3391797) (lf 3391797))) (node (node (lf 33537319477261) (lf 136353804124165) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023109831) (lf 125351037141036) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 1022425977131155478) (lf 1958059) (lf 1958059)) (node (lf 3539301) (lf 990883187821690906) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597603) (lf 126452897726492) (lf 108862791794726) (lf 1597603)) (node (lf 12550758539) (lf 102260219002908) (lf 12550758539) (lf 12550758539)) (node (lf 114912858316945) (lf 136353267253300) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056518695862450) (lf 16846225512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000833945388945089052676) (lf 117659422220334) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 95668115243054) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454570648) (lf 123159128408140) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3514795) (lf 107761535320076) (lf 3514795) (lf 3514795))) (node (node (lf 10000416900) (lf 112159112200268) (lf 10000416900) (lf 10000416900)) (node (lf 4228341807) (lf 1117018062517633124) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642343) (lf 1117019166458445926) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473723) (lf 990888684977258516) (lf 3473723) (lf 3473723))) (node (node (lf 158331889221648) (lf 1135032459483644004) (lf 158331889221648) (lf 158331889221648)) (node (lf 13490512069) (lf 1035953265466703916) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 124807723647008) (lf 8389500973) (lf 8389500973)) (node (lf 3457393) (lf 846767993437601824) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1237127) (lf 14362591365) (lf 990906279042613296) (lf 1237127)) (node (lf 34637904994343) (lf 1135019264605519900) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855446076609906933904) (lf 136354475212852) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130791) (lf 7969660049559096819724) (lf 16712130791) (lf 16712130791))) (node (node (lf 113810124955787) (lf 13825515572) (lf 113810124955787) (lf 113810124955787)) (node (lf 1396146674166186006) (lf 15033679924) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 123709823844560) (lf 9150666036628746534988) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326223) (lf 90169483231246) (lf 3326223) (lf 3326223))) (node (node (lf 2214797333) (lf 15034073221) (lf 2214797333) (lf 2214797333)) (node (lf 12752191664) (lf 112155286732844) (lf 12752191664) (lf 12752191664)) (node (lf 136905372803301) (lf 846753702403866636) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440973) (lf 8560145015501272629268) (lf 3440973) (lf 3440973))) (node (node (lf 88255274414891845003001860) (lf 112160789856284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 1008908582789791790) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 16845668388) (lf 16175194319) (lf 16175194319)) (node (lf 3219847) (lf 12616957984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1187975) (lf 102258474057733) (lf 7969849227131725791292) (lf 1187975)) (node (lf 8781505959783715651750) (lf 15034138652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623764) (lf 8855355991966666555450) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1121531563521933528) (lf 120955674558476) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5436219409) (lf 131950321729588) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399003) (lf 112160789921868) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731139018789) (lf 1117024662808625264) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293473) (lf 127552879132686) (lf 3293473) (lf 3293473))) (node (node (lf 3959644171) (lf 125351037140999) (lf 3959644171) (lf 3959644171)) (node (lf 125907840311491) (lf 1080966172666970156) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 1022401787740766228) (lf 892971) (lf 892971)) (node (lf 3227993) (lf 91269531746326) (lf 3227993) (lf 3227993))) (node (node (lf 2751782949) (lf 14361657372) (lf 2751782949) (lf 2751782949)) (node (lf 130306960662733) (lf 1080981569990950958) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057856721) (lf 16845832248) (lf 132507057856721) (lf 132507057856721)) (node (lf 13825531909) (lf 7010555471708161441828) (lf 13825531909) (lf 13825531909))))) (node (node (node (node (lf 1138821) (lf 112155286536197) (lf 14765293604) (lf 1138821)) (node (lf 1400875) (lf 112155286732828) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656526) (lf 1135009369000722484) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007251) (lf 15235416144) (lf 2007251) (lf 2007251))) (node (node (lf 10403029131) (lf 136347495268357) (lf 990910678565584966) (lf 10403029131)) (node (lf 434227) (lf 1135043453861691420) (lf 434227) (lf 434227)) (node (lf 12691900403601361141784) (lf 1035951072080609338) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1139548161054572732) (lf 7010609501709550452748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12013756563) (lf 1035930177937129530) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 15034138782) (lf 33539064504349) (lf 33539064504349)) (node (lf 131407277777063) (lf 138553499238524) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 6789140490831622602772) (lf 3522869) (lf 3522869))) (node (node (lf 105014032031895) (lf 131956428824688) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486466157489772093574) (lf 138546787287084) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056363) (lf 1022413882771505178) (lf 2056363) (lf 2056363)) (node (lf 3457383) (lf 103364428267546) (lf 3457383) (lf 3457383)))) (node (node (node (lf 172037) (lf 138546786828295) (lf 6936804530807277813808) (lf 172037)) (node (lf 33538124898317) (lf 1035930175722176540) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573265) (lf 126450682986548) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121131093) (lf 6936615359831718608908) (lf 8121131093) (lf 8121131093))) (node (node (lf 918813498284261508) (lf 1026916381478387758) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568007182266614972436) (lf 117659422408750) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 680011) (lf 123158993207372) (lf 680011) (lf 680011)) (node (lf 3227913) (lf 14765096972) (lf 3227913) (lf 3227913))) (node (node (lf 118207768879251) (lf 1026932874152804428) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325103) (lf 1117024659587399792) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738601) (lf 1135043460572610680) (lf 66527500738601) (lf 66527500738601)) (node (lf 3547567) (lf 7969822183543728963604) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1135033558861054054) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1080990361923141676) (lf 14027399365) (lf 14027399365)) (node (lf 16175177933) (lf 127558583386144) (lf 16175177933) (lf 16175177933)) (node (lf 3424627) (lf 828759092217905184) (lf 3424627) (lf 3424627)))) (node (node (node (lf 204807) (lf 15033680007) (lf 127555160834096) (lf 204807)) (node (lf 91277957943850287122169870) (lf 125358150811676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933443) (lf 1117018059967332404) (lf 5704933443) (lf 5704933443)) (node (lf 66527500640313) (lf 675616912067182604) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7600770206283894702214) (lf 14362386484) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639449) (lf 136350046027828) (lf 3825639449) (lf 3825639449)) (node (lf 15101264080) (lf 138552290541652) (lf 15101264080) (lf 15101264080)) (node (lf 3227927) (lf 7674638246268285353998) (lf 3227927) (lf 3227927))) (node (node (lf 5972959257) (lf 125358151082084) (lf 5972959257) (lf 5972959257)) (node (lf 13356277955) (lf 15032811564) (lf 13356277955) (lf 13356277955)) (node (lf 136904835899561) (lf 1022425976460066828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211601) (lf 8560172037099036901396) (lf 3211601) (lf 3211601))) (node (node (lf 125355399856260) (lf 15033679900) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 9150422825756193669166) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 1044959919260631078) (lf 16040714415) (lf 16040714415)) (node (lf 3441021) (lf 1044939574134423584) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1187973) (lf 112159112134700) (lf 107764756545596) (lf 1187973)) (node (lf 8781505959233624260750) (lf 136353804124188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 1026933977221201978) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531562716496056) (lf 6789140486433576091660) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11879456909) (lf 138546787024901) (lf 11879456909) (lf 11879456909)) (node (lf 11584834534455804051482) (lf 1117004868378099788) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 107598678076771388835266596) (lf 138552827412564) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 82473304375316) (lf 3375405) (lf 3375405))) (node (node (lf 86871821664394) (lf 131950321729620) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026930679425286276) (lf 117661435002924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 1022418280415428628) (lf 811083) (lf 811083)) (node (lf 3391835) (lf 103364159832086) (lf 3391835) (lf 3391835))) (node (node (lf 3288670245) (lf 131948911886364) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629901) (lf 1080987067549089838) (lf 130306960629901) (lf 130306960629901)) (node (lf 1085498367919587536) (lf 16845865020) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 10604290076) (lf 7674674287159932289060) (lf 10604290076) (lf 10604290076))))) (node (node (node (node (lf 1204359) (lf 8926167068) (lf 6936804525309719674918) (lf 1204359)) (node (lf 3020251147) (lf 15032811548) (lf 3020251147) (lf 3020251147)) (node (lf 62127843418185) (lf 123158993141812) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 15235481688) (lf 2023635) (lf 2023635))) (node (node (lf 11476787339) (lf 95661001654277) (lf 127557308317776) (lf 11476787339)) (node (lf 417827) (lf 13825720364) (lf 417827) (lf 417827)) (node (lf 136904298930391) (lf 8486529196882861523002) (lf 136904298930391) (lf 136904298930391)) (node (lf 25636487230) (lf 103363488743436) (lf 25636487230) (lf 25636487230))) (node (node (lf 46732801122323) (lf 1116994971095728186) (lf 46732801122323) (lf 46732801122323)) (node (lf 68723570860061) (lf 138552827691132) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266394310) (lf 1135033564296872038) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522871) (lf 7674584206371291693076) (lf 3522871) (lf 3522871))) (node (node (lf 87421510402190) (lf 138553498574972) (lf 87421510402190) (lf 87421510402190)) (node (lf 5973286983) (lf 131955757547564) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 1022431474957811738) (lf 7584194661) (lf 7584194661)) (node (lf 3391851) (lf 14765211674) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1220741) (lf 95668115906606) (lf 7231979457584931782704) (lf 1220741)) (node (lf 33538124849165) (lf 113263388491804) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556881) (lf 125358687682612) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566517) (lf 5682263784414951669772) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961448974183116652550) (lf 1135002771930857477) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825623079) (lf 1080959578684653614) (lf 3825623079) (lf 3825623079)) (node (lf 139103322218701) (lf 1117010369023246412) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195149) (lf 6124994650483552600078) (lf 3195149) (lf 3195149))) (node (node (lf 7895918115861830975622) (lf 1135019264605519877) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015844126878) (lf 837765192095219756) (lf 105015844126878) (lf 105015844126878)) (node (lf 132506789404901) (lf 1022395190134030348) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342661) (lf 7231970434992514236436) (lf 3342661) (lf 3342661))) (node (node (lf 12013854883) (lf 1135039055815114757) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 113261375029294) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 1022408385884373028) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 11811553312) (lf 3252619) (lf 3252619)))) (node (node (node (lf 204805) (lf 131951999623280) (lf 7231979461982978293816) (lf 204805)) (node (lf 105015240155303) (lf 138552290541596) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 1117024657037197364) (lf 14430134467) (lf 14430134467)) (node (lf 13872496542763149099064) (lf 7969687071156861091852) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214731791) (lf 125351036878853) (lf 2214731791) (lf 2214731791)) (node (lf 66524279119913) (lf 117660227715130) (lf 66524279119913) (lf 66524279119913)) (node (lf 843875) (lf 131955758317680) (lf 843875) (lf 843875)) (node (lf 3375389) (lf 7674692289463813898254) (lf 3375389) (lf 3375389))) (node (node (lf 14563877015) (lf 136353267253255) (lf 14563877015) (lf 14563877015)) (node (lf 14161600707) (lf 138546787024940) (lf 14161600707) (lf 14161600707)) (node (lf 9150666052579048063144) (lf 9396051980) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342673) (lf 14765162516) (lf 3342673) (lf 3342673))) (node (node (lf 127004935774371) (lf 136350046027804) (lf 127004935774371) (lf 127004935774371)) (node (lf 12249124496039062568972) (lf 1026933976415895598) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856913457) (lf 1044959919931719728) (lf 62129856913457) (lf 62129856913457)) (node (lf 3359103) (lf 13959299104) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1253521) (lf 5637505031) (lf 114361826410556) (lf 1253521)) (node (lf 62125695672361) (lf 131956428636188) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 123157785247802) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 6936723446222775697420) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 918836587625283642) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559987) (lf 15034073246) (lf 105016045559987) (lf 105016045559987)) (node (lf 134705543946405) (lf 138553498501204) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359023) (lf 84672327663636) (lf 3359023) (lf 3359023))) (node (node (lf 18143888236565) (lf 138546787287045) (lf 18143888236565) (lf 18143888236565)) (node (lf 1468213065706651654) (lf 1080976068271767596) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1958125) (lf 1022431474555158548) (lf 1958125) (lf 1958125)) (node (lf 3539291) (lf 14765178902) (lf 3539291) (lf 3539291))) (node (node (lf 7046832169) (lf 837765192095219740) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132620) (lf 9150611976940543574062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367650955440) (lf 15235268670) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 95660598853637) (lf 7674692301558441803812) (lf 95660598853637) (lf 95660598853637)))))))
set_option maxRecDepth 524288 in
private def p31485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57404551c988f60692717c1b11c5e12628e3c76b0da71f3436951a98952022a457c58b0b2a01340298415238e19b445747b58faa1ed430748af8c4a013c029861b0912252a366c89318b21b3430d8613235219cc2fa88af21d938460d58ddb9c221b5a457cde30c4a186c2cb858b009e013402880531ad6376c138848904a222ba24dc49b024e47063b686d18f9e1b428dcc31916d1126e1d2849aa35346e4366c445088246a205fc283017e1c2c3c086cca37319b42ad91c1086a127c4a591b8a38346a421691c1238f01440278def1b2647161628ddaa38703fc09a51c1811646fe2528cd8a37b092c14151bb82be04f288bc1a90d7f445c35f51b9895246de222808aa36b1f1c38d51b18c861ede3e387b70c1d1c3e3ea870ea35f1efc3b751a78dce1b163e686c4a34706ac717c76f1c231efc3754e09a3121cba6c4c0f3220926e63e786be9127239462c86230c36162c30985f90bee19c48d8821101f6224c704808b2216014c2908d891371224e4498e098082010c7178dcf09de3822475c31d063221aa449c0fb0c26186c33882112362188c2c5867d0116442c01080530a420d1c1a291a31b12245c475889303920c641988ffa9b1338bc6ed850d1c21239662c86230c36162c3098d8911ca153c2fc85f70a0219c4281821101f6010c0458021234708440e848e598b2162c8d388e50422156c2fc4c598c36162c30985590bee26be1de866e91cb469c6c491a3135e46d433e8df7052223924d7cd892346162c33e85fd135e37dc62c91af1821316618c8c5891cb2394876891106322382472c913063223924d7c9ad135e022c2228d2aa34f36248d1861b0c2619c42ac91a6a36b26b44d7919aa34f37dc8d38c59062a0c645da51a78cfa469c1a851b3863e27ca62cd1b318b136268d1861b0cfa184c8d8854f1bee0b9c3398def02c636241568c59182246ce18e8b58a363186c309866f02ca19c28d7c32316d546b635f87cf0da946ae26684c4a353130471451a7922624448cd51a58e561c628d1c67d06551ae603586b90ee146863b787bf0eb1467e1a385f8a33b03d4045417b82ca022a0bcc17b004a05e28cdc291051e022a8ccc21d063a0be28cbc5d104e5465639987370efd464e0b28211232303ec045518f82d643d28c6c7370e65462e38e91898f621e5a8c3c3312255461686d87d0a307179c13c826ea3030ca486bc67d21ad45fe1948696a2fb03cc06b50d7a1ae0c2234ac5b50d2945ee055836707bd45e62168414a19f0f1c1fc46978cfa1a5c34c8619219d45de37691758d7201aa391c7bf0e451c9e3c08726a2e714642b146b18d621bda8b8c5b70bed45be2e885fc8f471e8c2be516d8ba209ba3e9c63d18751aae35587d2a2d719f41148337061945a6114859aa2cf18ac15082a3229e166a8b2c0d3082d1dd63f08774895f16bc85844ab8956021c257448b86521312242c48b0c3e12128b1c5cb066a1a7a8b0c3cf079a00c28afc68122bb44cc8adc5c70d3d456626f8512a2af139c2e9838f0ca614928aac2090406140a8a9c4e709d607923cec6b10f3a15f28a8c6890efb15f43e887e10f391abe357877c8eef1f543bb514f87960f24018514d805a05da8a5d1310fc9452627484eb0061451e3ec87518f621d428a2c4bf0b7a1a628a1c6b10fbf1f7c34f51418c761a0a89fc7d30faa1eaa3d4c55f0f5144f62e1869ea277139432585b90a0544e67ec91379ea2062c755513581a608a419e8272a267448c3ef47038e0644c63e38794a25f086413e8254a15742ac2be512d8afa1dec3d887a2a2570a7417a512984420a7417e51278b1215fc3258502a24b1dd4891c7e10fa144863d88704a23f078c2ea81e68d731e9c35c511d86ae0e4a0e9c0410406074a12fc051040a097c0f1511b829e040409281ad22331b4488bc7cf0dd1043e07281a8821b043c086862ea22b18843168482a22700fc0b0808aa20f14641da910683a706dc0e9511180a60d741e38390a21f174c886c3c70b35441e0289106a2170144103808a8257042c095510982160584095510783ce00bc1ca510580a60ed404551039fca178c7ef40b5807a02d2379c7cf0de543f602890fca203080c02881b703cd43fe12f90faa1fb079c00d808aa1f7014410281e8800f003c003800100d60dfc35987418f9a1d0287cc439011543de35887d10d1143d617d90f38c1a12f2878c1c906421ab2877c67b0b72192c34a50ed85ca0b9c04550eb877e022a874d0e90d121f4435887290f660bd42bc860ea1d315ac2b7860f05ea439e3db87c70e594396084812e8d5b0d9c32080ab09ba13dc3c486ad21c71be43a790e1a17215ec1ef50df80fe12b286ec5d70835436e3f08728a1b30a7417e844da1761a7a223c4470106113286bc6190d2943561c48030a17316c485c50b389ba190c2d590b2a1a71154091846ea1a319f419483390d2a433e2c38308a19b1dd422a83670d621d8423550cb8342098c0cf50c989ca1402863c6d70f7e1b22862c31b043a0be2861c3210392048c78c50c1877219ba85fc67b0d2d42f631f85af06461a0a85dc7e30e571f5439550b98156091a85bc29905e942d633d8694a167072427b47558d8a1f343aa50b18b960864857c69f215b15f43f190ab8faa1e7a854c2a103cd429e1ab83af0c920dda2afc7e10fbd15762ae80890abd) (ReplayFast.packedGroup 6 0x126a810c5c70a21101607a8405204146a61ae8392a2bb185430e866ea043028406b501b809a01441384fd58c92153c3374fa38b56072412146798cf23d5e02984849a73137426f8d389dcb3b94128902c8a03192486085009e2b3e440c08e8c9d03194424386170ce5300e2e585c7180519e63288485090e0d7c1c946778cee184433c499f9d4e3d340c58fd492670ecc1dc83609257129c8d4490182fe062c73048a382be0574339485d8952135a42cc5cf078e105a3cbc4a509091e2e00e801f02ed1c162e7842d0bf901b603e807b00ee01e43c5806d0f3e15143cb88590e09211610e883f8662461c399c7330e6e24aa382c07d00f601dc03c806d0f3e15143cb878b00861e5441f85af0e0a244447089a30c7e0cc4451470580ee01ec03c879f0a8a01f487e828d0ba21e5c42e8275108a0cc43824845908a034c480485d8c7616bc3cf85450ba20cb419d885d108923ae2af87848e0b16bc31d870510bb217447488a38b8e1f7a42ec21d03920a6449991e48e0b010438288c4907f01f403d807700f201b43cf85450f2e1e2c435889110e218fc198915d00861e548f3888a8f2f0a342e88229066e43f4137468990ce0cbc438451389be172442e406d8f16144c021879510b201b445088e1118a169c31d879680db1e2c289885900861e5431f86890b5e01b445b89110f2f0ccc394406d8f16144c42c806d0d1207243cb88a3066220fa3cbc33500821c160e4900c8d13219c19a868880db1e2c289885900861e54036801b00f60cb40f191d70f2e228447088c511d21374110829d05ea07742e4872f0f621c14467479780da01ec00d878b0a2621640f191d7065a010c3ca88eb133e22dc48889a3043242dc26f81dd0b921cbc3d889570e0b1c143cb85cf04aa478c288499f8f16144c42c88eb0b5e0a5c31f832d133e228c73ac21d2389267e3c5851310b223ac00d85af0c7e01b403d81e3065a47340e491d700823d5c48a48eb865a1a26289868890bb0774288485991d6231419188708e53172c3ef471b84f21802358c6b10e511a2631f80430f2a219c438868911151c0e30b84770ce51a2685b85a721ed144e036807b0036078c8eb8041007a010c3ca871b0a261a2419188a111d20cd40ee8fe7047e3a02344c03f0082219c4358891066a07747f382b11e49144e036807b0036078c01e80410086144c34488a111c223a42e58219066a13740ee90291fce3a04277823b0a221c0c12a468980da01ec00d81e3007e00f40208689116e268c19a81dd1fce40947408f2504760abc80d834720411a262d781c9052e18fc036807b0036078c020883f0d120acc1608fea8d131c5c39b87dd0d11144e020886710d6222c44885cb066a18fc2d381dd0a263f9a41fc04120191c6e02187950672216403d801b00da078c8eb83391076210c0e4871a8fef13743c2870d09e60acc29382d30ce11c6e19c803f007a010441f885d03ba3c5473a8fa303161fda289c683052e13743ec87d70f621f1c3cb871b0a261444165837d0a4e13bc157899ea3d318ec8f3c5a70d05475e27391d6859b1cb43e3871b0599479626e87850dee13cc12191e38a4e478613c85f8a3bf1c4c37dc7b10df547768018f47055e41728edc1851b2947662e78435083142de11090b6a3af1514327892ea3ab3c4c8e9ce73030a3e1a8e8c5cf086a17f28e7c545224717342fc4f8383923fc23efc68322461f7a733ce5d1cce06147c14e5d82fe062c72e51cd84420a648e2c2f521ef43dc394449b88d2126a8a8c2a50c5d3886110832f05e924ae3f5915a8f1724ac2a289b70a4e010c3ca89ad09ba38842e8889d0b560a342e388f90c86072427987850f161f843d887290f221c4c28881db22a20d341a7826f06260b4c11482b3053a24928a8c337124a087418a9186a1cf0acc82fc78b0f621c4a710ce2100f601b449585450036079446089b700823d5e0ee8fea9ea7090c793c7890f8e1be2710c8f900861e544d681c9113938662c785fc9bdf44843974dcf9e920abc82f4dc5a1ce183a37fc7e10dfd364e0f78dd69afb173c21a85f69ac7048c41a4d5586ce40424cfc03f00863c9c7a9850d1ead24ce3f0872905e924be2e685209257258c2e785f7086a267a472c6511127127c337479f8ba20a342fc479589ca19242a785008b2f165c44988e50f2a17d43cf842d126621e23cfc54512561e7c4cf843512c51e7e2d4852709ba19f431d879f125d24ce01e8041126531663d8878a9267378c6e7823b1ac524ae499843512551e562cb803d0086224c2a2852711ca13742ca858b0cfa17f41fe87950b4e18ec1468c59125f241c43e892f12e60c7410e85c7078a454262cc63b0cfa1e7c47e8877114a0c7422a8333053a43a23cfc63b0b4e00fc01e8041008613741b384f11aaa35f46e287890f8e1f5c344823f056221aa3cac27909ba24944db89410b8e0a342d483c5113a230410e83330afa1e843cf87c70faa1e54380876f04ae0df405e841512c522be37681b08edf171c28746cd83621d6c3d386ec8d6f1efc35b806a8c471d7c0d587350de1165e62c88930ab6162c36685fd11ca22bc2a284ed0c4e188c2cb85db0ede19b4148808b02be0a340ec8d9321f6070a6dec7890f8e1f5a6c9cd931bde07948e2476f9c3236f407686551c420ea40ab84250eb21efc3b78498a397)) (q (ReplayFast.packedGroup 6 0x44cc34252cf81e202ea966c587061d4b2e14b92c982460ad2963c29725094b160fd9174a58718cc34252c1864e4afe31e9200a52f16a494b52bd878a0f7a95dc12308e14ae62e58bf6a56f1dd436f52b5989a349c0e48ba8a567044409f52b1838a0d8c28452af8246064a956c07f02594aae2e98653071e147a954c3c10acd4a9e0e4864309e54a9614b87b6a5470c6485b52a18c7a1a1294fc6490a114a763238672a537072415952898b5a4a2294cc5a70b5e2ec294bc36709ed4a568b0859aa52710ac948c3c7249f174c92752418c924902947c5af0d0130062e58c00a51b18cc340522b8c7e48aa93bc29d24ed4a2e0ad813ca51316bc5bf528783ba144c8c5d18b05954a1626f87b6a5070a840f15281845e0c3293fc3250c7e1a1293ec6330c7a343293dc6bd0fa145de8bb81a8a4f3022404284b4a4ef0a5c60a527588aa33d2939c29d05ed49c60af8142a4df49bc6308317195149be192831f182949b638b860ea4d7081c0f452698a4e140a933c07f08a149961808178a4c701fc25a52618b760dda92fc56d0d01497614c82faa4b7175c2cd525989ca18ba92bc21d05f549563f186ab0d01494e2d3863b0d01494604c80b4a483193c920524f871e1042926c5d30c2e18441c7851f0cce120a925c62f24930d6c1b95247866e4832922c6450f6d490e01382a4a483150491ac51f0a4615fc2ea9155246a078a91fc527247b123c32c523b8376074291cc123064a11c434192378ece1f6a91ac1b70a0548ce1ab8390a46312fc8fc40c584560314139522f8412078a916c37d082148ae1928682a45318f489752278b72192c34952258cb21e0c3e045018aaa14021b8c5bb06e24322911c22904ed488635787a4a3f716e48fd521f813a035290ec6ab0f85486e088921982ba04f290bc43709ad485610a8560a42718d4295865aa42309cc13a822703cd483e0b0812ca41b08a4184520b83921efa904cfe51fc2195c7e252078d6a1c2c14147cd8b521f32902c42b240712fc26a52018b5e1a0a8ffc20103e61ec28fec6d30d5147ee32590c88f9f194404284a50cee1f3c33951f98b7a1a4a8fbc09d22f947d604e80d6a3e710ac1e3841085170a2c143808aa3e3149c2478676a3df13c48f6c46b23871d9c3c6518f89861a4a897c5ad0d01446e110911aa2530ca4877511b863e1a0c8c282f8a1b316f485a50218c8e19c27b1c2130ac139763b187788fef0e4c016813c8fc31ad438582848fab1214241846102791f3e32485608f9b0d9c27847c784261592209c58d08251f161ab83948f7f190c3fb40bf81c202fa3dec04d1ec51eee1e2918e8f7305fc88d450189ca1402356c5b10d591ece19890d88f63137c81047038c3e1c0a3d7c18d1cb91e9e02391c28edf137c3b747998b8a44ba3c8c32f225113c626e84f0824b00dc092450f89be143a0e6c0390399073e01c81ce839700e40e5436b80760daa1b4c03b06d10db601d836c816300d405840ad806a02b2057c035015d02ce01a80b2826b011c09a40c3808a030a060c045018104a601b8128824f00dc093438180960e021bfc04b06fd0e0e02583828a23137c288474d8faa1d323c3c7d50f0d1af63f086bc8f071f843c846a58f4e1a9239ec7a70e791c263d387088d971e9c365475b8f4e1d6a3a3c7a70e8d1d163df87988e771efc39d46d78f7e1b5a39bc7bf0e891c7e39b871e8e2f1cdc38b46fd8e6e1bf2372c7370dc91d9e3c187668ea71e0c3a946e38f061b8a3d1c7b10f451e6e3d887ae8f131f1c3e247118f8e1c423b1c7c70ec51cfe3e387888e6b1cd439f47738e6a1dca3afc7350ebd1d2639a87488f031e043cd470b8f021c2a37ac7810de91a8e3e786a28d431f34350460f8f7a183a3d2c7bb0c1d1e863dc860e8d7b1ecc307457d8f4a15f235dc7a10af901ae35e806a8d6b1aec03546b38d6a01aa354c6b300d5005635480148d4b1a9400a46a78d4e0052351c6a3002913ce26e84f289eb137427a44f789ba13da878c5b121e146a602991a8926713a449951bb809e46ea8bec04d22f924be273892e90b310b442c47058b6e1c122cbc67b0b2d1a5633d8694a23f014488f51eb81ee02d28aac4e522a94476029911ca26b175c89a51458cf64512884c03f2211441e1049106825700fc09551e7812e02d20f1c05103c5079602881e483cf01440f341eb80a207aa1cac05307290e4e02983928723014c1c8439780a60e5a0f4c05103d142a602890a8862319f418840b9807a02e20e1c4eb03850d862748360825f00fc09740d9809a0362292c4e70a49439601f90e4827f013c09f4141809e05020a1c04f0285035602680d481af013406b40b7807a02da05dc03d017504b601f812c827b013c09e4131807e04c2281c4e50a05141e27285068a47139c291452189ce148228fc4e70a3d074602081d083b301040ec41d5808207520ebc04103ad0dd6021837486e7010c1b9437980860de21bbc04306ed0dee021837a861319f4184430b8cfa0c2a186c67d06190c3e33e830e8a0b1394282450989ca142234dc67b0d351a6633d86988d2719ec3494405809a10123cac5b30f29454e0289152a14f010c85351e5847a08e473e46a18d4200527b1c0d5013e02842cd435f872a13a41af862e9caf395c77881851ec5478e2c9822f045a18bc8e6c45f08c200c224dc1530076) (ReplayFast.packedGroup 6 0x46ec104802b03c51d4e3a985e4a3c70df420e8410941b1e0c3e84a0b8fb21e6c2f248939412048450985a126aa1a0491e8a090fb21f5c3e891890abe281c50584530c3e478c506915b2712149c29788931421478e33e85c31412048450987d10abe281c505861f100a200491e862d23c6114c50187d90eea1e6c2d092ab0a4e179420e924f078612f40b4934f0621282e5038a03247a19f45058a0d09ce0e3c95585d30ca6149431782092505282e50284550fa2157c50387d923121f5c91e93550cfa137c8ad87b7052a4e2429785291422282c3289258a7170e3c3298482a70f09e41a8524d883a149c2f2523d940a185c3088a090242284c2d085c326aa1a043ec87d70fa246243c4855f0d3e11545038a03270e4e24506924d071e284491e8482a7134d5426f87b1058e1eda9c3c5272556283429785291422192450553858a6619629c1c5330cb54e0604b830ca21f139c887537f8fca1e2432c4a01a68a13ca401c12114251a369a28658824304843258a0b140a1a348a28a0106ce16a426e89fd26aa115440184f726fb4d843c248038392278a346c1210c96282c26e8647142227f4502935506261a34194880313c627fc2d5821d03924df43c286f709e6090c29385330a5609e4507912314194df69aa937b88aa1af29bcc69f0aea0bd29b7c7110f121edc15a84650cb91d4e3c487ac8e37194c28f4121a6de28449aa92311402048450785b5216a28141898455078a1d4c2938329100627f44f189ff26fa08749bd8a0b21920d8c9bc85b10ea21bec1ec8243083a1c6a9bec52726aa13742d483670a561e8450687510b9a0f6420e85f6a6f707140e485031415452e29f89c98b9a17da3a9d2311402048450785b5140a1d4c5058801100a280c50389c9086a47446be82130a7e1544506936b011603cc90b841308f60df40d2832d22954dae25084d68ea70f1422a93550b520d9c9b584f082434dbc508923114024d542d1812121de42d4505857f0b0a14cc5028367078a13c43c2878d0f061d4c1ec841d1406281c208924f06fa1dbc5064121a46228042d1936f14224d5418981210b72278c5058533065227fc10e89fd0532072427987850f1e436c37e871705ea090c159832d04f24dd6169834e84ff07243d08c5909e50486189923126de284413f81210a66282c8648503038a4dd44f183630a5e283450083c5140a11549aa821d26f61d94235848f140e194c9b983b709ad4dee2d187510df60f642f18242a6f31c4c3b282b326ef195c2354e2b8f3a1bda090c9e324622804502845504fe38ac9aa8121065227f44ff82990f414dd619489fe8fff1e8c3d0427fa6de284413f87fe90070ca44fe829913fd1ffe3e4852726aa196c16c89fc84ff149c9188a0113c604862e1879b078a168c19489ff043a1e8c4fe85c3140a168c40187ff0bce179413f8281083a107c26b8db925aa06bc6c286eb02421ada9b7d231140228149b7836726e94dbe9188a0126de16a49ba536fa6de283c503849f14064dc621a84d6a6df48c45008a0526de4dc49baca0b100220145038651093e19cc33785551406485c8765373a4920dcc1ab8482a6e34d5427885270a522834327866f093e281a9b7c3c508aa4d549b5536d98b21dea9b5c78d0ea61d9c1ec846b083a123c26b536989e20f649b3c7530f1943061bd83bb21814d9610781d8a6c70eec1bd5361852e1af29aad35514094d7e2a08674a6bb0d8c1ec535b85a6123c3395359843a0bd29abc21d13c54d5632289fca6a7149c13c85e6a6a3170c299933b0d3d433e21590cea69f0cb434f534d8b421a1a9a1d3430fcd4d2e3c387aaa5db4bb43f253498a6613cc9a2865aa68f14cc27853458f0e1f0a9a1c79b0bcd4d062d08680a67f18fc18c8682a67b168431f8680a6771ea42f253398c7a1a0299bc55b00da022a99ac44708a203d420d533382260454998c6670cc218ba09bc02b004a04dc970532f82ba19ac3328141265b0454089862ea657025407880b48d9f1d243675329844e4c9e0f085d504dd100e2bf858d07f90fee201858507f5188e076862308454c96150822d061d4c8e0ae820705d144361bb83730b764432990c5870b320ffa98fc02b004e05f2989c10102fe049a27cc3bb0b6e13e239ac66d262616cc2b146c3899a17f220cc7490db5104e209841886d30da439a86c2a63b06e42cd531b81f6114298cc3f108a14c5e07c844ea62b15fc2c683fea62719b42b25311822246ea987c40901b14c3608b8097060605f2985d1890f4113e627c8374a613045c31753078406078a982c47b02814c0e33682e8a603127c0a052ff812e02da97ec3570f8a15041bb46c7811e030405789b90d8d4bee04780c2a5f313ec1bb40d7812a03c406b50afa15e4bde30592f58d3e42ee85d82f4a5e74734970848321ab04ec86a52f184160752977c14925c6041c36486d702694bb63c4865a98771904321863518754bae2b4869ea5d3197435e87c0a5cf36f427852e581c2037c7dd52e381260302823c0ed01c63b0a78ec3a90746411a70ec037007600e478e4dd59c1a37542868e1c8f031ad43c0853ca5c3473424352398c7e48e28a5d15b22961dba12bc22104ad1f161d787c4a5bf1e243f252dd836a072a96dd0c906e21f1296cc32725af16bc34352d582c604c2899d1330d0d4b4e151830ea5a3))) (q (q (ReplayFast.packedGroup 6 0x507e28b81e50ba21592a0ec02501694c0e0b29302a83714640f34ddb9bb606c2a0cc18527dd505e1dd8376a82b0ed41ca541387ea02daa08c1650cda0f042585119824a44640d4540f86ae0ebc1b9540d87da1122a05c0e907ae02ba9f7c091015d1d5e3ac87570e6e26e49f79409873a0dfaa03c1491c2204d2a02c2150115500e2c2841aa803023c06e80c0a7ff153c9fec5b30bf14fee0888140a7f30e8c1eb818b0c454fde0ca92b2a7eb04240cd813ea7e7042427d53f18746108a9f7c00f015d4fb600c801f01154fae00b801d01154fa61ce8422a7cf011c8bb53e5801a02ba9f1c3f506e54f8621b892aa7bf174c2905313829e4c4a9cec0990136166a101c20327394f761aa850d07014f6e0cc921ea567057c95953d98c661a0a207c5b31af90996206840f0b35097612e82650b35092608082af02490906120856f04914f5e01480d8a7ab058c09650df8106437a9e9c1ef036a073a977c215041a140a002c74722ea00141bf498781d6261a910c3ef0bde112a875d2210979384e07d90ea9c0b0edc1f583728f5f1ebc71f81831c91366e6cd818f0306351a700c4f30f0e1e4a6f2c09d2291370606f92ee9ae735cc6e08de5056235da6e4cd7102a636ca62bc52f1a0102ce1eb80e90165314e27284e718a6315c2978c549b7f380470283a31c25364e6df8d931b9136060ab814f1b014f46078809501a9366e6cd81811aa14f0607280910159370e27284eb25e135e60b184b498bb4f0462e4d739b8635e41558d729b870ab41578dc2a79f0fc405b4dbf83f607d46df4e0187560e9c70053cda79a06340c18d6ea79b35e40bf8d9a9ab303940768d589baf375c6a8818b1af1375e0c68dd6a797007403780b69acb01240228d649bbf025406c4dd7831e350a6e8cdd11bbe07c46eb4dd183fe07d46e853c98db204d26cfcdb102fe367a659cced19660d9c66a53c782fe040424d53518f461cbc17d4a8d951a38b2684c59f26a12a3627284e71519341668285291a114f1609a91c709293bae085812e951b3bac54693c38a5e14cc54253c18a52317a9dfc6c5018523d627284eb11e94ef69de8d250a6634b29dec52b0a5e349a9ddd0db0e1902fe0248251017d4ee60a481349b1f012c0238d8ea76f03ac3f053b58c3a18a424353b39c5a387c32b8dec951b13942738a8d0a562a1a9d8c0c9082d4ebe17d93ad8af612f28f7c5a906ce47ba9d5ce0708d2387a6d7cdaf08d236ca9d4c4e509d20dda9d3c9b901594c66404880d01154c164008805011545ce1f59107876e0dd2775c4e509ce3b765448a930a522a3a767c16102610a6e14d8a1a9ad70edc07c83ed08a126be6ad818b1b05264e07c9318930f1adc29d497d81f211224b7c61d0c2a0efc4d748f5841a0752471c64309de0aca14dcda91b4a0abc6b8411d823a0a6c15a48d589ca139c04380850ac11cf63bf918d05ed1ae607d844e8d37192c34d436d876a0db2005c04700163b0228ec6b9092913fe2bf858704e506fe0df82a489f7057c9824059805a050202bc15f08f60ecc258400b80b2012c774851d08f63bac02b90e51d7a002c77390a706ae016c27d84ff1ddd002e8728ebd00963ba428e847b1dd601640248ed508d2235400584ed03a63b3c27782af1dde3b74334932286db08248b9405b86ae0dda02bc04b1dd2147423d8eeb00923b541c383b5075e44047778ee71d9e13bc005846921ca3af2005c00b00ae016c24a836d0e7a1dc228ec05900923b540258ee9220e3bbc28e8eeb11ea021c04483af02823b9c015810903ce3af44718469130e25f247ac51d1dd6012c77480491daa441c77788f50282057476e86770cae264a47ac05900963ba4016802b02120e5475e88e309ff01640248ed526463b7432b897d11ea11a41578ee71d9e13fc1bb48e380963ba40248ed50a361844853864927323b9c767846909de25ba28ec04b1dd2012476a91071dde01640af83b3028212c408490a70cd6192475e8ee71dba074c76782af09de238a02cc0491daa012c7748d6b1ad201640af847b07660504016932d0a3a0e5202cc0591d91257e23f84810c5d01660248ed500963ba46b58d6900b211fc240862f265a06fc4af81e703d602141028207027a4e9619d834e92bf012c7748eeb00923b541c78519273e3bbc4af89878cae4c8c76e40599dd6012476a804b1dd2261c28585190a3a4e7c02c8eee8a771bac0d840599ad235ac99680491daa012c774805500ae016c02c93231dba195c4be8141010e056c75e81b108d21bac773874506ae14ec2768376930f012476a804b1dd21f147739101220e3b3c2838eef09de261a9d1c20703cd4e86084815b02814e7e28c851d0cdd4e760db81d0a73708141098522978f18fc31d8bc6a73307540e9820f0a414e5e150822d061148be292922f0a3d4e56284820f21914e4e0b1812aa68f18d49a3539181f60d325f2c0f701f60ff22f9cb4317ca07245e045ed8be617b42cd4a0f809e01340d34893940e28244498a0f14064e4421a85cf100216dc1e388590e0a35f4208821301e64dac88253919412224c5078a03086a4e2426484d4a71f0f1c216924ea71b08340ec5389824228229aac48d02be12d29a7c5cd0a8a17da300d19b0bff18042bf85fea50716dc21e85f6a4b3191c34a521d8d02487432c523d871e4aac9c5848d0a4a) (ReplayFast.packedGroup 6 0x11c239dc7590e760daaaa1c52f0cb5550614a8310aa7f0434097553d8ece1c522eec3670c8213741e285a318b21d443d187cd0bba0f629b3d367257954ee23587670f4954e60b5952d232a0be2a9bc02f06de532aa9ac7770e5654ce25e857b05f11bd631b86f4aa6315ec17d552f86ce4d1aa96c16b29f93f267e4818b1e7d4ebe3ba90db275d54ae984817caa53021ca93c0850acd54960e49348a56f53f495b8192aa474d1c9a5d34b0bc9520ea4194fcaa435454a8fc72d097a54762bb87b6aa3711540b59519aa2a53f2a8bc18508e11aee39f86ba8deb137ca6746a78dea1a9aa8ac7790efe1edc8c6857905f94dbe31b936eaa270ee41b9512d878a44b2a88c3d30bd1543e1ad950d87760dcaa85c3c707fd53e61b394f8aa13182c3d14de79bce51da232c4650d79541e05585b1048944b689694fc9e873d0c74d818b1f9554160c88fcaa1d711541e290eaaa0714bc2f35501966a077456154ff883a1e6c2f4536d8c820d9c9b694fd88aa53ea9a4c59f2691394e0c6818f1ca553ee1e284bca9f3167c29993472696179aa7bc6bd0f094db69b684f6a9eb0f1c8b254f381ee02ea1acc35906f1433e2de90cea9e319042cf853308aa0d9c1e284f126da12f2a77c5c50bcd53b62a094eb8c9e1482a74d4cb29a60dca8a6c0292299539e1ac8372a9cb01ac3af8422a9c719242a092410a06141c1d783570b760dca1c6c053071a00c2a70c20703c9537e07c91e6a3eb09bc13685d723e9537622a84bca9b7013c02681a4a377503c86483b52729449e88a91bb09191f1e32585b929a61f1ca3e9126a9b30a840bb8310a9af027413654d58aca140a9cad3950aca4322a0fc203283e449aa69d4cb01120eec0e88502a9a31f0ca67c4550f69533606981a2a99714249ca81d0a99316dc2e783c710b21044995805b07f945962eb9164a98f08a419e83109b330f1c2db885926560ffa6a7cd4f298636622bec3c50afa1e8c8c6877b0f75531674f8f972987025c05c54c184420a7438ec1dd05960954890871ca97f403411f8eaaa97b31643cd84f30472179a9a9c5d504de4d4c29054bb8192104aa5cc109027d52de2ba869ea96b09e42ff54b38266067a87cc43f21f152c618f831d13d952be0bb9324a95b14cc976d2ed227952ae11085c926a14d0e2e1859f227a14cc9a154a98b6a2e4aa53c5a909ba072410c83210f3a1bdc85c518b83ba462ca52c52b0a25528e3218533293105de013802b02ed43ce2e5822106661e8c397877b21e60bf2a50c27d043238ac12253458b56190c2999499268a4a9a9c0c0ab064239e204cc0b901324e02a4ec53325bd38062cf85291c02527296fc33529324b7c89e549f8646086413e90bd1f464cfe37e87dca36f110c8db52a3a67e4614951549d8a52144aa4dc33b06994d6614c831526b1315e2998c56a9330b6432d5471842651c299bc559266d525e2d09488a92b16843ef475781d21d5a093c153024d00160258004a65f139c997435f80a60d7aa42c5bb2909501e0839406a84b0524a12413780f204da945c10925154b6e2dd92daa5ef15c497b47cf810e1f3a3dcc0370f71522e14e948a82530544094424982a20922a49c0e325c5524607180c0a7bb0e9c9ee541f8412507aa3cc14d026948861df92208d8f0374363473587821cd297ec3bb25f951560af94788a330ed428c541b877e51529fac15b27e94c0e10a9302a7c70824a0d53c187724f8a96ec1ef25b94d1e2cf9346a77f06049e0514b8b66452a97cc3bb25f14bee06e92faa5cb038c972504781de411a944c5a125114a662d092988f4f051c3d3470781c20a0c9df870693ff224c4ff546f81e251ba005c0450015016e1d7805a9bbf03c46ef548f87724ea2919c3af2465165e2c18596a23b0ebc88e548d8bae034c13b444d866211348c3548b843a0cc417a50ad89be42b48ad5489a4aa1a7a1b8c55106e1521ea07851ea90b14fc8a583eb2191520e8ca82faa90315a42b792f4a8ff0f0425a417b842205eaa3ec20b03a151ee1098566a8f311f40a054778f6a1c64165547581f202eaa39c3bd096151c68cd8564a8df025406b85d701a9148e3298522a8db192428145198a320e4aa35c5cf0bf651a62c28416a8cf127c242546582b21adaa31d41d0259518607b91e6a43f03cc90f475581ba023c06087550845517e2c785990835517635f810e82530abc094545b81f20fc497f542b82c650ac0964e138e121bb2052c2131c25028e05280a30b35516612889e2a8af03ec10985f5052551562fa87c6a60f06dc983545386ae3812a28c0f50891513e2e783c70b6e166aa26c5ad078a0f628d2c29d05a2469417a544b8b6e0f1c42c825d289303cc3de513fa27e17a2a23c64724615116915927b852e49ea381c4850ca21c0c241544389d2139c314861d090651061d8839284eb037c29d426d84ea163c136469b8b721a6aa1fc5450ced498693083fea87b1f6462c84f6a32f0a348cb543b862e0bdaa1cc2210f65187e30f86170cdd50de1aa837e8eaf1d5c9f45435a2ea1dc424c543386e6503c1ac8410a61304649845431811e0374057542f86aa5022a16c03b074645d2a15c01f0032058c1de808aa853445c05751c18766022a24bc3d10845049e09391c1092d509e1c1874900d54f3e07c93cea84b05fc0d55423855e0b8aa10c4190701)) (q (ReplayFast.packedGroup 6 0x197c2478483090a114c9918de685e318dc5e28c1f189211542d484dd05e11df632981ad185225343be82e188aa0b824a6c1ad25be192ca42922685c3176c0d78637129a2544170548782725692a3bc4dd0d7a183c3c2918d0f9a4d645bc42bf8b9a0a34af082bf125e4b7e22a85db035e18dc4a6895118520b8667282e1170d484609186bd2c150afe2e6828d2bc2194c0d78331053a18dc57f838f0a4a076c5678b2105b2137422a9476835f0afc64b85c7035e0cd45e78ae1035a18dc9088c990a5e42bc3d68c750bae034c96f8599078e09cc63482790b46179a96fd16516d210742d285e4a42316d414685d11bf217f42168c74a15f14bc89887892a9e0b0432d4df98b6a0a342e885f90bfa1c64b0a83bf01a6112215fc1af066a2f3c5708c75125e32220d7c637035e326489e87e70fca1f8c8c487891bf2325c26f95432a9e0afca674df9991218dc5708c75255624bc2938bcf25be303a497c0d32c3106be0d68637181e0b6414b8455191206bc64b84df0e1e51dc5e781db18ea0a3413680d315c106be22a8c0f0ca631d4955938f0a8e14fc634837b192a06bc1b38df88e33020406392108e1f303c14b82d90c6e07748c582cb192a1c64877870f0626564415a477d8b6a192ca4341af852e0b6431b936128ee1e140ed90af125d06b6ad183310ef901960d68065035d586e2d9853f0f3d585e3ec87d723121e24b0b5171885a45c23becc892b460cd45e78ae1193a18dc63a84550d3a034cb0c8c9709be1df464c85a10a5e1a043eb8789250a0af432d477d8bae0a3442c827318d2085c1e285ad0efa44bab0cc5d725560e3c86e945f08260f1c13983bf051a4c6ab0bd5430582553ab0ac26d04124842b09c3230fbd57862d995e0ac23170ca4b53ad82d64eb417e560f99d64e3c68b53478c6e14cc9a3560d9dd604bc151830aac171c3415a56098a4e5262b03c20903d158160ee954ea5d71ed43db87e30fae4baab01c76708dd57d618593971dd657d2aedc5272bb5580614687048147028c0be54c9885a5322a84c31b043a1694a8455ff89ce15747164f278b3e09f49538f271f4557f60eb90c2abf73b3c1a555f983924a9c82f82b8abef2da48788c68a7770a6410e81c905f64eec15c54b581560d9c2d58c590ea21bec3e683e12a0e149c20e94b4abeb075caf9c1c906423c628b7c28d22dd4c7614685d10bfa0fac1f28509263a532aaf8c29925eb0ccc2e5822125e957b6299859f0b861f9caf6879b16ae2f1413e85e6abdb14cc2cf86372bd957be13e9342abdb1f9c3f295e918b21e24153c4f3054e196aaf5c75b08450b8618a82e0abd314cc26e86370fce1f9462c8789268e1eda29bc4df0b8e1ffa170c299043a13742d581c90f42183c62c86fb0e2e46349538fa3048e0acc17a85370a6a039c1708333240d579e2da8698abcb436c3c255e38fc61cac9ac55e18a7e17e28ccc31d23324afaae9c4550c6e0a640b583172ba612f42bd85771b8a0beaaefc0d303494bae975868086df0dbc1b055dd8d021a142d78b57064a27c291fd2ab247e4e2aaedca55255629f2aecc5c722b1497e3bb86ab24be5372aebc29904420beaaeac5331a49574e14c86372ba31dfc357918d05f615e43d255cf8b3e1e8aa6ac1d129a65352a55c4df295557361028292a5334a6434055cb959e048c4eb55c98c96140aae3d47529e617f2ae2c5b50d25570e0e282b2a33346148cc55c1876e1042adfd5530e5956f630682f4a973056ca5c55bb871e194c2e9922eab73554c3eb54878b9a521a857c5270a7e1f3464a42f18442172c87990af05e21ffa475d13d11d654baadbc53f2555521e29f9487219156d69b1837b076e17daad9cf5f214211a484855b1981e56b614e84552b5956be262906aab27172c34f4dff8bae565cac98dfea92b170ca4a55ab8e5a56aaad6d2f70c1e1edc8c695ab8fca4de2ad4d15b0dea1f8a97bc57925ed569ea6787e2ab4b06940d0809d01b1568e2629088a5a34b4434f51698ba245a2ad0d08120ee11a47a340b1811e0374058559f877212d2acec3b50909566e243848508be0e4aacccddf033d565ea258704ab2b16dc021803d2b02253aac9c70504c62162ac8c1231465563e835958d9d9e3d7aac5cfe31ebe062c75b5589a54a3142ac3d2a5159d5616182859a9b3310b46cc55838b6e10b4a855581885a0f1c1fe557f8d02494c2d68cc0aafb0fa42cd552b814654aa72dc1911cb555ee1c6922eaaf305aca784bb7976214ac5db5527a8fe0f04a9354d18c6e303c64a94a3052e1374a68557787720deaabac41d082555ce2dc85088d1b18dca9785330d19546622a9518aae3010c0208508aa8f149c9554fd382fe551a752cea51fa6062c7a5556f8ec611aa9bbc7cd06ce4ddaab6c1db125d55ae21a9164aad31c5c3ee55178fa21dd4a7e84550fae1d8c3ec87512a2e4af2a1ac3ad28695426a8482faaacf05ac25e530189524c02ab2c6492995558e1d586b6aac30e94a1a54f5885653d2aafc64f0a3d557619e94cc8ceb18643108674a68f19642319346aa67436c3ba845502d654caaadc05100a61492a81c5c12a0555663eb8684aaaf48642435555878a0f72aa9c29726dd55460ee8798aa9f17042978510aa9b0304aa5d1a7035550a604880e5030250a2aa4c5bb2191551e0809119829e4462aa2c0370076) (q (ReplayFast.packedGroup 6 0xce459481ad065a18dcb088b2492a712bc0d6832d12a632745418d35227a1f8c39587cb1759254e31b81ad065a12bc4a9829d17e912be0d6832d0c6e2fec19b8339095e2ca25fdc1ad0c6e406c64e8bfb1a2d406e22a832d0ad60a74570833b203534e6a408d38a0372f3c8b187e30d564a3c5b44df982460c5c15a4d398fbe15d48e24d318b9e565a257c45528ee15ac25d8aa50c1612bc55c4d2782720ba2673c5cd2bc12fee14e81ad065a18dc22a95a9165234c419d8bfb22c61f943db84dd1a5614fc9558cea97eb11542b5d2eb0ad615c4a444953ac22326246ec315129922d629995228f8f14cca5e469b8e220aca1f4c2d925950afe03f8292835b19540d682bf1a720ca49cb89530c9616e434d83e9061a0c2c2c7822f0c420a8c26195712a6e339a1f4c1ad057e0ca44a9869b11ba0a542618169035a0ca4b0686551a72254c1f487c70c6e22d40ba9235227a1f8c5a3c77708aa12f42bb94ce91bb06b415f832912a61a6c184822f098622d60d683292c1a195469c895307d21f1c2dc864b2ae24e5ca9b88b50c6e115446e48b5a2c644f445a923502e600c246ec1690fca1f8c3bb84bd0aee561c952817311ba00c23e3cc4d175229fc5fb832102460cd479e43e986524e5c34d867d045245ac92382a3098616e432594cb29a613941f4859b0baa1f1ca0f94d725ed254e0d68d39065258344a981ad272e075c6938df9178a2d1c9a28bf49bf30cd48b195ed14f6312480d8ba492a706b4194939703ae34e48b5924702d23bac14a862b0546349c4a98df9174a53c45bc4df98c6e37e4a7e94f10ef229ec624871102460b6419082b49bf3307c9a28cc092a708a433e85bd1bf205d44a9859b0bae30a46729345170d254e1e383c912a6253c018501b82460c8479e4d27989a2ea453f90c31a4d34e619493970b6a1a5487790d70c32075c117822906163bac69c833520e640347a882b116ae52fc11c91eb208934e65e28b4717ea224c09195f48a8716c489642bf88aa06b431b8543057e130469c95dd0fae1f44388855f22c62f144498dfb85b20a5c19292c89a732fec19a91631bf634e215fc54308aa06b431b82bf203613148448e25066a2f144498bf70b42511280dcbfb066a458c6fe8d39ab121f92673d4d525ed0afe2a18637098a406c15f83130d0a36643e88bdd060f157c8b142bf8a860afc80d84e5098a16dcaca81ad0c6e4e5c673861905460c1c1868d992a6e08bc4a98030860f19f40b48307289e5292673c30b02d23664a5242bf898a11540d686371a720afc19a91631bf61f943f192a50d56339a80dc54318a22fec14b83352b52583c6984d3998a22fec695829722c61374ad34543835a18dc26285432112389480d845522d6491c0b482950f6e1de43eb94fd2bba33222a1c54309ca13140d686370b7642247128d392037406cac78f5f058643947bf501bab96406c62881231505406e0d684c51c4a422422a86372bba1f5c3db92a5057a30a4ad78347226934e611484550cfa45ac9238169052a1edc3bc87d7097a15b41e186810b36175c6754543898a06b4114901b1a72462c7128542a03713140d6822908aa18dc8448e25229e4a6480d87d702d255043db514f98a22eb469593451a69406e22a863724be4a643e187d70f6e4a9415e8c492706313269cc4c5035a08a422a867d0c6e0a342e885b72b2a09cc80d826f2656560c57f8d3922ce0c4269cc2290cfa05a404e81732292166c1e1914f097a07843bc86af0fb6577469c9588a9ab556c01854a5a4be4c745ee548587120d82a3bd25f15724c763f19162a5ef16ecab894d52a6e01cc01852df82463d4291ac3351571462e14685d104de09cc82a81d3259e405c11d8eb68a8718dc5d689f116ae150cabf4df9964a2c845529345159d1006021803d0801379e329956c99cf494c62442bf91262fec5fa8bc5057e13742a1c2d9064a56e215fcbfb24a62fd20d7d0c9281e48d20d6c1af0c6e0cc40d68313129a56c20d6c1ad21de06bc14e8543066244f43f185c3057e18dca6785790f6605ac32f4543857e06bc5928331053a06b433d8de709ca192c2dc95a91a5a339c68985d3125e194c955838f0a8648bc292802f260e06f488685089bcf0afc31b81af1a4e115414e84dd0f6e1de43968331275a29fa5d3d5e32279254609195f8929b0b64198829d2b564bdcaa947cb8636522a32fca7f14f60b86af4913c84ff16ac13f42bf835a0afc2da81af0cf618dc14e833105c2192c87792270626130c32f82d90f96139498e465f853a312c5ab84df08aa3714a4542e1835e0cc414e81ad057e16d431b82e1129a197c3cf8df90a4e1154a3b8b20929b312c6248c1f16ae11542d583c5043a14da170c1af06620afc4a6865f051a1c14170494d853a312c6148c490dea1c143c9828d294a2f123e5c7cb0e5a4d6485b8b468f971c448da82b50596048c53e81dd14111df610e844c8cbf0b6414e865f1a4a2e945fa93590e3f077439691b50595197e16c829d09ba197c9ac83152b7d197e5d3918b168d0bc609193ba857f06b415f864b244e521426142bf857e11540d78331053a18dc17887b70e5a30f49ac8b9885e3137468842bf835e0cc414e85cd09ce06b42da867b0c6e195432982bf0efa4aac1c785270a7e1494917938f03b606f42cd83c305e20b64165871f0f96) (ReplayFast.packedGroup 6 0x20dc419857909c2138c3d9816f02da1a8437380651b7117ce198913d0fc61cac2f98633296252522f9cb970f9629b22b5c8390be60b6c32f8a0505b60cc414e8b970c6615ac3e3465f907217cc16d865f19fe1cd43e3483985b60cc414e863705ba2fd454a863706620a745fa82dd05b627ec0d68331053a18dc5fa82dd2b5217cc16d87351522293c21e914a8f8f0b6c4a685b311ba0b6c14e865f14da32ec18d843d25ea1f1a2b5d12f0ad612e43e8855f21b64c2a2f9c83906620a7431b8bf50be520e641c88dc940b33fc43f8a62929b343c43f8a6891bb0b6c5cb94b1186d21fe18f8c3690731cd432f82db0be633fc6878a6d197605ac21e85b722ce1f1e8b78be88be70b6c2f98331053a18dc16e89e1152a2a2c26e9299299e4c74509473587a2197c16d85f309921cd4536831b21051cd61e8865f05b617cc198829d035a0b7454a8a5f14f210d49b588390e69197e18e8c368ae718e4a4c451da56242e2170c21d0b4a1e8a16dc2e105b617cc531833102d6459c6198be3062e342c83942e185b606b216ec16b0cbd0b6e2f98331228a43bc2b9913d0fca1e2417087c716ea21fc43d8b8f0c6a52b46848ba705ba0b6c210c41f084214723e3c331227a1f8c39585db0b4a1f1c3e589d285c30cc489e87e30eee17cc8779145053a0b8446e89f32a5a2dea46ec331053a0b8431b913d0fc61cac2f985a50f9656a45428a5714e2551c92f45738be615cc46e8b9306620a74a788b1091bb17cc8a2863706620a745ae894d296d15ce2f98bd911ba15cc5a989ed02d60c5c7cb457397b217cc8a2829d0ae6528c94c92f51f2e05ac50248ddaa42237454d894d062e271a46ec8dd0be6451487786950c624e0c26e951f298a05aca91551f8be61a5431890ef228a3e5ca8f831b2a470a345e08a18aa4317cc8a290ef0d2a18c49c184dd2532547ca62c6950c6253140b58120a98b0a74ad3916297b317cc34a863121de451414e82eb02d205e494c951f17b22d4c4f68b43062e4bd25ecd14529464bd4a62812101562f62a8fc331053a4e0c26e951f129a0c5418b951913d1547ea8f8221043a2cf2a8fc331053a0bf49c2d4a50e594e0e198829d2706253418a831713e52e9e31a93848ae717cc34a86310b6a0cc414e82eb043a528cad5948120e611343c4833f0ae616fca5e9609174d1f1e2f98331053a0874a7885c3227a11343f3831b14ca18d43e354f194d20c6c97a907306762f9aa6bc31b14412e9e50d8b5318360c6c5d346a7886a135232fc63708aa197a0e6c6a70399493e0278139236d1cd621a84d706a247442ff8585249e085439a54b79846546c5124b5da96e2d7418b89f6a96f0c5418d8a24a9470c5418d8a1aa7072884a8d8c209a170cec58542718bae09c267bc28d2749335e21e93828be717cca5b8313186e33fc66b8d0f0b86113410e8b9699af17cca5b8313053a4bd461b8be9051a2e5c10e844d0b8e342c66b843523a216149278cf6986f18cca43427181a609c25e0c5b523a12e9ea45872f0ea24e1c055827907ba10742fe45f386260a7497a94b70be618d431c8c3516a62f0410e844d0b86171c61c961b186d24be19d892e8be70c4ca5b85f316a6087422685c31872535c61945f386260cc414e95ab0f121c4497a94b705b252641598527038a17cc89d8331174e2e3ca518b92974f2e9c0e48d028be707142da94bd2b9217caa6bc5b50626286c5a98c2523a209e49029387183553560b594faa9a71b4c9dc54d1871e12328b8c5cf22e152f62da879ea96f0c4c31b83312b59511610e9444a94b11543db5387843a4e1c3e5548986760682a43c29d066234e2a3bcf471e26060c0c78eff25fe3952a39d41f06a1250e4a1816509a551162e1844ca87316142c685f8a83f020403f82e8a70f1ac4a8353838b6e45ba4a1c4d328e6135241cc21d04f220e43e5831b0e5e1beca83894312824b2a41cc83510724b2a9a3c1891ce54c2ea5b82fc84bf0d4412f834aa5ef10f42ff52ed89be4c2c28952eb8992134a965c28f236e147e9b584d7093a466a1c3c5470ca617341c3851ea54b10f426a5299851a526a92fd13d0fce1e6c2e192ed0bce0b4c9c3523589ba0d9ca9d518b833e068419d8ddea2cf172ca1c514f86fa55d42f4501b95b64aac572429f89c60a7c35e4dff867653326fdc07f290d379e297876e92a70c84387c21904fa541a1f4c7890c6e13741f4465faa2a547c9d644af8c6e37ea1f4d3470f6d06b625783e9065243bc25783e9065206b419c94af13ae2b3c0918b2105b2075c55283212be607247678ff287d312bc0d6832d0c6e1c3c1f4829d1bce0cec32f95d31bfd197e0d6832d1412197c4a992f48e37175438d43e98e1e12bc0d6832d193244f43f2871107d243bca6843e9946618dc18983e9181d37fe14e8bc508aa05aca9087909bcf06b4196863715c20a744eb8acf05b20c5c09182b50e1a436c0b5927292a70c4c877470f8e1e254c537470f895e06b46ff833b1bce458c3f1872b0fca1e248da901b0e1e05ac3c8470f8c6e303cb04870ea03706b419686371466287c14e95a92bb652626f3cbcf1412574c5e2470f835a0cb45e78c0f0e1e0b6414b8c971bce0b2a6ffc4af0cf606b41968637067e2bfc6ff84c32bce489c18995b1129a2fee51995f71929254e61e95d3191112be0d684af12a6))))) (q (q (q (ReplayFast.packedGroup 6 0x7524ccd1c5133234a468a8f99264a2c9c5d5830b061a18842c79399189e07247fd899b86422a024cccd151f3245ac4cd8999238a4c94185830d0c32188415185870b1e08bca65922f06ae00c28a7c2a1045a0c427cccc4f065234dc5d590bd0fa2157c7cc833724793e6662783291a6e2eac85e87d10abe48f462783291a6e2eac85e87d70c7e3454593822906220a547cc8dfd09721eda15dc63f06424b0409187d70e220aea68ad14f1a2a2a028a7ca81164e2eac69b8327098a422418090829a2b2c9c5d5832921de313c67e8eeb1a520c840918f3d2be60ce40bb81d6964f313c59392991a6e2eac85e87d90f3646242d7832d1a2a0cd45fc822919d224bc069948d226a34bc0ed8279051a171c8ac914f1a654a6694c833517f14a661968329272e2eac4cd8999045248348b58c4f0c320a8c5938175150200c41909299198e026405584c31d354a665408c4f17564a6467e92d32bfa34a2a78c64502460ae2969c12f1dd64b4a915c5ad2455471619c8b268aeb025c01845698c1a18142ba8569238953660d0809d03494ec621793b0a9a305b456f4cbb878e32ea29ac3650a6a13c2a62c7ab0d5644baa5bc3b5072552c622a91eea6e74dcc3e654ad887a1322a38d04909de3fc29ced39d016951ae30b8611094204e42434ca38f12328aa2fc4c90d4d506e2d480ab26ad5016a9793739b7a48a29b3c3350fbd4d760b68c7ea673173c20846cd8d9a109a654c16d19514b2e193831d145d2f9e2e185cb17cd48fe18e9486a47b458c5fc52258992133a5ebc33117ad39761b385a7257a545c3418189032253f472e921d88aa0d9c23851938c2e1844246512586ce4d9c94a4e21863e0cc471050d5853a37148c3501b8a522cca6c4c37d0a521dba683c0ab1d5d341602d9092994b03ec2254ca38c62185c91f4ca186722bd264fc1691905325e2d09338991b174c91e4c83a9fa44949144c798be2166a636d2250f61315e2d0852f243928362d0954f141a1a02609cac304fa2ab25e9cd031a1a14ac6834b6d98ae3412572c087010a158433b49538a9e17fa48bc2970e220ae248ac4110eef0ecc1ca47538b66153c9ff8fd50a0217dc8c98670851308f475b422b877e50120d3cae5191a31e464b81a7051210d45b686a6834f320c64b8c79034e245448b920518da0f146098ca10b461ddc3a98ca312a6135c20e84310456327c3d587e30bca1a7c8b18527065a2f4c86a85d701a6503ca2f8272993f328c65085a30e9a1e1c1ec952f06c6327c2dc864b272908ae20e8ca30b4609e4a0d85e921aa08ac3d54c13886a147c5e047b5852e19143da428999420a246524b6d92a6135a51bc3bd08250a262d0828892a7128448a84cd12a628dc63685b718f20f1c2e78d7d23a2216420882131b1128de4a984cd093e328c24e84a1091e245448b8a3723362f0463c4a37a036320a4a9cca1093e328c641935d18da133431b849d091e2b9451b84550d1a327c63c92cb28660d8c2eb846b18262db45e987650df6254a9aecca1097e32942d0828915c9406e31b8915122e32942d692290fae1e2432c85270c020a2480d52cb893a128448a891726ba32942d68289259616cc2e786c2a6bb16e432591fb272a51c45e050d5a3f6327c299836721251dde1448ca1034e1944323849f288e320c337867318da28dc26b83c508aa149c20e83bf0bca4dcc3d587770e9a3b3c25e83dd030250ea3a9c2891942069c91384d309aa327c247849f083a328c5d385330ea50a26144832d194232940d38c130c7e525a144cca505122f4c86a863f182543560d38915122e1a043e8877518f2034c2eb94f51bfe0694636816902720f1425e86090f3a085c139828b08620c1e1c2841285133294609863f0d0209c618387d084571d349ae41a7834e170c65041a7834e172c5e941a7834e4c7c63c82890456079c63c80d30b7e105c2cc828d04e108ae63c85bf04560a2621a8c9684570a24069841728d616641048270834f31e42df8915122e034c146833b04e609b40d381bd04564354a2f51bb840a06f412d81e282870e3c8dd413d828604f4328932ca947191c3495499a0a63cc42349048a8773f6c7f084691e254f161518310a70700a401394e8a6af1f341b39366a1c702ac2d890e28e2b580c38a4839891e11a441c52ad8172530c117830e8dbb009495646a58642439a0b8c6a50dba05c234dd0bd0646072434d87d6a4b708a492d4d098b6e342298ec3c50f454c2e89d82030a414ac627295fea2d319f48b452a78316541294cc5bb2a6d4a5e11694d8826f01c409b52958c824a5a931c5b72b011f3632087cca4bf16ac95350f7a20a022c0268412a1cf16ac95381c921cd388687b92729c13569407981a49b7320cc70496048e3f0a7438f88329a1f0ef42244d0b84424d5a1ffc43d07fe0fec98a83c9282e4a0a684c43d0bf932ee2168410986f0c644f24be983161b1a5f1c2792a0d2f669ce91ea972f16e4ab84b938a7e1412545c6b12171293e04192629427034c86e4a058e5a0bea4a6d32d027923761b1852723f520e61ec8837883a135a419c29d1c411f1e11082f48e6b194ca68437586ae0dd2350c5c30bc9197e07291768be74aac58c456b8b9e4a5216ec14d27890b6e024804705a105be0b5943a82db0cc42b5913d0fc6170c16d829d0be618dc16e8bf5299e) (ReplayFast.packedGroup 6 0x3ac6f04065a6261b443748064aa9f0e748ba4dd189ca13ac6e892f11b254f6e07993daaa830604a0355238d6626e49f7c18127dd5196a658dd2a82f110491a51739b4205fc6c151539b42060c6f841cf809e073a703c6432bf112561d48423234212526e9c04b0092374a6f5c1551bd531760f691531b25316e0b68a3098a7139c6298c5d2a4614cc62d44f19c0e505c8b98e27291e18742c485910c52139402d8483082213c2908d2111c59505e703948f1c0e505c8b9946498bb139c62e8c528a6b14d43c65173a2e6381aa32c5890b02519245ac59f116935ce6b9880c9313383c4c455058b12164420b54658bee4574546541789ca13a4a0b514989ca139c8a453bd873e51928b9c3b7275145262fa8f62933338b49088e168e471624272858109ce15749cc85fc89e3381c8b9948f19b2541467184f1064e2e12278c58909ca16042738cdb19ba338c2d3863b0d061f6462c84f10a4e14a429585f722ba0902082c04f02220412383c61d0c52013c02984888aeb094c383453589ca139c9de41cf821245220e5c0f907e202ea085c04d021504a627384e91331049624a81ad0931041627584e9007a15d2081c20504c2454a008c23b13c9002637587230dd21bcc3688151006e07e41578129024a0b8c0048011020a040c31b86b70396073c35e85ab0f0a14d20eac4e509d60752a9dc5a926d14f6e13193daaa2f02548f5523d84ee547413941e58b1216040f29517247a17e2a8bd5170b021e7c8b7953784124672a8bc61d0c2a532ca8b55238a5614a41205517aa2e19c2a90c61d0c2a19c433981631235547e2c8858117ca0ff49f591eaa3fb187427284e70c2a47f4338551d89ce13ac10281e6821700fc27584e9013a042c0184e75853a39d2a8bc4e709d608240f345c98b92530619794c0aa0b1394274861524620de28b9c4e509d245ca707ce0f1c5950f62d3863b287a494aa65c4e709d64e8a707cdd90a1a383a6d7cdaf1ae152de7168e0709de3732a41c17302ea45229e3cd87278e368a37ec6fd048d51a692f95e526b150ce07b9403a7d602d29d6c3c12731476e8ed8d6f831606046b753ab842a46729ccc2131a294cb62c485810bf94a669d58d86a3b7476c6b8511b8c76446a0f2c4e709d60a3c14681e4a4fb187430a8672a4bb07f40758284a4af37346f0823b1ac149166e68ded055e361a91ec20922a548d627284e7010602042b0522f89ce13a4a5b52118bc63782701cdc709de380a8fec67307823d8a6f2c1111bc947e61e08560a38b293c8e0c3bd089d3c9e10c8f26a33b0efc68a517981ca053c0c581a8a2b30efc26b5141877a4672893cfad1ce608ec7df50ad835a1e32854c12303923c827ccc57f28d137066b08d87031636ea69ec03f007a01047908e7d03163eb269dc835064223e2686c323064e4c62493c3a723f924861dd9432923715642ad808a92173f8c0c581811ebe04ac7cf48ff921e23fc24f890a920715fca0148ff924224244818927121e014c026848f0826476467e84cd123623fc913868d1225249e4878053009a249c4818cfd8856104a493c92711fe243c02680531206104c266804f1dda3dfc7f18dc11906242262bc63318ad33be2e78053009a0f1c8bc4ccf8c8e47e2653c3b3077a104264dc5452abd317e192899a980b0c9493f956905710e461d984fb08f600b41c84bf9809e014c2464bbb852e0b649b74b378c42449a593c36719352a4e0c5808f2a9926f602991c0880316642c384009377190491a416f853205ba120c241166d1a762e48b2684831e341208a928ad30c7410e83330b962eaa178c5c7043a16c4856424197760904653816b05e234f42d78cef0ad2333ca7a8c05066649f488d456997f21abc18d89bb29aa1a742b442f198be0bc4667821d063605ac14c94831a190bc618d816b097e48c49138c5f1a1a18c41788d3a9377087418d94d50b6218242be424199fa0cf411489bd137609048b5920d272e05cc0ba803119de0f3489a85d701a6523420d8287071642a2120cf991a7a33f46778c5f15262eec85e87d90df60c9419e913529ea034c13c834729e6333c0d280ab21ca090474a82af1ca93e665498c5f1f322eea85dc4550c8a48427ccc32921de451469d8d0d21e2333a67eccfd1a7a0ca419c834b1bde0d327aac21105253a5e2d796129bdf0844a0f829299fb49f460291630fc61aac9478bba9937048c7aa4c4f83163a5a540c3671e7d26661d883948f1b266464d8331053a33f422a878d0d5e2a040b593ad189e12f439686452a3934de22a9244837f139c329838f0ba61cd43178525265a06fa699c3cf019e106a697c31702d64972694c4dd2b9d0f863e8868687b70f842b683da9a2b139c272856299d316b4aaa4cc78fb2316492f4bab8fbe1a7c30390ba8fd30cc489e478d9332326c198878d1a661fa489e499b8b421a0a3c6cbab0e621e34694899b1a6e266464d8a8117f30c742d7821d0e621f6c0b586830c0e0bea4cdc999193643bc627831305322a045d5816b24ad1e364cd87db0f1a266464d8bf9198e2eac68a8d37063a33a268ad4bd0a4e497c6274ce98b5245025fcc99b051a1c14674499b97f2266464d873113361e42593c32f106607746f78254933705ac5404999933247146278d151f3245ac5fc8d2f03ba4c940f58b271756266c81241d5841e)) (q (ReplayFast.packedGroup 6 0x18cc02080430a7e141c28286110c2e18642bf85870b7625944e288c511960cdc64f8310938b25ec3eb87890ace20c431989c517770b6432e49c58ace247c191807b00f20ba44bd87d7106218cc02189738e220b6414b936f056a11a46f4496592e6234c29082d9052e076c32e82cf091e04cc24389648a7f25ec3eb87890ace20c431985270cb60b644bd87d70f12159c41886330a4e196424787d90f36249448f85af003623a446288d70baa14fc11483370ca623bc2e185e726a609e49f18273108644542428195298d25ee2b3891f0b5e4a3441849258ace247c2d788310c6649542b3891f0b5e20c431986810ace20c48ad832d00ee01ec03c807d0a1643f448f87d7124a14bc4bd89a50ba20a340b6826f045224424bdc4df0082010c293852f0a0a16cc4bb88ef06462eea492c7d70f121f648c485671062456c319865b05821ec248fc87d0ace20c443587fd120f49fc3eb8711095d218e19287fc906322642b3897b0c7a20c447982970b5e1a0c3e887750fae11544ae88630f6e37fc2bb816929b920c62b3832311e5159e41888991ac620c42b3887710d621f42de890704520cdc8c0490790e2574c3fe48319062271447c8567128200f40218907124a19f4114891f12c7498c4b1491f80f601f44e09345135a34142dd910f12c5241e1758d88906327242b3883112da26a44708907065220a4ae98910920f159c41889c9135224dc2de8d5d04520cdc86b4831920e20c4465914511b520c64838831007e010448f95f302464df248fc81f120e247c0d68830923f451440c490790620ca448f890702da204248fc3291062072448f4907865220c4483891f82da2312483c329007e010448f90a9120d247e1948019002e01040be816b1f1920c64bd864111e6072475683291062247c0918f529d5b23cc756832110613ab64bd803f00824dcc78c45679ac64f5c9fa8567113223cc87888308acf4f5c1b38079007e0104021807b0ace05b4438832905d221ac16c8f331fea0ac482c4567a7ae05b41b389c900f200f4021807b00fa0ba481c88c5066e0ca490686190d2a159c47792530b8653e4756823d20e940e6020804305b240e29facd6327ae272403c807b13520ba4470888b05b220a401f803d0156048c723503983923fd2748c03d0082010c7fa8e91047640e29ebc97b11a64df60b68907139225b4194887d248e4d1430c869512ed4dce0918830a6db02ac0918e50a4f70d9c0e4900e9ac726046a9807b00f20ba447c803f1ac63cea929c8e10a6623ba8f7cea109de3aa2471c8e321651a6e14b82d90d3546c626e91b0a2bf07249c04fc19f4e0ac47e04f53864205ac9dd4de59c923c1c0c08efa9bc3055479b4d8982da24926aec16d1ab324444e489249aaf169c2d7888a9aa723e416c89c4880310046a8c49f09a5100619d892f21fa52342cc840108a245926a6c4dd0f3a1bdc7d14d4b8c8247ba6a2c393091934fe2d481c926d9341602080430b7655c428286490ac9328e0e4901097fb0d9c8594b978b42457a4e4c64b172d1cce39993588d17127c32395570ce50ebe07995cc86eb0ebc1ba461382e60a8ca63452b81ea0ec420493d70725133e8568a628217042c51941cfa556069a085ca2d021628ec3238a3d039e28e43248a35145e185c30884cf24a628c43ec849f252646240d38d890905133e51593730a4e14a40d392ab1461073e0858a3b1462127c26b84351459042e5178815102218c4518810b146a192c51e8a2d08aa08cc51c85a1039e1a040d38ca30fad08ce2d984350a3e47420e7c4df142a18c42d0927b0d01042e32a8a1509da19340e78a390216173c51641cf8a66279c92f8c590f9215ca0dac41d099d042e2da810b23a228b20adc2330f39042e3258a350216279c2d58a15039216d434c8313145e1854309827917b20a341ff8121145608647a992948217191c51d8a2f035a28bc3258a35097e28ac1b3868b0c8e28ec30b861102b6042c0da8a311a0a120a0daca350a6628e46be8a2c8217056c3458647147628bc3258a350c62123c51984cd021614ac29981a7139228e20adca2f0c8e149c51d81ad0c9628d426e8a150c6212fc515845526fa1f32085c4bf296228aa06ac4f106c64a62033cdbb002b019c27880e501be3784aa98d591a7e45240818d5d1a9a55546ab83550a1a00546a280d51a8e041c1c084192771035627895551aae0d540858d4300ab50843d3401581ca554c6f08d592292357406f8d3f02063534aaa8d570a1a01540268de50029015627884e509ce010406a89a2802b554c0728de101be34fc0818d4d1ab245246ae95551aae143402684f10c3a18a42c9862b09ca139c6a38015007e056c02a8d51061e069c1778d5303364fd4241914104162cac06ac4ef1a95015600a803f039e554c0728de101be34fc0818d4d1ab245246ae95551aae14342788dc31a9613bc1a185930c5613942738d530622069c59580cd06662ff200ac0e52aa6351c6f080df1a7e040c6a68d5922923574aaa8d570a1a036c2c9862b09ce370c00a80d51aa60c4419881a6802b554c0728de101be34fc0818d4d1a9606d42788d59229235746a181012aaa355c1aa80550076023400a874927b9554e06f95531ad15556204944189ce13a4a205553aa2e3782131c42b259d03560cd826301a945261df91489bc3) (ReplayFast.packedGroup 6 0x8642da8329046219ec01e804324c6233c2d5803d0082010c0e48d4d1fe237341e185ed07f9200620082190b96232c47e8fa30fdb0ccc8a186f68cb718d40208e911fda13bc32d472980da271426e886b0d021f8c43e84550f691a6e438850584421132200c09111520244450809110ce024403688c1139222dc01f804121522002036c401012201b428288a106461a6c2dd872880db01b42d085c30122219c43e886b066a18f443187de8e53024403c807700f601f439488a9178e228498288b7052e048c0e48c048e5301b43948271257d1ca6469949f12d91a6e04887291152234c31f869a8e5301b4048807900ee006c021807b00fa18f44cd87d70fa21c442af86810d3622849828297095e048c60288bd0392559445b469b80da09c44cd46818122458c43344018802141619a86810c7e5844036440180da170c04888a90c7a525c282806d0122229445492290fb21e6c45985a10b8610042ed809100ee006c03e8651093e135c20e844b0bca56ec29388b90cde14a432488b68a0b0244450806d114a22a491487d70f1218f400d8041008601ec45e9405116e078c85785731172149c45686530a4215fc282468180da234c27fc63d2c21100604888ac80db10042d6806d012213fc46988a910fa0c8c14f456784e242f227fc63f11a5100620084ff10ee00f40218d048a7f173464d44ff912a1006036809111a642f43e8855f22c622a215ec5b30082010c5c9406d857a01b403d807905d2024401e8043215a100445e88a1114e0b6421a926320ce3a5483483d71149100631e803d00860cd48b18bf50fc60a5c35588cf24524a3c9318876857b18f404888bb057a23ba036c655012218f433f806d0b3a115434087d10abe458c450829700f6024400d81e30fae4a148d884ff080225744c895bb136513fe048801b12b22634add89b08803010c3ca91d713450af619a829717e90a7e19a872881230af40488887107653d443c40918802159c29f8455217a1f443ba863d0b5e1f5c01f803d006623a414b829f0f6e15dc2708d851abe12f4091811f01221fb40b84401857a236c46794f510850af634d84ff0bb6159c33f82bd00f201dc03d807d0982253c4c1840110a91a6e2b384ff0bb619fc15e807700fa1a6c42f89490896127c912469b857a14fc2b3867f007e010c427849f0d35217e15e853f0ace13fc31e85c3292e0cb433f803f0032010c06981a526021a6e26495b289ff01ec03c807700fa159c33f82bd09fe217c4ac898d0992100227fc5670cfe14fc15e80430ba21e54146806d1aae115427f82bd0ace19fc0368585110e20ecab5887889ff161c29f85670c7a23a427f8297217a1f5c8d892850d36268a27fc8c5066e13fc46780d31085235e26283fa90330d9c46b45078c92141a2b3c567113a23e440c89ad0a7e00fc02090a9106920662b382bd0c9225cc4a0889d11f214fc01f803d123e20d22b3c5670a7e0af44e48647065242d42de881911c2271449289369033159c15e8647065242d42de853f007e00f4021881906ce24ec43587fd02463cfc726818f1e1524ee29f8329057a191c85a85bd10320d9c03c8077007a010c03d807d1276341c98c493b8a7e0d9c02080431945206601f8041119621dc86188188acf14fc2b38d5909ba190443888c503920a5c408832102460ae49bd870c912319142d589508acf0af444885671276227492c8894927714fc4bd864109ba00fc020821d127623e418a81c921aa25dc2338f18927714fc15e80410086191c85a86950b7a23bc49d831503920d9c7fe497b857a207c4e486470d2a26922b3c89106620af4189897b291646343f58d0d103e27244d2856722b6268a686c31329161cb414e853f09ba1904a52497b912214fc01e8043113a271444a94bd0a4e25ec3c287cd10ee341693188789123224429f803f0032005c682886b0ffa05f4091831702d63bea682c7e9066201e403b807b00fa1f8c39587cb26b24c62448c3130b8622443be89c5913a2724445489186260af444889c5288a2274a238886938b170c3be887691230c4c2e183310a7e0d9c4bb897b0f0a22443be886a92f714fc32084dd053a4dea448c2bd0a7e0d9c01f804321661f343fe85270a52048c4488f490c9e0d048104977913a23e4a4595e5216525ce02080430b7614224b2c5c30bcd255e2da94a2924b20a401f803d123f048c0558e549223191414b86bd08ce0ae2474c331063a39d246bd0bd1b7a42ca418c5b122f5207e02189ad0f2a270234dc2bd122226944ab8337051a326c2a28273081217fa29fc53f057a01e403b8041008601ec03e896d13921e5432494e3130225dc283850921fa16842e185270afe161c43e88d3217a0c8c31f87d9292a1e6c19691828c1b06040bf8e548acf1514a5e453f90fa234c0e48d3d103d0af62b388310c66247c29f82bd0d36234a15ec91f0ace01e403b807b00fa34342b388310c6614fc26e91e90fae235ca5288310a7e159c8f487d70ec61f6462c891f09ba2494319803d0086183415e949511de233c93193771195235e418853f0ace47a43eb8789123e137449286330cb6484c29388e911ae4aac4674925a17a0c8c16c95b88a7f247c2b388310c6601e4021807b12f61f5c3c482e90a7e25b447082d9064625cc32e453f906205b44bd87d70f1246d449285671062))) (q (q (ReplayFast.packedGroup 6 0x5c018408b802e022a11ec23d047238ca4a0c33517ad22562b988950f8124ee0f4926b041219da49bc017077a4642492c6411cb922de2e288b690fb012c43e407b875201ea283c1550a0d119e0728466923f190c7a9401b843a006a48cc04b277923f63168b3691f306b49ae46a58c861a92479c5ab1c0d23be33e925a91d318fc62f48e1878e4ec246dc6412439234e2d49356919f16a489248cb8c66283238fc32f0e3d228632288a091330c5444c48c5873650da03bc3b300ed0ebe13083ae9183117ca4248bd897e433a45dc641296922e60a793f8916f1694a5043ff8b6e0ffa459c6392a4922b62e7944a91534ea488648a78ca63232452c64321cd228614c8df8913b191496448998c864eea44ac63926c1222e31a9348910f552ca48487d81da553a43cc3d70d6121de0a380ff10124f22438c18f1fb121ae105834890cf010c755486398220c8451a485f84e244ba42ac1db0679213e01080731087074403e483b885647cc209946f262920d63e29262882b45c421683c70b9e13a427384f1282a0d8c20a932b24c517b600b91710e0a084c21685cf078e2164208959701e60ed488286150c52187468a84a51146121a29fd1a3024901b62db853f23ae139c2cb91cf269e01b48dd91110bd915262a491229053005c876422b802e08aa25dc4550b860cc430787ff231a12ec17e481f806a548a408c15101ca062c004810e90131b2c3a380c1001e0dfa400c1a302791ace1d1803b01da055435947fd806a037435447f587a20d4c1b947ed81ca03b475947d38b6205ac10e912c8e5316f43238677068e42d219ec0d30bae0cf4911471d802e175c329838f0a4a284c69981e122c2473409d848c8df318cc31f87d28d6303949f7469d87460eac846469b806e00d472046898b4a086413e82428d033ff49b290748cbf0a5c16c80328cb73d1c0c58e9e8a8f00a4016817c8a0f0604087447381ea4c3a236c0392589119e0c09117277d100632385270a5219bc32781a6878711cc302846c872b08a413742a9802e022c0bd82130ce1061600b80fb014a05ec33840918baa53b410194e280fb16cc2a7946c80f7054c09291c70f4d01e600b804f239501de23d84fb005a0e52036c5b70b9a10ec2a385f6808753cc1a640418df61f64343403f84320c6ca8386b1106500f6110869c8067190c94d401b8636072454593588033149c283401780da0f0c01984010b9601e403b8899002e0064194869a8033191c02190b520ee16f443b836710f9005e00c83c300da01dc44c8647080200cc03c88950b3e005c00d85cb007e00f40218313056242d472a8f590b7a13bc43b868107ae4cea00cc077007e00f40208f211cfa006480181910ff900661e1807700321ff203bc4010066005c00d83c300f207241548184803723bc13e886a802f100401983c300da01e403b809100f60a4c4e4867b007a005c00d8041008601f423388f310d6191c7f88e8d28e208fc82b903d0ac20ca43f68231119616f4918910f129d119e03b8033012201ec14983c3007e01042338ff11e620abc158903b207a0d0419486892089119e2008033078601e403b809100f60a4c0208f8280f301dc048807b0526272401f803d134a222c13e8f311d1a20a40c58fbe80db0f0c4e480330802024403c8077007a010403d865505d20a4c036832908ce269444588e104fa0b6481b8fed047e3a12233c033080218d4233865b04fa5274435465b80f601e432a82e9007a0104477889503920b647f9823d1ced119e03b8033012201ec149840122c61f943c480790caa0ba419a934311de225416c865a80db00cc200806d066a05b448c88712bde35621e1c467078600cc0488077008201ec1498ff088cf01b401989c108ce10021e1c06d0066270420083c308cf09f444e43c380da00fc01e83c31e623a3444e823f207a23e4157903b08ce26021e1c0770066024403d8292857b0ac41578e8e806701b401f803d0e5200cc15e88f9106a0f0c11d8981024639521e1c2bd00da20d4394803d0082010c73e80ab12c6250215ec0330e521004036803f007a0aa415e823b1d3e395419483c303920abc6ac8e9506660d0475543c38802172c3be88c4857b1ca401982a9030a34f440441858082400c19482bd00330ca401e80411cfa00fc7908019002e06140be8f8c857b1004af88810855300f402091e4806700cc15e83130552496403c807b0cbe0ba41e1465f807e010415582ad1e410f0e01f80411ff20ac479d42bd80661004394803d00820af44628335297e0ce442142bd80661ca403c807700f601f418d9318855301b40198d3b0e5100ce20087290432176c03682a90066207c4d682bd078626da233c03f106a048c1a38f30878701b447c85cb1aa60cd414b871c806701b415488f90fea10043948219007e00f4019804103923e8c37c873f2166497c1d383c31fe23c8473e83471ff234f47d681510402197a1e1c04120050aa63948079007e0104021807d13920f0c92c86951be6400c7a390770c620aa40e488d306ce11a44659081228a12d2154c8e1135225b415782a908d2119c97443c388022724036832907862384af88d58878710042e5872904320ca401e8041008616ac1e188010fda07246a68e7d07aa40423f6c4010432172c40488c50fda541a1e1c0910036005c39484010b96) (ReplayFast.packedGroup 6 0x18145d241cd852e1f943f187110f6e1cac15a82b908ae11648c382d5044608940e64605a4622dec5c786452a3516b60b585ad22ce2d222d6c16b063e2a9c5c4885b0e621abc5d294f516f616b4a6a86051c41216e1989272909b14a492f4845831a39ca41fc3290986579a185c2a302e60c2a41dcf09031e392a416c36723da4a5234bc3370d2d209685f86990c324b3240ec08724cd205e29381db0f611fc60b587f08777171c2e18c0086b70eec1ad8376900f0cc419a8bbc8ff7168c3cd95110f451fce18793250c560a8c2b54369a8160f5c1b447f1843a0b8439782f88fdf1394324862e8fb7191c868478f84520cdc139474d866e0d2a292c64f05a60b9c17282cb03b61494290827704de03cc4a4474b8c9e150432486708dc70ec4204945085fb0a740b582fc8dc305ac86246dda4b216d43278545239e0d1c810456f8ec21c34322812311424d6c2374555917a016c41d451d86524512287c85927a2560a286c5cf0b6a17da27ec0c9034913de33d85cd0b6a166a1efc5b50bf90f6e863940085e710441df9334848f02ac3a886fb0a3a0f6a119c5b10df61d4405590e0832709f4a77406181721b7405d4041800201841898041133a00e401b89b7032616bc3fd88690c7e0a5c60241938326091c01c803705e618fc119868285e723b42a785b30f3e227c15bc2710d0d091e01c80371112237c85e863f0467245c3eb4193806a00e401b88d9110a209431f90bd0fb21f5c3ed86fb0e221b8c12386890572064c10b88b1052a05a419b8310808308cc03083130082248c422889a808301043fd886f107e00d401b856f0d0e1f443ed855f0dc6456c17981928083010410e890c808316bc01a8039008101861898329121a20940308968821b4064809850d1fd5018e31e89bd246e4d02030c035006e05ac4e086e10325005e2d892bc8003005c11983df056e00044d580611329017690b805d09ad018632487f3093e194447286730aaa20a490b896080bf04349ea405d886220a2000c017056e1d2c3c787bb0eca1924000805d00be018c03080350076262c42684f709fa1b2c00280c10a1e1f1496d8eaf259e3b9a287c2330072404c774910101a640bc0ee88aa89fb000c02e805f00c600dc37687710db206c424c81351e263f847b58109260113de02e805f00c6018401c803b0a4e13dc28780050dda06c47ed84fd1f59143e01c803b211e13f480944f78b4208cc2e3805d00be018c01d837d0f8a143c7ed8793226206c43a687ad0dda13dcaf586a08f77192424f86510cde19cc2aa855705ce1eec90b89488f77127ca33921700f11e3e3c78929136225123c7c5bb0fde19244a3849f0ca219cc28084d7087e20a23b2c54f081d1d2e4aa874b093e26123a5c4d7085624d44d8896a8adb0b4c33b44f5821a483a00bc2b70466269c4bc898f0fe20f7c4e1863d09ea1d8c3eb934112b6005c12044f58c7a26f215bc2b7046615b427a44f7806a00ec95e44f587be25fc01c8035119d0ade11983df09ee15b449f874b19ae26fc294859f09ea1e143c1876f0f1e1c5c47b837d007200dc3218297056e0b4c4ca849f0e051d2e45f8039132a127c47b86431c0226fc37ec43d09ad1b7e33683508adb00e401d943c89ef08cc1ef89c30b4e26b439f87d7112e0f7c4e190bd11e10f7e01a8039007613dc1ef89a70ada24f48a288f106260ca444b90b3123a16ac3c7821d0df915b627b83df134e00d401c88cf12f10f7e325923111e224f41ef897889ef13dc2b686470dbe00d401b88df100e2344877831306524adc0b588c28dbf0f7c01a803b10f620744b585b1064243bc95e83290e9624143ba90db043a1eea1efc3c5006a00ec32289bd0eca1d843a8877507be16742d890b50ff60ca4a96886e8adb511c01c8037126a43bc1898329119224b447d82990dbd13dea2384f70b5216ac43a44f7806a00e440b84f7119e21ea27bc817105a0c4c194885b007200ec871873f0ada13dc4e088c290b700d401c885a905b205c92c882c90b7233c40e482d806a00e401d92bd119e1d3c4ba873f09e9205ea23881710ea20b492c8939125a13d432091c3137920b601b83291192247c47d44f5807200ec29484f4846708cc41646df88aa1914aa2953d057115b601c803b0c8613da119c233111e0c844734233806a00dc42d856f0ada08cc0d3816b03261b7c3ba90db21e908ce42d888f046626d42d5912913411b8637084550ec6551242dc85b12e2191447349c18c0e181401a803702d6064c9d786de90b700d401b885b03261b843b18971137b1154aa2485b82d205ac42d81a7046626d401a8039006e0ca419c830b061a0a54473888f042e0ae48ef8246936f169c8f48dbd135926ce8a38ce8846725c4119863d08aa55143b19558936318f422a95450eca1d4401a803b0b5a4af2119c233105926b601c803b0c7613da119c327111d01060208246802f005c11949a9802e54824d2c0172281268e00b94829237005c48d4991802e26f23a9c0170ea5180600b8600931b005c87b456b802e15aa4c1c017249d260600b957a8a3f005c28f438d802e0e324bdc01721f125de00b91b682f7005c0bd4973802e4f82052c017014925b600b92f292c7005c970495d802e4732145c017051524ae00b892a92b3005c8cd4951802e45824a7c0172215252600b91048063)) (q (ReplayFast.packedGroup 6 0x14b44fa457b9d52410c771818b28b115e6024900b1f563c6c7f790051d9a0e9c0ff814f04a2481a01ec5b524b2173c01e9303233d00f62da803d1afa0bc201ec957007a1334178440f8c860a642d487cd06ce1e149b490db0af60bd21e9c6bd0add0bc613d84c312ad00f612c85b524b209ec2e795c725aa09542d686dd22de17f413c83431fb213b49b285270626103c7a882f1200e418475182af031627f401e8a2285e313b49b2900d20ca3aac157818b07a627941788a22881f44dc50b946913d109ee12c84ed299209ea1b8c02d005e0a9213dc5ad04aa0964a23827b0a4e2e1ca348c2885b7283c16bd3eb27da05f2168c19f2912036213dd44724b20ca413d90210ca23362159c089010a12b213dc2e505ce0d041a385ff0876110404593ed27d605f4507884684b3255c32382b30a9e47ec12c944706e245c41f5884f12a625648df872884b3095414e82590b5a09ec92c8957056616d42a786e10e5a1c4418991fb06c601f40e2872f04660b44655854f00fa103c2d542d1a9e2130c2078c1884b30954168822104f616b492c831302d6096417c42d1856609ec2da854f0f3e09542d68b3d02de096612a829d0566153c2da879f0e5a09642bc8221167a34dc5a1425984aa0a7413d85b50566153c3cf925906261b7412c8b3d1696137c2f68b4284b316b439691b504aa0a7416d87110e5e09ec159865524b21b7402083130bb609645ad82d105a622845c842d18a9e1b748108651173909662e591892242077438f803d0a26469412c95d90402052c07083a10fc109ee159854f0b6a1e7c12a925906261b7413d89e313ea1c7c01e82d304f240849ff86510b9e2e1213dc5b50566153c3cf925904aa342c2d6831322560acc2a785b50f3e09542d6865524b21b7402083130bb61cbc3969189236a0b5c4fe8a2310160a740ee871f007a144caec82d123fe09ec1d0814b0f010b5e15985b50a9e1e7c9c485ad0e5a46d432a85db0dba4964189804104aa0acc2a7872f23120a6416d82d70afa0d1c810865114e515f69ff85cf14b10b5e0ee871f007a144caec91ff05ae09ec1d0878085671b742d6825504460acc680873318690ae610e85b10af90ace11182550b5a1b741598a851442137c14c93591a6e1cb2159c255044608742d6925906261b7432382b91a4a312426f82b28573087491882b92a72332a15cc4df0b8e0ae43e98c2085730874159c2990bd9095692c832906261b740d384df04aa0acc293854f057228d46088645052e2b8c22a90bb25da0b4c67b8bd085730acc293825524b20ca432382b9169a28546078415a462506c60342b984aa1904159854f0a4e496419486dd034e137c14b84550d7a4bb43c2925f0f9a1c6459f960116c10ace12a925906521b740d384df06261efc20a86410d5a0a5c22a86bd0e1a0acc15c82d3024640843288a308d5b0c4c5a68a150d5a301c8b88c08882b255c20a8c11181245c420784c2882b137c92c83130c8e0a5c32284550d7a1c3415c8123082a28d23dfd259065216d40e2913b0f7e32546be8c768f7f095492c83290dba069c2da84df0f7e40843288c0d03922d9a3dfc31305a60d1c2fc85cf18120a5c0e490bb13cd1e0e3c184ef1b9d1e0e7a782af20c51d4e2ff85f90b9e343a37fcfe71f6240ac8148f251da207ec27783a7029e01143c045ab8b560d1ca3e8677005e544a2d5c5ff0bf20edc2e78373089200bc04081d0882b20545168a310b9e19443a94255a4b20ca42da82550a9e31fc6be8c7084ab10542da879f24b20ca436e81a70b5a0c4c2e38a2f18162d946408bcb03ba0954632917118e1095610c81c921721bdc63886ff0b9e478412a4415882a4964194829718151056293925906521b740d385ad0626191c2d584150f0619cc16987bf250e2ef44528bd08f7f4a1c59f4783a4b20ca43288c7c882b4964194841506762b72134c269080a166a20ac5b522de0a342e885590dba585402680f5082916ae2d5828d12ae16d42e886c324b20ca463f45aba4b20ca433085270dba069c189864718162d946408bcb0a2616ac0e487830f7d1c665b18c0924be31da2d6c3310b591816091891e8b5b496419486dd034e171c1968313066a181438c851124b20ca436e89cd13fe20542d64719865a496419486dd118e201c2d68ac48c0b496419486dd179624242d68adc8a23048c322829709be115485d94cf0d7a0b4c16087930ec214448f8846e8bdb05ac69b8a048b5b1744a5e828d0ab21c6420ac829069d0bf62f684151a61088e17e8b6b04460ce455342fd974a2e3c2d6816d1766191c9188b7b154e088c19d8b49044227cc196952d232a0bf222ccf5f25aa4282112cc4f1e79088e22c8b6b171e088c5da863d2366521a111c85b0c8e11645b5833113e6088c189887121b2219a111c45916d6216c1118bb10fd22e3c1988dfd1112223411245ad93e616b45da445990b611645d28b891736127c26b84d3085618145bd445988b22e9242dcba5176605b45b58459176a18cc5c78aa717122e6c42d8b7b1906217c0b494cd1691216e21594c92526135c5d88baf0f6f123c62b460587a2132222cc3290a3a2d645bd8b8f052e27cc04c960d0246361422a8f471caa34dc0c4877929f5115e32882d5893e0174339422596b2191409181cc844749643238b5906520a5c5b589f30662) (q (ReplayFast.packedGroup 6 0x14c20d403f8c8e436413d94c3216a43bc27782e503b242fc88480430022135c2a183450af617b40bc949b081e2efc60c8c2d16a200fc604440f8d4a088c5b98b631706103c18b95328d4b1a945ef8c77196233b401fc27d007d1a960e4816f2702318a2f6c33915da2c04564915f153d15ee02190ef0af60ce44e8457b94ae28644f5816f1459150e9c8922111ca294c112c2251cd23f1c0c88f08844b08940c6883a82df0c540b744ef8c8e42fc33b84ef077e436426b84c289df004487786770c8e19cc3278f6306a1119e19a89fe87ab0cc460a423f86ce1dec3bc87510ec64af40c888da846b00cc82f90b280871b7413c85ed065a191c86c804321de004411f90031be63a7cafd8f4707aa088c11a8fcf0316119c5438a4714ca0a5c32285c30ff611543d043d5865a57ec7a3900300863a7c6f983d5046a07247e784678316289450b8a1b0b861ee42a143d5865a57ec7a380431d3e37cc7e7818b029e27944f689e908ce190c14b90ea847f0cb413d8647217e17b486c8043216a161c8778011066208fc1ea871f06124b4c31082a3218213bc24f857b173d13be32390d921de42d42c3832d0022010c2f68331047e0f5438f83090c4243041868169052a4b4c339866f05a6149c27794a90ea60d9c5bf44ef89de28945348d3f149513be3528c392836308a1eac22318aa0c84543423f8c8e42d486c90ef0dba09ec85f832d066209e42f680430b3a161c277822310c60c2496985c30c420a8c860857b0cde149c4b287ab0e3208fc11b8dcb1f5a4044855818f07aa291a38cceaf1d6a39cc72a8469031a29922bdc57b065a133424f93010696504438c87291cfa3abc7598e731caa39640fd83a301da06340a793e68e5308fc80a8fad0ece404238cd019047e3ae2277c64721b243bc13d90bf065a0cc42f6804309de1c64abb92d5099a127c1a594111d72424c7b08fe51172427a38cc32d0c8e436402185ed04f6004485a90ef0dba0cc4277859d0b0e16142bf87290e3219cc17387832ab6029426b4783a2b23d8a38cc2790c42193c1848f63034e0efc1da85c10822179c3d6873f0e311ca680c8eb90cde08fc310864f1fca0c2439481a689df191c85f832d216a161c87790d90a4e13bc33784010c420c22277d57725aa13342778eaf202208fc3a944ef89de405473e8fad0ecf22e479047539d5e3f6c7ac9011031e0ac44f2473384460c54a6b472b847e13bc111472984462dbc4f38529031e421238fca3916de30548af8c6e8dff1eb44b246e18106022414946dd865a0d32356cf911f36178c7d0427b8c8e436413d423d847a3b2c11d8e3685b70b9c17282db105117b619690ef03b20b9443545ad8b860ae618d82b88b571944ace866e8afb0cd459f457b807600e401a8e7a8af30cc419a8bce8adb0cd41988ab085e30bc419882548a5b130c91342f58642400a178c2f1065231a2178c64704f7130c85f425984060764143826e84ab09643f1872b04aa4d6414c827b06260bdc0b589e884f71cac9ac829913d20c5c3e38a9d16820cec83941af8c9e191c2dc8541035d06ee0dd850884b332bc5bc801104aa0a6418a935921b633142d2825922b6330a12cc6470c9e174c9058cc1038f193c0e3425596f231a419490ef1982072457987db06720a8452281d706423fea0e3c54126150046178801104b209542d69259062616d436e8647038e16a413d82f5053214b44f6888117220f140b594ab168652f4146916f1716156c2ac8bc112ee194445186788a5b190c14c85a909ba11541e28d3713761e943a787671072236a207c7850e1a1f3445085270ad90bd65a989e50c821154a96816b053a545213dc21d02de09ec397912a84f71bec13d8c2514362f8c8e8427b98b21f3445d85271afa28620e3c01104f6096426e82550b5a4964189803d043a05bc60d852d0c820a749c2416f853251a49ac85270e5e1cb433b8c590e220b4c471403d89ba2d3c4f48b750532190c22a8dc502dd00460e382590a4e16b401e825500220bd4207803d04f63062296d25904aa16b4189912a881f087424792590626286461288bb1a961cbcade42f5807a2d42008c2f5038e149c12c85ad04aa004413d9259062616d420742f585ea1cbc2bc87930dba16b412a825904f600f40e3852728d214b45be8513168114b662c87cd17050bd62d68255053209ec4ab9259062616d429682f48af3071c29382590b5a0954a34801104f6496418985b50e561e1c85b840f16821f345a1440fa8d245bc19d841d153a103c550452d898605bc266916f1a1500460e386610ab21b7492c85b512ae16b412c827b002200f4323834f051a0a4429694db2b4a228c4ac452d84f6496436e85b512ae16b412c8011069e0a440e3855b007a2bfc423892a838f16d44ab827b007a071c14885790bee16fc12c84ed051e076436e879f24b253cc1a182790b5a0044abb92d504aa403429684dd0f0615f48f7818b1022288ca6089fc8af3133468741c78dba49642da89570b5a096413d80112042194401e85ff099a3362008c4ed2aee4b5432a80410bb60b949818341068e07643cf85ff24d651d4266875301b603d437f85790a5a15f40e3857b09de40fc750818b002115ee7549043047615ea2becfd709de3f42296cf4f09de3d220e3c1c9038e01240a7857b09de40fc75093b70316) (ReplayFast.packedGroup 6 0x89c5e7841508aa303c11284df0f6a1c04aa84227a88e00f419482f9082a191c0e38c0f0246243c32885bd29460954008867b0676118c6bd8c75078e175c069859b22ca2384113842907d620a4ab290211ec6585220ac03d0652511c17c81c7181e0c4c20a85c30af2118c28881a688c7243c38e8c74882b00f4194944715c20be61989447007a191c1898651038e16f4a51837108aa05ac1128acf043a169433d953305f254d437b873118521c0435783c7097a15dc14e84bb0c8231242728463178a175c8b284150b35118e3449551038a538c62541c7844a0044a23803d14fe0ca45198313043a287c14c84550b4a1914a4584bb0e5a46c426f8a7b14aa29f42e981c688af00f41899444882b0fac113956488030144104808a84ab4b547678672846f048c3228647204219bc169848f0e2a2272112c651046e089412a83d38c8e0f4c01e425584aa00f41948b6884ab089412a8223046e194401e83290626191c91888e5093e4304293867305a60d04767840116c20a5c3e6905f1139100609184dd0c8a0a64450870d06623d2c7a484630d79089612a82370ca200f4194864713ce0a644f8923111ca127c4f485270ce60d0476783310449095611b803d065209544f381230c8a0c4c22a840106c611c43b087690e2e191414b94f1038a538c0d384df0d79100622a803d065209544f385b9046e19141898647219214242a081c5034e137c14b926d29e109563238255288e00f411b89f10ca20f4e1898371853211540b593af0add0bce19892de84ab16e43288501244e00f419486470cf606ec3f792490986432424f82550ce506ee1b894e906e606ea12ac03d244e0b4c17383412606130c0d782370b721944280803d06260044323867b0532139419882550e5a49cc0b484d70f76112c07a88010cf10956388889d13ea137c69b4237807a0ca4189864713ca2d345ab9231169e0a74198952d02d61cf2112c2232182137432083670f9a3d2484384650f09010e1ba95c106f500fe2e185e90f5244f201ec03f0c8e42d42c38043061a0c3c19c86210c5a0a8c01e8aa50d162a8a01ec043046e191c85a8587007e0c3419c916b007a0f1411282551572275c2e594a684ab010c11b803f0c8e42d42c3830f054618b431090ef264a075c1868339044a160433d868b2a7e09544ea4237808600fc32390b50b0e0c3c151862d0c420c3419c90ef16421a2c58c404387a600f41e28225007e191c85a859d21de43640088043082a137432181c905e628e42e18a2f08aa0d9c94a882d119e1e14247879d03b2100411b900126c61a02179c2f321e2321220ac3d30086191c8778913192a31dc22b8c8a85e70c840e490ef05e642149b2900285e7191c85a857f21de149c200852925aa069c12a864f03a61482021c043044a4d6439886af0e5e087418a8299007a191c85a859d0b0a15fc87790d900220bcc20a84ef2a5a15864158a5708ae29c2277c3c514ca340c055816b0b86353c3f84415a6b21cbc37d8c59043a0c5426e81c9003651a47d1931d252a177c53442f398b20f1420a864508aa14dc5fe8d1119ca3494955838f05e5105667c8cfb0b8634a21e9c4150c8e436485f84c3044a0a6487782230c8600f40218647216a16742bf801109de19441e944ef9716546c4f743d38532088c32184dd078a13bc24f85ed17160f4c4f744ef844619cc33784d705ca149c1df841d0ac24da4aad836700ba2e0a20ac64710e62da45b1845716cd089611282d585aa19445aa42d590da191c5ab8b5105aa2d52112c03f0c8e42d42c38225061a0c3c19c86210c5a0a8c567868b1599089601e80430022089461c8c15043a28945ae9538844b00f402190ef044a087420a8c3514421ccca9c441589ba10542d68a1a882b137410e8647216a167413dc64104f508961e2864721de303c6088c0b08aa19041b38a15082a20c4200874f091e55ba01ec225007e010c32390b50b0e43bc86c803d142e27a4523816f14560c3419c89ce807b00fc32390b50b3a161c87790d9002200f46108b4f1846306c26e864109de301c1868339158d13be10e827b853a12ea01ec67b0c8e004487790b50b02089423581d9007e010c2c390d904f6088c5ba8455007a13bc5b083172a6615ba277c30d06722a7201ec621061e00f45b0446baa7e3b3c098864f15c909ee19082551972048c79e8efb02d63284635425586420724af98f8b02fe3ea20ecc1d926ca0b9433b4225807e191c86c822504aa127c96a827b148605ac633427b8c8e42d42c390ef21b20c34992833903ae30744e78aef15ea430c54e42558086191c86c8254844b010c32390d9044a095612a8c1e844b191c86c849f095204c45218c1d16ee32d419081231df500fe32390ef21b205a401f848f044a09ec24f8c1d186230fc32090cd29f9089632390bf21b2130c3528647216a15fc85f803f272643bc86c9577091e530c0b480430b3a1614266849f08d6089436e84ef29fa048c11f8a8089df2c242778cd08dbb088c19080ab1c92048c679446b94c21914a7e84550ef21d8c235836714e11a9632390b50afe42fc01f939321b2530c021858504aa133424f8a43044a32b457884ef8332105a207d3090c5e490c0be403f89de191c85a803f081e017413d45ed88aa2e2a2bdc1990699150e21b84310115103e2c2857f009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cce73280e91f751c5e4a890dc81bb1c5c76180dd1cc91cc6398873301d2038c71847339cd60374762473181ca03b406f8e388e5b05442ee472982aa0524779471f809a03c4045471da5ca411c76b47198a5e575238bc0e501be38d238ad1e90c764b9a0a9c14f02a503860708ec48e1b00940a04701829e06a2294c5330a522ee237bc0e101ce38c236ec15d27f5054e0a981471ed11ace0a481571de912ee07a84ba8d5f03e422846a582be0502345c6d10d651a0636987a689670ecc23d815f096519e62c0859107f9183e81181f1207517b60d491a70185177e0af89908bbb0804ab145ad83f2508a130c261040a078a2ced281006115f62ec859a85470a8c47e4577866a2aca2b7d0ad19f515a64ef80ab15551586009818f0f5d0b2e16c81dd059514b69cb8339295d126e26f852f11290da60c381891c81004e7338de4801b126c234800d00260da2288c39d10ed14160b680110481140609c816689df15741da911d272912ee1db8450833b05040ce42f3894e0bca238c0f71ea911ae24f84d688cb168c3cd875107b223742f244638c8a4aea214d0db0abe0a741989378882b16bc2b443dd843a0c7422643d5809a26921e9c0dd10ed0dc60dc81d085e3054c0ab81591e090afe1f69474846b03e41db940c839b0e8c39d8422838303fc9dc412781fe049a0d7c3670445010604282be807b11546a5401b8382166a008c011003600f419482f1007a0ca4008801b16ce10541e9842902460c4c63380ab008208645e692b702d22b7c6ff8c728083004400d803d0652319c008803d065206bc00d842916ce0f4c20a90f119161d2c0d382350b4a191422a83c5052e14da008c3dd0caa00f400881af0e960104276841507a610a40918645046a006c1898883173a137c0e687e8802310541e984290246006c01e83130022191c33d83dd06e21874af883d5168a2a8c198833b1ea110a611a801b007a0ca418984291461115e13c834e885351144f74415807a0ca400d8b55181a0f7622b823487ab4b5423543d3803600f41948c7d007a0c4c00d8235288a2e2a179c4a905b70a2c9d24235803600f41948011191e004400d823518850b5626e90d4846b00f4194801124ee06bc00d831319ea2e7c53a82d506621cb48c687110fd653c40e48d190e96456c68d41af803600f4189801105a606bc11a82f305b6310a179c011003608d467a42db94ea228438690db05ab522c5cf4235835e00f47678341003608d416d82d505e627ba16ac2db05a90be63208645144108d611a82db88ae06ba11ac01b171506be01e801b065231f401e801b0652303417c82db07a208d4169801b007a0ca41898c8b052e06bc0d384df21750be600d803d065228c216dc01b007a0ca41788c66846b0b4c00d803d06520c4c11a82db05e2301a16dc03d06260ca400d82d3046a0b6c51582f1a88e322216dc4dd052e42ea11ac367046a2d9c8788c0c846b28544f38297046908de0138236859b0cc42be422781121142112d4bb1319071e079808a83773cec79582c51ded006e11382250ca200f419483130c8e006c472849f0ce6135c1698341077e0be416d816901ea06940998331053a0b34939401b844e071c1e881bb0a5a298c5c68c3319f20cc400d4227837600f41948c7f007a0ca40dd89090ca2191c24f867300ba31c2112c1bb007a0ca456e801103762c4401e8313288a06ec55041c7838e0894178822503761944323849f0ce624c402e8caa844b06eca238b0b044e08940dd803d062600441e9833b288e0f1c49780d30bae459450988e10852014c3288011105240843e780a52c290f4e5c1944519a907060e08231046f00941524227802206ec5f38225288e00f41898cfb288a14145a14225837600f4194944718fd071e0dd803d0652302c0dd803d062600445a99445187106ee0e3803d0652089c0dd8c0f0a5a2fea0ddc1c7044a194401e832906260044323867b11ca127c293867306820d1c11b8a15118e305460383c50156234c60885b90a0206bc0dd87ef1052069c92484df2aca142445b81b7177a09b40658c08846f0a5c01e83130ca2191c24f867305a608940e388e50a4e08dc45281231d9e0ca426b94751caa02ac63587bb18c508de322803d06520c4c323867b08aa0a5c4528a350b7214040d781bb034e1fbc26f92490c1e142438b95c2844f071c1128651007a0ca418986470cf6089c472849f0a4e19cc16982e505ce0d04767823705322294269869109ae03541df83d307aa0be43ea813d00a6150cacd81af0ac10f562a3930902fa009ca74856087a70b4c450870d21b61f2a17cc1a301ea0b6a11bc21d007a0ca41898011046e0be4a2283d52a710be6466805d1831095605585a5043a0f14a96816b0ef61dfc3a886fb231a0f74a8385e12a1108de406805d1431089e112821d038e089c11b8c1f143e130c913952d189217743bd4237844a071c3288237148a191432384c3244e115453d90c103920d9c416900f091e076211bc65107a5089e328803d062600443238c4d06e229fa0e3c651007a0ca418980110c8e511c0e38227189a0dc464c4227807a511c19482f9044e069c12a8ae0844f1944a2381c705f200f41948455046e303c1128313082a2f3c1138ae0846f00f41948c0f06260a5c11b44158a4e15047938c9484ab00f4194944705f2) (ReplayFast.packedGroup 6 0x11dc3658e291c4e103a498c341034916f61a081a2821f51fc25a83bd111d040643a8fe31ebe3e7c447895711c60404a3f81a902be1b9ca698f7e80b7012c8bb403d807a4cac02d810f03460ce4195400992623d7c8358e250011016e0089227007a176c4a992cf0b7a1a4c308861712b64e946ef83c707f20ee402d935492b70ef498b840926a9254e2ed92270022549c087895312ab25540cf495781d603b48274939802212d2442c16328c5219e02588668d7f43940cf458b8b16165420d403da5aa00f2223c9f902da279a01ec10f007a111a283d47f111d111e2b084ce807b1afc28380c9009a111c1fd810f09461294328808b0aae123c2b0888f0a4e298c522803d14f51afe087856114a9155e32485570ce1111e1a7810f088e176c28380c9033622141e88f7f1f3e3f8c7af8eb7038246b43584507821e158406e8f9f1fc63bb447187ae888f176c49c844707a203747cf8fe31ebe41ac75b94190d7e141a087c10f023306641a7410f8232293c8f3810e92ab04e423d8a370969254e8e2888e91f323e43c643db9d6e3d7c77683db1efd046608c810f012e0d3c1808197067605f401595bb03d641ac7bf82c52069043e9c9834f032e043a1edc3db0f4d043e06e810e823304644a2c197069d046600889450ca24e4c1a7830112a6025c43d817d0cce0464246922f1c524c224a9c0e1021f562c7f1810f20a9251e8228f71058640ea4a2c5db09464c5c49fd393127b562c52a493981ea470249ac47d03491b2e33e86ca92631c040d481551e711b2e18189a30c5d000e00193b8816302c43d345838f4e1b4c373870081631b5436c89b90d9602c413e92fa87f7542c98a858307f520e641c8622925b4bfcac544f3a69613ca2f6c5ed1f4a07e47db47a9a27a1ea44b24929a1ca068248ac4e909ce16442c489149247384c0d8491f8afe161c137491da4a20c4248bd4610fe1244e2cf85a50445243e7f18eb703023e7a486c3c1272a1572484d47509a9241632390b4815f0394057490186560d42294c529044509a613487bc91fb039c07490508cb7196c7e748cf919e21b2458d1d50c1b18344588efe91f739640c58ef691ef004419540dd8dee0372478c18f031a3952476c0110991043e0878f7e91cf053c0a48ef691cb0e9c1d0908e91c7053c0aa8f3a91bf0d2c46ec21106d123667be9031058a41a2468ceb91fca062c7b048cf9136062c44b47a589e245dc3d2839b1c15233606f80e51c7923260c58e8c918f51841a748c380820d4245fcfdf1d66062c7ae48bd9f8a3dac1628fb49177277c0b689cc837b06f40f140098012405a45cc17f031a3e5a43dc4c5111d21ce43686ad10e605fc43d46f781d61bda0ddc1bb23a606ec0bf88b18316398a38ecf811ee2178c7be40e18e3a0382455d02d20460b0c7b748a385920b1483242c19ef23dbc1608f7289eb13d433848a18cda223a44fcfe32106060c7cf489d81ee0aa244dce8d1d72178c75948979e623d842f18f5c821f052475b810f1dd9223e84e90550bc64292446c39d130d2226a389056910b0ef422848838bb6139c27291f91331220600884ca90fb03cc154487b9e62178c7b048799b3e35fa43bc86f1f7d15862b08fe290eb3d7c7f1817f1f3d21ce356886d02fe3d72438c54d011521be798817f1f2121b68818fbe90d721b44358e45031e3cb2436cfb91cca064478143fb87f64c841e383b911520d5c20846a5804a1a92435c18b031a3a1a434c19725652006a47859c87970fec01483cb24c11a96352819e8ffb1ff44008e9b03023e52400c1831001218e4318fbc905b05e400947ed905a1fb2433c0471ef5218e745818b1e5d16762c0859107f10c2e9cb830b0b39216e2c9923c909f0ee4a73483b810601fc2584839873a0eac825456192023bf40c08e5086d3059417440138ac2004c1b48e5b1df120b67298e9d03163d12406d1db1a9235bc6a1817f1a8d202e10981c69003063c73047fd9f9639bc0c48f848ff74c2418080a28fe31fec3f88f0e8ff73d0c0c7818d1ca11fc69538e6e8fdb3f3478881911ce11d2e2ed87ec8d831b043a547eda7863b721cbc3b3072d1fae9fd81a48fd308749a841b98372075a31ac59f0c6a28045d347e1846e18ba1e9cf4120f241f47ba8edf1d320e841e947d5829e45da3c1c7831e023c141558f068f971f543e58f41055e3ffa3edc15f27f51f563e582ad05563c7a3e9c63f13351f2e7fb8f350562416a3d6d1fb07821eb23dfc037007600d472647338e661efa3e3c1fd03ee3c5a3a5c74b1de2052c782473381d61cca3dfc73301de039c73547b9806e00e401a8e428f6b1ed4597852f16551ed6299901a8f5f024caa64793808e1e4a3d6c5650aba083cab9469d81da06ac37586ed0d6e21f434e47a5807603b43d74729808e1e9238ec0eb0e390386070871c8d83053c39445ed83ee07f47d340e181de0382087c08f021e17b4374827d274d02b604780350d6e1eb4360827d01591ebe1d19176847308e411147ad8ffa1b1497d47a5809601247b647938092011475f478780a2081404547839f820ab41578fa88ed30bc46f0476781d203b473947538fda03a473947198e321e323a5c151029e051c7b341c7809a071a39ecf911d1a21e4824473b8e76427c1d090948e770eac1ce909a8d8f3b643638e8c8e671ccc07280ed1d11)) (q (ReplayFast.packedGroup 6 0x13141fd40d7807a0d0c06b94f304b606ec8fb84cb121e29520ddc1bb02c6439409581a084b72bfc01e83430346035ca7984cb127d035e02d825b05520ee415180d711ad0aa601e805b04b60a8c8be80d7098a0f2a151c03d06860a8ca30939303750a8e26281a114aa439443a425b807a0d0c12d81a515fd096e57f803d0686068ca3090e50377131449e40b18b4244fc9a6405b8bb600f41de86b90686016c05881bb00220ca425a808504b605e20ddc0b1007a016ca3085db077a4c6c1e881bb028a058c262958b1efe3d7c75b8fe301ca1b3a12dc0fb034a034c14941bb8162016c26285db007a0ef435c834328c20ef425a93930b7a194407d83bd034a536c2049193055102c61de815f127200f40af804f126e082c02d9461068e13148728009ab163adc0048fe280b702c402d803d0686096c0b181ba84b700f41a1805b016206ec0d0812d129a00948f541bb90ea06844eb40b180b600f42ed83bd2636057c0588ccf096902c602d90e51fc600f40af804f126e082c23d805b06860d1c07d832b0162247499581a3054502c643a8eb700130394004405b8bb600f41de86b906864c6c1e383d113260fbc1f584c50cf61a3c00892d5096a0214020825d0bae068c2cd825b06e2455c28481bb08f900f602d88a10bb602c44cc83bd007a264c27284e709d600440eb8e2d24ae14a2058c5db007a016ca4786150b02139c4ab890c81471a4405140ad9dca093c1298ed480b702b44b4805b149e479a02dc03d098602b402d896928fe05941a79265007a25a402d83c11af202b42ed947f010a15940b2834f2a4e16ec1e883010ca6142c0af81450332037400584c50cf61a3c3fd931f0a2a174c28b81d1238a236445e87b9016211b42f18269073a509a0ddc55d0b762432056c96912b6176c01e805b12d206ec05643f794ba080e0b68a2c83770f04527947f098602140af83f70aca131433d939d0baa174cacc40ad807a130c02d896928fe05941a7833b0bb60f0404285652a4e183401e8d790b7602b4262867b0d1e06ec10181bd0a2e55f4284460d80b625a40af947e8127024c443446d83521b1a203c39d22ed09a60fe860e8353232479840b183523efc7898e731ed60d3c05881991d9106a639986c1069e066413481aa815b0f4436081a91f7e39cc07380ac835306a47b88e8d1f220394a0341a981d611b420381a888db03ac77b8f651cb220e4a0c44078dce1b4c3d3813512d6041c71f42698dce1ba436989b9023250c44b58ec0823339543d38e58815b3c4c7398f870c4e3daa02dc969007a016c1de8d790bb6264c52791c5096a11440af83ef07d609a408c895501ba0694180871d098a19ec34780ad08f2101ca95411992d2016c13485db238a00f41de8a4f08a20fac25a815f02ca4aac6bc89930812464caa4846d0232183238ec9271ed5183630689271cad11b63a5846c84d3176c02d83bd007a264c4b48d79149e471425a816504d211441f583d1255613148fd847d8f6a102e4b88fe484d30ef4228840b07de131433d8269069d11b682b8f811fca3d84075858281831b4c373917880b7016c261803c80b7030401e805b08fa11dc4b48a4f098a0ca433d868f0fc202d202dc0c112d212cc87283d100b621b2060c71d018225a44368a4f008e05244428897006e1e9c36c86d30dce11b407581b09143131401e46cf92d645e2060c89b0e3a21b439988a12726225c4678582815b1b3c0568e8d209a41240608ed88d9f3ae484d909301823bba056c7bf11ca07fc0568007029e39547ac8ebd0183231404786cf0181001e00586b7000e1aa436487410182231477340ad80163d6c75885e31dd2053c05649719d723d845f48eee907326e437491788eaf3abc0c58f588bc73d6c0c58eb080b71cec44b814f006e226c39988cf0bc6016c41c90508bc7427c3ab909a80b707fc2f1805b2129249e34d80471ce63c4c7f28fbf1fb6051c3d381ff01ce249a236d05120ae03b41d586a908da07d47f88203203925ae37386e90da626e49f2813492d300f44abc0110989228643686ad0302501c38e46278f4e46b4a0c410f820e4ee2080d1c90825006e313801a807b389c4ab810f007a0404a3f816512d104060878957114251fc0b18165020125a6932834e92af223c450c10f077a12d40b2834f02c600f4450494d921e275a43dc66d069d043e008810f094a194401e887b0cce3f8c714895725aa25344738f5f1efe25866ed87a692b71e340d68b0a92a7037c0d5488781da221a3a3c14f0e8d1da60a787688e2b169c38a45ad82a216b242dc0e52a81064e2d281928d67162442d44f7829e1aca1e4c4e709ed0dbe1e4836e9263173c65d48c1841a074239fc3cd118106161de818487d31cfc1f4481f81ca207a3a3c0e5152519ae3298980821f389c251803d0e8e013c08780f5105224c2087c74708f619ac01e858b021e24c6872834f1143275c93288748e8f00f43a392d5265616f23a3c66b0946176c7148f7f25aa3d7c1ed87a701f235ac35783f30db242449ce8747080e231484c466ba5aa176c2519317127916f6ac589d6821f19ac08745078302356a087c4a5027900f601e8165021e00f4283804d094620a400880f50cda21ea283c5bd007a059428385bd114200f2332c1a529b6044401845bd807a05941de84b50cd619942de8931009e) (ReplayFast.packedGroup 6 0x21fc3c6406d8ff601b469a8c9d0b861df45d6406d80da0bdc64c8d2d0b8e1df45d442f79912521c303816b05ed085e3a385530af2228434f406d8ad601b439182171a6a3264626863f290d085e39185d50fbe32742e1829d06621134ad58217236a14923efc0910b861684391878111921f7a3d9c4290fa24d32036c7fb1a2e01b42558781290e32223c0c63f0c7631222b5c5790ad51d1e64c8bf72be23132255c64f0c924d7a036c06d09551cc619d95de8e33064442246dda2e636d2283cdb50a0e3682356d3cd1b551a967a38fcf02fe3e5a2e2cf151f7d169e14e92f48aa7170c95c43d38e8e3a7a1cbc4cb125908060d48fbe83d31c64841406d83d20cec19c85c50d5a0d0c537806d04024b540094201a6561a948f5406d80221c8c9c9829123ce21a49ed816906860d1419687f1099621640368397191233ac87f85a70e521fc436085530bb61954276854f0f2a1fb41f5873107a60eac3c081f50402407a356c5c505c61ab4256815f02c61b7453780110f651b760cf918b0e0a4b3a356c16903d20ce419680111a2e2e64644919919e1169e35685a71a211ab65ee911b19c91a1e2d086870fa2157c89e45c583d20ce419d832d002215ae5378d1719122fac689831f044217142d08baa89fb1ab44368181113507a6a6d86dd0fc2199c33083c10cda084c1a584fd051a17d42cb854f0a8a17c42f5895902be068470481e9122a4c24a95830506064d940e1856a8fd71fac0d147e1a9b61b7466c84fd0fc245c400884cb02c60a4405d8a6f187a2e64678936d197913f666c86dd10f6336436e84fd0346034c37084ac90f7057caef804089fb336436e87db2bbe13f415982928fc30a3c49b88d88f6713142b046dd90f60d3c0b282e505f60f542ff801111c90bee0d186dd03490bde3d9934d0fa2436c17b82fb043a1f82472c4c5111e344a062d11f018923662e783010b1a329c300458d8b0a16342fb48d78c4219c2464c331191122862d09132912f255c255488786220caa442c4f702a63c3243ec1f303fa407240cd34d25422c4233cc4f106c619e22a9c037006a392215ece49057a39e22a8c5530aa2022a334c3b729cd17ee2c2858d0bf510b621685cf27fa441a144d08305124152331c6690cc618ba393c72700221e340d68cf08e4f21f44428b170672583458b8175067229bc66c87f1016a01fc9fd84fc8e4b1c9440c8726910b227c537487d991229bc68b831f2105215e85e8d1690730e7c24c48198e4a0c941938b568ff71fec193831f16d11fee5d6831b19391f861988b688f672eb410e8c9d1a6a1ebe2e187b28e4f287c19189f08e4b2eb4541832118a11c8e3928723064646e2392cc51181e0c745ab4723975a0c5464e425384a6093c7694721947a28a418a89fa8e3b420c7f1818f1d6d1c667f1818d1ebd1c565ae8b6f06423052379cc5b14ed1b3e2d085a513f5105620a89ee863349bc5128a95063228e2363d4d116391ae607c92fe844f2074a0f822705d11ad61148337232d189e96589ec8c1b0c9c5a645bd863a0c8c50a45ad97a205b45ff45298a522cea2b2c4dd053253dc8594441923619ba21dc4410876022a2adc0df0f5d155e0b68c9c8a6b16142c685fc8a5305b457545218a6a4ac204dd32b017251d404d84168a2f090423ec16d147111b67418f2903163eca22cd25d01d6248a1fdc16d19310f2e0ff81f703e23fa21e1cebd04a23caa1b8c33903410d962c485810e4617da199c39d0746422a171c3c1077a17fa070c01101c2131471340e18022038425284a306660b8c42b895885c70ccc07084a509460b8a199c00901c212942518cfb132e0d0c1458a7f098a4b546268bf702460cd47a64301809a014c20942e38686536c4ac42a995ce0ccc55f42a3834a0c040cf40e186e20d941e180e1054617fc20e8a63196e2e34619922b015626ca151c0e10786128c328837106ca0a8c2938a63196e2e346198cf9198e48aa070c3c306ca128c328837105460c4c247863d01c217fc20e82af05c61f643eb87510ec6434c62482a9183d0abe5228a7b143e20644f840e187860d94251865106e20a8cabb801109964b54252865500120c4c247855b0a8a19b49b28e1d0a4e116482a906b202e07f40a882af0b5a0384392840103d21c2406d91bc87870d94251865106e20a8cabb801109964b5467f801107850d961b8870519a60dc438292d512ae29547af812318510b8e96091e9044503868359055206a09a417180490e421c9c37992dd27a608ec38a8eb706ca4caca0180f901c21ad21e1ca83199231445938d2a8547165c32485b305464bbc2ab43718012123c1b883cb19f64a24189863d0d061f5c3b18a7f21a631321b8c0090626123c1e58a7f189a33ec5d490bd02460a5c3eb87630e220f0ca788363038a0dc495a43cb8022002469a43718b764a7a154c36728990a8e03e86490f2a48ec925403d8b4e4a8a004c03d0012176c1a391fd09ca139c2ed87192561096e7598e151fbe3d7483488112029002600481bb8022040619488f881af013443e405b8a423512004c03d01ae0d0c1a3805b037653cc26580091d6e132c7f189d715e62ca458581811905002608080d320d642241618f7f032a43942bc914f28fa00220ddc1bb01ae00f402d84c507f6275ca3092d510e906ee06b803d0686016c08080cf23d6))) (q (q (ReplayFast.packedGroup 6 0xd2212ac59f09e50816a7988b083c3053c0d841df817202eca3a94f32b8e00a40138083010217fc2e694e90ac5026600c80010132028a069c09b0ba6034a04cc33900220ca428e960d0132180c12b40d3a65651d4a61832f09ad01762e7932b10b2026a000c30101460064000868906720174a7a81df25d5017619c805d188e2fcc6908ba3064209f4069833520e641141a3906480bb0ce402e84a902621fac9958bf3023b0cd489c40d385b2348a02ed4db00ba13fa000c01901460c04344800101a609043198c43064a0a5c16c86850fae1f4438891b50f12157c257811d0ae62eec8b183ad05ba2fbc42a82ce81a7006405183010d12000414f93410fae1f442af913d03c2311485791631882034c5e141e1853e006405193410fa2157c3eb85c306720c940f0833d226a077c13c860b09ad078614f93410fae1c4405180d303c209542578be083bf37fc3ed95de8003006405183010d12077c0008d1b1886137c93f82970fae34dc67a40018b4200043d586ab06b24d32000c5c301460ce400c830129b6000420e8437086217a4414845680030064051830103be1954000833929b6217426b84d50fd6129c96a80cf01921324414892b07a20d3c0f68205041609e48f5825b12ca22c43b383ab032a1b04455804929c90e2e26684bc83bf0ce40ef842b28ea132428941df8ba6536c42e84d709aa04c43f584c9019e032499591f3125622c41c581df02e600c219ec3bb0d3e458c5f78bed215e2fc214fc6330c7e311212ac5a106b218cc14f41e197e2095462240d38672536c30980d3067a55740f081750cca0e2c38b43018602338a282c63326810d66192832716a90c061808c27170a42f43eb871106b233842578cd086b3309c5c290bd0fae18fc14b835919b6309c14b8cd1012211549428cdc86b342f43eb84dd1a6e3342180cc2717b6159c5c2425584e223a20cec0b901764cac012807f033902de2ea82728147006405b842904aa48145b38c67060216d42e795c7178209e463e8435015616c405184d7179a303496a85cb0432048c19095071a820f147154301991e170c5b3920518ce02ac00880a319222f3413e8c7d0c0653e405d83c51916357c8778313116d028e2eb80d30cf60cec6ff95df0fd61acc3ed811102ba134c051834a81d303a4a724255885202dc12a801885730f1415c831b060109569028255086a16d48b780110a0a1824ae98b55183a0d645e1460997422fc41ac8cbe8a0b32d45c58be106b30c6c2d8835884ab18242829205002205b45d08255197d182628285c3240a004430180bb196a2e2c0558d5f0571180e41d92168b4f1bec387451389a612f6ac59393121d10a62148c72848b169413e8219048910a605b80110c110f862998634879b0c5c14c86452ba1095618d825486b305ac1e290f30603180c25e425f88260ed42c640b7885202dc64941dd9f9e3a7c0c08f96816f0f8400c80b703ba53d406984c9067651d4198877c84af51dc38c865a83bb034c8b283cd079e0cec6ff931f0cc902de05b842906b102de00c83e10852097c12b8437085613241988bf31a3e08840ee80b7127640d205bc4a90602144c096802b004a07ac7c78fb3030202dc7414513913e158418992cf29664692180d31f0d7204ac0f5846c84af00641f0842904be2fcc26a84c90e8e135c253885d0602095c2d3882912560cbc06787810426149c1a8831310661cbc8c485131a3d1e06098856b0f020d0c8f580128f0321cc690432f865e104a2d3c0c929760cbe03b819e84af0cbc26b84a7060205a42a387910eee1cbc8f98cfd297644842df80bd033220a422b82568a9b0c5c18d8b5e83bf193c2a681df27bd097e2e9864f2ab61e0421b842b086220a426484d317e625cc2a693df03be097c18985a68f03174c327955b09aa135c26484a711c220a4495854d27be077c195825e8efb06949d0899e86b305b4691404386b2010a3a3c5cf11c216dc21a830110ba4cdc8b8442987c210a400c8689886a1a9c2648931299221648a5932b106913fe26b867728ae0d3a214c429191e0cc414e831f19ea18f493a90e8885300641f0842918fa13fc19a8bcd29ea37fc64f8c668c171074058460982da338225ec6090c16574425e46078c9219ba1f0c3e119c510a618f87b287c331cc14e831f066210a4a4083e0854f1e2431c859f0a660a9c8d8456b86560d2a2a9d2630f8a24c217ac5d329d501b63108672803329bc0368339003200441949129215a4e5c67c8b8d186607240eb82f4803300642a98cd9098a36622a9c0191732131c66c8cbd0b9e02ac04d8eb68033344c00c855300d9155e299925e8aa70044894878d215a33e46199345171900660368d131a2e33c461e85a1215a0c945cc8cd9098a115491c836300322fac3098553226a04bc65e94f326d900663e987d90f361beca4f8689032634440e280188aa716842e18cd9187a2e6442b83c7226a1f648b2827929fd149631f936687f7004447c406d99120fec008806d19111136293876e80db01b468b42178ba20a349ff406d842e01b42e8828d089a4ffc1fd444d863e1e04a434217863e15e410b43fb82da1e3210bc29d25ea34e431f8bc480db01b41968217193232742e1869f0fc61aac3fd934c842f085c68b42f787f61e3210bc31f00da0cec10b406d991201b43c6855700da) (ReplayFast.packedGroup 6 0x22fc181830502e605d426483d10ea6082c0ca945509f611dc365864d09da0dbc16b92f90692178c0e6875686933f740e68fda85af002c3a9873b0816108c3ac875f0de206ec7e28f130d361cb2105c75329b61b040d28e09075e071c40581ed041622ac3dc81c30092539401883890e7509a61a194db1dd6135c28080fb04d219f41818305134605cc0ba84c9085610e41f283ef12f61e1c145859b0416070c2ec8653071a4e6a134c3430ad508dea3081eb84d2196a0e8c02903d60d0c49481d083d7078c04c834b06720cec0b3829f0d49059e87281310a764b541d6936b02ce12120f1c0290036078c0f58237032e0d2c463958b09160b3e1fd84c4858b50ec5b68fe4846f00a400d81e3046e562c134865b091600a404c801b03c608dc134865b0ac223e2134c8f11ce606447894237803600a40f1946103d722c443a8957265619ac0d141e3a1ca04c477590cb008107464589517034503f60c18efe81a709040b68c7a80530b3c306867b069e0cec19c8351013200a445882012b16065c0cc868f0d221b0406981e3093a12841c584bf01fa4c7c2a382d72a2607b43df81eb08ea07420f5c8bf00161bdc0f5888d0bc5078e069860d06a20d3c008833900360e1404c41d188f210a420740d3869e0b3c01488b10332002c0cb86c10c1a0d44ac586910d1e080433d833b06720264242861b097e4c7ca0784290f7e22f413488fb0eae261c1d282c480530b3c1a8860d00220d3c19d8339003602641b283850052537c0e5887480534cac33d831309aa1a3c34884bf0176530c05c80d30102067c0148027004a08dc23b84fb28aa53a40e881e30c5e4aa4291924506910e1600482f686cb0fec19ec4d70396134a167c60d069e004419d83391dd6439404c819f075a4b5432984850a56135c47c41eb9fbe3c4c7ee8ec90a223daa0ddc8e3036102fe76480bf1f69059e329852a813f113c19e401b83d6027c00d8099118e0d3c0b381bb21ca0f0a0b3c28f0c15006e1e4828d051e0e140f5809f01320d2c0d294db29b238241948eeb02ce006c16784350a3d006e2e780110b6a19ec23c8475076611cc206838f06ca143400d85630c9618ba167c38501320f240f5828d1c1216d48c98931231d059e2428167059d0e5e2ff85f90b9e11221c2c1eb013e02641c2839700a611e423a83b307920a3c146829112b2144c6fd834b034a173c204840d06560d9427b86cb0b6619321cbc1eb07920a3414883972b4a1a9c49884c8872f0f2404f8291051a0e149c981eb1c1224c41cb43c983d60d3a1c2c1eb013e02642428eeb02ce014c1a7828d1c120e144ac41bb83760d2a1e1c4c52b15001e1cd800683d7027c04c8339032e3bac1e481eb051e0a4431a849d09420b5a0f5c5490b6a0cec04f8339263e07ac2a4809f07920eeca6181971dd606642ed80dd0d8222f410088fb036209a437386ed0da61c243d383c305050eee25f92a4858b40cc16283ba87930f242a4466b867223e2207c40f117a23ec6f682c51bb118d6242816709ae014c4bb45498672152414f809f28c20d0c32d8eeb013d184624f8e808ac30384740409f8ac24cac458809f0ac224a4995809906860ce400983ad0c221a5414f81dc8ac3027c14780990ac2067c305c04f1306147a2b0c1a306720fec19c809f06860a7c35f86a485c74024820823b1d4d07ae0f581e285a3161c70c40a18b9e3e642fe409f81320d3c19c809f0c1a0044ae28611075a1584995819f0272028417184b5254a2422050c4d311f1027e1a8809f25aa18342da80110d1e028491881df116102861a8860d0d1e004404f92d505c60d3c19c8099014204ec23b94550c15028604f92d5033e4cac458409f869e0cec1a880990c1a16d4008868f0c3648c45e084d703be111404f90e51161027e0cf848505a214ac050809e8c3718341a783c986720fea04fc09f079118361a78549867224020f5c54903d5182e458867b03960d943178237149e02d2304cf9d03023ad203fc131025e01fca0e46038ca20eb22e6c67d0c36025a117c22f0cd516c673f8f2303163eba2cfc653072513de33e9584829b13dc0a6457da1ca004a29dd0e51dd6067a001c003036107361aa81cc8a37184430b8486890312140298653264e258a1b0c3a9073a425a001c0470dce1bac36980030d6d095e07a825682a749e41b4414d82a622140a68ef086bb0ce499581a485e3068c09d94db038619944ae83610902536c13681c30cca25b41c6835d0af905463b482f102a10b768d7853a859f0e140e3429f859e0a7c16e442983d6194c28d842884af102412b4097812e15320a8cfc302a2055478644f39c7613cc763456783f207ec76d43598752108c8d083588a9b4c7c4b1813b02f9144e25284a3011513fe2a5887089e7062c75d44999b3636aa155c783031a063c72382ab1c85115e039807105d10cf6630833d0481113e1208437195249fc3eb87d10e22436caeb84af190910de0b68bd48853139ca9543bb9f863cdc0c58e92875b04c409792d5026d0d661d48498869330b46178c09177e36e461542578762113a0cec1650959026600c8001013210a419c83290696583428e819d0022507c12b433da4de30545e48833230a4b0a197c63917750c5e293850c85bb0c7c306419da9860672167c29f0a9a305a14fc321062e0c945b8425b92b2)) (q (ReplayFast.packedGroup 6 0x5d64d78db482cf0c941938a9a82a740b44518f7881fb1a940e880fd1e25021e043808905d105361f8897c82770e6c1d28e0c820317b40fe87c703ee05fc7c440dd82d62ba206dceb91fca06047d040d3821a0772056c56915ed027e0bc88b0811f35d46d3817f1b2d001e18581750061000e0568003097a023c0568003000e027c99581bb057502b60038003011e004446e80ad099a059425f80db25aa4c0c17488cf03da083489d957701a60d043998201227222fc0f183a3084a1d7438583350505034e047800700064c0c008816505d2083489d809911ba02b425f80db25aa133446785ff04821274a0f894f069a21ac009949b0fda0ce42bd931f086e1c5406985b12b76094411e8bb681b700440f340ad800e000c047809f8022054a047c099011e180c001849f01c207a404780990006127c262408f8006023c05684bc811f02b4001800711ba023c266809f1d9e059498182e903da083426483d101b6065446787330402234445f83ab084e1d743858285224e239c36640db800e02fe76788b0815b4cac04fc003015a12f405680db02d2001c001816501320ba410688dd011e1274a0f894f2606115c76784cd0bfe233c0e6834d034a24d48e4826d062611dc04f8175060a1b2c18184c90c9a070c1b78664815b001c04780ad09aa537c15d40ad8006001c04784cd015a507c8f340ad800e000c46e8ecf03464c0c19c83410bfe21cc93786a4812f247c8b4408f8006054c0034003800e026408084d709a6000c173801105ca023c027808c811f1214029808d92f61322001c00702ce442404b824b02ce02340cc81950202135c04c857b00060ca41054003811a059c2bd8101032a026426b848508120ec404e84730a3603d40cc84d3295a112c1f7820b060a1204277808d0132059c0ca84850202135c04e847309a603d420483b10332001c884857b295a112c1f783e5276a082c27b826b060a12041f5851b012e43249c6814d0402078c1e588d1074e023c00182c4811f090410083a7176e449c001c8fb01d6000a046c007013202341a282111a4e0692046c10109a6071c25f84d702ce02640f0834d06524c7c00388c10d1e507c22b81a5027208ac34885030a8e441c17481ed027605f4046932304da442404b82d3001644e410080ad011e250416685ad1166201a047c0dd040202fc1528157011d078600381672212025c0e641c7800e026422b810109a6135c0b382650272065c99182e9042208341a681c70cfa05d44d183050606078426483eb07de0f9417841e18202134ca5684d6811f13cc75282530aea0a0c047870b1c9e39b437781e0838f001c1328167032e026409c82e904220476195834c8203001c0b391090132025c080804d032a066428d8485023a1944173801105ca16ac243866f098a022c0e3845f133e032406388630a322f74127846c823b059c0039109012e562c0b380072212025c0f5848b11f1040600381672212025cac5811d0916040447b811d82ce001c04b82308203001c0b39109012e562c0038099283e059c884809704ca04e40cb932305d2022410a821104da04740808227072e16d42634101800e02640b38265032e04e41748211069a0404003809904ca04e41748215041a025c0b39109032e0844991826d023a0fac1f783e5069a115c195867d02ea268c182830309ee0bc42e7826d040202b45ee411d919e17fc08e8bf684cb001c0b39109012e06940e6c34103d5059e04c8097039a22c4872948902cd073604b809904ca19440e64265812e22c404b80db0132001c872920f02c206842428371004a0ba41a2833b042a11cc27e85ff05ed036e00381a3033e0d042be4097867a4cac04c800705a60b248f394612986537c03780db283e1954328801112ae173404b833913460d741a6930d04ca0a1c23f86630fde223c1344287800e3f8cac6814f050d0b2600381a305760ce416742bb83460d0444f42a58f72037410081e3015a0f2c90383a7074a428a143d0a11fc642741b08e2e84d334d467d8ba9189a4ad415d42659faa17fc29a85b70cc60d6c1fc424b868e07aa118d10903d5079ea0f80ba83c71d5c7ed41cd81320eb445841bba9be480ca6141838ca2127c94e41738ca2191c48280e10ce50546164902282333bac0f5410d821a4d1c7c3410d8306063c73140fb9f8a3e4c0c08e94805303b4a16401ba8b607aa003c029003602640f181730cf600440e68eeb046e0d0ca30832929b6562c89c84bf0d1e1a4498f854728fa53a43dc80c3000e127425084cd051651ec16680fb0276515423b915081f722fc3a986c129b206947048231075e071c13281ed0e521cec35494e50da602ac08c4007803605cc008802903c607347758099046e0ca4a30958b263e51f406184bf0a8e1a3c34894e906f20d0c89c94db0cf6135c280820b027606540be82a5011a257c00340c3a56249146294007801602940a887b9000e092c143828b0e360e640f380fb119a178c3ab81bb06aa1b9c37587410d8a1adc1c080c30ace043207dc2c524120902003c0fb02a22504149920903da23342f180070ead082e2a394db29b20694242854d08120ec42cf41cd813207344588875097e53ca0e8c8b9030e3e1a0e6d0e52196059a0b9c1e30052006c04c81d11dd608dc1a1946129b6562c134849f093a1284266832b0516) (q (ReplayFast.packedGroup 6 0x62430e8615002a19c400683c123fa12a44ac4015801a4b5409f8581001a0624108816500c213c41b185911b8600540c28be50b3a0ef40e69318830b06246e1813f001a19b4a79814a802b0624108800d02ca0b4c13c813f00c213c41b1861d0b1216442c9862b0b02139c30a801517ca08ac1de94cb030a0f541a2830904ee07e2115c00d0312084427883630b2216045f2866d0b12164c33c85f70526532c1a2932b04ed07e647f93050b9220ba0a5c4f109ca37d47168d610e56373200ac13f0b02185400690b5002a133426540158312370c09f85810c2a003485a866d0b1217dca6583451b2607e40a584cb002a06241a2800d0cda13c41b18dbf02ca018401d861d09ce13a430a849f094e1ddc06b94650f4a0bec0c8814924e235b20fcc5890b264b3c13b8470839b37d46c382b11b99062609f8351027e0034336818911ea07e20c4c13f06a2062411583f1001a19b40e6422b827e0d4447a800d0cda2664996806109e20d8c27294b7150d07e6278836309ca37c46ee8e231b8e380c11c41899c4e07e4006861d0c2a19c40c483bd0b0216242fc84cd0d5e0732100c6150b0204fc85a84ca831307e44cc85890b0217f4030818883f304fc36f800c827f04fc71341cd91ea06720c8c4f1007600543ea418989e213945348a8706ce292a09fc00d01c2187430a813f02c63b3c0c8800d099a24540c440e1893e03820c8c4ad078219c209fc00d027e00448d5413f8322187430a813f0ce105d60a781551aed04fe0068191078207e40e6817509e20d8c2c8858128c20ff409f801109e20d8c2c8858128c20ff4263413fa3fa003403084f109ca12a409f895883f31624272858109ce370c10785fd23f107360308191001a05d427384e9039a03843bb804503ab13c46dd8e171b9a361c6d18ded03f21a2c12441cd82ea084c00683c109e20d8c30e86150952035ca8f94f309e2385c6b48d6107460f5c3aa418980c2294a0bac00d078216242c085fd11aa06240ba419d89e20d8c2728200832300340c884cd01c20ef40ce41918312139c274800d01c21ddc33688f500c213c41b184e52996383ca5b8a8483130034030849f122a294a081c01522ed011602281031ba5035606a829a829713c4272814a801b003471340e7802a369c0738d48801b004400684c4830f00546d880ef1b4d003693e800d05ce018430e84e509ce1854337896f042a48544bb8707104504fe415882106ce206a09dc13b09e1003630a861d001a19ca047cdcd03de3762006cecf001a45742c484e50b02139c09f810528c217f40479214827f19546dd84f1278e387a093c13f1bd636ca022c04b008a359a080cd811b9100362788e1f074a018432a84f11c3e385c6c3800d1ac1035627883631b5d023e1cc80610caa13c41b18e1f2532361c0938d9080c3023c0808061031201840808187011e072c9c980d480c304040478163030e0ef4030817581c212b2080c191020205d20c8c01100c213120c3c08f25aa061a0c4d3930311061e001808f00c2187431484e709d2073407084a30322061c082848d07264caca8241cd80c22c5a0a5cda51b5635243958db6811f187430a86731d9e023a06ad1531b69023e03084f10c3a18a406a808f02ea386c08284871b0611a4678408f8022139430e86150cde139c339814b12de48548a4806109961c14a0b808e8297052c03084f106c616442c083fd1101052e06a80610c3a18a427384e903960414243814b282a45720a5c6290c3a041424385890b22104466c40d580c2255c36e406181aa052c9c9806109e20d8c2c885810a0e13341fe88ec8297135c06a861d09ca160427386150cde19cc4b79149042a058490a91d112ee510c4a5413f82b2055c6d440d59c4e004403080d5099a13c41b185910b020ff426440d589ae1874272858109ce1854337867312de452490a91d1088a023ea2186150c3a19cc41480d512cd0186030822b0952023c9c984e709d2127c3bb813f100203e4a31413fa1ca16242c892cf0836067c57e40618c2a08ac047849f099a245403092310601023e0478101839a1b72047c22b093e129c254861d0b12160430a84cd122a023c080923100021e2c44e86c319be266491a91e68203530c047c61d0456162424f84cd122a160430a818710f2023c2fb8671068e484466f408f8456127c30e85890c2a08c49188001094e12a42c0808f009e04fc44e80250d8608ea047c22b0c2a08c4918866d093e139c2748777099a1874000891509e221e41d183d1094e12a401d80671b1e052c42394e5113a0754080808e846308ac2c4849f099a24542c084c929e608c436180811106337a115c4d30456516c26b422b89ae08ac07c83f10462132211dd2350169061e35693cd1b2a061c6b84231a88e02ea115c61d0b12139427386150cde136433983bf042a452407c92151a124f2c88986dc8313366c24c8d4903123652113c31b270d082e00f807102590806a5b92570445079e2c4858103ce17e203ac07500e634520c5cdbb1b0e05fc0c58da328c235820a5c2011b52052c6c54201829205546c641e7a75617f20f1ceab201a08ec82241e18bd631e20a8c2c1058605420eec5b30b6e13e488385fe83a318247f041cd89e20d8ca6194df0b39071e43e860e83770c8456c41a5a8c251cc8f341919bae35246d581911ae1) (ReplayFast.packedGroup 6 0xc4c0ef8e5f08d24ada07dc4d7086a2bea06dd14d02ee53a2056c53311a501d601e84bf09ae040c03a8011117501d60bc801100ea02b457b407580ea00441208b11017f2b9cae98ad480eb05e42e18075015b004405686910d1e072c45881d1017e04c409780fb005a00ac32b94e92a52036a056d47501a501d600880dd28ea01d4189820129fa1dfc37280ac8403321c0b98b9480eb43bc06e817900ea2c4ca7e87790ec6236c597410389ae107425f9129020608044e789dd0022170c4ef89d913a60d9c45a42018652006e00d80fc82070ca47758ecf026245ac46140c582d62b72052c351069e0c4c19692d0812f0d141a38308807b025c26b803d099210ac52f403d812e135c264842b087e0f9421c843d07de2744529803d07ee19f45288a5b14ba18f406296110fae060c857822914b21754086403d8ca2180c41486730a0219dc32482db014a0d3c19683390079025e26b84c90856040c0018b06801b003404b41e1801a07820fcc00d09e9017e006805e83cf003447741e5801a2f6209ec00d027907560069168839b0034a2441bb801a513a0dcc00d115906ce006825c834b0034999419d801a4cc20c5c00d0f790436006859a8207135c20e84c9085610f41f88103000605e44588ecf031604340e880fb10321f645828b030f36195c0c8c5a10d41062e0bc88b121ca184457e410389ae13241f783e5000610f421c843f0856040c57e800d0cfa20a432886771d021c0c0c5851509fe166c09b8229045a08ba0c5c7cf0fed04ee09d8a6a807b28b45018a57007a28620c4c63d14ea27549a087d114a6157ca7a81832279061e5358a690c664d0453087d70fa229442af9291227a42bc533410582d62b6a081cb03020a1f5c3888102815316dc9a7406396362c2422a863d26821f643eb8c590df61e6c3b1806308de048c5664063963a018c22a849309222c742e186c7001a2bf41e3885107a22a8c0548ab711de2b342dd82a7163102a62d08327032609f412285390bd202a4a72418582da29320c1c33108cd05d62c3858f0bed05ce0b582b882cf059c0dd8aac82cf000c0b340178156005a0b0c5bd186e279a003d397000d052e19b834c827f2bec5808a9f21e22b2209dc16d145d04b61988a3a825305b456e4127871a1c6a056cad7162602b49574027817653cc0408026820b1be49a040c5a68218f43198a6a804f4b3c05c80bb04da009c062410395922bec2578b0482034d0499e863d143501b630c806c81cf05240d840d5885a17fa061c6430ac9019e14b8066811f060c0b9408d87c619a203ac11b002501c60ab853e80cf0cd416540618372096202dc4bf0aa9014e33e87f280a3245c44f40458c961eb200ac5a9047d0036713800d002a01d402980510c3a18a42738bf913110056022861d002a0eb45378045002a18741d68003162d011600a804500b601840338dc3029501860228dc300c2016c6e684db1b76361c6f688111ac1019e006861d0c524eb49cc83b50f1a06b42418cf080c30d1c022405b802a072c9959505001a1e340d68cd2808b018400a805b039637040224061801a005402d919d041e4eac0e592451b82495c4f2405b8b1216042fe800d0a41011600685890b0217e45464015802a160430a8045216a018402d9149099a019c9d984cd001a439426493b508563382033c0150b02185402290b500c2016c0b0821101190116030801500b645242668dc3068e049c9d990e522920034278803b09ce019c9da81292a3a01146c98d1d2ac23752030c05b002a45242c080711afa510402284cd0276162494194f31b8604040f2808e80b7003400a85810b12016c03085f908863454042813080c3072c00684e709ca157427580c280b70054266800d09e200ec2c48581020201c422185f91a1247440f384451a2a54dca2081ed041e04ec6e980bb01ce1adc3758351002a133408084c90652016c030408f9b82023a038c4cd00e1016e06a880c802b135c96a84d7002a00349d685890b0217dc006818b1519005600a858909ae1604361805a8187075c0ce405b9b8204b200ac4d725aa135c2c08589001a1394275801525e24eb42fb80c309ae005400688dc802b005426b85890b021b0c00684e709ca15744cc8615216a164c3158df506320694187401589ae003430e862909ce13a400a816321ca4caca3195050106351441d40158b2618ac00a94f328c20d0c25f8886802b135c2c485810d86040c4cc805b2656541427884e5002a12fc6594015a65613c41b18dbf09ca13241e8810503a636ec6e88d6502ea0052082c00d0185016e26b8103133213c41b18dbf0b121604361861d001a18a42c984e709d613a446083412656541413994e118ba359409f810523ce020c02d883a827f164c315831103460aa46d68d7b1b3a05fc0c84071801a13c41b1929900e24ac2081c00d0b1213942c084e70bfa1572038c00d09ca139c5b68070811f13c401d8dbb011e040a096c00d09ca139c2ae8a8c81ab000c0bc4071801a13942738bd280c306cc06a4015801a139c27285890b0217f42ae8999030e13c401d806b0ebe109c70b400d801a01c400f812d0312370c00a800d027e01846b9400d9c4e062430e8615002a19c4109914923fa1604006806109e20d8c2c884e709d2370c0c28be507fa26a42898777008a51840ea41858402))))) (q (q (q (ReplayFast.packedGroup 6 0x2040448085129e40740f6808125fe3e4409980ed0072012435486c5292608e20a6d03b042a063c06a820d1fe200e40408089010a253c80e80491f7e028c82880ed03da05340019176829b05240ab814f1ee2414c9f98f308147063c04480590146053482a40a3a076063c15f808900b23efc051899320a9028e10682151112412406a8ff1007202040448085129e4074024905703da01642ed870525fe028c9678f911db24b8c36487370e8a1adc9ee853d0292055c82686551ee212cc82940d5a0ae01641d583a707424144824904d046a35ac1ab80d4831f40ec0c781df9f7e06a488485c4831f40ec10a9057031e0eac1d383a120a24124826945320a9063e0f6903b01020224042894f203a01241068ff100723efc74680e522ee3efc099c149029e3dc4071d0e51e61016602c90548147039406f82391d1901660518f710266414c26690e51f7e414479880ed029e016443b81df1db2063c23d904d073a038c45741df832a06f202cc13320a63efc0518f7121ca3cc40a784cd20a203b40d586e70dda1d043ad8059093a11ec826942f28124fa43fa904880b304cc82984cd20a2028c7b890e51e62063c76c93f710ee3efc076814f03561bb43ad8059012a03c40ef405981463dc40999053099a41448728f31031e3b649fb88771f7e03b47c8814f03561ba44dc815f1d1a1cf4a1483b907a201641b941dfa59e504c1e893f12091063e7df80a31ee2057c0c793fb1f21063e0a7817f012504ce0518f71009e123c00b40a382663efc82a823f20a213341248017009a00740ef93cf10a63a34051818f054640f2124d055047e4144266801703be208a11fc249047e4154105801684934b5411f424593224132121d3931f2108fe7988fbf01da08f60a48960847714449f48ed907a24b3a11cd2cf1db1079607680df20a20f5476c41bda5164cac0d440ef8866097a06bc5d322ae04348aa81bc815317d426c40a7802200842648d50804310f42358021014e511c2cb800101ae294a010c021087a02a433084d681af16dc2e781e50e0902a637e80a7004215642548667093e511c054889d0e0a4a940318b068153127c6778afc814f1bf4010854f07fe10f40549447093e154c180944714f2208c05340239256135a010c6fd087a16dc2fb92f70952129c300828f00460084a19840310860dda059c47708ea117c23086250946194425280d701c2127c20885850b320f1c85a88a90982427482a909921223dfc433833301de231401d87430e9226e405981ed00d6051c9ea8f5e8167129407084a30e3e0a2475b890b016508c616e8124845f1a04373422d8bae175488e422b82da2cca08ec29f0239088600b84d284271e34107c1ad031108067678e8080670c8c01941e38b5e480499f824283bf013c7ab41d5a45a1dba0e8c3292bcd073e17583fa83132c2c0018a62830f018496781e2830b1ad48b7840503a905de00b84d082e30584530801114ee44a417c851d143a290c538829706ce16a426e83c508aa34dc35e874f0f0a0f64a9787cd083a294c18b8a7482c30044379414385aa2a22098c16d151d04be08f8a088243128c07084a504b5047e503880313fe20140b68a11093e031c269411d82c21c82071c0e31011046624e84a112b1029600b84cd00c6128424e89590c02031c33f84c90e0a34242df8b050c664c0c0524101878216346534063818e005c08084cd0cfe13240318189030d0406080867d0cfe132417e8afc82031b1c063c67f002e127c08f8001023a0464063889304e2040208fc017093e04742478b090c7a4d043eb876313aa434c566411d814e005c24f867f023e000453a40c78952127c19d80c70fd504660538017093e19fc08c800114ea19fc24f80010952047419687eb0306031e25382f3018e20a208ec687227a1f8c35593410c7a189a08cc0170cfe0464196856d0952129c145811c8233047c89e87e30d5604649a6411f814e005c24f8b1a823319fc14f8160814f029c2a28017099a129c2548600814f005c25484a7093e13342cb89590c0214d4333866d0cc20d3c1a880a706720bfc1af933915f9029e00b84cd093e129c25489590c0219b41a782d10b2e19fc0538cd703760cfc0008a52814f19fc2644079aa8e15ca01ec527160217cc3da4017807a04bc03c801700224dc41fb401780f204bc00b803d023212fc05340fb8a4e14bc0e740a78a2e04ec26b80a702da145c09d80870de6168c1e28455025a289c14e86452a320fdc0b49217086237fc0908221026214dc2dc864b151e050c8ab92ab090a04e420040a7810e10741e284550b86203c4098a15147603ec14b864505b243bc232844728ea0c4c389877b0f420ad4a7e84e109c6357c08f80a702e104c654484dd04f503ee51a80fb1475021e0c28a2a80f301e401e8017025e00441948339069a0d2c34a828f05d251ac9b88a5280f3005c01e84bf02320ca419c834d06960844043941f052601e426b95df194904be00180168233004401e4103945600440c240fb8c6e0f141b38533106e54ea03ac0111555005e01e8075023204c425f812f002203ec22a817702d654b43bd8751079a0f1454d80ab002e20c40818ad082ef135c21a8ada823301d408c8131a6e2274208cc03d00ea12fc19486950c324ab408c80d2825f135c21a8aec820716d4877864b01b6) (ReplayFast.packedGroup 6 0xdec02ad18f09823d7c84890991efe0e6c1aa8054811b189430b92ab22ae174ca94881d078e16ec20d810d04ce035a044c6170166104a042d2ab0782455c10486530ba6556c24f91f309424aa42a182250116104420989210b0a032c45393070c2e1422040c38f248101f692692aa80f7289c0018ad680e70f5c07440718bae1e3a02cc011099d00d64eb8059165201c4570831f006a5114552407180b22ca44eb8aa5064e00d4107878d00e22ae456788e900e61f642d38af280e700d413e821913ae0c9c31f88e9293e078c3ec8b21038a1e6c32485bb24d2064a038c03500b22ca44eb8aa5159e23a43ec8c5900e22bfc114867d006a175c1e3810d0b762c84426925f1646149c9558b1680e3275c02c8aa515e602ac57f85d70136132c75b4059806a00443c68059154a2b3c894934516410166008878d02da2b8201ac21300222c9401a8b21154a275c594818925821f643a88059124a2bca02cd4c915fd00d655289d71652062496087d900b2174401a8ae104520c9c33e85b30a9e1e5403e810d06c6071404682330bf62bcc0dc8afe80b32a9459485af13ae0c9c15b8ab8806b2a940e78b2913ae0c6ca45918d0fba4b5a014c01913ad002e084920e80133efc01a80711f2200a4829800b00b241549c98f3103520634a2d932b207a2bfc0508b2500122c5a038c02920a605a401a92d510dd00d6005805913ad00a602c800b13ae01640058b17091e00a47b880350402084a01ad05500b23cc443b81a928b601ec8284029a0aa002c02c81bd25163b6443b81a928b60204828400b80b2378c7df80731db202147b880470292002c82980291d1a00d4072808920a202547c8809d20aa028c371825708e60fbc1f283eb0ba2412408683a504ce01c409281df0ee2071c8ba40a38016021402c8485003102567df80291d1a03940059053010a3dc40a4810703023844a3c40898016414c1d48fbf00523a340728059000601c2014c0731db24b3c04486db0ee61b6400590531f7e02147b88149008e016482a802900d20492044c0731db203c40428f711f7e043c8f38f90801702147b880731db2002c04a905107aa058c0b28f310f4e3cc481d80731db23efc36986e70146039404440a3810a3dc40398ed91f7e0b0ca12904503323e4204acfbf010a3dc40a480731db2002c07680951e62028c0cc9045058640ec0b287a70db21b4c3ad86e7035606a4078823b0489028e0428f71012a3efc0768f9110ee501a04ac24302c63efc0428f71012a216c7464095810a3dc40398ed91f7e002c078871f13220ee48269049285e10640874085810a038a044ce8d012a4f3c82a40859f7e016408d808501da03948288e8d057e0224a4c818881133efc005815f03c9021604280731db206547c88fbf02fe1c02042cfbf029e046c0398ed9032a3e4402c86e90dd61b448d79313010a414ca4c81ad20aa20e4826940f07a20fd4a148e8c810b01cc76c81951f223efc3689313033601640d6878d003203841a6407380e63e4404480851ee2065c1a640859f7e01cc7c8808527263cc40a7800301be024e11781aa81133efc0398f91010a4e4c798800301be02242c18f708113021404480e100e63e447df93931e62000c06f805902be11ecacf904d20920e6c40486ed0e010226042905500b2225a042cfbf20a6055c001805912a61bac8d7808507520492042cfbf0006414c0ab89530dce1b140398f9120aa4144a2d94011d1902060ab83a9024a46bc13a4073817a05a40cf90e51e623efc0a7816910ee156a012c1b727c5002e00593750145002e0398f3101460094829815900163e4402c819703323efc7b890551db2037c03d81c120a21b4ca2d86e7035206aa039c00b1f2202140954025810a022402c84b500163e440518fbf27263cc40128f7101fe063c0cc8ed901be01cc070903d055a063488c407380b20062012c00b1f22035408884fa80173efc05d807300160fc482a400b829a3b6400580a302aa02ec039816903da020402c9051012602d482a886f004a0fd401493d50ee2414c78e8124829b4cac05d402987e20fd48288029209102ee03983d102d2028c7468fbf0b8a0554a2e86b080e705a4051808100e63b647df8155017617142ad40739f7e035405181ed010a020403992cf02d23c540aa80590dc63a3447e803520a250a40d5882707ae1bac8bb85dd2092107c82b83750aa229fa06acfbf029a413402580a303da055411a8e8d1e2a00d407280d5080e414206ac08900e6020404281ed0146413406a814d046a3a3478a80e5006a012c02c84510472415c2a8823f073e0e6c8299577209108fe072803502aa45da11cc0a302aa012c0f683a122ed08d606a8081017505360a680d5209a020497f8fbf1d1a039401a8f71014607b411a81991db2500436486d71232070482993931e6108d6051818f85a6251a0a6c0a305a62512099c04b00760e6c8bb40d5a0aa3efc06a8e8d006a0f44826804b014607b4042815501ca04cc82883eb20920e6c40f8f9102563cc40d487d48267039401a904d00960e74a7240d5a09a028c1f883f520a241247df815501da012c1d1803b03da1aa43a0942e8147021404080892076253c1068215203a415c7df818f01aa028c0a6904d02660f4482a83f5209222241aa836b0e721d049ee4133a0a2085406a820d1fe2)) (q (ReplayFast.packedGroup 6 0x5a048c073014a038489483290a5a075c029800301d216d434a81850c2e02442da80110cf62f042e784351afa229c14781cd060e158a074c00301d22b5459681232be62aa2074c00316210296039832922fe209419c8eeb29861fc40524073802220fc2b74053865214b4008867b225202240eb817100062c2457e8b1b1782173c21a805d03a216d434a818505220a3c0e685f72b6a038430c8417082638742cc808b12920db40298097022205143c98acd0556048c3e585b1057a3f2478c81ef074601ca070d2d5002d028e07480e109461294336804f2722028a042c1231dfd01160228aee809b17fc26c8291051e023a022c0031481003602284a1093a02140468009009a10d426680a113a20ce41a79089042a081ca1c9035001a0422026c04d021a0214250849d011a041c31b848f0146149c32c87c90f861f048c486ab0abe48a408d8119147d046e66b9163023d046629a80550b9e1c140ea8a48821b008c04284a1093a02340778045093e0ce41a7836913f64c0c103820d014650e4266843d28ea00340c182e28213093c08f408581de01340838637091e042454a810d00aa2a4429780850cb231b43e182c70de904360778a5e8213041c0268637091e008c0848a5b26821f5c50c8789065d0426022804d020e18dc250849d0212047c0c191632c221f8c355928f13ed01360778045020e128424e849f152e18f4011804d0482584452e81830213025489a40ef808a127c0868022808b011424f805507ed011608480450942127404682030e0a03bca2f4109808a013624f804d09421274046810909921a9c52e410997822972026c49f09421274046870514b90116083849f008a09045478a3b021211540268a8f09be12fc9189227144e18c4544874b13f20a6413f4109893e011451d8241149a041c24f8a270c8a0a6454785c109be11541e287a105c227e2026c49f0482041c54b863d025a2e5a022c47d020e127c084816d0c6e123c0858a3d034e14bc91889e7145619642d2868d0f9228d48c4879b008a064c4278a2d025e175c0264109891e042462b81a68213127c3db8130820f127c535848f020e0464536863313da048432c8527023629a42e18109143504863e186ab217a286a08dc4a1093a02342ff843514a1046624f80230276043619c832911be0d32084c6391d2d041e24f84a1093a008c09d8183012a44d452840ef811a2f0202ac38f00a9036620880d88123008c09f8aec8067057c05a402381de278401187d10abe041c019848f0212276c07789e1138e008c3e887d70f121c443ec8c5913960c8c19789df01220462019c10913b603bc4f089c700461f6462c810d0066149c2a089d924be272a019c10913b6043432789c701de278401187d70e22272c14b811b05a600cc30389d88237271c07789e100461f4408489db13960c8c08687d70e221f6462c84ab0233276426e81c9216624444e9410d93aa03bc4f0802313be04244ed87d70f12272c2b9852725562742084c10913ba03bc4f080230fa2157c3eb915b021a277c31990ae821b2754086849f13ad04364ea865101de278408489dd0046271c3ec918918b21f5c08689cd0cfa272c31f884d13b2192496384530906121c3f7837d027a05742268674821b03bc4f0810913ba170c1ee89c68213042409780ef13c209c40114109821a04244ed80ef13c2008c3ec8c5913a2275494895b72556273c4ec85270f9a274a086c10d13ad04264eb80ef13c2008c3e8855f0fb246248ad832d0212043621a89d082130a348b785ff102e247a083d163025d03be4eb80a58022277c05289dd1396271c45d9129268a2762052c5b5014a19ec4e885cf086a2f048b781cd082e03bc046801709422752052c011014a27742da92270d320c4c0e889cd138e272c4ec81c913a657c409794bd19ae4d949b18d55139d02964ef80a5244e2762052c5c3139618e44e3853303920f8412a848f0369008e4eb802313ba041c4e789d119ae02942874107a25e18ec31989d113b21d944ef4023992e274a00ec01d004503e600e817681e3007411040a5803a0292074c01d0241038e00e811880c700740314017803a005a063c01d018d001e00e800681af007428940d5803a110205ec01d087502ee00e871680a7007402940b5803a24da059c01d1235028e00e8600814300744bb409d803a05ea04dc01d12b9025600e828a811f0074495408d803a2562045c01d12a100c600e803080df0074045404f803a20a2026c5c10a5e379c8f185e4803b0074027401f94164f6200ec01d29b5006e00d81e8803b013400f801d009e0ce40be404f8f160136026806f003a02d40274089803200d2027c20b116101363fc94db009a05a4044404d809a013c0cf408986720cec40a9167025d02169bf913c8103304c59c40558ca6174c8ab92ab2ab608241e08055094202142a1808b23b21044079853480ab015439a815f255651fc32985d32ab64aac1e091570412015439a815f011615143338081011210bc1ea90c1266a162c39f83cf034a067401882a1037d022620894bb0b2a04f202ad2ab0782455c10486530ba6556c02a947f011619b423b86250c2e022421783d501f2240c04784c100be0f6a02ac4770c2e4aac1e085d30a16058c0468411252224842c28054811b1e5c30b92ab0a1602349c795b70bde) (q (ReplayFast.packedGroup 6 0x105c57f403783c2070c04591a8805b0044007402b8b6e0fe2012c15102a5006e574801115d5003e08e800480174cac4874005801600147bb800f1e8e051c0158fcf00d6024c00d802520f5006e015800f003641fc32d802d00d23f3c03580051eee3d1c07f81470a2204d477086d9259e1d6c24b4025801e03f432d9461005a00240f881ff03ee409c8428025200500b60158fcf00d600147bb800f1e8e051c01b80470076006c83f802d0d6e1bac073403b80563f3c03580051eee003c7a38147006e011c8bb802d023e41fa016c02b1f9e01ac0028f77001e3d1c0a3839d074641ec83b83570126003c32d93c103d100ae015907f1f9e03b40028f77001e08f47a3402b9f9e00b47cb80051eee420c0e5802b1d3d00b6841945b1d3e3f3c0028f77001e3d1c07f80c1277100ae08786d513721ac41e884c2801f4b54005c0f1000a42047bb8fcf029200d400c84852106002c83f9453039641dc74f83a501ca08c2005c0051eee42040a480ed075208c2002c00f000a002ca5c80f10031002e002800f0016006c26b808880170014078800f14dd0016002800f1f9e01649d087db1e8e01947cb4005801e3f3c002908102be016401690df056612b42ef83b9077a0f0483d907720fe4214025803b0fb605040058f9700561a742ad81ff03ea3b8481e8261204d00b600290811f9e01ac01680570766057c0078fcf1bee4e843ed8141072201dc7a38f97022604540d280a305ea3f4c3f7932f03a64772016cfcf00d60014840805902be003c83d804b00de41fc1ce93a10fb605040058f471f2e00b40d58623006e156c37386ed07a245dc77087410eb6544c0f6842520ee0d541eb83811d3e14c438f83c1210901be002811f210101ae07680df20fd016600787db0231001624780f11f9e055c247800f035a084c9d095a12106016483d839f10721dac3b887410eb60e0c1bf83531c0a001483f4059a4661f1485392fd273e0bd2007c059001e01ac87295a080d701ac0c4400f9f9e0164840806b001e0f44037907f07da0fac38e802880df055c0768495035a0d62007c00f281e41ea007cfcf00b242040ab806b073e04943b5876d0e8226e4462837f20ee0d4c007806f20fe0edc1b98fcf07a20fb41f58e9f0e3a02ba037c05921020e7c7e7815700d604943b5874107060dfc1a988c520ee1dc43ad800581da001421284230a620f44a86908480b3002c0358189035a1e342518fcf00b241fc01a80f71f2e04642ad8ee101ea066c03780eb207a027604e834a80df016483f815f1f9e03dc08c806b08f641ec0378189035a3e5c2ad8ee107aa07b407a878d009645dc0999083074241dc84283eb016612ea07bc06b006a016483f8fcf032a3b84841939328b60f4c7a3405980d600d423d907b00060162037c03721ca3d1a035cfcf024241fc26b80ed08f641ec025839d024e3d1c01b814f00de539403583d10e9204aa037cfcf024e3d1c0a7812109ae11ec83d849d02be41fc0f6806f01ee016409084d72622046207bcfcf024e3d1c0a7812109ae11ec83d907f00b204640f5819701ee0d3202cc39d1f9e016431186e707a21d04095d42f281241dc1a99512824f048496a84d6823f1334841400b9f9e05540a7905d00163d1a06fc0e501be047c74f82631dc104860889082823f37dc07580e501be40f474f8ee1259e377c1f383f30365046687280fc8223133400b410d800620b2051c64f0ca612c202cc0ed035500a6537810d13e2287c85e87d7052e01640c4863d08aa4a1453e8725005229fca4a8035030624bc52a4029822200a401a810d06720624109865101463f5415794c914a90446519810d031218f491f89f0819b003407840b7816e297c088865507ee02dc01e8a5e816f047c1fb8121019a04bc19b80b6819b047c52e8633298902de11485c3023e297408c85a3032217a4293852f04f2296499480b713a2294c30980cd024d048608f8a5d0c66217a08fca5514a6046e24f80f082332954529800d106d04460088a5c821b0164541400581da0012084c16114f228c40848a710c7648fc4f74109821229d4518810d0a9e1bca086c5b3082a1e7c09741098b8628c40b08a7907ba27ba083c4bf1f3d02963ba90db2a620292077c45508c5029622a956680e753548ca8d2e80a701549c54045878e079a01ec0110652014c01e80a5015a4514039804518762c4c2e1853315962a8442588490392222c12a83e102b20b7c21040a5814a02b60088212814b00f48948073161900f600880a5225200f4597803d002242b402980a52252244c2e180ad0652004455580ef04322b048b5807b02d234fa077c3c509ba1e743c28bfd00f502b60088329228a2bda01ec053002242b48948329228a244c05285c3007a02b4077934329f20a549238576815b0ca40298011215a44a48a28913007a137405285c304f2041c0848a99155e2acc2ab83c5015a056c3c2410989ba170c13e8a9d11d60f14a97824d0d7500f60299129014a088c01e827904fa2aec083c329029500f60298637002244a41948913014a170c083924722d60a540b48b470f5600f42f341078022014c89480a512262aec19a803d0f5103be29983e90dfd0296008821300e70ce48bf8017000603bc0b8405380e6014c28e8091800600d2039c0530a3a0162029c05300e6029404880e9801a) (ReplayFast.packedGroup 6 0xc4c452405181120cd40498063052e150402585270e9a0214189805700a223ca044c06300ea1504025833102de015a00ac1db22ae005203dcaff01362bec03d87d70e222b24044805d16090226078849f15f901ee57d802325822a7a034c09913dd007e14885cf01f2040404e400d8052003408d8108801b00a40448a3b145a003420e84351472170c053801f01f628c2006c02901f20034518406580d2019413e812e80cb01ec03285db1bde002203dc31300d21694097809100f6170c2924065809201a41a5800506720192056ca7700062c72054d21b278a4862008c6332682585cb08400f8022003a032c01100c900b6008802c8103004404040a780220472052c0110631028e00886ce81430044601409f80222c7a04dc011160d024e0088ac28123004454b408f80222cea045c01114f102260088a3c810f004454a408580222c5203ac01115d501ce0088b3480df004459c406380222b6202dc01115f1015e0088aac8097004459840478022131a01ec0110991002e00584d2803700442944015aa02004605680470022005401e801b0006015c02580630252137422a806f0a6622540018ac72af22b12025c01b0006005433f85b500024744025405780b6006a023d22701c212fc32585b90036011c9c180b911610126034802280631cfc018401f8b42007a021c0ad0989006e02c803d008604bc02b83132be2006c0248a3280af006c8a28028803700f400d4043808600a200dc01b0205010e00d8011008612fc01e80868087006c021804914560ca434b4049807a042c918403780ae294a00dc01b008600f4085401b803644a4014801b0112489a00dc015003600f402480730b6a0164ae2869502220c4c8b7812f14ae172c2d489eb145a0f1401b4073816e296a024c01b14a9010e0b68014806f087414c84dd0c721fa425c87fe80370044109801b0d2603a40b8401b80b216d400d8a8714d227dc01e808b1471006e2bf801500b20f4401e8043003605b451a89e70a660d9c0e480852125006e01e8011027500560088015003645143c6401b802a00f4008807b0626006c53589f91476191422a821d005248c4325814280370054008801b097e1e3200dc03d0006004406e807b244e0124091807515d2226459740158022005400d803d1475006e01e8015000619fc00d40158022005491384c3006e01cc526800315ed01ce008807b244e43bc18982eb00e6022600b800d021101ce10e864b0b7200446978173044e1cbc2df8279048e10742f083df048100de00889f9000601d200ac089002a01cc047801100f60a6401b876101de06bc5c0408f802227e2039c08908aa0054008821d00e62a2426e864121a9022e1b38455018501ce10e808908aa004403d860500e63332044c01114d6000c58940158022022400a8a6b06362e52044ca890636088a00ac011002a0c5403d4015802227e45c080152a59015602a80f8810b4d94808407189aa00d202dc003007a016c0018179020a041a037c003017d01a6048800300f601a40bc80dd00f6000c7cf80e1010a2c4a034c03d15562cec93f87d10abe1f5c3ec8325052e458c5608337252e01a42b88d37162501a62d7863f163a01a413c828d048202c420e80f9093a128404a4069960a175c114833723122c74430886500e209bc06881db0136014c59984df258e1ec4aec845d08b612dc1d0837f0f461d0c10f821b0d45018e0018ae315a22cbcae98b0c80bb12bc01140518246008a023c00301b500ae2db83fc802708ac0d3400b816a1352000c02b00020a34009921f0015004e028802b00260a3c148804702c6264405a841315fd011e02380012b150146023801300020a3c14884d52856562a015c0470002562c009939300560d0c000800b0345011e015834328c24cac0d194f3000201749528afe8057004c000828f00a2058c04680b507720f042c68047005653ca023c013000201449c987fc8027001c00084d30425000600382130026005c071800100c62c7a009c003008e01bc0018013065201a404f40478026000c03483bb008e0812009c069002600f48a294f30219004e0348237000601a4009806f80ba2bfa034c00325aa01a2035c007069d013e07c84450886013a026c0a705ce0b9402680a1282203e2026c2e701420132010c01100421322034c0170069016e25f922700b5019651d831d152d0166014805901d2287202cc029143a015e00684d280972c1c01e8afb1592008cae98ada8093000c01e8179018a3e7a023c32902f1003e195800e8073186446b403782d60292016c00302cd00660aa8458800f00e4148828f000e00b401b801880730a441478007005a00dc58b402d811e005c0548676800f0a3c1488039003a0a440278559007205d42c682e7068a0d1c2cb8011005a0c2418686190c4218b408b80d503f224cc00384c500a2008a016c347005900e61738347006e0a3c00880a1017a132c3934037851e0a4432880d7006e013c2ac861f00720ec424140398ca20a4414780d7006e0b9c06a8619051a013c1c390fb0ab20d141a38fd503b2029c0088175061219542bc872320da3f1c8378ffb204a41c40ab80ed007207ec02494348077000c014403785220a3c06b8677016650fc14696070ab217c42fa85eb00da19447ea81d9014e165c7408703026e04e40c580370b32)))) (q (q (ReplayFast.packedGroup 5 0x19e035800a80430084005400d801a002a032c18500150006000800a80bf1ad400540418bb6010202cc5db0dc1011e2ed83ae80873424005403b99ce002a00ec01d001500de2e7800a806716dc005402b8b66002a00fcab7006a024c41e884100f62ad4097801f15664a4c55e8a9900560194328849f0f760eb455d81d921522aba015c63d26821f5c3c487d90f36168462b88cb0a5e540caa18491092607cc0c8828129c9007e0498ab50c7a4d043eb87110fb21d44097892515761eec02484af155d0076000834e801b000497b400b8016000c006801c8017002c588401d8016062200bcecf1dd6017c188400b8076002c0064005800a0d32006c0cd14e9002e001803b0016046c58d400b8006002c120890715a9002e0378003010d0016000806700da084400580cd000a005c0219089001a007c9068f5f247601641589016801b001400680a505de0bb43d7401780160334021806703064222005ca6f00da084400b801d05ce002a00ec06d1286005e021801702ca044403382110fd603cc00e8368803f019cb0640018076011c033800f0cfa00cc00080750d4e007c01e81a1060a06ea000c033006e0004066828f02be1c3404691eb07720f042c6802b007a01c203ac001019a294a019c037008e0a341478067086a00cc70440378002005c9b8803680e3057c005406d8696019e0338023068601b407e807f01a501b601d80f127260d0c11b40678672003a02fc6190c42017c036403b807600d2018c0d100610146038843500f500662ed8023000200240638fe301d6013483581fd0032055496c81b10fa21bb42af870922c60a0a027c0ab004500be2e5802d809e00bc0498335000e015c047869f0fca1c448da802300c600b4033865f00e6339c025404f805e011e0008022805f024c19a800700ae023c0378081227a16943f387e50f361e242f4841d00c60cbc24780f90069001e01a8007093e027a003c09f0ca2001c339864900960244196834b0626021433b852700c6015c01182971121001e0318091065a0144198833500ea024c1148083000e085c0278185013a012c0ec80570b6e4e8c02d802f03ba0214023927a81070244198807501120cd4049809f065a014404c82290ca2025404b831104da47d406580832b35025617386510c3218b4150866f09120ed490a8095123e0e541169564813b001c8b64099a52e4e8a048c05100e6171c0318085052e1a7c26f8d370fc9014604f80512556026a044c32d066a02a4114809280a3018c29385450a8201bc0258051227a1f9c62c925f00ad014603182970a82012c2a58527065a0cd4049805105a60b9c04a834d00ae) (ReplayFast.packedGroup 4 0x44004827d00d100460668028801b003c309814102be03c2005c6f90d050006000834c800f002c003800d0092004c03d801500222c3a00ac0131596003402480070a0a1f5c584878900f1004e0068049000e141403d87d90fae1f443cd87110abe44f419680150026458c00f801700ba2b3200bc007006a008c94b84af15a6014c1c792ab25261184a8780310175005600880068027170c00385a1006a5344009807d00a9002e01a807b006e00d401e800a801b003c00a8acd0036001c01a8019001a266c3e8855f00461f5c33e9495052e458c1968b09156e048c11480171b0a34da00dc00706462a8a00ac11b00690036003863f0c7a2b2a003c00d000e006a006c01500b6009c003808f00561f943c4808500c615cc0d68527001900ae01991630126011403d402780c6027c0428455006a001c047849b00e6005402d92930135005604f83d1002a0cdc013802300ae02ac01640158136024c19a95930fce448401580150f32015a016c03d1d6d00ae1e2802b009616a41e8802d0afe015c017832d066a024c031806100be0724967804f1cf900be01680570afe00ac02584dd000242c40498337030e017a016c065005e024a015c001005600ec03280a1005900de00080370085002e028800a80330064005406ba6e2002a026c04d0015)) (q (ReplayFast.packedGroup 2 0x29bc008800f000a0ce44ea4005801a004400280090082016425880f080130034008800913a9001600889d50022003c006812f0026001407884a9094e028c00487eb101609e41a38047019e032401c82f5004a01dc3ed83110b1e166406c841d066a00fa006c013002227540068730802700445294009825e) (q (ReplayFast.packedGroup 1 0x27ba000c0050022003c19c8001062616bc006800b0fae1e2400e82d30df202b452980090cb9003600780050672019c010804c8013123c03540058022) (ReplayFast.packedGroup 0 0x10006001a000c0010052033404540018046004453780010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31485 : (runProg 6 (evenMask 217) (s31485,get4 s31485 0) p31485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h106 h109 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u63 (R u47 (R u45 Z2404 45) 47) 63)
  have u43 := (R u63 (R u47 (R u45 Z2413 45) 47) 63)
  have u39 := (R u63 (R u47 (R u45 Z2415 45) 47) 63)
  have u15 := (R u63 (R u47 (R u45 Z2417 45) 47) 63)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s31485 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u78 78),Z7529,(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R Z4772 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,Z5303,Z1975,Z1975⟩,⟨(R Z2911 u128 128),Z6606,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4152 u86 86) u106 106),(R (R Z7762 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1198,(R (R Z4886 u48 48) u78 78),Z1198,Z1198⟩,⟨Z2235,(R Z5545 u106 106),Z2235,Z2235⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6809,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4378 u39 39),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,(R (R Z5006 u15 15) u39 39),Z1476,Z1476⟩,⟨Z2607,(R Z5774 u106 106),Z2607,Z2607⟩,⟨Z3538,(R Z7068 u80 80),Z3538,Z3538⟩⟩,⟨⟨Z654,(R Z4582 u106 106),Z654,Z654⟩,⟨(R Z1789 u43 43),(R Z5135 u86 86),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2738 117),Z6150,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R (R Z7292 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4012 u78 78) u106 106),Z7579,(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R (R Z4793 u78 78) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2046,(R Z5357 u90 90),Z2046,Z2046⟩,⟨(R u121 Z2938 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4190 u90 90),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2275,Z5577,Z2275,Z2275⟩,⟨Z3317,Z6848,Z3317,Z3317⟩⟩,⟨⟨Z456,Z4412,Z456,Z456⟩,⟨Z1517,(R (R Z5036 u15 15) u48 48),Z1517,Z1517⟩,⟨Z2661,(R Z5812 u43 43),Z2661,Z2661⟩,⟨Z3582,(R (R Z7094 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4673,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u4 Z1828 4),(R (R Z5162 u43 43) u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),(R Z6278 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3805,(R (R Z7397 u64 64) u128 128),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4055 u15 15),(R Z7656 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1097,(R (R Z4839 u78 78) u106 106),Z1097,Z1097⟩,⟨Z2072,(R (R Z5385 u43 43) u90 90),Z2072,Z2072⟩,⟨(R u57 Z2954 57),(R Z6733 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4246,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u27 Z1346 27),(R Z4934 u15 15),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5687 u48 48),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3375,(R (R Z6916 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z543 u91 91),Z4506,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1633 96),(R Z5061 u86 86),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2694,Z5957,Z2694,Z2694⟩,⟨Z3642,Z7131,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),Z4714,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1864 68),(R (R Z5198 u90 90) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),Z6358,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3858,(R Z7434 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4109 u15 15),Z7699,(R u4 Z150 4)⟩,⟨Z1161,(R (R (R Z4859 u43 43) u78 78) u106 106),Z1161,Z1161⟩,⟨(R u121 Z2125 121),(R Z5413 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3086,(R Z6775 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z340 4),(R Z4290 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1410,(R (R Z4972 u15 15) u48 48),Z1410,Z1410⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5722 u39 39) u43 43),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3454,(R (R Z7000 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u68 Z586 68),(R Z4545 u39 39),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,(R Z5103 u86 86),Z1706,Z1706⟩,⟨Z2715,(R (R Z6026 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3707,(R (R Z7172 u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨Z956,(R (R Z4749 u15 15) u78 78),Z956,Z956⟩,⟨(R Z1950 u46 46),(R (R Z5268 u43 43) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2869,(R (R Z6490 u64 64) u128 128),Z2869,Z2869⟩,⟨Z3881,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3986 u78 78) u90 90),(R Z7535 u46 46),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R (R Z4777 u48 48) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R (R Z5329 u39 39) u90 90),Z2010,Z2010⟩,⟨(R u57 Z2926 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4165 u86 86),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1215,(R Z4891 u78 78),Z1215,Z1215⟩,⟨Z2239,(R (R Z5552 u43 43) u48 48),Z2239,Z2239⟩,⟨(R (R Z3183 u46 46) u61 61),Z6823,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4384 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1495,(R (R (R Z5012 u15 15) u43 43) u106 106),Z1495,Z1495⟩,⟨Z2611,(R Z5780 u106 106),Z2611,Z2611⟩,⟨Z3548,(R Z7073 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z660,(R Z4604 u43 43),Z660,Z660⟩,⟨Z1802,(R (R Z5142 u39 39) u86 86),Z1802,Z1802⟩,⟨(R u117 Z2742 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3778,Z7309,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4026 u78 78),Z7597,(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R Z4797 u78 78) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2057,(R (R (R Z5366 u39 39) u48 48) u90 90),Z2057,Z2057⟩,⟨(R u121 Z2942 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z242,(R Z4214 u106 106),Z242,Z242⟩,⟨Z1296,(R (R Z4917 u15 15) u86 86),Z1296,Z1296⟩,⟨Z2287,Z5582,Z2287,Z2287⟩,⟨Z3327,Z6854,Z3327,Z3327⟩⟩,⟨⟨Z466,(R Z4469 u39 39),Z466,Z466⟩,⟨(R u96 Z1530 96),(R (R Z5040 u15 15) u48 48),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2667,(R Z5840 u48 48),Z2667,Z2667⟩,⟨Z3589,(R Z7103 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4682,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1836 4),(R (R Z5174 u48 48) u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2759 53),(R Z6306 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3826,(R Z7401 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4081 u15 15) u106 106),(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1102,(R Z4844 u78 78),Z1102,Z1102⟩,⟨Z2078,(R (R Z5397 u48 48) u90 90),Z2078,Z2078⟩,⟨(R u121 Z2974 121),Z6738,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z316,(R Z4265 u90 90),Z316,Z316⟩,⟨(R u27 Z1358 27),(R (R (R Z4941 u15 15) u39 39) u90 90),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5691 u48 48),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3385,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4518 u39 39) u43 43),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5067 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2699,(R Z5970 u80 80),Z2699,Z2699⟩,⟨Z3651,Z7137,Z3651,Z3651⟩⟩,⟨⟨Z882,(R (R Z4734 u15 15) u78 78),Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z5204 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),Z6394,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3862,(R Z7445 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4125 u86 86) u90 90),(R (R Z7722 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1169,(R (R Z4864 u78 78) u106 106),Z1169,Z1169⟩,⟨Z2151,(R Z5525 u48 48),Z2151,Z2151⟩,⟨Z3093,(R Z6784 u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z347 4),(R Z4294 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z4976 u15 15),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5735 u39 39) u48 48),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R (R Z7021 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z599,(R (R Z4561 u48 48) u106 106),Z599,Z599⟩,⟨Z1734,(R (R Z5108 u48 48) u86 86),Z1734,Z1734⟩,⟨(R u53 Z2721 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3715,(R Z7197 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4756 u78 78) u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1955,(R Z5275 u106 106),Z1955,Z1955⟩,⟨(R Z2883 u64 64),Z6501,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3885,Z7499,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3994 u78 78),(R (R Z7545 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z4781 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2024 u111 111),(R Z5334 u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2930 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4170 u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u96 Z1228 96),(R Z4896 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2256,(R Z5556 u43 43),Z2256,Z2256⟩,⟨Z3204,Z6831,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z424 65),Z4398,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,(R (R Z5017 u15 15) u106 106),Z1499,Z1499⟩,⟨(R Z2635 u59 59),(R (R Z5796 u43 43) u48 48),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3566,(R Z7080 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z669,(R Z4610 u43 43),Z669,Z669⟩,⟨Z1813,(R (R Z5152 u86 86) u106 106),Z1813,Z1813⟩,⟨(R u117 Z2747 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3784,(R (R Z7342 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4038 u78 78),(R (R Z7622 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R (R Z4817 u43 43) u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2061,(R (R (R Z5373 u43 43) u90 90) u106 106),Z2061,Z2061⟩,⟨Z2946,(R Z6716 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z251,(R Z4225 u48 48),Z251,Z251⟩,⟨Z1305,(R Z4923 u15 15),Z1305,Z1305⟩,⟨(R Z2292 u106 106),(R Z5657 u39 39),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3341,(R (R Z6868 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4476 u106 106),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5045 u15 15),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2673,(R Z5845 u48 48),Z2673,Z2673⟩,⟨Z3595,(R (R Z7117 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4694,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1851 68),(R Z5179 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),(R Z6326 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3830,(R Z7414 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4087 u15 15) u43 43),(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R (R Z4849 u39 39) u78 78) u106 106),Z1135,Z1135⟩,⟨Z2082,(R (R Z5401 u48 48) u90 90),Z2082,Z2082⟩,⟨(R u121 Z3028 121),(R Z6744 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z323,(R (R Z4273 u90 90) u106 106),Z323,Z323⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z4946 u15 15) u90 90),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R (R Z2502 u80 80) u111 111),(R (R (R Z5708 u39 39) u43 43) u106 106),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3413,Z6962,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4527 u39 39) u48 48),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z5077 u39 39) u86 86) u90 90),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2704,Z5990,Z2704,Z2704⟩,⟨Z3675,(R (R Z7144 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4740 u15 15) u39 39) u78 78),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1924,Z5229,Z1924,Z1924⟩,⟨(R u117 Z2836 117),Z6402,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3873,(R Z7453 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4134 u86 86),Z7739,(R u68 Z161 68)⟩,⟨Z1178,(R (R Z4870 u43 43) u78 78),Z1178,Z1178⟩,⟨(R Z2161 u46 46),(R (R Z5532 u39 39) u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3100 u128 128),(R Z6791 u80 80),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4301 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1453,(R (R Z4993 u15 15) u43 43),Z1453,Z1453⟩,⟨Z2581,(R (R (R Z5754 u43 43) u48 48) u106 106),Z2581,Z2581⟩,⟨Z3475,(R Z7038 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R Z620 u15 15),(R Z4569 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1750,(R Z5113 u86 86),Z1750,Z1750⟩,⟨(R u53 Z2726 53),(R Z6110 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3729,(R (R Z7237 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4761 u48 48) u78 78) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1965,(R Z5282 u43 43),Z1965,Z1965⟩,⟨Z2898,(R Z6554 u46 46),Z2898,Z2898⟩,⟨Z3962,(R (R Z7511 u64 64) u128 128),Z3962,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u78 78),(R (R Z7566 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4788 u39 39) u78 78) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2028 u111 111),(R (R Z5352 u39 39) u90 90),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2934 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4178 u86 86),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R (R Z4904 u15 15) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z5568 u48 48),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨(R Z3208 u128 128),Z6842,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4406,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1507,(R (R Z5023 u15 15) u43 43),Z1507,Z1507⟩,⟨Z2649,(R Z5803 u43 43),Z2649,Z2649⟩,⟨Z3574,Z7085,Z3574,Z3574⟩⟩,⟨⟨Z745,(R Z4662 u48 48),Z745,Z745⟩,⟨Z1818,(R (R (R Z5158 u43 43) u48 48) u86 86),Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z6253,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3795,(R (R Z7369 u64 64) u128 128),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4044 u78 78),Z7635,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,(R Z4822 u78 78),Z1087,Z1087⟩,⟨Z2067,(R (R Z5378 u90 90) u106 106),Z2067,Z2067⟩,⟨(R u57 Z2950 57),Z6725,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4234,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1313,(R (R Z4930 u15 15) u48 48),Z1313,Z1313⟩,⟨(R u47 (R u45 Z2308 45) 47),(R Z5666 u106 106),(R u47 (R u45 Z2308 45) 47),(R u47 (R u45 Z2308 45) 47)⟩,⟨Z3355,(R (R Z6883 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z526,Z4497,Z526,Z526⟩,⟨(R u96 Z1582 96),(R Z5052 u15 15),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2684,Z5855,Z2684,Z2684⟩,⟨Z3632,(R Z7124 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),(R Z5184 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3839,(R Z7424 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4098 u15 15),Z7689,(R u4 Z146 4)⟩,⟨Z1155,(R (R Z4854 u39 39) u78 78),Z1155,Z1155⟩,⟨(R u57 Z2093 57),(R Z5406 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3073 u59 59) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩⟩,⟨⟨Z330,(R (R Z4285 u48 48) u90 90),Z330,Z330⟩,⟨(R u27 Z1398 27),(R (R Z4950 u15 15) u90 90),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R (R Z5718 u39 39) u43 43) u48 48),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3427,(R (R Z6981 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z566 4),(R Z4538 u39 39),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1692 65),(R (R Z5082 u86 86) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2709,Z6006,Z2709,Z2709⟩,⟨Z3691,(R (R Z7151 u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R Z4745 u15 15) u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z1945 u46 46),(R Z5248 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2857 u127 127),(R (R Z6446 u64 64) u128 128),(R Z2857 u127 127),(R Z2857 u127 127)⟩,⟨Z3877,(R (R (R Z7460 u64 64) u80 80) u128 128),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4146 u39 39) u86 86),Z7748,(R u68 Z165 68)⟩,⟨Z1182,(R (R Z4874 u43 43) u78 78),Z1182,Z1182⟩,⟨Z2223,(R Z5537 u39 39),Z2223,Z2223⟩,⟨(R Z3104 u128 128),Z6796,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4306 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1471 u61 61),(R Z5000 u15 15),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2598,(R (R Z5768 u48 48) u106 106),Z2598,Z2598⟩,⟨Z3530,(R Z7053 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4577 u106 106),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1763 u106 106),(R (R Z5131 u48 48) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2732 53),Z6130,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3737,(R (R Z7264 u64 64) u128 128),Z3737,Z3737⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4765 u78 78) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,(R Z5295 u48 48),Z1971,Z1971⟩,⟨(R Z2907 u128 128),Z6569,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨(R (R Z3976 u15 15) u78 78),(R (R Z7521 u64 64) u128 128),(R (R Z3976 u15 15) u78 78),(R (R Z3976 u15 15) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3983 u78 78),(R (R Z7530 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R (R Z4773 u39 39) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,Z5305,Z1976,Z1976⟩,⟨(R u57 Z2916 57),(R Z6614 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4155 u43 43) u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R Z1207 u32 32),(R (R Z4887 u48 48) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2236 u111 111),(R Z5546 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6814 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4380 u39 39),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1479,(R (R Z5008 u15 15) u39 39),Z1479,Z1479⟩,⟨Z2608,(R Z5775 u106 106),Z2608,Z2608⟩,⟨Z3539,(R Z7070 u80 80),Z3539,Z3539⟩⟩,⟨⟨Z655,(R (R Z4594 u43 43) u48 48),Z655,Z655⟩,⟨(R (R Z1790 u39 39) u43 43),(R (R (R Z5138 u39 39) u86 86) u106 106),(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,⟨(R u117 Z2739 117),(R Z6154 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3763,(R Z7297 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4016 u43 43) u78 78),(R (R Z7587 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),(R (R Z4794 u78 78) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z5359 u90 90),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u121 Z2939 121),(R Z6694 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4198,(R (R Z7848 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4912 u15 15) u43 43) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,Z5578,Z2276,Z2276⟩,⟨Z3319,Z6850,Z3319,Z3319⟩⟩,⟨⟨Z459,Z4413,Z459,Z459⟩,⟨Z1518,(R (R Z5037 u15 15) u48 48),Z1518,Z1518⟩,⟨Z2663,(R Z5814 u43 43),Z2663,Z2663⟩,⟨Z3583,Z7097,Z3583,Z3583⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4674,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u4 Z1831 4),(R (R Z5163 u43 43) u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3806,(R Z7398 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4058 u15 15) u90 90),Z7658,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R Z4840 u43 43) u78 78),Z1098,Z1098⟩,⟨Z2073,(R (R Z5386 u43 43) u90 90),Z2073,Z2073⟩,⟨(R u57 Z2955 57),Z6734,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4257 u90 90),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u27 Z1347 27),(R Z4935 u15 15),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5688 u48 48),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3380,(R Z6934 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z544 u91 91),Z4508,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1634 96),(R (R Z5063 u86 86) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2695,Z5958,Z2695,Z2695⟩,⟨Z3644,(R Z7133 u46 46),Z3644,Z3644⟩⟩,⟨⟨Z859,Z4721,Z859,Z859⟩,⟨Z1871,(R (R Z5199 u43 43) u90 90),Z1871,Z1871⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6362,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩,⟨Z3859,(R Z7439 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4110 u15 15),Z7703,(R u4 Z151 4)⟩,⟨Z1163,(R (R (R Z4861 u48 48) u78 78) u106 106),Z1163,Z1163⟩,⟨Z2138,(R Z5521 u39 39),Z2138,Z2138⟩,⟨Z3087,(R (R Z6778 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z341 4),(R Z4291 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1420 u32 32),(R Z4973 u15 15),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5723 u39 39) u43 43),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3456,Z7007,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z587 68),(R Z4546 u39 39),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,(R (R Z5104 u39 39) u86 86),Z1712,Z1712⟩,⟨Z2716,(R (R Z6028 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3710,(R Z7173 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4751 u78 78) u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1951,(R (R Z5270 u48 48) u106 106),Z1951,Z1951⟩,⟨Z2878,(R (R Z6492 u64 64) u128 128),Z2878,Z2878⟩,⟨Z3882,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3987 u78 78) u90 90),Z7537,(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R Z4778 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2013,(R (R Z5330 u90 90) u106 106),Z2013,Z2013⟩,⟨(R u57 Z2927 57),Z6630,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4166 u86 86),(R Z7799 u46 46),(R u68 Z174 68)⟩,⟨(R u96 Z1216 96),(R Z4892 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2240 u111 111),(R Z5553 u43 43),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3201,(R Z6825 u46 46),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z418 65),(R Z4388 u43 43),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1496,(R (R (R Z5014 u15 15) u48 48) u106 106),Z1496,Z1496⟩,⟨Z2613,(R Z5781 u106 106),Z2613,Z2613⟩,⟨Z3550,(R Z7074 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z663,(R Z4605 u43 43),Z663,Z663⟩,⟨Z1803,(R (R (R Z5148 u43 43) u86 86) u106 106),Z1803,Z1803⟩,⟨(R u117 Z2743 117),(R Z6174 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3780,Z7310,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4028 u78 78),Z7603,(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R Z4814 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2058,(R (R Z5368 u39 39) u90 90),Z2058,Z2058⟩,⟨(R u121 Z2943 121),(R (R Z6709 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z248,(R Z4217 u43 43),Z248,Z248⟩,⟨Z1299,(R (R Z4918 u15 15) u86 86),Z1299,Z1299⟩,⟨(R Z2289 u106 106),(R (R Z5653 u39 39) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3331,(R (R Z6855 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4470 u39 39),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5042 u15 15),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2668,(R Z5841 u48 48),Z2668,Z2668⟩,⟨Z3591,(R (R Z7106 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4685,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u4 Z1837 4),(R (R Z5175 u48 48) u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),(R Z6310 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3827,(R Z7402 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4083 u15 15) u106 106),Z7671,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R Z4845 u78 78),Z1129,Z1129⟩,⟨Z2079,(R (R Z5398 u48 48) u90 90),Z2079,Z2079⟩,⟨(R u121 Z2977 121),Z6739,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z317,(R Z4266 u90 90),Z317,Z317⟩,⟨(R (R u27 Z1363 27) u59 59),(R (R (R Z4942 u15 15) u90 90) u106 106),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5693,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3386,Z6949,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4520 u39 39) u43 43),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5068 u86 86),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2700,Z5974,Z2700,Z2700⟩,⟨Z3671,Z7140,Z3671,Z3671⟩⟩,⟨⟨Z885,(R (R (R Z4735 u15 15) u78 78) u90 90),Z885,Z885⟩,⟨(R u117 Z1907 117),(R Z5225 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R Z6397 u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩,⟨Z3864,(R (R Z7449 u46 46) u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4126 u86 86) u90 90),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1174,(R (R Z4865 u78 78) u106 106),Z1174,Z1174⟩,⟨(R Z2157 u46 46),Z5526,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3094,(R Z6787 u80 80),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z351 4),(R Z4296 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1447,(R Z4977 u15 15),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5736 u39 39) u48 48),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R (R Z7030 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u45 Z609 45),(R Z4565 u106 106),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1735,(R Z5109 u86 86),Z1735,Z1735⟩,⟨(R u53 Z2722 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3725,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4757 u39 39) u78 78) u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1961,(R (R Z5278 u43 43) u48 48),Z1961,Z1961⟩,⟨Z2892,Z6514,Z2892,Z2892⟩,⟨Z3886,(R (R Z7500 u64 64) u128 128),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3995 u78 78),(R (R Z7551 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R Z4782 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2025 u111 111),(R Z5335 u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2931 121),Z6666,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4172 u86 86),(R (R Z7817 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R Z1231 u86 86),(R Z4898 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2258,(R Z5557 u43 43),Z2258,Z2258⟩,⟨(R Z3205 u128 128),Z6834,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4400,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,(R (R Z5018 u15 15) u106 106),Z1500,Z1500⟩,⟨(R Z2639 u59 59),(R (R Z5798 u43 43) u48 48),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3568,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R Z677 u46 46),(R Z4611 u43 43),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1814,(R (R Z5153 u86 86) u106 106),Z1814,Z1814⟩,⟨(R u117 Z2748 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3786,(R (R Z7352 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z35,(R Z4041 u78 78),(R (R Z7626 u64 64) u128 128),Z35⟩,⟨Z1079,(R (R Z4819 u48 48) u78 78),Z1079,Z1079⟩,⟨Z2062,(R (R (R Z5375 u48 48) u90 90) u106 106),Z2062,Z2062⟩,⟨(R u57 Z2947 57),Z6717,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z254,(R Z4226 u48 48),Z254,Z254⟩,⟨Z1310,(R Z4925 u15 15),Z1310,Z1310⟩,⟨Z2293,(R Z5659 u39 39),Z2293,Z2293⟩,⟨Z3351,(R (R Z6873 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4486 u48 48),Z493,Z493⟩,⟨(R u63 Z1568 63),(R Z5048 u15 15),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2677,(R Z5847 u48 48),Z2677,Z2677⟩,⟨Z3596,Z7120,Z3596,Z3596⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4698,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u68 Z1853 68),(R Z5180 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2780 117),(R Z6330 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3833,(R (R Z7419 u46 46) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4088 u15 15) u43 43),(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R (R (R Z4850 u39 39) u43 43) u78 78),Z1137,Z1137⟩,⟨Z2083,(R Z5403 u90 90),Z2083,Z2083⟩,⟨(R u121 Z3039 121),Z6746,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z327,(R (R Z4274 u90 90) u106 106),Z327,Z327⟩,⟨Z1394,(R (R Z4947 u15 15) u90 90),Z1394,Z1394⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z5710 u39 39) u48 48) u106 106),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3422,Z6966,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4528 u39 39) u48 48),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1659,(R (R (R Z5078 u86 86) u90 90) u106 106),Z1659,Z1659⟩,⟨Z2705,Z5994,Z2705,Z2705⟩,⟨Z3677,Z7145,Z3677,Z3677⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4741 u15 15) u78 78) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1928,Z5230,Z1928,Z1928⟩,⟨(R u117 Z2844 117),Z6422,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3874,(R Z7456 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4136 u86 86),(R (R Z7740 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1179,(R (R Z4871 u43 43) u78 78),Z1179,Z1179⟩,⟨(R Z2162 u46 46),(R (R Z5533 u39 39) u43 43),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3101 u128 128),(R (R (R Z6792 u64 64) u80 80) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4302 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1461,(R (R Z4995 u15 15) u48 48),Z1461,Z1461⟩,⟨Z2582,(R (R Z5755 u43 43) u106 106),Z2582,Z2582⟩,⟨Z3489,Z7042,Z3489,Z3489⟩⟩,⟨⟨Z637,(R Z4570 u106 106),Z637,Z637⟩,⟨(R Z1760 u106 106),(R (R Z5127 u39 39) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2728 53),Z6114,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3732,(R (R Z7247 u64 64) u128 128),Z3732,Z3732⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4762 u78 78) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,(R Z5283 u43 43),Z1966,Z1966⟩,⟨Z2901,(R (R Z6565 u64 64) u128 128),Z2901,Z2901⟩,⟨Z3966,Z7512,Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4004 u78 78),Z7569,(R u65 Z22 65)⟩,⟨(R u53 Z1030 53),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2029 u111 111),(R (R Z5353 u90 90) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2935 121),(R Z6674 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4181 u86 86),(R (R Z7832 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z4905 u15 15) u86 86) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2268 u48 48),(R Z5569 u48 48),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3209,(R Z6844 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z440,Z4408,Z440,Z440⟩,⟨Z1508,(R (R Z5025 u15 15) u43 43),Z1508,Z1508⟩,⟨Z2658,(R Z5807 u43 43),Z2658,Z2658⟩,⟨Z3575,Z7086,Z3575,Z3575⟩⟩,⟨⟨Z748,(R Z4664 u48 48),Z748,Z748⟩,⟨(R u4 Z1822 4),(R (R Z5159 u43 43) u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z6254,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3799,(R (R Z7387 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4050 u15 15) u86 86),(R (R Z7642 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R Z4823 u78 78),Z1088,Z1088⟩,⟨Z2068,(R (R Z5379 u90 90) u106 106),Z2068,Z2068⟩,⟨(R u57 Z2951 57),Z6726,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4238,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1314,(R Z4931 u15 15),Z1314,Z1314⟩,⟨(R u47 (R u45 Z2310 45) 47),(R Z5670 u106 106),(R u47 (R u45 Z2310 45) 47),(R u47 (R u45 Z2310 45) 47)⟩,⟨Z3357,Z6896,Z3357,Z3357⟩⟩,⟨⟨Z532,Z4498,Z532,Z532⟩,⟨(R u96 Z1587 96),(R Z5054 u15 15),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2690,Z5857,Z2690,Z2690⟩,⟨Z3635,(R (R Z7127 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z845 65),Z4710,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),(R Z5187 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3840,(R Z7428 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4101 u15 15),Z7691,(R u4 Z147 4)⟩,⟨Z1156,(R (R Z4855 u39 39) u78 78),Z1156,Z1156⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z5408 u90 90),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R (R Z3074 u59 59) u64 64),(R Z6764 u80 80),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4286 u48 48) u90 90),Z334,Z334⟩,⟨(R u27 Z1403 27),(R (R Z4968 u15 15) u39 39),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2507,(R (R Z5719 u39 39) u43 43),Z2507,Z2507⟩,⟨Z3430,Z6990,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z574 68),(R Z4541 u39 39),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1694 65),(R (R Z5083 u86 86) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2710,(R Z6014 u46 46),Z2710,Z2710⟩,⟨Z3692,(R (R Z7157 u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨Z917,(R (R Z4746 u15 15) u78 78),Z917,Z917⟩,⟨(R Z1946 u46 46),(R (R Z5259 u39 39) u43 43),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2859,(R (R Z6448 u64 64) u128 128),Z2859,Z2859⟩,⟨Z3878,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4149 u86 86) u106 106),(R (R Z7753 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1185,(R (R Z4883 u48 48) u78 78),Z1185,Z1185⟩,⟨Z2224,(R Z5538 u39 39),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6798,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4373,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1472 u61 61),(R (R (R Z5002 u15 15) u39 39) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2600,(R (R Z5770 u48 48) u106 106),Z2600,Z2600⟩,⟨Z3531,Z7058,Z3531,Z3531⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4578 u106 106),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1764 u106 106),(R Z5132 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2735 53),Z6134,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3738,(R Z7274 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4766 u78 78) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,(R Z5296 u48 48),Z1972,Z1972⟩,⟨Z2908,(R Z6585 u46 46),Z2908,Z2908⟩,⟨(R (R Z3977 u78 78) u86 86),Z7522,(R (R Z3977 u78 78) u86 86),(R (R Z3977 u78 78) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3984 u78 78),Z7531,(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R (R Z4774 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,Z5307,Z2007,Z2007⟩,⟨(R u57 Z2917 57),Z6622,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4161 u48 48) u86 86),(R (R Z7768 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1208 u32 32),(R Z4889 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2237 u111 111),(R Z5547 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6818,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4381 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1481,(R (R Z5009 u15 15) u39 39),Z1481,Z1481⟩,⟨Z2609,(R Z5776 u106 106),Z2609,Z2609⟩,⟨Z3540,(R Z7071 u80 80),Z3540,Z3540⟩⟩,⟨⟨Z657,(R Z4597 u43 43),Z657,Z657⟩,⟨Z1796,(R (R (R Z5139 u39 39) u43 43) u86 86),Z1796,Z1796⟩,⟨(R u117 Z2740 117),(R (R Z6165 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3775,(R (R Z7303 u46 46) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4021 u48 48) u78 78),Z7588,(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),(R (R Z4795 u78 78) u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2055 u39 39) u48 48),(R (R (R Z5363 u39 39) u90 90) u106 106),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u121 Z2940 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4206,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z4914 u15 15) u48 48) u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2278,Z5579,Z2278,Z2278⟩,⟨Z3323,Z6851,Z3323,Z3323⟩⟩,⟨⟨Z461,Z4414,Z461,Z461⟩,⟨Z1519,(R (R Z5038 u15 15) u48 48),Z1519,Z1519⟩,⟨Z2665,(R Z5838 u48 48),Z2665,Z2665⟩,⟨Z3585,Z7098,Z3585,Z3585⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4678,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u4 Z1833 4),(R (R Z5172 u48 48) u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),(R Z6294 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3809,(R Z7399 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4066 u15 15),(R (R Z7659 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R (R Z4842 u48 48) u78 78),Z1100,Z1100⟩,⟨Z2076,(R (R Z5387 u43 43) u90 90),Z2076,Z2076⟩,⟨(R u57 Z2956 57),Z6736,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z310,(R Z4258 u90 90),Z310,Z310⟩,⟨(R u27 Z1349 27),(R (R Z4938 u15 15) u90 90),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5689 u48 48),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3382,(R Z6940 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z546,(R (R Z4513 u39 39) u106 106),Z546,Z546⟩,⟨(R u96 Z1637 96),(R (R Z5064 u43 43) u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2697,Z5962,Z2697,Z2697⟩,⟨Z3645,Z7135,Z3645,Z3645⟩⟩,⟨⟨Z864,Z4722,Z864,Z864⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5201 u48 48) u90 90),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2810 53),Z6372,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3860,(R (R (R Z7443 u64 64) u80 80) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4111 u15 15),(R (R Z7704 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1165,(R (R Z4862 u78 78) u106 106),Z1165,Z1165⟩,⟨Z2140,(R Z5522 u106 106),Z2140,Z2140⟩,⟨Z3088,(R Z6781 u80 80),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z345 4),(R Z4292 u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1438 96),(R Z4974 u15 15),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5732 u39 39) u48 48),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R (R Z7008 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4554 u43 43) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1726,(R (R Z5105 u86 86) u106 106),Z1726,Z1726⟩,⟨Z2717,Z6050,Z2717,Z2717⟩,⟨Z3712,(R (R Z7187 u64 64) u128 128),Z3712,Z3712⟩⟩,⟨⟨Z966,(R (R (R Z4752 u78 78) u86 86) u90 90),Z966,Z966⟩,⟨Z1952,(R Z5271 u106 106),Z1952,Z1952⟩,⟨(R Z2880 u64 64),Z6494,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3883,(R (R (R Z7488 u64 64) u80 80) u128 128),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3988 u78 78) u90 90),(R (R Z7538 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R Z4779 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2016,(R (R Z5331 u43 43) u90 90),Z2016,Z2016⟩,⟨(R u57 Z2928 57),Z6634,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z175,(R Z4167 u86 86),Z7801,Z175⟩,⟨(R u96 Z1217 96),(R Z4894 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2241 u111 111),(R Z5554 u43 43),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3202,(R (R Z6828 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z421 65),(R Z4393 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1497,(R (R Z5015 u15 15) u106 106),Z1497,Z1497⟩,⟨Z2623,(R Z5783 u106 106),Z2623,Z2623⟩,⟨Z3563,(R Z7077 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z664,(R Z4606 u43 43),Z664,Z664⟩,⟨Z1805,(R (R (R Z5150 u48 48) u86 86) u106 106),Z1805,Z1805⟩,⟨(R u117 Z2744 117),Z6190,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3782,(R (R Z7319 u64 64) u128 128),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4029 u78 78),(R (R Z7604 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R Z4815 u39 39) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2059,(R (R Z5369 u39 39) u90 90),Z2059,Z2059⟩,⟨(R u121 Z2944 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z249,(R Z4218 u43 43),Z249,Z249⟩,⟨Z1300,(R (R Z4919 u15 15) u86 86),Z1300,Z1300⟩,⟨(R Z2290 u106 106),(R (R Z5654 u39 39) u43 43),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3333,Z6861,Z3333,Z3333⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4473 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1553,(R Z5043 u15 15),Z1553,Z1553⟩,⟨Z2669,(R Z5843 u48 48),Z2669,Z2669⟩,⟨Z3593,Z7108,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),Z4686,(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1838 4),(R (R Z5176 u48 48) u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),(R Z6314 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3828,(R (R (R Z7410 u64 64) u80 80) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4085 u15 15) u43 43),(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1131,(R Z4846 u78 78),Z1131,Z1131⟩,⟨Z2080,(R (R Z5399 u48 48) u90 90),Z2080,Z2080⟩,⟨(R (R Z2998 u90 90) u106 106),Z6740,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z321,(R Z4268 u90 90),Z321,Z321⟩,⟨(R (R u27 Z1364 27) u59 59),(R (R (R Z4943 u15 15) u43 43) u90 90),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨Z2491,Z5695,Z2491,Z2491⟩,⟨Z3388,Z6950,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4525 u39 39) u48 48),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R Z5074 u86 86) u90 90),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2701,Z5978,Z2701,Z2701⟩,⟨Z3672,(R Z7141 u46 46),Z3672,Z3672⟩⟩,⟨⟨Z887,(R (R Z4737 u15 15) u78 78),Z887,Z887⟩,⟨(R u117 Z1909 117),(R Z5226 u43 43),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2833 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3866,(R Z7451 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4128 u86 86) u90 90),Z7735,(R u68 Z159 68)⟩,⟨Z1176,(R (R Z4866 u78 78) u106 106),Z1176,Z1176⟩,⟨(R Z2158 u46 46),Z5527,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3098,(R Z6788 u80 80),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z352 4),(R Z4297 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1449,(R (R Z4991 u15 15) u39 39),Z1449,Z1449⟩,⟨Z2560,(R Z5739 u39 39),Z2560,Z2560⟩,⟨Z3472,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u45 Z618 45),(R Z4566 u106 106),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1736,(R Z5110 u86 86),Z1736,Z1736⟩,⟨(R u53 Z2724 53),Z6102,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3726,Z7220,Z3726,Z3726⟩⟩,⟨⟨Z970,(R (R (R Z4758 u78 78) u86 86) u106 106),Z970,Z970⟩,⟨Z1963,(R Z5280 u43 43),Z1963,Z1963⟩,⟨Z2895,(R (R Z6530 u64 64) u128 128),Z2895,Z2895⟩,⟨(R Z3895 u78 78),Z7501,(R Z3895 u78 78),(R Z3895 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3996 u78 78),(R (R Z7556 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R Z4785 u78 78) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2026,(R Z5336 u90 90),Z2026,Z2026⟩,⟨(R u121 Z2932 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4174 u86 86),(R (R Z7822 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1235,(R Z4899 u78 78),Z1235,Z1235⟩,⟨(R (R Z2264 u43 43) u48 48),(R Z5566 u48 48),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨(R Z3206 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4402,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1505,(R (R Z5019 u15 15) u106 106),Z1505,Z1505⟩,⟨Z2645,(R (R Z5799 u43 43) u48 48),Z2645,Z2645⟩,⟨Z3569,Z7082,Z3569,Z3569⟩⟩,⟨⟨Z742,(R Z4613 u43 43),Z742,Z742⟩,⟨Z1815,(R (R Z5154 u86 86) u106 106),Z1815,Z1815⟩,⟨(R u117 Z2749 117),(R Z6234 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3787,(R Z7358 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4042 u78 78),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,(R Z4820 u78 78),Z1082,Z1082⟩,⟨Z2064,(R (R Z5376 u90 90) u106 106),Z2064,Z2064⟩,⟨(R u57 Z2948 57),Z6719,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4228 u48 48),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1311,(R (R Z4927 u15 15) u106 106),Z1311,Z1311⟩,⟨(R Z2294 u106 106),(R (R Z5663 u43 43) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3352,(R (R Z6877 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4489,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z5049 u15 15),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2680,(R Z5848 u48 48),Z2680,Z2680⟩,⟨Z3613,Z7122,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),Z4701,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),(R Z5181 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2781 117),(R (R Z6334 u46 46) u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3835,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4094 u15 15) u48 48),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1151,(R (R (R Z4852 u39 39) u48 48) u78 78),Z1151,Z1151⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z5404 u90 90),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z3052,(R (R Z6747 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z328,(R (R Z4275 u90 90) u106 106),Z328,Z328⟩,⟨(R u27 Z1396 27),(R (R Z4948 u15 15) u90 90),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R Z5713 u39 39) u106 106),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3424,(R (R Z6970 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z563 4),(R Z4529 u39 39),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u1 Z1663 1),(R (R (R Z5079 u43 43) u86 86) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2706,Z6000,Z2706,Z2706⟩,⟨Z3689,(R Z7148 u46 46),Z3689,Z3689⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z4742 u15 15) u43 43) u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1931,Z5231,Z1931,Z1931⟩,⟨(R u117 Z2845 117),Z6430,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3875,(R (R Z7457 u46 46) u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4141 u86 86),Z7746,(R u68 Z163 68)⟩,⟨Z1180,(R (R Z4872 u43 43) u78 78),Z1180,Z1180⟩,⟨Z2217,(R (R Z5535 u39 39) u48 48),Z2217,Z2217⟩,⟨Z3102,Z6793,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z367 68),(R Z4303 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1469 u61 61),(R Z4996 u15 15),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2583,(R (R Z5757 u43 43) u106 106),Z2583,Z2583⟩,⟨Z3495,Z7048,Z3495,Z3495⟩⟩,⟨⟨Z639,(R Z4573 u106 106),Z639,Z639⟩,⟨Z1761,(R (R Z5128 u86 86) u106 106),Z1761,Z1761⟩,⟨(R u53 Z2729 53),Z6122,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3733,Z7251,Z3733,Z3733⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4763 u78 78) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1968,(R Z5292 u48 48),Z1968,Z1968⟩,⟨Z2904,(R (R Z6566 u64 64) u128 128),Z2904,Z2904⟩,⟨Z3967,Z7514,Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4009 u78 78) u106 106),(R (R Z7577 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4790 u43 43) u78 78) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,(R (R Z5354 u43 43) u90 90),Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z6682,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4182 u86 86),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z4909 u15 15) u86 86),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2273,(R Z5570 u48 48),Z2273,Z2273⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6846,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨Z446,Z4409,Z446,Z446⟩,⟨Z1509,(R (R Z5026 u15 15) u43 43),Z1509,Z1509⟩,⟨Z2659,(R Z5808 u43 43),Z2659,Z2659⟩,⟨Z3577,Z7087,Z3577,Z3577⟩⟩,⟨⟨(R Z752 u80 80),(R Z4665 u48 48),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u4 Z1825 4),(R (R Z5160 u43 43) u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,Z6258,Z2753,Z2753⟩,⟨Z3801,(R (R Z7391 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4053 u15 15),(R (R Z7651 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R Z4824 u78 78),Z1090,Z1090⟩,⟨Z2070,(R (R (R Z5383 u43 43) u48 48) u90 90),Z2070,Z2070⟩,⟨(R u57 Z2952 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z281,Z4242,Z281,Z281⟩,⟨(R u27 Z1342 27),(R Z4932 u15 15),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z5673 u43 43) u48 48),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3359,(R (R Z6900 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z540 u91 91),Z4501,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1593,(R (R Z5057 u86 86) u90 90),Z1593,Z1593⟩,⟨Z2692,Z5869,Z2692,Z2692⟩,⟨Z3637,Z7128,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z849 65),Z4712,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),(R Z5194 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2787 117),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3841,(R (R Z7430 u46 46) u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4102 u15 15),(R (R Z7696 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1158,(R (R Z4856 u39 39) u78 78),Z1158,Z1158⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5409 u90 90),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R (R Z3075 u59 59) u64 64),Z6769,(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4288 u48 48) u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u27 Z1404 27),(R (R Z4969 u15 15) u106 106),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5720 u39 39) u43 43),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3446,(R (R Z6991 u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z580 68),(R Z4542 u39 39),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1698 65),(R (R Z5084 u86 86) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2713,Z6022,Z2713,Z2713⟩,⟨Z3694,(R (R Z7162 u64 64) u128 128),Z3694,Z3694⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z4747 u15 15) u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1948 u46 46),(R (R Z5261 u39 39) u48 48),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2865,(R Z6478 u46 46),Z2865,Z2865⟩,⟨Z3879,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4150 u86 86) u106 106),Z7757,(R u68 Z167 68)⟩,⟨Z1186,(R (R Z4884 u48 48) u78 78),Z1186,Z1186⟩,⟨Z2225,(R (R Z5542 u43 43) u106 106),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6805 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4374,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1473 u61 61),(R (R (R Z5003 u15 15) u39 39) u43 43),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2602,(R (R Z5771 u48 48) u106 106),Z2602,Z2602⟩,⟨Z3534,(R Z7064 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4579 u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1765,(R Z5133 u86 86),Z1765,Z1765⟩,⟨(R (R u53 Z2736 53) u61 61),Z6140,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3739,(R (R Z7282 u64 64) u128 128),Z3739,Z3739⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4768 u78 78) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,Z5298,Z1973,Z1973⟩,⟨(R Z2909 u128 128),(R (R Z6597 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨(R (R Z3978 u78 78) u86 86),Z7523,(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3985 u78 78) u90 90),Z7533,(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R (R Z4775 u43 43) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2009,(R Z5328 u90 90),Z2009,Z2009⟩,⟨(R u57 Z2918 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4162 u48 48) u86 86),Z7771,(R u68 Z172 68)⟩,⟨(R u96 Z1213 96),(R Z4890 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2238 u111 111),(R Z5548 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z6819,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4382 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R (R Z5010 u15 15) u39 39),Z1490,Z1490⟩,⟨Z2610,(R Z5779 u106 106),Z2610,Z2610⟩,⟨Z3545,(R Z7072 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z658,(R Z4599 u43 43),Z658,Z658⟩,⟨Z1799,(R (R (R Z5141 u39 39) u48 48) u86 86),Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3776,(R (R (R Z7306 u64 64) u80 80) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4023 u48 48) u78 78),(R (R Z7596 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R Z4796 u78 78) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2056 u48 48),(R (R (R Z5364 u39 39) u43 43) u90 90),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2941 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z238,(R Z4210 u39 39),Z238,Z238⟩,⟨Z1290,(R (R Z4915 u15 15) u86 86),Z1290,Z1290⟩,⟨Z2285,Z5581,Z2285,Z2285⟩,⟨Z3325,(R Z6852 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z462,Z4416,Z462,Z462⟩,⟨Z1520,(R (R Z5039 u15 15) u48 48),Z1520,Z1520⟩,⟨Z2666,(R Z5839 u48 48),Z2666,Z2666⟩,⟨Z3586,Z7099,Z3586,Z3586⟩⟩,⟨⟨(R Z757 u111 111),Z4681,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1834 4),(R (R Z5173 u48 48) u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),(R Z6302 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3823,(R Z7400 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4080 u15 15) u39 39),Z7662,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R Z4843 u78 78),Z1101,Z1101⟩,⟨Z2077,(R (R Z5388 u43 43) u90 90),Z2077,Z2077⟩,⟨(R u121 Z2973 121),Z6737,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z315,(R Z4260 u90 90),Z315,Z315⟩,⟨(R u27 Z1352 27),(R (R Z4940 u15 15) u90 90),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5690 u48 48),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3384,(R Z6941 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4517 u39 39) u43 43),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1643 96),(R (R Z5066 u48 48) u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2698,Z5966,Z2698,Z2698⟩,⟨Z3647,(R (R Z7136 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨Z879,(R (R (R Z4733 u15 15) u78 78) u86 86),Z879,Z879⟩,⟨(R u117 Z1900 117),(R Z5202 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z6386 u46 46),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩,⟨Z3861,(R Z7444 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4122 u86 86),(R (R Z7711 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1167,(R (R Z4863 u78 78) u106 106),Z1167,Z1167⟩,⟨Z2145,(R Z5523 u43 43),Z2145,Z2145⟩,⟨Z3092,(R Z6783 u80 80),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z346 4),(R Z4293 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1439 96),(R Z4975 u15 15),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5734 u39 39) u48 48),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R (R Z7015 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4556 u43 43) u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1729,(R (R Z5106 u43 43) u86 86),Z1729,Z1729⟩,⟨Z2718,Z6074,Z2718,Z2718⟩,⟨Z3713,(R Z7191 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4754 u78 78) u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1954,(R Z5273 u106 106),Z1954,Z1954⟩,⟨(R Z2881 u64 64),Z6497,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3884,Z7492,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3993 u78 78),(R Z7542 u46 46),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z4780 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2022,(R (R Z5333 u48 48) u90 90),Z2022,Z2022⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R Z6650 u64 64) u128 128),(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4169 u86 86),(R (R Z7802 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),(R Z4895 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,(R Z5555 u43 43),Z2242,Z2242⟩,⟨Z3203,Z6829,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z422 65),(R Z4396 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,(R (R Z5016 u15 15) u106 106),Z1498,Z1498⟩,⟨(R Z2634 u59 59),(R Z5784 u106 106),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3564,(R (R Z7078 u46 46) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z666,(R Z4609 u43 43),Z666,Z666⟩,⟨Z1808,(R (R Z5151 u86 86) u106 106),Z1808,Z1808⟩,⟨(R u117 Z2745 117),Z6206,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3783,(R Z7328 u46 46),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4032 u78 78),(R (R Z7617 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R Z4816 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2060,(R (R Z5370 u39 39) u90 90),Z2060,Z2060⟩,⟨(R u121 Z2945 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z250,(R Z4220 u43 43),Z250,Z250⟩,⟨Z1302,(R (R Z4921 u15 15) u90 90),Z1302,Z1302⟩,⟨(R Z2291 u106 106),(R (R Z5656 u39 39) u48 48),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3337,(R (R Z6862 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4474 u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u27 Z1564 27),(R Z5044 u15 15),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2671,(R Z5844 u48 48),Z2671,Z2671⟩,⟨Z3594,(R Z7114 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),Z4688,(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1848 68),(R Z5178 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),(R Z6318 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3829,(R Z7413 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4086 u15 15) u43 43),(R Z7674 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R Z4847 u78 78),Z1134,Z1134⟩,⟨Z2081,(R (R Z5400 u48 48) u90 90),Z2081,Z2081⟩,⟨(R u121 Z3027 121),Z6743,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z322,(R (R Z4270 u39 39) u90 90),Z322,Z322⟩,⟨(R (R u27 Z1365 27) u59 59),(R (R (R Z4945 u15 15) u48 48) u90 90),(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5702,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3390,(R (R Z6958 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4526 u39 39) u48 48),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5076 u86 86) u90 90),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2703,Z5989,Z2703,Z2703⟩,⟨Z3674,Z7143,Z3674,Z3674⟩⟩,⟨⟨Z888,(R (R Z4739 u15 15) u78 78),Z888,Z888⟩,⟨(R u117 Z1913 117),(R Z5228 u48 48),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2835 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3868,(R (R (R Z7452 u64 64) u80 80) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4133 u86 86),Z7736,(R u68 Z160 68)⟩,⟨Z1177,(R (R (R Z4869 u43 43) u48 48) u78 78),Z1177,Z1177⟩,⟨(R Z2159 u46 46),Z5528,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3099 u128 128),(R (R Z6789 u46 46) u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4298 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1450,(R (R Z4992 u15 15) u106 106),Z1450,Z1450⟩,⟨Z2576,(R Z5747 u39 39),Z2576,Z2576⟩,⟨Z3473,(R (R Z7036 u64 64) u128 128),Z3473,Z3473⟩⟩,⟨⟨(R u45 Z619 45),(R Z4567 u106 106),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z1744,(R Z5111 u86 86),Z1744,Z1744⟩,⟨(R u53 Z2725 53),Z6106,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3727,(R (R Z7226 u64 64) u128 128),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4759 u43 43) u78 78) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1964,(R Z5281 u43 43),Z1964,Z1964⟩,⟨Z2897,(R (R Z6532 u64 64) u128 128),Z2897,Z2897⟩,⟨(R Z3930 u39 39),Z7503,(R Z3930 u39 39),(R Z3930 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4001 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4787 u78 78) u90 90),Z1023,Z1023⟩,⟨(R Z2027 u111 111),(R Z5338 u90 90),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2933 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4177 u86 86),(R Z7823 u46 46),(R u65 Z206 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4901 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2266 u43 43),(R Z5567 u48 48),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R Z3207 u128 128),Z6839,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4404,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1506,(R (R (R Z5022 u15 15) u43 43) u48 48),Z1506,Z1506⟩,⟨Z2646,(R (R Z5800 u43 43) u48 48),Z2646,Z2646⟩,⟨Z3570,Z7084,Z3570,Z3570⟩⟩,⟨⟨Z743,(R Z4660 u48 48),Z743,Z743⟩,⟨Z1816,(R (R Z5155 u86 86) u106 106),Z1816,Z1816⟩,⟨(R u117 Z2750 117),Z6246,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3789,(R (R Z7361 u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4043 u78 78),Z7633,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1084,(R Z4821 u78 78),Z1084,Z1084⟩,⟨Z2065,(R (R Z5377 u90 90) u106 106),Z2065,Z2065⟩,⟨(R u57 Z2949 57),Z6721,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4230,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1312,(R (R Z4928 u15 15) u43 43),Z1312,Z1312⟩,⟨(R u47 (R u45 Z2306 45) 47),(R (R Z5665 u48 48) u106 106),(R u47 (R u45 Z2306 45) 47),(R u47 (R u45 Z2306 45) 47)⟩,⟨Z3353,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z523,Z4490,Z523,Z523⟩,⟨(R u96 Z1581 96),(R Z5051 u15 15),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2681,(R Z5850 u48 48),Z2681,Z2681⟩,⟨Z3620,Z7123,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),Z4702,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R Z5183 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2782 117),(R Z6342 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3837,(R Z7423 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4096 u15 15) u48 48),(R (R Z7687 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1153,(R (R Z4853 u39 39) u78 78),Z1153,Z1153⟩,⟨(R u57 Z2091 57),(R Z5405 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3072,(R Z6749 u80 80),Z3072,Z3072⟩⟩,⟨⟨Z329,(R (R Z4278 u43 43) u90 90),Z329,Z329⟩,⟨(R u27 Z1397 27),(R (R Z4949 u15 15) u90 90),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R Z5715 u39 39) u106 106),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨(R u4 Z564 4),(R Z4530 u39 39),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z5081 u48 48) u86 86) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2707,Z6002,Z2707,Z2707⟩,⟨Z3690,Z7150,Z3690,Z3690⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4744 u15 15) u48 48) u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1937,Z5232,Z1937,Z1937⟩,⟨(R u117 Z2848 117),Z6442,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3876,(R Z7459 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4142 u86 86),(R (R Z7747 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1181,(R (R Z4873 u43 43) u78 78),Z1181,Z1181⟩,⟨Z2219,(R Z5536 u39 39),Z2219,Z2219⟩,⟨(R Z3103 u128 128),Z6795,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4305 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1470 u61 61),(R Z4999 u15 15),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2585,(R (R Z5759 u43 43) u106 106),Z2585,Z2585⟩,⟨Z3527,(R (R Z7052 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4574 u106 106),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1762 u106 106),(R (R Z5129 u43 43) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2731 53),Z6126,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3735,(R (R Z7256 u64 64) u128 128),Z3735,Z3735⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4764 u78 78) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1970,(R Z5294 u48 48),Z1970,Z1970⟩,⟨(R Z2906 u128 128),(R (R Z6568 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨(R (R Z3974 u15 15) u78 78),Z7516,(R (R Z3974 u15 15) u78 78),(R (R Z3974 u15 15) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4010 u78 78) u106 106),Z7578,(R u65 Z25 65)⟩,⟨(R u53 Z1033 53),(R (R (R Z4792 u48 48) u78 78) u90 90),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2042,(R (R Z5356 u48 48) u90 90),Z2042,Z2042⟩,⟨(R u121 Z2937 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4189 u90 90),(R (R Z7842 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R (R Z4910 u15 15) u39 39) u86 86),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2274,Z5572,Z2274,Z2274⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z6847 u64 64) u128 128),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z450,Z4410,Z450,Z450⟩,⟨Z1510,(R (R Z5027 u15 15) u43 43),Z1510,Z1510⟩,⟨Z2660,(R Z5809 u43 43),Z2660,Z2660⟩,⟨Z3579,Z7089,Z3579,Z3579⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4666 u48 48),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u4 Z1827 4),(R (R Z5161 u43 43) u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z6270,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3803,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4054 u15 15),Z7652,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R (R Z4838 u39 39) u78 78),Z1093,Z1093⟩,⟨Z2071,(R (R Z5384 u43 43) u90 90),Z2071,Z2071⟩,⟨(R u57 Z2953 57),Z6732,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4245,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u27 Z1343 27),(R Z4933 u15 15),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2388,(R Z5677 u43 43),Z2388,Z2388⟩,⟨Z3373,Z6904,Z3373,Z3373⟩⟩,⟨⟨Z541,Z4505,Z541,Z541⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5059 u86 86),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2693,Z5954,Z2693,Z2693⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z851 65),Z4713,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),(R (R Z5197 u39 39) u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,Z6350,Z2806,Z2806⟩,⟨Z3854,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4106 u15 15),Z7697,(R u4 Z149 4)⟩,⟨Z1160,(R (R Z4857 u39 39) u78 78),Z1160,Z1160⟩,⟨(R u121 Z2123 121),(R Z5412 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3076 u59 59),Z6774,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4289 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1409,(R (R Z4970 u15 15) u43 43),Z1409,Z1409⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5721 u39 39) u43 43),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3451,Z6995,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z581 68),(R Z4543 u39 39),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1700 65),(R (R Z5086 u86 86) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2714,(R (R Z6025 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3696,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z947,(R (R Z4748 u15 15) u78 78),Z947,Z947⟩,⟨(R Z1949 u46 46),(R Z5262 u39 39),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2866,Z6486,Z2866,Z2866⟩,⟨Z3880,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4151 u86 86) u106 106),(R (R Z7758 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1195,(R (R Z4885 u48 48) u78 78),Z1195,Z1195⟩,⟨Z2230,(R (R Z5544 u48 48) u106 106),Z2230,Z2230⟩,⟨Z3158,Z6808,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z389 1),Z4376,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1474,(R (R (R Z5005 u15 15) u39 39) u48 48),Z1474,Z1474⟩,⟨Z2606,(R (R Z5772 u48 48) u106 106),Z2606,Z2606⟩,⟨Z3536,(R (R Z7067 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z653,(R Z4581 u106 106),Z653,Z653⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z5134 u86 86),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u117 Z2737 117),Z6146,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3741,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3741,Z3741⟩⟩,⟨⟨(R u4 Z989 4),(R Z4770 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1974,Z5300,Z1974,Z1974⟩,⟨(R Z2910 u128 128),(R (R Z6598 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨(R Z3981 u78 78),Z7525,(R Z3981 u78 78),(R Z3981 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31485 ok31485)
