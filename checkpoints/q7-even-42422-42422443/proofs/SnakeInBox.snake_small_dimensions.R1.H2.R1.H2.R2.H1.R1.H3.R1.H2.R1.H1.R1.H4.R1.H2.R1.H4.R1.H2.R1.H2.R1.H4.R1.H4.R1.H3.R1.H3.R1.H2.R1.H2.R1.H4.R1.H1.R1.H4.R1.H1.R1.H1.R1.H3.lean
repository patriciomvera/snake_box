import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s17949 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298086841542593069086) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 1153011674090078222) (lf 15637749925) (lf 15637749925)) (lf 1761367) (lf 3260685)) (node (node (lf 9597722763) (lf 8412643141396086767674) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974287270054) (lf 122060555944028) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1004422578034032798) (lf 3514795)) (node (node (lf 1243022085866012676) (lf 124809469083662) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 13758963909) (lf 8389501005) (lf 113258757996588)) (node (node (lf 34636696870927) (lf 140754334040102) (lf 34636696870927) (lf 34636696870927)) (lf 8707854109071898132676) (lf 7852564533) (lf 112159246712908))) (node (node (node (lf 1335431) (lf 927843783054671916) (lf 1335431) (lf 1335431)) (node (lf 3020201997) (lf 1153011674492731412) (lf 3020201997) (lf 3020201997)) (lf 9076798001593970114710) (lf 3277079)) (node (node (lf 1171471) (lf 8412679181188222074958) (lf 1171471) (lf 1171471)) (node (lf 1126002723126591642) (lf 1153042462026727462) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 107598678076773038304280612) (lf 3424633)) (node (node (lf 1253401) (lf 1022413882503069718) (lf 1253401) (lf 1253401)) (lf 8486430125394151096454) (lf 1958095) (lf 927837189810274350)) (node (node (lf 122606218043535) (lf 1022438074443595838) (lf 122606218043535) (lf 122606218043535)) (lf 122609573945487) (lf 2023639) (lf 981902375571374166))) (node (node (node (lf 1105927) (lf 139646433427500) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 140752387751958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 121510733373595) (lf 3522881)) (node (node (lf 1187857) (lf 9298185953719744233562) (lf 1187857) (lf 1187857)) (node (lf 8523341871) (lf 1153030368606601272) (lf 8523341871) (lf 8523341871)) (lf 9076843046387410583718) (lf 3473791)) (node (node (lf 14564139161) (lf 124805576917028) (lf 14564139161) (lf 14564139161)) (lf 14564270279) (lf 1153052362330144944) (lf 125351036878855)) (node (node (lf 1026913085091496068) (lf 124809469624400) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 6107619411) (lf 14020088513050675347548) (lf 1135026961791287386))) (node (node (node (lf 1646727) (lf 112158239719476) (lf 1646727) (lf 1646727)) (node (lf 3825639445) (lf 990888685782925360) (lf 3825639445) (lf 3825639445)) (lf 14832853197) (lf 3424599)) (node (node (lf 14027202705) (lf 1022421578413490188) (lf 14027202705) (lf 14027202705)) (node (lf 516145) (lf 1153042465382170712) (lf 516145) (lf 516145)) (lf 1941731) (lf 981871589245796382)) (node (node (lf 10805797013) (lf 1022424878559035428) (lf 10805797013) (lf 10805797013)) (lf 13893198019) (lf 2023651) (lf 981886982274367546)) (node (node (lf 2751782949) (lf 855771899526365196) (lf 2751782949) (lf 2751782949)) (lf 14832836805) (lf 17249059068) (lf 1135033558995271782)))) (node (node (node (node (lf 548871) (lf 1134993975838441502) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 7010591488410552565774) (lf 1400875) (lf 1400875)) (lf 122610110881991) (lf 3260687)) (node (node (lf 10403045515) (lf 981886981401952314) (lf 10403045515) (lf 10403045515)) (node (lf 1107989973884518550) (lf 1153012775078117412) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 6241853521) (lf 3506533)) (node (node (lf 1237015) (lf 1022401787740766228) (lf 1237015) (lf 1237015)) (lf 56630151028807) (lf 1941709) (lf 119855827861548)) (node (node (lf 105014166282395) (lf 1022435874480783408) (lf 105014166282395) (lf 105014166282395)) (lf 8707854107422429315212) (lf 2023543) (lf 963883578881130574))) (node (node (node (lf 1335443) (lf 981896874993221676) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 855771900197453846) (lf 34637904994319) (lf 34637904994319)) (lf 8120901657) (lf 3244315)) (node (node (lf 81605370651179753903570950) (lf 9298140911126400680014) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1024059) (lf 8117423173124600873008) (lf 1024059) (lf 1024059)) (lf 9003074085041039229092) (lf 3187075)) (node (node (lf 3825410069) (lf 1022431474689376278) (lf 3825410069) (lf 3825410069)) (lf 1646665) (lf 16040911023) (lf 95665565057031)) (node (node (lf 10805829785) (lf 1022438074846249028) (lf 10805829785) (lf 10805829785)) (lf 8191291231262545068174) (lf 13872496543863466033208) (lf 117656670634070))) (node (node (node (lf 581639) (lf 9298086850338686091310) (lf 581639) (lf 581639)) (node (lf 8781505959783715618958) (lf 122056529362970) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9224371956933029675162) (lf 3227973)) (node (node (lf 3288473613) (lf 9372081016405773746266) (lf 3288473613) (lf 3288473613)) (node (lf 69823216607263) (lf 1153042463234687032) (lf 69823216607263) (lf 69823216607263)) (lf 57731273498665) (lf 126452897726469)) (node (node (lf 10404368998033136959498) (lf 124806919094328) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 15638012101) (lf 1153051262549885104) (lf 8926462004)) (node (node (lf 1368103) (lf 140752723837016) (lf 1368103) (lf 1368103)) (lf 1728707) (lf 1139548161054703836) (lf 1035953267547095140))) (node (node (node (lf 1646725) (lf 113257751363636) (lf 1646725) (lf 1646725)) (node (lf 12416606359) (lf 122058140024888) (lf 12416606359) (lf 12416606359)) (lf 2072797) (lf 3227993)) (node (node (lf 3422724115) (lf 1022435872064864268) (lf 3422724115) (lf 3422724115)) (node (lf 1597507) (lf 1153049062720471132) (lf 1597507) (lf 1597507)) (lf 2056431) (lf 86870479274014)) (node (node (lf 14832328845) (lf 1022438072698765348) (lf 14832328845) (lf 14832328845)) (lf 14698504331) (lf 2056403) (lf 1135009369739460666)) (node (node (lf 3288670245) (lf 999900281741705228) (lf 3288670245) (lf 3288670245)) (lf 14564237461) (lf 3416479) (lf 139646433427463)))) (node (node (node (node (lf 286739) (lf 112155286732844) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 1153029266276384782) (lf 11745452171) (lf 11745452171)) (lf 118211661586583) (lf 3195157)) (node (node (lf 7453250302387237781643) (lf 8043744298613848326220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416516248) (lf 1153035864822644772) (lf 12416516248) (lf 12416516248)) (lf 827491) (lf 3457387)) (node (node (lf 84023517438318590189256710) (lf 1022424877485293588) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 56630687948871) (lf 8523735143) (lf 126452897726508)) (node (node (lf 122606352326807) (lf 1022424879901212728) (lf 122606352326807) (lf 122606352326807)) (lf 44535523106831) (lf 8523800679) (lf 1026933973664432206))) (node (node (node (lf 106501) (lf 1026933971449659436) (lf 106501) (lf 106501)) (node (lf 105015240155307) (lf 140748227002390) (lf 105015240155307) (lf 105015240155307)) (lf 119311374549144) (lf 3260709)) (node (node (lf 96217938911371) (lf 9298194954321929224270) (lf 96217938911371) (lf 96217938911371)) (node (lf 434221) (lf 1153035865627951152) (lf 434221) (lf 434221)) (lf 57731273252903) (lf 3416479)) (node (node (lf 10805780631) (lf 1044959918186889238) (lf 10805780631) (lf 10805780631)) (lf 7047028807) (lf 16040927441) (lf 1144009971924451374)) (node (node (lf 2617548835) (lf 1022431477910601798) (lf 2617548835) (lf 2617548835)) (lf 8781650092016033906830) (lf 1040507) (lf 1144031962157006934))) (node (node (node (lf 1630343) (lf 9298140893534214635566) (lf 1630343) (lf 1630343)) (node (lf 97318457376912) (lf 792723705108496420) (lf 97318457376912) (lf 97318457376912)) (lf 1810525) (lf 3342663)) (node (node (lf 10805715087) (lf 1022398488668962828) (lf 10805715087) (lf 10805715087)) (node (lf 105015911243935) (lf 1153042464039993412) (lf 105015911243935) (lf 105015911243935)) (lf 1049465172316979368) (lf 783713205641134110)) (node (node (lf 14698143899) (lf 124808529707088) (lf 14698143899) (lf 14698143899)) (lf 1663051) (lf 974899) (lf 138547525812276)) (node (node (lf 88859811084653856798556166) (lf 140752723869788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430134419) (lf 1720444884832141374) (lf 125353386246244))) (node (node (node (lf 1384601) (lf 1135026961187029044) (lf 1384601) (lf 1384601)) (node (lf 12416508055) (lf 972881983854805054) (lf 12416508055) (lf 12416508055)) (lf 140202699612367) (lf 3490139)) (node (node (lf 10134659219) (lf 140752723214348) (lf 10134659219) (lf 10134659219)) (lf 14161600707) (lf 1859755) (lf 1144001175831429150)) (node (node (lf 87971266199692) (lf 1022413883576811558) (lf 87971266199692) (lf 87971266199692)) (lf 51132727140365) (lf 1728691) (lf 981896877879017548)) (node (node (lf 7046832169) (lf 720660612304289806) (lf 7046832169) (lf 7046832169)) (lf 16443482261) (lf 3178761) (lf 86864908615710)))) (node (node (node (node (lf 1204357) (lf 8053489708) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 1153049057485979662) (lf 3020251173) (lf 3020251173)) (lf 8191327264458147414166) (lf 3326229)) (node (node (lf 9887797121270128132100) (lf 981896877006602316) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015911211163) (lf 1153022670817132582) (lf 105015911211163) (lf 105015911211163)) (lf 1859779) (lf 3506547)) (node (node (lf 118208171532435) (lf 124809469132820) (lf 118208171532435) (lf 118208171532435)) (lf 118211393151171) (lf 8523735087) (lf 138547525812268)) (node (node (lf 87421577519247) (lf 140752723574840) (lf 87421577519247) (lf 87421577519247)) (lf 122609573945547) (lf 17114783959) (lf 113258758340686))) (node (node (node (lf 1155205) (lf 1135026961187029036) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 1153030366324899862) (lf 105015240155279) (lf 105015240155279)) (lf 12765696388745191309338) (lf 3227943)) (node (node (lf 7600770206283894702214) (lf 9371927891819419615318) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564735) (lf 1153049059767681072) (lf 1564735) (lf 1564735)) (lf 128108608413863) (lf 3359103)) (node (node (lf 12416393365) (lf 1022424877887946778) (lf 12416393365) (lf 12416393365)) (lf 7047094345) (lf 17248886961) (lf 113258623778868)) (node (node (lf 55528894341157) (lf 140752723689542) (lf 55528894341157) (lf 55528894341157)) (lf 14027448525) (lf 2089211) (lf 1035947769988956250))) (node (node (node (lf 79791760605869320014184452) (lf 102262634922036) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466515) (lf 855775199403425830) (lf 1466515) (lf 1466515)) (lf 8389369933) (lf 3457359)) (node (node (lf 11879456909) (lf 1022407284762116108) (lf 11879456909) (lf 11879456909)) (node (lf 17114325151) (lf 140752388145222) (lf 17114325151) (lf 17114325151)) (lf 909387) (lf 918821194462494750)) (node (node (lf 14698111115) (lf 127558583844968) (lf 14698111115) (lf 14698111115)) (lf 13893214411) (lf 2007267) (lf 927843786745823290)) (node (node (lf 15503515811) (lf 140753059471464) (lf 15503515811) (lf 15503515811)) (lf 14564352149) (lf 9445881521099734106334) (lf 126452763656294))) (node (node (node (lf 1138699) (lf 139646433427508) (lf 1138699) (lf 1138699)) (node (lf 12819161239) (lf 140750777221190) (lf 12819161239) (lf 12819161239)) (lf 122609976598687) (lf 3408225)) (node (node (lf 7748434236364146507923) (lf 1022408384407977998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11953832472922519257092) (lf 1941613) (lf 102263641554988)) (node (node (lf 120957017686156) (lf 1022435873809694758) (lf 120957017686156) (lf 120957017686156)) (lf 100344827939107644646129676) (lf 8121131109) (lf 1035940071326973957)) (node (node (lf 12416524455) (lf 972865489972428814) (lf 12416524455) (lf 12416524455)) (lf 1098999269854691476) (lf 3326217) (lf 1134993975837884446))))) (node (node (node (node (node (lf 548869) (lf 8043744273325080887326) (lf 548869) (lf 548869)) (node (lf 12416589993) (lf 1153012773601722382) (lf 12416589993) (lf 12416589993)) (lf 48934106488855) (lf 3162383)) (node (node (lf 10403029131) (lf 9298086856935755857978) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974287270038) (lf 140752253616220) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1144036915530088606) (lf 3391845)) (node (node (lf 1243022086067363844) (lf 1044959917650018318) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 15369609413) (lf 8389500973) (lf 117656670355500)) (node (node (lf 34636696838159) (lf 1022418282294476848) (lf 34636696838159) (lf 34636696838159)) (lf 8117504253868195217548) (lf 16980549861) (lf 1135019265209892940))) (node (node (node (lf 1597575) (lf 1035930175722176556) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 1153018271562596372) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 3293463)) (node (node (lf 25840603750411) (lf 8486466157483194499150) (lf 25840603750411) (lf 25840603750411)) (node (lf 9224227823600260169882) (lf 1153049059096592422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 107598678076771388835266596) (lf 3449251)) (node (node (lf 1677910037) (lf 1022418280549646358) (lf 1677910037) (lf 1677910037)) (lf 8486466154191170060422) (lf 1958063) (lf 963865986829303854)) (node (node (lf 122608365592727) (lf 1022425980218163268) (lf 122608365592727) (lf 122608365592727)) (lf 122609439695047) (lf 66527500640313) (lf 1026938371710943318))) (node (node (node (lf 122887) (lf 95665565106222) (lf 122887) (lf 122887)) (node (lf 8781505959783715651750) (lf 1153049058022850582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122610245066907) (lf 3547567)) (node (node (lf 1140973581) (lf 9298194960918998990938) (lf 1140973581) (lf 1140973581)) (node (lf 8523341855) (lf 999913478834225208) (lf 8523341855) (lf 8523341855)) (lf 9076870067985174806694) (lf 3506559)) (node (node (lf 1269787) (lf 124805711134758) (lf 1269787) (lf 1269787)) (lf 15638012103) (lf 1071986469257216176) (lf 126450682724357)) (node (node (lf 1026913085091496068) (lf 1044959922079203408) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 6107586579) (lf 9445872513900345131228) (lf 1135026961925505114))) (node (node (node (lf 1187973) (lf 1135019264605519924) (lf 1187973) (lf 1187973)) (node (lf 31339638464533) (lf 140749300826160) (lf 31339638464533) (lf 31339638464533)) (lf 16980353243) (lf 3473751)) (node (node (lf 1204243) (lf 1022424876948422668) (lf 1204243) (lf 1204243)) (node (lf 4228325425) (lf 140752388292696) (lf 4228325425) (lf 4228325425)) (lf 1941707) (lf 1035914784640122910)) (node (node (lf 10805797005) (lf 1022425978070679588) (lf 10805797005) (lf 10805797005)) (lf 14698537163) (lf 2023635) (lf 981886982408585274)) (node (node (lf 3288670247) (lf 140748226920460) (lf 3288670247) (lf 3288670247)) (lf 16443482329) (lf 3162371) (lf 1144040758250029158)))) (node (node (node (node (lf 155659) (lf 95661001654316) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 999900281875922958) (lf 3959808043) (lf 3959808043)) (lf 122610110881943) (lf 3293455)) (node (node (lf 11476787339) (lf 9298140900131284402234) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 6789194542823244169252) (lf 1515577) (lf 1515577)) (lf 193520221225040) (lf 3424615)) (node (node (lf 47830836387863) (lf 124805308383252) (lf 47830836387863) (lf 47830836387863)) (lf 56630687899719) (lf 16980484325) (lf 125353251864620)) (node (node (lf 122606352326811) (lf 1022438073504071728) (lf 122606352326811) (lf 122606352326811)) (lf 8707854109071898083468) (lf 8523817079) (lf 963883579015348302))) (node (node (node (lf 1597587) (lf 1135019264605519916) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 972865490509299734) (lf 25841409253391) (lf 25841409253391)) (lf 12691900403601495359512) (lf 3277083)) (node (node (lf 81605370723237347941498886) (lf 8486529207877977800782) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959857197) (lf 1153025970023153712) (lf 3959857197) (lf 3959857197)) (lf 9003056068993060733092) (lf 3219847)) (node (node (lf 5972893717) (lf 1022435872735952918) (lf 5972893717) (lf 5972893717)) (lf 4899528773) (lf 17114718415) (lf 95666572296238)) (node (node (lf 10805829777) (lf 124809469526084) (lf 10805829777) (lf 10805829777)) (lf 8781587041621250719886) (lf 13872496543862660726840) (lf 117656804851798))) (node (node (node (lf 1171591) (lf 8043744282121173909550) (lf 1171591) (lf 1171591)) (node (lf 8781505959233624260750) (lf 140748227035162) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9224371956933029609626) (lf 3342661)) (node (node (lf 5435957261) (lf 1135033558257041510) (lf 5435957261) (lf 5435957261)) (node (lf 12819325103) (lf 140752388030520) (lf 12819325103) (lf 12819325103)) (lf 66527500754985) (lf 139647037456389)) (node (node (lf 10671579283) (lf 124807321747518) (lf 10671579283) (lf 10671579283)) (lf 14564335817) (lf 974965) (lf 8053489671)) (node (node (lf 56628003282983) (lf 140754334449752) (lf 56628003282983) (lf 56628003282983)) (lf 1728659) (lf 2089087) (lf 1035953267681312868))) (node (node (node (lf 1253521) (lf 1135020364117164084) (lf 1253521) (lf 1253521)) (node (lf 12819308711) (lf 140749837697080) (lf 12819308711) (lf 12819308711)) (lf 16980353229) (lf 3359067)) (node (node (lf 5570207763) (lf 1022438071088152588) (lf 5570207763) (lf 5570207763)) (lf 4765294659) (lf 1958091) (lf 1134993976442454046)) (node (node (lf 10805747853) (lf 124809469263908) (lf 10805747853) (lf 10805747853)) (lf 1679437) (lf 2056371) (lf 1144016568994218042)) (node (node (lf 3825541157) (lf 1153002877996924942) (lf 3825541157) (lf 3825541157)) (lf 16443449493) (lf 3514795) (lf 139647037456504)))) (node (node (node (node (lf 548883) (lf 113254932578348) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 1153030365788028942) (lf 12550758563) (lf 12550758563)) (lf 122609976533143) (lf 3227925)) (node (node (lf 1155085) (lf 963882478497087564) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 1153042461892509732) (lf 1531963) (lf 1531963)) (lf 843875) (lf 3285391)) (node (node (lf 10256777027746147745798) (lf 1022425976996937748) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 98530627489893313900199942) (lf 7449927759) (lf 8926461996)) (node (node (lf 105014166282383) (lf 1022425979412856888) (lf 105014166282383) (lf 105014166282383)) (lf 43435743043599) (lf 8523800663) (lf 1035941172919189582))) (node (node (node (lf 172037) (lf 1035941170838618156) (lf 172037) (lf 172037)) (node (lf 97318524510351) (lf 1153012774138593302) (lf 97318524510351) (lf 97318524510351)) (lf 1794139) (lf 3309861)) (node (node (lf 113811198697611) (lf 1135020364117508174) (lf 113811198697611) (lf 113811198697611)) (node (lf 1024053) (lf 1153040263674527792) (lf 1024053) (lf 1024053)) (lf 65427854647335) (lf 3441021)) (node (node (lf 12416393367) (lf 140754333909014) (lf 12416393367) (lf 12416393367)) (lf 5436416069) (lf 17248919761) (lf 102263641554996)) (node (node (lf 11208532131) (lf 1022435875957178438) (lf 11208532131) (lf 11208532131)) (lf 1712209) (lf 1007707) (lf 1026940570734198874))) (node (node (node (lf 204817) (lf 1135002771931463726) (lf 204817) (lf 204817)) (node (lf 3959857203) (lf 855774099891798052) (lf 3959857203) (lf 3959857203)) (lf 6241869901) (lf 3457357)) (node (node (lf 11879456911) (lf 1022399588180606988) (lf 11879456911) (lf 11879456911)) (node (lf 140200551866543) (lf 1153035867104346182) (lf 140200551866543) (lf 140200551866543)) (lf 909421) (lf 86870478716958)) (node (node (lf 12550627475) (lf 124809066578008) (lf 12550627475) (lf 12550627475)) (lf 5302231115) (lf 679987) (lf 139646903238708)) (node (node (lf 10847144904496058220550) (lf 140754334482524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 14698569923) (lf 1720444884832075838) (lf 1135032459349426276))) (node (node (node (lf 1646745) (lf 125352379449396) (lf 1646745) (lf 1646745)) (node (lf 16577405079) (lf 990896382364319806) (lf 16577405079) (lf 16577405079)) (lf 122610245034143) (lf 3539291)) (node (node (lf 10403094675) (lf 1022398488803180558) (lf 10403094675) (lf 10403094675)) (lf 8338874188302428700867) (lf 2056363) (lf 95666571690028)) (node (node (lf 990879889287708812) (lf 1022418281623388198) (lf 990879889287708812) (lf 990879889287708812)) (lf 51132458639373) (lf 9224480056518695862450) (lf 981896878013235276)) (node (node (lf 7046897705) (lf 747685508603494414) (lf 7046897705) (lf 7046897705)) (lf 16443285653) (lf 3211529) (lf 837756396002181150)))) (node (node (node (node (lf 1597573) (lf 138546787024940) (lf 1597573) (lf 1597573)) (node (lf 3288703013) (lf 792721505279934484) (lf 3288703013) (lf 3288703013)) (lf 9076798002144061571222) (lf 3162391)) (node (node (lf 9887797121270329483268) (lf 1135019264605880396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1126004372998078634) (lf 1153030367398641702) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1859747) (lf 3252619)) (node (node (lf 14429642899) (lf 124805308399638) (lf 14429642899) (lf 14429642899)) (lf 127007486173379) (lf 7449731119) (lf 139646903238700)) (node (node (lf 122606218076311) (lf 1022424880303865918) (lf 122606218076311) (lf 122606218076311)) (lf 114912858300559) (lf 2089207) (lf 1135020364721520718))) (node (node (node (lf 1220741) (lf 1144034160575987756) (lf 1220741) (lf 1220741)) (node (lf 131404458762415) (lf 1153035863883120662) (lf 131404458762415) (lf 131404458762415)) (lf 104576584816600607743361050) (lf 3309863)) (node (node (lf 7600842263877932630150) (lf 9298194958719975735382) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4228341791) (lf 8117423177522647384120) (lf 4228341791) (lf 4228341791)) (lf 135805189808295) (lf 3383707)) (node (node (lf 14563877013) (lf 1022425977399590938) (lf 14563877013) (lf 14563877013)) (lf 7047159881) (lf 15638077617) (lf 113258757996596)) (node (node (lf 88253503491431971867082756) (lf 140754334302278) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14027432081) (lf 2056411) (lf 1035947770123173978))) (node (node (node (lf 1187975) (lf 1135009369000722484) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 122056932065318) (lf 12550824099) (lf 12550824099)) (lf 14832853197) (lf 3178833)) (node (node (lf 14026940557) (lf 1022408384273760268) (lf 14026940557) (lf 14026940557)) (node (lf 140200551768223) (lf 1153049061244076102) (lf 140200551768223) (lf 140200551768223)) (lf 909355) (lf 927828393583034398)) (node (node (lf 14698373275) (lf 17181728928) (lf 14698373275) (lf 14698373275)) (lf 13758980291) (lf 2007251) (lf 927843786880041018)) (node (node (lf 15503581351) (lf 140754334580840) (lf 15503581351) (lf 15503581351)) (lf 14832787653) (lf 9445881521099734106302) (lf 126452897874022))) (node (node (node (lf 1006739467) (lf 1144052852273938484) (lf 1006739467) (lf 1006739467)) (node (lf 16577454231) (lf 122059750637648) (lf 16577454231) (lf 16577454231)) (lf 140202699579551) (lf 3440993)) (node (node (lf 1220629) (lf 1022424877082640398) (lf 1220629) (lf 1220629)) (lf 11953940559313576148996) (lf 8389501029) (lf 112159112134700)) (node (node (lf 1302559) (lf 124809469280294) (lf 1302559) (lf 1302559)) (lf 121510062301381) (lf 8121131061) (lf 1035940073407561804)) (node (node (lf 15637749927) (lf 990879888481943566) (lf 15637749927) (lf 15637749927)) (lf 1098997070428668052) (lf 3178765) (lf 9297996769550045495326))))) (node (node (node (node (node (lf 90119) (lf 9298122870339612098590) (lf 90119) (lf 90119)) (node (lf 15637815465) (lf 7010555459613533536270) (lf 15637815465) (lf 15637815465)) (lf 12618104419557713788998) (lf 3211535)) (node (node (lf 11476770955) (lf 8043744288718243676218) (lf 11476770955) (lf 11476770955)) (node (lf 1107986675349635222) (lf 17181687968) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1144036915530023070) (lf 3424613)) (node (node (lf 10268876947) (lf 140752723230734) (lf 10268876947) (lf 10268876947)) (lf 8412634141899923931268) (lf 1941733) (lf 117656804573228)) (node (node (lf 88521357615255) (lf 1022424879364341808) (lf 88521357615255) (lf 88521357615255)) (lf 8707800064226900869260) (lf 2072821) (lf 1135019265344110668))) (node (node (node (lf 1204363) (lf 1135009369000722476) (lf 1204363) (lf 1204363)) (node (lf 34637904994343) (lf 720660612841160726) (lf 34637904994343) (lf 34637904994343)) (lf 8120901719) (lf 3162395)) (node (node (lf 43433863667727) (lf 963883578008715342) (lf 43433863667727) (lf 43433863667727)) (node (lf 483381) (lf 7010591507102250238000) (lf 483381) (lf 483381)) (lf 128108474179749) (lf 3473785)) (node (node (lf 3825410071) (lf 1022424877619511318) (lf 3825410071) (lf 3825410071)) (lf 8486466157489772093574) (lf 17114718439) (lf 981880385338818606)) (node (node (lf 7010483411371519295630) (lf 1022431477776384068) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 122609439662223) (lf 13872496543863466164312) (lf 1026938371845161046))) (node (node (node (lf 188423) (lf 1135002771930906670) (lf 188423) (lf 188423)) (node (lf 8781442908838841073806) (lf 792721505682587674) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122610245001371) (lf 3178821)) (node (node (lf 3288473615) (lf 1135026961187274842) (lf 3288473615) (lf 3288473615)) (node (lf 69823216705583) (lf 1153035866164822072) (lf 69823216705583) (lf 69823216705583)) (lf 1908841) (lf 3539327)) (node (node (lf 50031738740763) (lf 124806382223408) (lf 50031738740763) (lf 50031738740763)) (lf 14027399365) (lf 1153052362329948336) (lf 126452763508788)) (node (node (lf 125355399856260) (lf 124809469689944) (lf 125355399856260) (lf 125355399856260)) (lf 1761491) (lf 1153060609606975708) (lf 1144034161180262490))) (node (node (node (lf 1253509) (lf 1026933971449659444) (lf 1253509) (lf 1253509)) (node (lf 3557072917) (lf 855785095008075832) (lf 3557072917) (lf 3557072917)) (lf 16980353229) (lf 3490135)) (node (node (lf 1543675923) (lf 1022425976460066828) (lf 1543675923) (lf 1543675923)) (node (lf 466993) (lf 1153049062452035672) (lf 466993) (lf 466993)) (lf 1941675) (lf 1035914784774340638)) (node (node (lf 14832378011) (lf 1022431475628900388) (lf 14832378011) (lf 14832378011)) (lf 13893197963) (lf 2023603) (lf 1035930177937129530)) (node (node (lf 3825541159) (lf 1153011673955860492) (lf 3825541159) (lf 3825541159)) (lf 14832836757) (lf 3195139) (lf 138547391594616)))) (node (node (node (node (lf 286731) (lf 1135002771930857516) (lf 286731) (lf 286731)) (node (lf 11745452195) (lf 1153022669206519822) (lf 11745452195) (lf 11745452195)) (lf 119311441649815) (lf 3326223)) (node (node (lf 13624270987) (lf 9298185936127558189114) (lf 13624270987) (lf 13624270987)) (node (lf 8120639541) (lf 1153018272636338212) (lf 8120639541) (lf 8120639541)) (lf 23623073880) (lf 3457383)) (node (node (lf 47830836371475) (lf 1022407285298987028) (lf 47830836371475) (lf 47830836371475)) (lf 56630151012419) (lf 15906676941) (lf 126450682658821)) (node (node (lf 88521357582479) (lf 124809469362224) (lf 88521357582479) (lf 88521357582479)) (lf 1695823) (lf 8121147495) (lf 981897977390645326))) (node (node (node (lf 1597603) (lf 1144026463994478636) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 990879889018814486) (lf 34637770711055) (lf 34637770711055)) (lf 14564384969) (lf 3178789)) (node (node (lf 81605370723245044590043142) (lf 1026933972792016974) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8389091381) (lf 1153029268558086192) (lf 8389091381) (lf 8389091381)) (lf 9003074083391570215076) (lf 3375485)) (node (node (lf 5973155865) (lf 1022438071759241238) (lf 5973155865) (lf 5973155865)) (lf 5436416071) (lf 17114718383) (lf 1135002772535476270)) (node (node (lf 88521290481808) (lf 1044959921273897028) (lf 88521290481808) (lf 88521290481808)) (lf 8781650092566125297806) (lf 13872496542763149099064) (lf 1135024762768031830))) (node (node (node (lf 1237127) (lf 9298122879135705120814) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 1153018271965249562) (lf 1450033) (lf 1450033)) (lf 9224362949183415074970) (lf 3211591)) (node (node (lf 5436219409) (lf 1144052852273938552) (lf 5436219409) (lf 5436219409)) (node (lf 12819325087) (lf 999920076306743358) (lf 12819325087) (lf 12819325087)) (lf 15638257893) (lf 86870344433694)) (node (node (lf 10671579275) (lf 124807724400708) (lf 10671579275) (lf 10671579275)) (lf 15638077641) (lf 958547) (lf 9060679732)) (node (node (lf 56628003266595) (lf 124809469722716) (lf 56628003266595) (lf 56628003266595)) (lf 14698602707) (lf 1720444884832141422) (lf 125353252028516))) (node (node (node (lf 1384593) (lf 117655797940276) (lf 1384593) (lf 1384593)) (node (lf 12819308695) (lf 891817190561988670) (lf 12819308695) (lf 12819308695)) (lf 122610245099727) (lf 3391835)) (node (node (lf 1812127763) (lf 124809469067276) (lf 1812127763) (lf 1812127763)) (lf 13356277955) (lf 1958059) (lf 1134993976576671774)) (node (node (lf 14832378005) (lf 1044959919126413348) (lf 14832378005) (lf 14832378005)) (lf 51132727140421) (lf 1859795) (lf 927853682350473292)) (node (node (lf 7046766629) (lf 720658413281001486) (lf 7046766629) (lf 7046766629)) (lf 16443482309) (lf 3547567) (lf 1144052852743716988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807651372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 1153040261392826382) (lf 12550758539) (lf 12550758539)) (lf 135804653068439) (lf 3277077)) (node (node (lf 9887652990688889487364) (lf 9298122895628379537484) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228341787) (lf 1153049058962374692) (lf 4228341787) (lf 4228341787)) (lf 1876195) (lf 3482023)) (node (node (lf 14429659287) (lf 1022431474555158548) (lf 14429659287) (lf 14429659287)) (lf 98531217785703672605851654) (lf 7449927727) (lf 9060679724)) (node (node (lf 122606352326799) (lf 1022431476971077688) (lf 122606352326799) (lf 122606352326799)) (lf 12322920481182758551622) (lf 7986798679) (lf 1035941173053407310))) (node (node (node (lf 303109) (lf 1135020364117164076) (lf 303109) (lf 303109)) (node (lf 105015240155303) (lf 1153018271696814102) (lf 105015240155303) (lf 105015240155303)) (lf 12765696388745191374922) (lf 3162407)) (node (node (lf 113811198828687) (lf 981902374564741206) (lf 113811198828687) (lf 113811198828687)) (node (lf 1024045) (lf 1153042462697816112) (lf 1024045) (lf 1024045)) (lf 108203214782563847118798918) (lf 3473789)) (node (node (lf 14563877015) (lf 124805308432410) (lf 14563877015) (lf 14563877015)) (lf 7047028805) (lf 17248919729) (lf 112159112134708)) (node (node (lf 11476983971) (lf 124809469542470) (lf 11476983971) (lf 11476983971)) (lf 5436465229) (lf 1007675) (lf 1026940570868416602))) (node (node (node (lf 335889) (lf 927843783054671924) (lf 335889) (lf 335889)) (node (lf 1532083) (lf 122056797847588) (lf 1532083) (lf 1532083)) (lf 8389369947) (lf 3490125)) (node (node (lf 14026940559) (lf 1022401787203895308) (lf 14026940559) (lf 14026940559)) (node (lf 12819226783) (lf 1153040265150922822) (lf 12819226783) (lf 12819226783)) (lf 893003) (lf 837756401169678366)) (node (node (lf 14698111123) (lf 124809335013468) (lf 14698111123) (lf 14698111123)) (lf 6107537483) (lf 111830139851395718072385586) (lf 139647037456436)) (node (node (lf 10847144907794660253702) (lf 127558584352872) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 14698569875) (lf 14093884496544902529086) (lf 1135032459483644004))) (node (node (node (lf 1646761) (lf 126451891093556) (lf 1646761) (lf 1646761)) (node (lf 12819259543) (lf 140750240350270) (lf 12819259543) (lf 12819259543)) (lf 140202699612319) (lf 3318163)) (node (node (lf 10403111059) (lf 1022399588314824718) (lf 10403111059) (lf 10403111059)) (lf 1613893) (lf 1663147) (lf 8925904940)) (node (node (lf 120957017735308) (lf 1022424878693253158) (lf 120957017735308) (lf 120957017735308)) (lf 100344827939109294114947140) (lf 2007157) (lf 1026932874152804428)) (node (node (lf 11342766245) (lf 792721504877281294) (lf 11342766245) (lf 11342766245)) (lf 1098999269854691524) (lf 3227913) (lf 1134993975837818910)))) (node (node (node (node (lf 1138823) (lf 139646432870444) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 855771900063236116) (lf 26941055082509) (lf 26941055082509)) (lf 9076770979996205891734) (lf 3211543)) (node (node (lf 13758472331) (lf 1144026463994839116) (lf 13758472331) (lf 13758472331)) (node (lf 1126004372998078618) (lf 1153035864956862502) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1876069) (lf 3375481)) (node (node (lf 14429708439) (lf 1022407285433204758) (lf 14429708439) (lf 14429708439)) (lf 127008023109831) (lf 1958119) (lf 139647037456428)) (node (node (lf 122606218076303) (lf 1022431477373730878) (lf 122606218076303) (lf 122606218076303)) (lf 122609573945543) (lf 16577781975) (lf 1135020364855738446))) (node (node (node (lf 1351813) (lf 1135032458745249836) (lf 1351813) (lf 1351813)) (node (lf 131403519221903) (lf 1153040261929697302) (lf 131403519221903) (lf 131403519221903)) (lf 122610379350227) (lf 3522875)) (node (node (lf 7600842271574581174406) (lf 1135024762164019286) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8523341883) (lf 999906881764360248) (lf 8523341883) (lf 8523341883)) (lf 9076870068535266394310) (lf 3408255)) (node (node (lf 12416458905) (lf 1022435873004388378) (lf 12416458905) (lf 12416458905)) (lf 13490512069) (lf 17248690353) (lf 117656804573236)) (node (node (lf 88255274414891845003001860) (lf 1022435876628267088) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 941365585509941392) (lf 2056379) (lf 119855693889626))) (node (node (node (lf 1253511) (lf 963882476215304244) (lf 1253511) (lf 1253511)) (node (lf 12550824083) (lf 828759099197292592) (lf 12550824083) (lf 12550824083)) (lf 16980353243) (lf 3211601)) (node (node (lf 11879587985) (lf 1022413881831981068) (lf 11879587985) (lf 11879587985)) (node (lf 1144019321196232862) (lf 999920077514702928) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 109412288176133264657432618) (lf 927828393717252126)) (node (node (lf 102815008776339) (lf 1022408385884373028) (lf 102815008776339) (lf 102815008776339)) (lf 14698520779) (lf 2007219) (lf 963872583764852794)) (node (node (lf 8486285992611741450374) (lf 1152999579327774732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832787605) (lf 9408965512754617893054) (lf 1135033558256893957))) (node (node (node (lf 1812045835) (lf 9298077849736501100602) (lf 1812045835) (lf 1812045835)) (node (lf 16577257623) (lf 140751448309840) (lf 16577257623) (lf 16577257623)) (lf 140202699514015) (lf 3473761)) (node (node (lf 1243006692703223812) (lf 1022425976594284558) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 13758931139) (lf 7315693645) (lf 112159246352428)) (node (node (lf 17044242358287) (lf 1044959919260631078) (lf 17044242358287) (lf 17044242358287)) (lf 114912724033677) (lf 8389566565) (lf 1035940073541779532)) (node (node (lf 11879653541) (lf 122056529264654) (lf 11879653541) (lf 11879653541)) (lf 1098999269451923604) (lf 3195149) (lf 8043699237328807100446))))) (node (node (node (node (node (lf 155655) (lf 9298140884738121613342) (lf 155655) (lf 155655)) (node (lf 15637881001) (lf 1153018271159943182) (lf 15637881001) (lf 15637881001)) (lf 12618104419557713788950) (lf 3244303)) (node (node (lf 13624254603) (lf 9298122885732774887482) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974287171734) (lf 140753058922600) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1144036915261587614) (lf 3457381)) (node (node (lf 1220755) (lf 140754333843470) (lf 1220755) (lf 1220755)) (lf 1630279) (lf 2072813) (lf 119855693643820)) (node (node (lf 88521357615247) (lf 1022431476434206768) (lf 88521357615247) (lf 88521357615247)) (lf 8707854109071898132620) (lf 2007269) (lf 1144026464598868044))) (node (node (node (lf 1597579) (lf 963882476215304236) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 792721505414152214) (lf 26941189316623) (lf 26941189316623)) (lf 8120901705) (lf 3195163)) (node (node (lf 81604190059559036492267526) (lf 9298122896727891165262) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 483373) (lf 1153022671488221232) (lf 483373) (lf 483373)) (lf 9003074085041039229124) (lf 3506553)) (node (node (lf 5972893719) (lf 1022425977131155478) (lf 5972893719) (lf 5972893719)) (lf 8486466157489704943750) (lf 16040911055) (lf 1035923580867362862)) (node (node (lf 8191210140627843072142) (lf 1022435875822960708) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8781650092566125297862) (lf 13872496543863466164280) (lf 1035945571099918422))) (node (node (node (lf 319495) (lf 8486430111093989425198) (lf 319495) (lf 319495)) (node (lf 8781505959783715651726) (lf 855771900465889306) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9224371956933029675210) (lf 3195205)) (node (node (lf 5435957263) (lf 1144034160576233562) (lf 5435957263) (lf 5435957263)) (node (lf 69823216705567) (lf 999920075904090168) (lf 69823216705567) (lf 69823216705567)) (lf 66527500755045) (lf 113258757996549)) (node (node (lf 10404224882845061103626) (lf 138000521756720) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 14564270277) (lf 1153052362061512880) (lf 126452897726516)) (node (node (lf 125355601207428) (lf 1044959922616074328) (lf 125355601207428) (lf 125355601207428)) (lf 1794259) (lf 1153060609606910172) (lf 1035953265466703877))) (node (node (node (lf 1384581) (lf 1035941170838618164) (lf 1384581) (lf 1384581)) (node (lf 12819308723) (lf 990893083829436472) (lf 12819308723) (lf 12819308723)) (lf 1810637) (lf 3211609)) (node (node (lf 1812111379) (lf 1022431474018287628) (lf 1812111379) (lf 1812111379)) (node (lf 175926021652528) (lf 140752388325468) (lf 175926021652528) (lf 175926021652528)) (lf 1958115) (lf 86870345056286)) (node (node (lf 14832328853) (lf 1022435873675477028) (lf 14832328853) (lf 14832328853)) (lf 14698504387) (lf 2056419) (lf 102263642062906)) (node (node (lf 7046766631) (lf 1153018271025725452) (lf 7046766631) (lf 7046766631)) (lf 16443449541) (lf 3260675) (lf 138547525812344)))) (node (node (node (node (lf 548875) (lf 102258474123308) (lf 548875) (lf 548875)) (node (lf 12550791339) (lf 1153025967741452302) (lf 12550791339) (lf 12550791339)) (lf 122609976631447) (lf 3178773)) (node (node (lf 11476885643) (lf 1135009369001230394) (lf 11476885643) (lf 11476885643)) (node (lf 8120639529) (lf 1153030367264423972) (lf 8120639529) (lf 8120639529)) (lf 23623073872) (lf 3391851)) (node (node (lf 10256524826167014998022) (lf 1022418280415428628) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 56630687883331) (lf 16980484301) (lf 126452763508780)) (node (node (lf 105014166282391) (lf 140754334122032) (lf 105014166282391) (lf 105014166282391)) (lf 44535523139599) (lf 8121147479) (lf 981897977524863054))) (node (node (node (lf 7158066364012550996100) (lf 981897974504865836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 122056529330198) (lf 97318524510375) (lf 97318524510375)) (lf 14564384921) (lf 3195173)) (node (node (lf 81605370723245044522893318) (lf 9298185947122674466894) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8389091373) (lf 1153030368069730352) (lf 8389091373) (lf 8389091373)) (lf 1892455) (lf 3391869)) (node (node (lf 10268893333) (lf 124809469149206) (lf 10268893333) (lf 10268893333)) (lf 5973286983) (lf 16040714415) (lf 1135002772669693998)) (node (node (lf 1335331) (lf 140752723673156) (lf 1335331) (lf 1335331)) (lf 8781650092566125265038) (lf 1024123) (lf 1135024762902249558))) (node (node (node (lf 1368199) (lf 981880384332185646) (lf 1368199) (lf 1368199)) (node (lf 3288719405) (lf 1153022670011826202) (lf 3288719405) (lf 3288719405)) (lf 9224371956382669815962) (lf 3260743)) (node (node (lf 9731956877) (lf 15235022971) (lf 9731956877) (lf 9731956877)) (node (lf 17114325179) (lf 1153035866970128452) (lf 17114325179) (lf 17114325179)) (lf 15638257833) (lf 86870478651422)) (node (node (lf 12550660251) (lf 124807858618438) (lf 12550660251) (lf 12550660251)) (lf 15638143177) (lf 974931) (lf 138547391594548)) (node (node (lf 10846892702916925472774) (lf 1044959922884509788) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14430134467) (lf 14093884496544902529086) (lf 125352379449351))) (node (node (node (lf 1646737) (lf 119854821228596) (lf 1646737) (lf 1646737)) (node (lf 16577454265) (lf 936853186835775550) (lf 16577454265) (lf 16577454265)) (lf 140202699612375) (lf 3440987)) (node (node (lf 3422740499) (lf 1044959917515800588) (lf 3422740499) (lf 3422740499)) (lf 13624729795) (lf 1859787) (lf 1144001175697211422)) (node (node (lf 14832377997) (lf 140752723410980) (lf 14832377997) (lf 14832377997)) (lf 44535388872717) (lf 1859763) (lf 963882479369502796)) (node (node (lf 3825606697) (lf 1153003977508569102) (lf 3825606697) (lf 3825606697)) (lf 14832672917) (lf 3383707) (lf 1144052852877934716)))) (node (node (node (node (lf 1138821) (lf 125351036878892) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 1153042460416114702) (lf 837765199679471754) (lf 837765199679471754)) (lf 135804116066455) (lf 3293461)) (node (node (lf 9887797105876965343236) (lf 9371909871923351961676) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 94905178124557991190806554) (lf 1153018272770555942) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1892579) (lf 3424627)) (node (node (lf 10671546515) (lf 1022438071625023508) (lf 10671546515) (lf 10671546515)) (lf 98531217821732469624815622) (lf 8523735119) (lf 138547391594540)) (node (node (lf 122608365609119) (lf 1022438074040942648) (lf 122608365609119) (lf 122608365609119)) (lf 12322920481182758551566) (lf 17114783975) (lf 113258624122958))) (node (node (node (lf 565253) (lf 1144031961552699436) (lf 565253) (lf 565253)) (node (lf 97318524477583) (lf 1153022669743390742) (lf 97318524477583) (lf 97318524477583)) (lf 12765696388745191374874) (lf 3211559)) (node (node (lf 6420178585566483398790) (lf 9298140915524447191126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8389042221) (lf 140752387964976) (lf 8389042221) (lf 8389042221)) (lf 108203214782563847118798886) (lf 3506557)) (node (node (lf 10805780629) (lf 1022407285701640218) (lf 10805780629) (lf 10805780629)) (lf 5973352521) (lf 17248886993) (lf 112159246352436)) (node (node (lf 8338730055520019054755) (lf 1044959921408114758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12396576851988690042896) (lf 2072827) (lf 1035947767908483077))) (node (node (node (lf 335897) (lf 1035930175722176564) (lf 335897) (lf 335897)) (node (lf 1466531) (lf 792724804620124198) (lf 1466531) (lf 1466531)) (lf 68725718605901) (lf 3440975)) (node (node (lf 10805715085) (lf 124805308317708) (lf 10805715085) (lf 10805715085)) (node (lf 17114325167) (lf 1153042464174211142) (lf 17114325167) (lf 17114325167)) (lf 909411) (lf 918821194328277022)) (node (node (lf 12550627467) (lf 15235530912) (lf 12550627467) (lf 12550627467)) (lf 6107553867) (lf 2023669) (lf 918836587625283642)) (node (node (lf 15503532199) (lf 17181728990) (lf 15503532199) (lf 15503532199)) (lf 14564352197) (lf 141304358756543) (lf 1144039658738401380))) (node (node (node (lf 7379454317793767374980) (lf 138546787582004) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12013854871) (lf 122059079548998) (lf 12013854871) (lf 12013854871)) (lf 140202699579599) (lf 3375457)) (node (node (lf 14161207443) (lf 124805308334094) (lf 14161207443) (lf 14161207443)) (lf 55530505183301) (lf 9224444023323630321834) (lf 9060122668)) (node (node (lf 120956615032972) (lf 1022431475763118118) (lf 120956615032972) (lf 120956615032972)) (lf 100344827939109294114947084) (lf 8389599349) (lf 1026932874287022156)) (node (node (lf 11879653543) (lf 855771899660582926) (lf 11879653543) (lf 11879653543)) (lf 990910679371776148) (lf 3260681) (lf 86869472083998)))) (node (node (node (node (lf 1204359) (lf 918836583665713196) (lf 1204359) (lf 1204359)) (node (lf 3288702989) (lf 140748226986004) (lf 3288702989) (lf 3288702989)) (lf 9076798002144061472918) (lf 3227927)) (node (node (lf 918813498284261508) (lf 9372081008709192351820) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1126004372998013082) (lf 1153040263003439142) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 57731139018789) (lf 3408249)) (node (node (lf 7895918115861830975622) (lf 1022408384944848918) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7896134315035445444742) (lf 2089199) (lf 837765197262700590)) (node (node (lf 122608365592731) (lf 1022435875420307518) (lf 122608365592731) (lf 122608365592731)) (lf 114912858267791) (lf 2023655) (lf 981902375437156438))) (node (node (node (lf 1613957) (lf 138546787581996) (lf 1613957) (lf 1613957)) (node (lf 96218744414351) (lf 1153042460952985622) (lf 96218744414351) (lf 96218744414351)) (lf 122610379350171) (lf 3350935)) (node (node (lf 7600842271574514024582) (lf 9372081014206750490710) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228243487) (lf 7969885253729721565240) (lf 4228243487) (lf 4228243487)) (lf 9076870068535266394278) (lf 3441023)) (node (node (lf 14563942553) (lf 1022438072027676698) (lf 14563942553) (lf 14563942553)) (lf 14027399367) (lf 1153052362330144976) (lf 119855827861556)) (node (node (lf 92370051022980) (lf 1022438075651555408) (lf 92370051022980) (lf 92370051022980)) (lf 1728595) (lf 2072701) (lf 119855828107354))) (node (node (node (lf 1384583) (lf 981896874993221684) (lf 1384583) (lf 1384583)) (node (lf 3825639461) (lf 855780696961564720) (lf 3825639461) (lf 3825639461)) (lf 1810651) (lf 3244369)) (node (node (lf 14027071633) (lf 1022418279878557708) (lf 14027071633) (lf 14027071633)) (node (lf 516153) (lf 1153049061915164752) (lf 516153) (lf 516153)) (lf 1958125) (lf 963857190736281630)) (node (node (lf 8043618172539877081226) (lf 1022418281489170468) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 13758980235) (lf 2056439) (lf 963872583899070522)) (node (node (lf 1384489) (lf 792721504743063564) (lf 1384489) (lf 1384489)) (lf 14161584277) (lf 17249067261) (lf 1135033558861054054))) (node (node (node (lf 1812062219) (lf 8043708259921224646714) (lf 1812062219) (lf 1812062219)) (node (lf 855785096216887446) (lf 140751985180760) (lf 855785096216887446) (lf 855785096216887446)) (lf 1144036915530088654) (lf 3490145)) (node (node (lf 10182836929063844724740) (lf 1022438071222370318) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 15369543875) (lf 7315693613) (lf 113258623778860)) (node (node (lf 34636696870935) (lf 140752723427366) (lf 34636696870935) (lf 34636696870935)) (lf 121509793800333) (lf 8389566517) (lf 112159112495180)) (node (node (lf 12416524453) (lf 140748226936846) (lf 12416524453) (lf 12416524453)) (lf 1098999269854576788) (lf 3244301) (lf 9298077834343338311710))))))
set_option maxRecDepth 524288 in
private def p17949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b214bc5b5052d16be2d785c0887316cc21c44358b6610d221bc5b3086d10ee2d9843a8943124425044a38922128a5c2c5b917092dbe0258b6e9703125c5c04a6f877229ba5cac50917292cfe2dc8b3e95db01345764af38b6e2bca0fac05103e92e8628b8b3485df014417741dd809e0772191c05106450c860288320863f014418f432580a20c922edc5b90bb517762dc85dc95d716e4575444b8b76112a224c5bb08910a8e2de82a2889f16ec22744478b76111a226c5bb089917162db85c4836f126c0db42f389320bca05dc04b017502fe02580be8987125c261411f809a047a05ec04b017902de02580b68173012c05c409f8072027a254c495095112ae24a84aa8983125c26044bf892e12fa25ec497097906fe01e81be838f00f40e341c3807a070a0e2c03d03890c1601f8304853716f414d429d8b7a0a72150c5bd054112b624a84ac8b9316dc2e445c78b6e171a2e1c5b70b850e6e025839a872f16bc1cb4b638b762d8a5b6c5bb16d92d160278b4493cb087c10d89e48bc7178c00a4b9f816e022c04684f685e30c8c24c82f10ae52e762b980f917350f461e783d1005d2e6e27884ef01222cda25bc511096d0e6e06a839b011a02e25ccc255059a107a1cbc5b30b6223221a9c353076a0e5a5cbc3c507f529be2908359075929b653689f7072229ba5cac5210772151237ac2b50de92e4e1678b848cb31a5432c46bb8d5a1ae635d86b90b9905e601d80390032005c0bc8171087e057a5c8c4ed0a892e2e19b8b8a92fb07844be4b8b971601625c7c23304720a8a5c6c0591716026a5c2c51f0bb52e0628e84be8bb311ec2ec49cb84aa0a024ddc06300ce09424c0c48515091a1e34a8686896b144425a45f58d3617d402c465f8cbe0162499c059170206ea342c6850d461aca3b2c13300ed08d611a81dc8c371aa430d4747827a2e122fbc4550c8115a63b282ad0e8d157e2fb805889d3272c4c785690abe13cc274804d0096013c0288933120e260412289bb083a089c20187228c231aac3084b8b8bfa17ca5c4c0e502212e1e026804f05111a5e35186970aa919a634d86688c071aa430145d58b22144420e83070baa1a2c25a46638b2a101433184b48bfb1aac2fe4b8581ba01da4edc9db130212c44dd4b8381be01da3dac7b50f6601da5c0c62f0be517de2fb80fd0d26185232fc5f50d36197a5bfc14100ed2df62db846915e50ffe144828101ea04cc08f43f787ee156c1ff4b7b84ba096c1ad4b498b7214b45a44b138b72165c29285da8cd7123c589866a960316dc2c28b0096f303740d646618d4619825bbc6430c791a3634a868c96eb2064157887696af141c5ab4b73878210d259ec5b5028a10e2222c2a910b10d9e2de82d30a5a13dc222836906ce2cf41514af1841e16f412a8af096e3164428885cc96df034c05c4b3d84b62cf25b6c4ef0ada11325b5c31109692ce62f78b38853f083c2de82cb053d2da6101829096cf0ee41d54b65869201da5b1c35d078e116c2264b418b7a0f541508aef04b609745a04b6187720e0257ac5bd0a1e2bd2312c6a90c492c86590805887ab16f427a8213042a0f525afc4b909a11a46284853e89bb1a4426e45d98a3e176259fc5990bb11abe2de857104b6097459f844e8bd317a43574b5d84aa2caa598c5b306aa14045984b5b841e13da5acc6bb0cd52ce62d98439086e136459c45d38b62174a33fc31d074519b628b85d28bdf16bc35c86bd0bde17a4356866d16b117ae2f5867e96b310e421b84d50a9a17025abcb2910ed2d560a78b53859a2cee2de8b3a96a3053c5a7c5bd04aa0b3414e43cb8b7a095414e43c987920f2c0174b4d840a094220fc5a1023a0a2220cc41f0ac610621b2c36506c200ba2e7c5b10b2214442e74b4b892e149c18e859d09852d2616985da968f0b5c2ed4b45892e126c0ee46718bd619c2588c50108ae19062d88b110b821ab42f7866b0d721902588c3570a2e16c42a5854d0b9a2c4421a4b438d6219b25a0c369167f0d9c017435b86be0d6c0174b11962219b259ec25d005d1a2e34586be967709541514b398a9e173259bc499093600ba59ac5930b992cce35a86538d2a194a598c6bd0bd219b435c85ef0d5a115c2e0854d08692cbe2d885ce965b12542c1850b09512cae2d0811d05052c8e59186b896530ad440c4b278ae21082345c6a30d151a3e34784dc8cc71a3434a86628b9b16c42e64b258cd62c8e35d86ac96431a4c2fb41f585da0c820e0c03d03ea0702576c5a1023d0e8e2cf8aec838306cc0e042ef87460bbc18f4b1f836a085a193c327163e0c94191839d05da0e0258fc33d067e0e02193c3a3064d2c760a0834f1637013c0fc807696330d7427b462f8d5618ba58bc13d03592c561a6807696271aec33b4b118bd21af21e9c3d3089d2c3e1da848e95ff12442c084ff15fd129e24a84a6961b16842b94b0b8b760d7422646418b62145c1ab85cd0a9e10d22f6c5ed0c812c2657b8676960f16ec1e6846d06c6111a582c495060612b2581c5bd04aa0a6a580c4690b852bfe0dc84a295fb0ed42454afb8b6219ac33685ef0bd21ab435e85c109a61732347c6b10d1d2be62bd828d0b512bde35d86b895eb1194579c5850b912bc6165829a95df11342b882a087ab11341e9c3d307aa00ba576c4970a52076c261432785de0c9a575c59b0bb9) (ReplayFast.packedGroup 6 0x1f3c2d18a110e960fcc5afc26313d51fa60fd8b5e8f9f168c24f87ce8e53098c24f8740882f011c5018049142612e40ed8a190b461fa416087288823104420b857298d72bb461b4c69836606fa202c3c10809319e12d8213053531962568201094d0eee1dd80d7070d318e0688bb286d315c41b443d389ea084c10a83d298c30b3c57546b98d721a7262fc1ff038d31761fd837f07f12c962c983c10a911a4e1e08b248a93115426a45478a92137c2a3444389261a4a21ec571087a110c1ea82a2964b11542d78b250d512ec62c78455084a1abe2d78bb10b49113e2cd858086d3113c1b486ae98b7119457945818b7a160262cc6bf0c7e1692582c58716091a26266851d0a7d190e321868898af13143504c558b3e15ca629c3c50861193e327869e98a304fc627c0df035931360ad8b6295d312c45744c4b82fa3092624c22d039d311e13181ba8c1b18ec306438b987e179a1c1c38b09c60e0a622c25b04260a8230cc32b05d603f430c82f8988712c40e84c41800a025a61fc61b0be6043c0e7817b187b088c05b4c3b89ca13d41c34c39827a03445b243af8a0a13421d4c3a9075d2b9603584308bc7178c572463d8022073a224c3c708be054422446198c7a1862593c13f086115960958c32897f09b4553441f8b420474593841e850f167c29481db097d09fe143856504fd0f9e09580e50806044a1ebc3d707ce15ca353c0cf0d4d09ce07280fc84d309cc1348572986f09dc2b94c3597d603f2619c0e701f930c6332861d185f184407e462d8be618b2612c07b184930b62fe8604985701ac1de4c2980f602aa608cc110c0d30960548c250c09309e07681490222187c3144c258bfa025a611c081019e02e2610c56f0ac20a120fec1fd0385307e0ff81c2983b037458b4b65807e2d9260ccb2100b2188431d811300260c4a2dbc5bd101e16f42db8c191837216c153881a983316f42db8c1785620a9441246a78102027a323c6470d4d10162c7842508093056076810e982701fc0544c118c3e043a607c1e303a930362cf84c298170cdc4e14c0984060942603c5910b9e1a2c25a4c0581f200ba086c33d0219300e0d881ba980308e40698250901f0ad415482b3101d2ffe23383f897fb174c584848e97f716f412a8b0c97f3034405e4bf781fe184430e4bf58a322cba5f9c17d13ed2fc612a828297df07b45904bed84aa0b3c14e4beb8c0218525f4c58b0ba12f9e2c985d097cb076c1444b7785862dda5f1c0f5023d2dde36186b70ba61744269854b0b5d19ce2cd82cf0bb5160612a8572852f19cc3388b770d860a5a2a8c5270b3a0c7425e44db837216042504297858e174c2e884db0aa20a5a5f0c2c90a32174a33ac59b0a5a19d2591c5af164617425efc5ef0ba1146e10a8b3a86a7029428d835297bb15dc5c64bdb87f20fdc2c3830497b32c9421c4bd78bd61a9a5a0c15b16812f560ad8bd097a71744584848c97a30d74230844c8cbf197c1db4bcf8ce21b0c2e84bc989f615f42d7446b88d6172205fc08b017d1aee1098215079113665e4848c89ab2bec21a84d509b21aec2d74bcd851a29925e5c42509192f2633c86770bd22bdc2d784d30b992f1e57b843509b217325e2c671086d2f0e21185a485db0bb418f4a9f88b22e341da8a9f0d6d2f0653e8a79072227fa5dfcb4308692ef617c863d00b12eee28585830b852ee634a83aa976f119c1c04bb594fe29e42018a308aab19c42aa4bb3811202da5d8c5e90d3d2ebe2bc84c70b4d2eb6107829a9757022405f4ba986c60f1c22f8446974f07cc0f284b68bcb17943024ba581ca2e8e089861b0bcd2e7e04480b89727142c5804b8f88a60d5432846b188a61ac25c6c459171314042d746a18a1a1a825b9c5770e8f140422b874716d72c942d74b4781aa02f259fc52b167d171e235850f0b8d2bbe2048430953f17ac24547478782115c358c35508691aae0fe81c68d530d5c21a46a386aa10e2350c5870606129a34dc4250b49082e10582968caf195c3308404875313ac1d445e3953e12c456a410d85da0c8a085c10b021a178c2f345d58b62175234cc03117190d9e10783668d2b012c5cf46638926198a1ffcb8707fd0f4e2dd83d28d2716545b5432780a20c9a341c5bd15dd12de24984b68d0316e45c946758b722d1a336c5bd171d19960228b88896b124c25a45d98b72176211ac04f0469195610187468ca316cc5b941bd806a06f20ddc03503750be601b82f885f700dc17d40998062026204ac0310129025e0188096813700c404d4113808a044a088c0450221043e022810e81ff00cc07f40a78086029a055c043015502a602180a8815f010c05740ad808602b20e8c04703a1074e02381d2839f011c0e741038066040a0eac04703a90406019810081fb00cc07e431580920c5218bc049062d0c4e02483128ba316c42e8464f8d621a0a00ac693002918c634986308c031a4c30046098d261822325c6930c9d192634d86488c731a6c31c461f8d36187a309c69b0c25191e34086648c871a0432a44dd8d2a137231fc6a30d4118f631f864a8c7718fc32846358cea18ea319c6750c65179635585e48c4f1aac32345f98d56189a2f1c6a90bc517ce35486348aab1a642aa40598bf201622f8c5f300b1179e2f88058802b179c00a45e58bca00522e0c63d0c861b1459745b58b62)) (q (ReplayFast.packedGroup 6 0x14b467cc2db0bb933de0998b688987013c02884c286ef0d541bb4cf582860a7a679c10d074d33c61718a7299df2fdc0874ced81ce03fa5aac2cf16a9339e2498ce697cb0b545f24ceb8926144c26e425984b200ba260c59f098133a60ed828099cf165434b4aeb8a5a0b5c5754ce586b20e1a3fdc7fb054e1fd258cc5091631282e0528a0a99c701c4035825099c3036404f4b2b84aa2cac5cc8cdf83f207725dcc4ed09e213d45dc4be58b3e2f920d3c04d0096069a5b7c24316de092a013c0270171337605c824098cb053c59d4b55960613b457543d398c213b45aa436987a60da41514bbf895a31940df42d1841e0b441514b35966a0f045df86bc99b7076c2cf82870502131414585a699b303c408f44a189f615f42504bd986aa115c5ec8bc899670e8c1438343063d0f0e12a82a08217011408540ef878603ba2eac4930ba9000619780008c6707ac31946678256199a178c05105e1192619d8648985f079c6174cad818e32b2014cb450051312e0618c4a9833049c60c4b83809a2e0a642c129190932360638c8c990f049c6434c0383c2300a612c0c3184930e61038c389887079c6214c4783d6311a5d7c58d175d0fce10083f2968f0e845a34c91827e325221dc349192106760ce843a8887144c22146898a0a1a22614c0c318512e9e2c88ba6896f164425b46658246199225ac591096917662cc85d8846b07dc11a46818b361a0213bc04304ed31be0678c6e88230b642084c5b8a1e316a176c33d05d907d619e81f4995714bc05a824a86b70b3c58141ab86b62dec0a982a0835306ac0d4807688970d74230844a96ff080c5bf44ab8b0e12aa192c33f073a0c921f9c34919550f7e1ef83f30ae5306620180ed0225000e2ce84c0800301242018c19000600046594b4783422d1a66bc045024e17d25cfc0d5074206745cf4cd58a5e0eaa324c1f305f304b42fa4009806e19242fa800905f1334e0698bb299a313b427a83b0962b081458a4085810a027a667c02d0385333607083bc99970e8406a83bc999314841ac8cc78a1213da1bac50106aa115c1ba4b8382622e0a572c15702a62cda285c0d30d2909260378ae484830924276824082b3142c0ac4cc58d6a1a1c2514cc384aa2eb225ec51d0979330618884c70cc532fe312860e8de303943784273824609ca65ec413023d32ee2ab83fa997301c403681ac996f0dc465ac07b19692c162868b04985f08b46174cb58186025a659c621022532c60d881ce995f0d0403b4c8d80fe3232656c181191931560c881ac985f12c40ea4aef868204fc57740298052077412c8c548ccf10ac6178666995712942684ca981ca048c30980fc994f032c1b78096994b01f404b4ca38b3211dc59f4ca1865a0c4a64fc13f193b03440d64c9b827e06b2378c1230de132660c581ac992f14142a04c718bae178213dc27504f615ca378c0fd0c1e186c638426784de099c2b946ef8de21bbc03b4c95869610c200cc019003e01da0cdc017003a01da09ac19b0269324e1b98096810f081c2684085810a021c27b4135881604d2648c4a50609323e11680a6991b0e440544c8b82fa304a2afc0330abd3226019812b066e157a2e2c5850b8904d609a8be28c9b0f14210462786560bac18982f90c4e193259fc52b0bb908f623b8b3e846708cc11e84f6990f100c0884c8581ce098c07f4c83826a102c08f4633836218d431981bb049e073a5f7c035024e011419d8bee81ef103c07b811e8aab0e9418f41bd83c206c40de443b874a2e7a001c64b1642000c18940ef81da03bc2aa843a99030ef42848388962b038458a4c7f80fe029a639c089166d257e0278c20921f31cc4af8265121d31f6130812901fd31ee0918c7181ca043a4bec5610ade064c0c6828892db31c44d68333138525764ae897d12d9300e1328c0298f3033c04080b698ef01f404a4c75892a126c0fe4c7384c2097c486495d83da079c4ae4c7186720cd44d24933836224ca637c08101751f3e1a087ce98db01b4035829098d301cc03a8290986f125424d8c1e96bf127c4a649c980920114493499993b227242d18998943315842b784970936077416b8282941f125424d89078402070a3f4c3c1086d1f3e24b849908120c8a1bdc37b0e970d141824741831a0a0a059c0b3166d1ca62f985e68b0725244a08263121512ee4da89c5080624ba20bc1f703b905662c185c882ab05640aa802e882314ac23e8aea84fb0d0c3f44277808a27bc4828907008e280c0248a1304fa12ec39484b90822105c50a827703ae0f5c63484aa882f011c5018271141a09f413c8a0f1626105a208c047140609c45068905120e0124509827d09761ca425c8a19038228042088a150f9e168c3a5826313d60f7c61b4411808e280c0e08a01120a241c0248a1304fa12ec39484b9143209dc2b983d707b21042394c0491426011c501827d0972286425d8907120a15742c38271038228345008c6d142a0f5c1f5841194221ca44f5427d808e280c0248a13009a241c482827d04ee09c45068741081a104450a8587038231bc5008c6d14311d06506804714060124509810d142231c42c381c1140231bc50c8c6d093e28543a083eb16bd31be0fd8c6e98e30124509810d141a011c501890705e201d41a08343142a31a43e7ca191422280425587ce98df0d0c2684c6d8b0e) (ReplayFast.packedGroup 6 0x253260ec17b183a25326bbc20304d62d1413882371336249447d818318f535d602381e70be134fe023804512ea09c449241c9839235d406e828b0ac215bc69f4d75851604c46104b158196030c4d288fb00962c526b7c04d01e235bc6a14d73934a0cb44d1433586520cd41988d71881a268a6b6c16101e235b26b7c18d16f131ce27784e118e61a9a6b6c04d173535ae0a68b3697a7139c2788bd318d1350e01d8d429ad3012c027824a9acf246c0be88f6998b00ec24d8499011203cc0174c0b88ce0ef2498c91f126212c449349c7998a26c24dcc9b9129d26f64e3833b067226f24e3cc0b138d0dee24a849906f533164e184b112ed26e64a184b112b125be4b789d892ff13ec2be8cc517910cd619a833b134d25be4bf84b11371127e4ec89af093e25ba6a4c4f10ade35226b2c193162d35861a78d609ac7081c18e4d61840a34f26afc495093607125afc1c316bd357611088e29ab7238c1b889a49ab3086c4a24d55892a125c1038d549aaf31741824d5586921342538c94514e225026a9c1fb03b935461a78d3c9a9f07dc5a24bcf82622f3a6a6c98b12d208744754d3f9a7e0a021bec37d0609352e2b6855907f9103624b8499081a0c8a6a4cae50541351e2b0856f092e126c141823518412d7e5af89409a8705ac0b08b9a9a7f2f3c1424d3789de138469f4bd7893612645eb4d1189c215640b785c8999b01a403085610ada15bc2b3855902da05945ce4c7382de0e02634c1fb168931662b0856d0ade159c2ac818f03122e72604c497093234da5ebc15516d91d062b0856f035a064c3a042398ac215bc11c823705012f4e13c8246979f063c0d64b9992d2127c4d44b938ada15645b3c34707f12d7607a8c72863b0d3469e411d89ca13b42a040bb823a02ea0d2c0dd181104760328b99059a2d740fc829081772e641668b5d03f2168412a8b87023a053c6348c6d05a20a8c18e81a9042a02ec0d24b0d84ae2c325a9c05d00c210c42468051009a0f142d08420965b16641e68cae95f30d8c6a146f988aa1a84688448d891a1be2350cb430bd21ac42a68b88891b12343ad805d00c2108c2bd87570b0a11a42e1876b0ece10c42c5846d08f21d8c36a845317a515ee290805100960d645b3448d95f2017403084230ece10c42bd8b930ed215dc246457b8ece1a842bd87328d43017403084310ece2be42118b2d0ed2123654f87570d421314246876b0b163164595448d898a1d9c292846f10461d8c2c684550b4a2f5c2464b2d965a177c3b54b2d95f21d9c010805f0846162c59586bf0c7e169426281bf16592be657c86f98df21da2595c5171a311be637c82b70e652be657c876b0bbe14941c6805f00c213442e385070a3e333257cc4230a2e1d9c2c585cd0d7e18fc57c87328b2f017403084308a4b14942cb84c287a3148427183990a7d0c7e015831e863b047423c82cd16a62f3c10a8b2b07a20c72657c04d00a21082520c4031481309e0938c26987701446574b2f89ea139459740e181b2038461d4b8988ae2e226a2c0b71766146a6a1c52b076112de2e7868b096d35062c285c29a7f02741c44d3d892e125426843778a02115c1bb4d3b962607725e7c25b04260a8a538c21d11ad17061ab84388aa7020c01742c5979e10e2105c5530a9e0b142e0820a94570e9412049f994e227e40c18a2a9983144c6604d3994e62a0c2eb8a808d37163c34d4d3786860c82666c53f199a150269ac0bd13f912d626384b48593146416444a183d61282699c2a910fd341e2ba855d1a0d2f1e5ac8bc68e531ca40ea4cfb88ea33ea698c07303592fde072812317ed33a62ae855719d134be2848b189a5b338c5bc4d2b81a202da68fc3571a3d2f4e1618bd29a530d04191444786c611c42234d2787ea05b41fd4b6b8a02114c2a7854b16d61ac2692c6790cee2d0c57b86b10a9e17425f5cbeb04e5348e2128ae09a430a342bd85a69a3f145c59a4cf989160c1c67c4d1d884a2be22eec15116c50b6616c85dc9a3719dc2464d198b16173268bc58709512ede282835906060ee45db48578a0e2c02411c8570562208a68acb8f08a62d6433b8bca96ff141c284887c9267078449940a780f6029a285c0d30a16148405e4b61868e00fc02580d316fd1a0e1ac8b6087ab1a0c23183d49a27005431581468d230ee429086909a0b0f04354468589421a145e44cad81ca157a26ec35509b92c662de8d048b7716ec58c44ff80fe32b21c2c5090709136e27f84da9873012c61c468388c6056c150855d1a261a0a1c5c0470715193e27f84c709b6193c5d74d1389c61722688c67909150c762ce831c886f161423484369a1f14841d5482988aa11644144bc38b0e1a8418184c517860fd2287c45516450c7618e842086bf02741af838688d7143c2354d0d86320bca597c03f00720e22164c2c9165d342e27a8246894f14142534d098a2e17322eec59b0bb9336606880b884b311bc575425784ae0962543ca7f0b462a1a2e1c5070bbe170a2eec51f0bb904be0978cd897eb0b045fa44378a0e172214bc145052e10da683c2d519b52e062cf8b809a0b148c5ad4d0383ee09421eac15b07a92e162cd82d91709340623a81510895339628483b919c90e161dc8359070933be072812319dd33fe16d847d167d33f61698bac99f30ecc1d4452d8b3214b423d8cf899f7))) (q (q (ReplayFast.packedGroup 6 0x5540a588010306255c4a581cf12b5070627784e701420ecc1d5849b093207240aa84550381072627784e701420eac24a849700c2017c027879509a226e20e0c78f15ca34ca0a2c45109de0c1c27380a107660eac2b68143089a051422a882f09e215bc15082af10fd0516228856d09de050c226830709ce02841d983ab09c215640a285c91151051624484510ada13bc0a1844d065a031c22983b700fe050c277830709ce02841d983ab018e196c32e86030bfa323427f809702f605140e081c911c223b447881cf8bae12120e4c4f10ade34441508882838305ec6b3895312ae06ee2058480834b176c23f4199892a12641a2837c829b27041c889b48283013407a808281f715b424a84990ab20d246ab40b3985a0252003c0070281024e02680510839001e003894c8023017c0308d3c800f0044027897500be01844d580b313521f3c4d18007122213bc2b684e1092e15640b0844d0b9204ec2588d3d1359004604989ab016626a40038911007613842ac80fb020e10b459b8d37129a05ac6a188e30b92332c0088d5b01e720a441540939356001c48885610ade03cc09780930512053407d81cf090505360498007122203cc0978c2100b62c5c4a6413b8f7611543f04093800e244407989ab009e03ec0a0813b01250506059856d0ab20fd2059c0070166244207dc007122200ec5eb80b382da2532049c7cf009e04bc01d84e709de120c24080fb03f22d1404983ab020e02ca07dca1900ea10c2079c0f301f624e2079c9ab000e244401d85610ade03cc0a6819f170e2cda07dc9ab000e244401d856d09e215bc2ac8143129a05ac0ca81970542266c14a81071a4e12345cd409382763252012c04b19890046110821f0669001e0038025132207bc0f58334800f03ec4d28025132204a4003892501ca024c07f8011019a351c4c2401181ca01144d28025132204a401984970932183c30a861b16420ca419689a306461004089400781f626940128991025200cc0268141034a18540e0800711f6010c2f8862f1abe25841318c8501fe24e4071801103763574041c49b093200e42a94007892a126c04181a50c2a06644c280fb134a07040a0804d004a2644094803304c6321407f8939000e00445ae85f1007218bc471821d03750666012899118ea25846428939033208e466941c1804a264406080cd018e032c4c288fb11c625340e48081031a25d411b80b6834b03ec0e081a4840707dc11b8b44834b03ec4d28141004a2644094803309ce13845908049008e010c4d1897511f6069403a8343168a08dc2a141a5806603ec4d28141004a26440948b21008623ec02489a3092e126419083a5135505061948337065a35c44d340fb929a009406f80fb1a8e04c40d68191135503ee4c2802505ca2642049c0251322125424d8263010707144b04025929a009407d856d0ab20c2a012c0250bfa24e404188e30282024c4c241418192050463b4093929a04f45b440839272253404989850106039c012861101fe099461b8960810704f404180db00720094317812b0246269c492834b16362e0c4ba81ff12c2086c6014093810600e407380250c22080c04980ff0256048c4d3892506962e0a049c49b092a07f41328960810725340418985004a07042fe80fb0ada156404988e302de0ff2049c093028231dc04d89391ab605944d44141892a126c10e8b1481070094317814112ea020c4718c75048e2582041c49b092a07f44b0826b0282009430884e709e2099418e80831272039c07f8123129a24940d2826d04950c7627784e119c20e040b7894c85e3099407f426b85e209ac4a642f18406125424d81c284d70094317814112ea258463988e3048f088460141c1934a031c06588fb11c631cc4a64141838226940fc8b45028203340638985046e23ea0e0c32905e105060e08271124a048c0fc8b4504d634fc01984e709e22c843108d7718f60504123817b193a25320e0c1f9168a088c135899b04e2249424a849b063a188430481c1130a08dc47d8183015a0e341c881fd1346258460481ed1359070624a81e90382258218ec26b133609c449281f9168a139c2788d7718f62614123817f03d207c44d5894d127225844d680d1033a00f44d18b1d07ce269a012c0fb0ada156430e802504e209ac492899b18f605fc4a68939061705941fe42f1892a125c043896c839f175c4d74057831a06b2012c97505e226ac136899b0c6e125424b81cf00ae04ac4a689a715de064464189a3004a0c2c4d6834f010d0c2e61784b111f607540688c3c839f09b44cd86370066125424d830b181e0c744d681cf03622c5660f8960839f31240e981cf11f612c411181a1017a0e944d1431d861609b44cd8133009a011c31b8207063a25840d88c49039e23ec1118225034202dc4c280170102066c4718329162a17c218ec207092a126c01e8077063a0ca44d285f1019a07f44c2430b8616303e0f081e3066b258463a8984861703040378047092a125c2f88335010e26b2178c975008e18dc30e80330ac215bc2b384970ab2249409180e518f6044c2008c1d130a078c0a08d7900de03046b982f10be223ec4d182270616303a0a0c12301ca044c20085610ade159c24b855900e6050417889a707ce268a6b9c5610ade159c24b855900de030406a82f11ae617c26bcc17b035a) (ReplayFast.packedGroup 6 0x139c2778951075a1f3c20989531236020c1bf814589122552041c36b09de138446b8387196a0fbc2ff8ca91215004e00384950932004c1a28199060a0dac04188e5184a05ec06f8145124e04c40d64145996a17fc3098c4b04e624ec0b0891281070d140cc80df06f6028401f808301bb01442b0856d0ade159c2ac8b9b020e0fe42068b9c8107014411c8053829635aa009c0a1000e139c277856d092a125c24c855900260d24182808303ea040402983ac8107001c00980a109de139c1d5849509e215bc24d814502020554489890702c634444b182a103d5004e05081010026028427384ef0ada13c42b78495092e020c1d589b7122603740b781c106d6058c688844d12760a840f881c91162208c157883283e322bc41882af110107260198339018e010c26483b70cbe196c091812b0c06249c4d98c1302f606ec4da40dd8142020c27784e70756004c0638043007e125424c821b060a07040308075068e33340b28b9b1a92038c23481c88107139c277856d092a125c24c855903ea0cf41d6830500a71f3c5ff40138142139c277856d092a125c24c8559136207d419e810d075a0c143e7841306d624a4080891518ba09cc47386150c0232d2005c0a1000e004c041800b00a60374080c16b02da055206ec00b00a613bc18384e701420eac2788497122a03744ce810103e2271c4bb824b045a211a0f8c2711252060c3784101933a13bc18384e701420eac4ca810105c6261a080c995122a270c24a849718ea2594131886710ca131c43440dd922a13bc27380a10756125c24d80eb046a271c06e899518ea2594131886681bb125c3ca80dd007e19541a3856d0ab20fe40b78c59162d03ae27384e10a85014e2b68495093215641a2837b01be0c141b58053184a05ec0758c9b07f103ae029849509320d14182836b184a05ec06f80ad826e06b2029c199008623bc198805311ba03140f880ad01d604c40c28c4e81d70664469816111a202be0918cac815b03141a28199007e235405688d302fa322c30386130c3e03a2056c8d500fe07c4062833101be010c050804d170604c45cd80e301e223442af812911be2c6c0ff88db11b2089c0d880ab188618d43054053833223bc1a280a1007e02b446a807f01d602bc02980a90c0e184c30f80e911a601345cd865501e2237c09488d0815f066406f803f015e088c6a788db096208b44708bcf11aa03ac05085610ada15bc2b384970ab223b40cb86e516f204dc5ce40ad833202b40c588ec815f0664050803f11aa03ac03f80af0c0e184c30f80e911a601345cd80e301e203f446840eb81be06040be88e1179e234a056c37b01be08e2005c3070016030c06280eb033214ec46e400b892a12641a4830506d60c1c00585ff0c0e32d4075837b01be066429d88dd020202ac056807f02f6235411cc56d0ab206b40b08237827e0fe2080c223044e31a446d40eb814208da005c49509320d24182836b060e028427384ef001605ec61280eb033214dc47840e984e603b44688c870471002e3098495060e028424d80e9001601ec03f8237033223540b088d11ac60404483890e81d3028418380e9092a12641a4830506d6125c05586050bfa025c11b80df035a01c4268423987d223a211bc4e709de03ae1d588e709e215bc24a849b02c634440b58907054224540f5896481d3125424c8349060a088c63480e912ee089c4c38205028a13bc270838701ae0942074c22318d2066429d80e90062236c11388dc81d303a406f822318d2010c4b880eb12e607bc0488c9b12f103ae06f8b1681d3037c02182270a7603a458b898281d307940488c9b1311024619782f88107125424c8951068a066418288d706d600c403d80c3012e17fc2fd86030156088c0418c691286089c29d89448107184c0218959066201644a983e9121609cc48d8083129204a40f985f4810709c44a1822d04da252a02cc3310c72010c3248949186e25040f68cd7123609b4138894b185e250a009c30700860284003856109ce13bc2b68495092e0ecc063832d0756020c048895507c2254c0a2895907de004c485891b083a04ac2018cad1142132445140138122001c0418955076613bc18384e701420eac0a2895907c2254c24a8497002622ac4dc82711292168c4564013800e0ecc277830709ce02841d58083012225541f7890b08d20f840a2895912a6233c0638043092e004c45884c71165004e0958033065a15f45e4897f0d6607b46448059002603ac074863b062a339c6504145892a12641a4846706090246041800709de0c1c27380a107660eac0638043007e13c42b78495093612640a2815507c205940b680910542086c182846900c201d41a48ccd005e038c0e4c4950936070c11b81eb12ce0724644890f04e2257211bc8d1121a08840e48835055a208210dc0a108ce05520a2c4f10ade058c0b78d1102d60a8448b8495093607140f58968810713bc18384e701420ecc1d5800709e215bc24a849b08a20514041815502c634440b582a11212071449b81eb84ca072642a886b055e204a0e0c56d092a12642ac8b6706090556277849509c212641c3830500c22e4c0a0c1071a85020e49a808308a20ecc277849509c212641c38305068e12244a9408388a213bc27380a107660eac01f84e1093612642ac8141123617240e0879d0106)) (q (ReplayFast.packedGroup 6 0x2514066890b0066108c19b80fb034a24ca012c495093200341a48305009600fc27784e109360fa41f78953004a25441c38337019e020401780e301e2041448d8b65141e049c0ef81fb040a25044a18945006a06c4066838a804b14dc006c0530a7a0d140cc837b1abe25042b6855914e2009400683f8804b066446b89450192357c5388959092e05544a783310092125424c8345060a0dac06a894103da00fc1f4802512a6026449a894900fa04e434c80971636049c2ff89431372246c31c81b103a2088c5a3895681370af4411405380a60fa44a9895107de0512029c95912a20ce4485805311ae032c075809b025204ac4a48b6112a5026e6af89410406250c0d8804712b207b401a803f0be2184404d8c331269026e101894301a6012c24d849901122d74017891b01c60e2a029c90b00a60484091812b1236254c1a384310816255a029c04b0932126c01f8081005e038c485895112b2357c4a081ed0ada156404d80cd128a080c4a181b100a6088c08c81a101fe183c2f98c43129e0cf42068c5d0d4d068667b85828233250410189430362038c04080cf1216246c61f860f05e1014e0258499093600fc040802f019e15b42b78c6f016e046402980f88233139c277849703420464679409b92b2357c4a081ed12a20ce404d804b0932126c01f8081005e038c2af890a82e715b42ac83f8813715b424a84990ab20124022894f12360cf42068d568133125424c8345060a0dac0cc88d706f615b424b855912a60fe419d812d0b46009449a8b6300fa02642ff8669085610044ab810d0742253c24084030342246a041c00b0106256a006c3e91216125424c830506d6235c01f81730c2a1804318809b013203240068945188e2d844a441739216012c139891b16ba05ca081c199068a14ec0d288d7128a032424a8499060a0dac1f48d6312162524094809b0bfe184c0818a0f0b05069624a849b120e29c20c2c305029b13bc27083ba8297126c24c804b0102052a041c0070106053406f813f192206b448285610ada125c0ca818d084205561cf81f4829b0d1c1f083e9038200fc27784e1029a0e1a0a5c14b005d053606b84e709de15b42b7849b09322c9c482804b010200bc0a580b902c603e4206840b074d052e2b6856f031a061c07c4135809615b42b781ad01d2063407c4083800e020c04881351872241209ac495069215b42ac837b07f204dc06f849709a2017c3a0814081230d240094083800e020c48289d7032a0344698801389de15b424a84e1093215641828bff08ce004a041c00701220d142b6855906f60fe409b849509320c1406f803f09ce138424b83b90a8207d4482804b026a19544cc80831ade12ec45240918122052c482834501be0e3424a8499060a15b41bd855907f204dc24b81f5007e012c04189d68297024424b838d03ea04fc06f8c91026a241209dc4970096013c47e890311fe23e4258813a826b15842b681ad032a06342104091871a00fc277856d0ade138424d849901220fa41f081c1070e24140258c23010206340c38c048123125424c8135060a2414068856d0ab2024409b8bfe826b01bc0398905012306b40ca89d680b3117c5b6401382d60e1a005c0070016016400940838ac2139c2b681ad01d206440cb8bd1083a069202cc007014201640808497071a07d40a680a10ada125424c855901060fe4233816f060a3334037807318a9020e24b838d03ea053401f84ef092a138424c834707c20c141c381630ada15bc1c684ef089a020c07c84e1070e035c24d849906be00bc64d85610ade065c5c34059800e01642b6837b0ab20fe404880df071a066424b81f5026a017c24a849b038615b42ac83f901be04fc0d6804f0ac215bc4af8d6312ba052c0cb82888297010c49788ed136a24644ea80c3066202ba09ac56d0ab20fe409f80a1007e15842b78567173a03a602981ac81230d1406f813f033202440c281ac8123013409f80a1007e2e6c59381190359020e0c881ba80b3001c0cc80a1007e35b400383e9092a12641a2830506d606641bd8497071a07d4050856109de15b42ac841d00b217fc65a88e511d2234c475840311da058422688d508fe01fc0be8c270b8611543d7814080b3001c1f48497071a07d402c84bb0ada158420e80a1092a126c0a0805f0f4a070c39e8705037225aa02cc61f0c260fa424b81f50ada158420e8137092a12641a2830506d606641bd80a1007e139c2778161089a11fc24081970bb6050429b805f02f60a4402c88d511ca03a44694059808600c403d80c3196a17ec312808300b2264c32489b6810724ac49e817d01da051c14a899e80b3030c018813701be010c05084e709e20cbc02c8cd70122248c61b8b1b123a247c0d880830a76081c122892100ee087411386f28107247c31c893103a5016609b80df092a126c0ef8077009e01640e1895c80b3077c69e4013892e0e340fa894f072225444ab849509320d14182836b0332235c65a85ff0c260dec2b685590026242c1fc817304e604d448d40138332235c0618031068a125424d83e912a60cbc009891b19ae077c0e189411a7a07b44ac40138c72235c06180310142125424d81c500b225044ac853b17a625144a181e9044e32c2005c007092e002c009894f03ea020c1ce89568107125424c833d060a125c08681f50142) (ReplayFast.packedGroup 6 0x1b6c1438d07098a0372075cb3d053e1d62074c063002e13f4058858b0af2143c15c806317b2050c00b8b3116e202c42bc874701d20aa4411867f0eb903a61078b3a8163018c01c80170efe033c3f284590afa2f243568af701d20ed43cb80b10f7a1d1c5b887a90cfe1f62058c0390efe03a41da80b10f2d03a600b85cb019e178400b803900c6033c3f2877f08b22f243568b590d6a1a1c2be84fd007600f407484a31526288417b845f0f7a1d1c59c86f901ce199a074c0630e2606e43a4406380c6038c3e6406381c6018a06ec58b007600fc2bb8bdd0d661ab431f8b590b4a1a6c21183fb077e0f1c1e286b10f3d018e06e8039002e019c034877500c6134406787d30aee2f7435986ad0c7e2bdc34d8b2b0f4619fc3c840dd898a018e01f803d09561f3401c877500c61f4c067c58501b9018e5ee86ad15ee005c5b882870f9100e600b85cb01d2178400b80e9007a2c1407584c500c600e43e984c701070a1c3ef4039802e03ac03184c5007a2c1401c8083019e0ad438540cf807a00fc24f8523019e0ad43834083802e131404184fb098e17dc080c2870f25020e00b8791010617da01cc039007e0e12031c039007e0e1407487e5007a2c143e684fb00c600e401f80690f2e17dc3de845b06ba32041c140eb802e03a401e8b05007200fc03380690a460e1407587cd0fca1e5c27d85f70f7a033c69e89d881d700f458280e9007200fc1c280eb010615dc2c5803b020a169421183f70202114422d87b30c821e42082c577007200fc1c2869f0d3a17a457b85af08a2115407d8b2f0ab216ec595878c820300f458280830aee00ec01f83f708a216bc34286ad15ee2cac37f80f983721ce2075c7d30e2e1e6c59586c10d0e136c3a740e980ca00ec01f80690b0a119407c4017802e03ac2c2875301d21fb207dc065007600fc03480f987ee314c1fe40eb802e03e43f680dd80ca00ec01f806901d60f1406e40eb807600fc07540f9802e1d4c074c017056e1c6a071c03d007e161c08240cf88b62cbc2dd40b3878e00ec01f858501d102c622f809d80ca00ec01f806907ee2c1c2184017813a005c0588cff007600fc05983f7019e11a437540b3802e0194034843105ae328a058c065007600fc03485570161005e032803b007a00fc03480e3002e03e40598101078a10c41fb845101f61ea43cb87bd1a0a19c435b8bc9020a1f3207dc0e3002e03e40598101078a00ec01f806500d210c41fb84510aee027401e80fb020b14142564103884a163c2d441018166038c00b809d00ca00ec01f806907f60ff421184310a5a1b9c36d8577153e119c36b40b381f2038c00b809d00ca00ec01f80690aea161c059852d08620fdc22880fb0f521e5c3e687bd09f61a4a07dc0b30a5a03ec3d987910f46020c34940fb97921adc2f580fb17961e2207dc4fb056a1c1c349870281f300ec01f80f908be0fda07cc06500d2096421840e3807600fc2c280e3078e03a622e83fc81c7161401d803f01c603a41e280eb88d20ff2074c48115d5038e032803b007e01a429680dd886211a41fb4017813a019401d803f00d21bac3cd87e50a5a0b6c21887ad07ee114406e87c11a0a19bc330840506221f7c00b8b1281bb00ec01f83c7197633ea067c09d01670ad436640b18ac6166421883fa813b05ec0328063035a0272057c17d145d027604e8aeb02f605e204ec2d3198502665238bf31451024615d8a6c803702d46688caa802f0b5c57582870746076c00b85391455005e16b8063002e006c14381db196614e42968cdc810713ec281870a810315dc5d8405980f6030c05980a680a70a446744049809e012c27a84eb049500961ec83eb0ae5004e00382f51a95003617583128017001c17a856d0ab2041c1fe4007800e020c006802500160124040805300b204dc2b0856f0122004c0758075040630046b78288812300fc09b80d1068a2c6c4be81ac8103034402c81370e8101660b9805381a204fc0d6813f009600fc068834700ee077c1f481c109de138424b818d032a052c1c38155139214f44da892f13aa2464476898d066203240574049801a001c1bd83e1001600940b7816d002601cc03a833d137a0344025803f0936126409a81ad005e06340ca80b1139212ec5a2897b11da27044e2892f13aa24640f38031019604ac5d2400b804a0034005800700920f841bd816f002601bc0398ccd00b206b2024c04900a615b42ac823680a7014c47981ad02f6020402686f111e9020602981ad007e03a40e0803f0ada15bc0bb809d166e03e402cc191120101260b6804880a7125424c806f0309012601f84e10ab204040b0805902d60d142e4814101ba04ea012c00d0106001c01280490a6e0402024c0070016003401280490692125424c83050ada15645ff40498692355424c8495060a125c1f0813f029a13440fd81ad0092065c48040498ac215bc1404025800e0d2424a8499060a003401f84ef09c20344012804900a60f8409f8387029606b2029c007001a0094048404986920fa400940258a6e020a006c0830016001c2b6855911ee003401285391aaa01241bd810307f101260038083001623dc012800d069234f44a4894512a2242c0948499092a0d24182804b007e13bc270849b03f608044a189410b0601244a983e1070e020401780e301fe18cc30b4049808e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c45488c310a22eb444582c7016a201a143c58b084a2f1c68d42458b1611443d788b7112a1ac433886c3048a342468c8b710572229c28c88bb109a2eb44438297016a2012139c58b08be0f142b8846704e60a844488bdd0d5a2bdc14382a911090a8622882a0816b076c05a42a18aee162c21284d8850f0a1c40182c915e2212a143c14f05a22fd442542738aee162c1df8548821b16842cf810c84d701f40a3426381ca31f212cc0c318ed0676068819c84af032c65242438302016211cc0ed02fa0522108cbc5046d08360f984a0822f065c5bc40b58a4e303418d80b505aa092c108820d03d200bc08b8be4846f095c3618be90472173c46582430ba6146428b823684731b0c5f486b708aa08e212bc245048f141c579424588d2091211cc5d10b2608e2122c6c317ce1b0c5f484510d6e08e62e785b50ba2174c2a584d30a3216bc11c42438d862f9a11cc8cb046f22f4429867f116508d65378c7919c9075e0eb84cf170108ce2d984dc843b2a5454784b11511086e221868b1741082e1e285d483d71d0c10587dd04361edc36481eb054a208a10dc21b04161f7462d84530ef1086e386874304161f74018803708d22df462d815909f21de43e3835506f2190c57f420b856a1c32102c0ed02fe051a101c5950622144c1ab83c10cae0e5200bc0171a9107ee00b8bd68353005c0d441f5802e30ea0f8c017161907b600b8b4083d7005c1ea41e9802e095a0f3c017170506ae00b81aa83c3005c21e41df802e1aea0e9c01706cd074600b83648393005c1e441c5802e2cda06ec017163500be00b802e80ef005c03b408d841e16f45b7824b0486022404685350cda15bc06e41c18cea34ea0ddc9ff030628c209ec125021d033e09e80ce834b04dc6b7414b89e6052a0d0c0d11ac9066628c820a830b039c63e400d86560032082c2cb020905e60f08cb082ef0f3c686417388e22be2053c0c3014d05560c38c62829b11bc596414b89ca2ee2077c5b301dd01966788a608003049c000400586de00242ff8097000a003c03241458ff60aa415a87f28283005c0ad843d06d104ee2ce84c2826b137c27183aa8243039409186188233155c2ad841c820f1d6c157870082031cec15b870081d7017402d81ad01d503ee02e805b035903e637084550dd903ae028804b14f627f41c88a7681c70d2418184d081bb08cc28540d98d222e5410283b90a120d64672838101b20bd40038b1904a1033e63681ac81730e6c05e80b9077a022c2918cc68167182432580a9001e0c4a058c2eb06560bea04ec0310186179a04dc0170ad62dec5ad408394ea0b8c5354069824e0442033c017009a1d92032c03706de0ccc5de406393ea08b452b40538306289a00bc017019e1bd43a7403d8b360b3c4e540178566033c00b80e30fa5005e06787e5051a005c396806700ca0a4438b8017007a093c0dc89bb151500fe4f38221151900ee12a828880730d5422b8b34802f005c01d803f00ce01a401c8063093a02c42c580530106131426886fb01361e0c06e8b2b0eda02741fb84510d0a06e439a409d80ca01a409a409b8072014c033806900c6127404186fb09a213140588579002e162c032803b007e16fc2c280b301f61dc4228809b02420fec59584310cfe1db204dc58b077e0f145e3876f0d3a1a6a041c03900a6018c0588579002e162c01d803f050e1dec2638b710d7e037431f87830b4a1a6c2c28423172e1dba029c0cf0136014c26280630162131c04180eb00ca00ec01f806907ee027421885510f7103ae058806300a6131c262809b050e117c3dc40e9808a2e8a041c0630162014c26384c50106131c262801717ba1ab457b8b2b0201014e04d80170162162c03180e900a62cac3c686ff01661e6c22c80f90d09014e04d80170162162c03180e916e2174415c80eb078e02cc04e845100a61f7c387868503721d12029c065007600fc03380690cfe10c402983fa81d70ae400b87b9020a0af43b040e98af21afc06e863f0d3603a4383879f078a0482074c0dd078e02cc090871681bb15e401d803f0d7e1af431f85e90b4a2f24211845107ed026e058801708a6037404d80e9084610940758b2b0d8617ac58740eb807600fc3cd87890b0a2e5a074c09b002e02c406e845301d2033c3cd40e995fa2c24595409b81360ae41658106813703a406e845300c602c42bc80170b16127401d803f00ce01a4075809b098a134408c85a50b4e108c145813b19d20fea09dc0170b1615c466d4119802e02c42c5806300ca00ec01f80690d4a1a743438bc709b60efc08c83fb026b19fc218409b820e03a400b80dd026a1ac433886c316e20a1c04d4135802e02c42c58063077e0a1c09a812116e2026a090c6c10d7e1a1c31f81208137026c00b41358162018c00b84c70135041e074801700c602c406e858b0ba21b0435f86bd0d0e18fc5a186b1077e048426284c7050e041a090c579007600fc26d85a508460fec08cc5850e9d041e153882281d7005c058858b020e03ac2e8410788a60d5435e8b4319ea10e2075c01716e203aa082c20f053e095433f81db0b3e32ac1ff40eb841e114c00b835500c602c42bc858b05860a7c12a8143087219bc31f8cdb18ca1b8a074c0dd019e1c5a06ec063002e2f640a186a10d3e02c42c5857908a62cc45b88afb16220d54074879301d6) (ReplayFast.packedGroup 6 0x232003c55909c213bc00382f503fa002c1f58013002205840b585c916da0e2419c4011801607f40038135027e021c4e7823b01e605840b5893f11d6004403e853d137e2de40d28ca702f624b42fd80ed0c4a051c14a89a1022e2732079c1fd0025021e0fe8495092e35841a7808707cd00460fe83d9186e0f9a005c00705ea125424b849b0016017c0278051002226e44ac8b5f0f95005e2008596801707f400382f5002e34dc00581c4802f07f41ed80f303f613842ac85c9002e0cd41008495092e116422988c507aa230a100c55903fa13842e482ab066103ce4ac80f30a6e256a079c13503fa0f6c003895912a235846a8836d040225040fd81fd09c215642e48d5901e50f660fe800705ea2e641ec43db83fa25521eac4c7118104d62b381fd026908ee4e881fd88d20f5411d856d0ac20f6c0308b27195e07f407d847b0bc107f61ea801100a2013c27384e103fa15021edc3db047711a41fa41fd892a126c0fe823a87eb0f544ad83f50ac215bc6388b8687eb0044028804d0ac215b424a8497195e165c25d87ab0f4a1e9c26389d487df33dc14443eb89c2005c5be83ae87ab11a41ea43398672115422c877287cf265c172898a87b715b42ac800705ea349a1ecc4951a9a09121eac017075d08ee00382f5092a125c24f823a875f203c60b8c1a875b147c1d7439983920fe2168c3ad05a1032e24280cb090d0a0e29084f70732151212dc25b05050ebe2a383af0a8900a60148c6a850b168414241f5878a19340fa841a8347089c4fb40838346020a1e8c3ab13c50b4e5588aaf140e2ab41698a4c879f13945c843cd8972354a12ec05f00ba0a4412e4379809601441bc42338926145411943c9805a0c8a1e3c5770b490efe2c384a6877714341818587177d096e66f8288826b158409a41b7841e094204ec21304b606da021c04301390ede27184eb0a7d07460e882c687630f4468743ad83ca07bc54b43ab818627fa1d3c25503be0a8a09ac5590ade15b409a439f83fe06fa1cdcaa905ca2aea117c2a718ed085e1dc8521192e1d2a095c1b5045e085a07fc12b01fd0e5e52589ff030229d20c1c18314e50e561328cee87172b8451f840315ad0cd6414833501e50d9e2818366870f162c35c85a6870b15e42d34383878208421c0c07318550dfe1bf82e105be29721bfca6505ca297a1bec0db010901960328a668173035405c437b9472290c2588a3286f314841d8437395a2189c56b436f809601441d4436995ae2ba4550436789f6091211dc96f0f9508c6118823b09ed0d862ae8280853b0cb414e40b38cca02cc31040cb879a2c2a002c0cb000908fe045823e85c7048c17142f38b360bca14bc201052d05de1b08176835713d40d5405394be014c4fa405980b22aaa041c08314c508e603f823886cb14bc6858cd4847f08fc58f42ab856e0aac43e40cd818e0334503435d8192032c55843578cea07721a4cab9152e12c4557433d8bf2052219dc2df15550ce63c284530f850cd6229883885930bc4531409981321ffc22a87fc830728b40c189fa84530f1c223410598ce04141644225844a08a44f9419b8b56152c2d640198032066c0af433190c6115442f42f3859e2fc2163c02f03920bca004c373001102662298459100d003e04c82c713e2060c512400980120cc401b85f50bfe0dcc649800f17790cc62ff8c40813b02743018c2880af03440988056865f281c526817d146906ee0dd8a7480b308b402c431d863a2a5a17dc9ff13c601ec17d4321809e01da18ec3391ae90c562448ab286270c4c56f833115a50c4e19c832d15b50c2e525830793fe05f4518430596660dd217dc9e3143e025451842f985ca28dc527817d14190bc61728a6a85c7039408942db8a121a0a16bc03717790b4e1c88c8d0c1a0032168ca9903c62a9a164c51b005d0b1e04c818102fe27b2057ca49015e27f204acbeb01290aee5038391155d00161998004807f279401f409b8ade026a150c45319690a761c884ff0c1a0c5214bc4a5199e10ea013c0d1032a15541d2802684e727a41b78ac284bb0134027827e84a7088402c424b89ca137c6b44245886e205c159883c83b711d4224415d82ca298a09ac57307ea0bd4003410584ba057414e40898a52083c16581db053e04145b78089049502d609a8544807300e42338469048a02d444f82b51059091601c846908be232415a883a816b09145c7866f0c7e02d401c846904a621ec68e88cc84a709145c786710d6e00e45ee82b5108109161e2803908d222fc1e282b5106d02d605a83c50072119c44b845f117211a45b588be816b00e4233846908be163c463889d16d6233201cc253016a09141ed83c5077e156c233845f08a221b44378861052e00e42be851110e609cc43a4253816a091422f8469072e0f142b883bf08ce11442bf82a1052e22642808b8d16461acc35682b915ee173426b85190d2e213c1298bad11110a862a58593116a0a5e26a8b2516d6224a143c4c30fb502d62348467048a226c22f8469077e091405a86710d62231205ac3c508d21b0c45e846908be231423485930ba20ae42e6851917422dc42b883bf08a21f9c46588b310a62eb44478297016a2022139c4cd094d091622f846904e6119c1df8571078a091422882870d8617ac5e542879742162c2288b710b9a174428c82b9050e)) (q (ReplayFast.packedGroup 6 0x2c5a002caa714c6001c51a805914c600945538005000e28d4092800d131e05ac0b089e7149a01f401b8453156e005420081110c3a17f41508097140e02e41ae401588a2171400a4037801a298c0b589e702c2293403e8025027e052431583e90c022ab46538030800b298c0038a35024a0d2c1a3834f06822ac45568ab9155e0db40f98121144605ac00289e6806b2ac41c48a068063313c558402d93ce035c58b4015886612045ca8098801b298c0038a35156e062c0ca8197149a281c555807f001a01c4302400d82f6001c51a8ab7032a062c52681971556003400a8a97005a2acc09f8a07045a100463f80cd192a2ac2016ca07045a10040938403182a2abc31186210c6a182463f8055019a075455884af06490056027803103520054111800d000e28d455b818b149a03b40ca8a0702f600b4559812708062abc19f8ab1019a304463f402d956e065c0ca80150cea0034200818b149a281c03f8007146a03b40bd834b06822ac45578365191a11fc3028433067900560278ab7032e2aac0ca8a07031629340188037156600b40ee84af002a0d2c1a3834100ad00b601b8ab3009e00342008007146a2adc0c58a4d01da06545038045006205ec01681af03662a3401a81d91a522abc0d4807f06960d1c5588aad191a0bac2f24057955e2ac455682eb053900de55b818b149a001c51a80ed02f6049c01b8621021d00de0068401000e28d42018aaf00662ae40938ab7031629340768197032a281c018817b0c12011c01b833f156203345f78a8d0366015a01bc0ed032e05ec01b80578382043c30e85f908fe10cc11c4047940e0e341ce8c13019a2ac201bc02d03b20c8a019c343079a12e41e4400d956e062c526817b000e28d40768033156601a430e800d1562065450386210c1201fc06680a9076a011a006cab7032e2aac0ca8a0700ae00340278082801b003400ac0310351003602b817b000e28d455b818b149a03b40198ab300d218843258195140e01fc022803106520d341a2833f155a2abc01b82eb001a069400a838d095e0d240d7835708fe10cc613405782f6001c51a8ab7031629340768033156601a4310864b0c1218743088195140e01fc022803100ae0ca41a68345067e2ab4557803705d6069400a84af069206bc0ee8223014e01d44f34057956e11e406f817b000e28d40c58a4d01da00cc55980690c3a0ef41b5804680672adc0c58a4d032e2aac0ca8a07006205ec09f80a10066037c03b8321152e0904116872301760a545a9403382f62adc0c58195014200c40198051035100ce55b8195156203340038a350316281c0bd8aaf05a6015c19680b3006502861a5834706820b4a041ca97048208b439140478bfa184403a89e7196a011a03ac16b0aca288a023c047140d0166511826119dd00c602c800700620a2c0418ab680b3298c03a8059149901d60238a07146a00c40bd80ed00fe2adc0cb8aab027a1874038c5f9040901660c58ab680af0aec023c195156d00c6553803114c500ce1f48a22806301b403a807101ba2a5c0ff817b0062061c0b18189140e279c01f80588063001c51a81ff151a05ec0188395144500c6526802503fe2a3401a806d00ea01c406e8a970362011c02f817b02da05ac4f3803f00fa17141d7829304d6344c31582e90c02041412c8193140d00960038a3501da03941d08a4c800f009451180330262263c02b8277140e00c40c78bcf189e030406b826d1562279c5538129000e29340b28ab504f209d465b82d10bfe04342fa40078262015c018818f179e01bc6278ab101420094511898f197209b45538129140e035c4f3807b018200cc0738ab701ee03c46148223015617fc65b8257194e096455a836b155a00fc63e829707da184455c8007063902ae0128a23015600c2078c025144600c430380ab8c260cda050c38d05762adc65e8413063d00c602b8a070062064455b4031955600945118131035a313c06080d71562279c03d8031149a039c0c0829505be051c553862b04e218246478a96806301ec0508aab026203d40b28ab5196e0b7c2fd8aa70c0609c454b822d01562adc65e82ba804b0564553802504ea0cea012c159154e263c0788131031a063c576816b004a05b413c89e715662ad454b82d1025a011c018818f02622f3c62780c101a22ac45038b8b196d0636555815905be2a9a0acc0cf031a281c1368aab02c229341388a97045a05b40b589e7169e090c0ac803e866f061425f4145949a039c4f383b10c2633b40c28aa7028a311419b43b18bfe18a411742c984da0b221d0c16114450e2661a8cb685db0e74176433784ca0e7c54640b9874202e208ac1150b4210bc20d4205852a0812117c22f04d5056662f8159075d032e225846101950cce22a85ee844b21741588826821b0cdc196833315662abc556810d0401018e112806286fb049c0728c30805315dc3574007800e00a2141c00705050c5e003837c8463001c1184085800e0212155c0071a5d02e600380b884d3001c1344025800e00920f8c00703e10a3e0038b1884f7001c1ef4267800e332211dc00704cd085e00385808403001c1eb41fd800e2fea0fdc0070d29074e00381d2838b001c2b941a585d60c5a09ac007089d03ce27284ed0a7d02362c6828f0996169a043c00704f5004e1d883a88023085c2a3400b8a46) (ReplayFast.packedGroup 6 0x1ec03e87d5008a134403f87e080fb1a1c00582b900be018403e8083008a1342041c5170b62012c0048051009e0c4c26081eb0f96124427d820d01062b4c54e83930d1e08ac39382cb0ad1020e025800900a2013c020804d018e0e441c78a3915361a3c092822b0e5101f634685b10016012c0048051009e017c03084af09a201fc03e808315a60e3c028804f0042017c1b381c3048a33ac10c821c81070e442588a9c80fb01f4603407f898e12d403ec39115bd01ee03f87e680e30ae42da86c50bda1afc31f851700f601c415c805f00c212bc268807c80f70ae42c5807b0aee0e1c262807d8a8e0934173407b80a2013c3ea8385175e131426087e080d30ae42da86bf0c7e002c03487e700fa0144025800900f61f9c34487e10a0a0ae41378083009a066c10d842304161eba03ec28d0ea101a6005868900d2002c025800900fa022439580a50dd20b343b382af0e29022638a82cb055e1d9a03fc715056e00b203ec505057216d435f863f0d821a34005804b0012016c02f8577011201fc111807d04a213140028227096d022628b83870107131403e407f80162e9c15c85910a0a1a2424e804b0012013403e84c50436301c1e384b7072204b451d8d2100fe2a441f98acf0106191405840838c3617cc31e811280ff06f4316817880fb016c028804f00be151c4ed83b70462094203dcac507222b0203cc1010f3901de5e487b4803f2dc42e885930f4d002e00585bf003e178203ac255170d01ce1548b7106661d8a00fc075003d003e37486d916e61b82005c01f00e610dc2f0800f00ba016c025804d00c2175c03b81ad0dda002c23b84310f5e10944fc400b8dda0144027804b0f3a002c53682bf0e5d01de29287e100ba014402f806108f611f421887af0f3a1d44148842506220a3455f400f8ed2178429285d70fc201dc3e1800f08f611f43d7879d084a0f0410183b50a260c4466087850cc6315c3ea400f80ba016c025804d00be01840d686ed0032003a03bc05d00b60144025847502e606b437680910f3901d62eb825c80e710dc3f34071808a1f6a034c2b50e21007e02b804b00a20ea4034807101f6007c5aa875a803f0134025805107521b74057801f003a0a4c0af814d0f16012c02883a90a4a1e54363804f009a2bac3908a7b145e296c53b89fd039a072c196830f018e028c0854071809601441d48069086e1e7402b83d3020d01a602b82d901d50166233878680af10dc2f04055854e1daa023c4851696120a022c051009e1474606403f81b6027a01bc425171e114c3378b590cc219dc67c8404806b0f141f0841a80631d441548732805b00b4594887716ae2c02016c819008e00d40228861007e00dc42c803110de2cc40164045808a011e43c85df056a21da022c5cb18b6178201fc03716a2216201bc2a9006b21dc5ab8b7c806300c401f803508e2178201ac0310bc200dc4308869006221dc22c80350cfa2c3a01ac03f006e21840188877006a1fdc5ab874d0cb20d4c42181d3088900fe01885e1006221dc01b886108b200d422f822910d20ed456e8381189e2a0201bc0310e9a00fc01b8858807f2f540ad814118e2112a01bc03116e900d601881db0bc100c62318b5715e500b63fb8be116e2210c0448874802f168400b402781ae06b200bc09303e100560bd80fa80130024506805d00be0a42004c04d13de005c0138009002a27aa004c027002e013c0268a0303ca27bc092828b00a2284c02e805b00be1cf413f85a1078a10740fa83e907ca284450b832b005a277400480c90756045c002402d82d627fa013c02100be097c0df8a00804b0b940024017809a27bc0288a130806005c50a401597ee0b8a008c1e501d1003615882b30fe9001e0ba83f102e10016008800d14c600540038005065e034405640159446298c003800500220cbc51a8a4d02fe2aac0d08aa704c6183c30d82e30802298c0038a35000a00445268ab7065e03440068c9f035a2acc0398c19004e2aba008cab702ba2ad400a8a63000e28d40068cb902c2058c51189e7024603f430a8601004a281c03d80c3071232d404a8c9315620dac01f8aad189e0e0414b81c705fe0042012ca63001a057455a8c9f173e2acc2448ab0802b0094531400594c6001c51a80051566049c012801514462adc0188403155e00dc55a8045149a058c0ce89e7005a00d2022ca63000e28d40028ab3024e009400a8a2301fa183c31286030062100c5578401156e003402284810866052411c807919b2281a01bca63000e28d40028ab30062100c5578ab702ca29340238045006e1812023ca6302de279c0b28a4d00fa001c51a8005156600c42008ab7002a288c0128127001a12042198149197e03f2022c3a5008d00de531816f13ce05945268015144600940028ab30c2217e407f82a504d500c600a8a2314c60014559800706fa28d200aca63001a04dc00a8030805b298c06f8007146a10042018aaf067e0e7417682ef19010056531816d156a0c54002ca63027e00346278005156a298c0b789e702ca29340b68a23002a2a9c0c286150c02183c312802506ba08ba00aca63000a2ad40b78165000e28d4006816d1446048c58b80c108d20512002ca63027e0034627800514c600340168ab1156e0dc400a8409006e281c15d8c24806f298c0068c9e802b298c002800d0492))) (q (q (ReplayFast.packedGroup 6 0x347c3af401185820af43688af10da9002e00185cb0022006415c82c10015006600880190dc22a04000805b00c211842208379077900660088143000608442a78bdf086e1bb2008c1430006014402681a702a2053c15c801116a61d8c20c83830ebd00460d3815102862a0423480030022005e15487c2801f1704007401185520ae410882d503321cba007c2a90f39000e0078003000200443f18051009e14dc2604011801e1fac00180010bc214cc29b802100be161438e81bf0eaa12a4146864f0fad003e02480030bbe00260188009054a1da2004c2b30061000e000805b00c2000c0088c0b0032104400083b900a2012c0b9823d002211441d9885700c2149402f84d1006e01742188051009e00243dd87bf084a178a004c0610a4a017c268803700960024028804f009a005c00e837b00461094007878100521f4201bc52500960024028804f009a1ebc3d386df0f4a1e84112837b005305f45ec401d80ba016c02f8061003a122c33c8b430bd200a45c780770f8500a63c28bc90eed00763d787a10df2089200cc001047a017464a801100a2012c0b980010772141442b8525082208f41c684510b7200241d980550a76131400280370506005c10480190f5e1e8411287ab0df214043508b6b0aee109c5ee84290d3e1ad42d38653046607bc02183768033165400c87c30f7e1dcc2808425005100660258009009a00643c28781084a007451e40378002014402581730772141402a853b000a08f429585b900820c5c4f286fd0e121c1401b871480ab141468b80418042017c0df40238f5e10943f340178f761df43f087a716e61f6a008c0510096005c0b9823d002200041d983b910ae1e143d787c3067200663358b8e802f004402580091a821e745c286ed014a19d439740118a4a012c00480010766016c028804f009a0184008823d029a16641e283bd012617642118017154228fc56b848b0cf619e431f8b430bd22f2400c80230f2a1e6425984b1078d008e1c986a9087215342a7817d0dca1ba425885a48033017402d805f00c21eec3df87b5096615dc5e140178b7e012c004805d00b6013402f806108aa03e43c780a50e4a2d2462880190615004600885250002017403087a70862005c2bd878b004611543d08c4d0ebe0ab439e402386d6012c0048051009e0104026805f154228fc56b836915c20c34184853b01c6049c0028ad1018a078c16b40178022000402d8061077a0894208845900e10046000805d0802005c64a8010803b122c33c8b430df21fa40be86d8802f1004000805d192a1154000805d00a2013400b8a39147a2904518801d0a4a000402e805b00c20ef402a8d01189d005e22a85bf0a4a000402d8061002e100c5718023077a01546268107062215a202ac7bb06221e3a011c4710af60ce200bc051009a2b542128ad9002e2ed200ec47d189d005e00a86e908ea1efa008c051009a0e2a001c0550f8a01a43f784550022274c00083b3003a008c02c858700ea1ec41e280030846005a001c7b10fd615dc22a8003098a014437c848b0f0e19ec33c83030c7e2d0c1b985a50a9e1aa203ac00100aa1f1403487ef002211540288ad7009a28fc1d9840108062b9c37c847f0af61e1a02cc45500ba01843f580590f6210c4691405980be018400184d10a6204ea001c051009e000c1b487e280231d5403487ef0afe004402a87c500b200041d98467077e1e1c17a83051719016602a87c500d21fbc2bf801100b21f8c22a8001003a008c262853b0fd6163423380390b0e1e1c280808100521ec421184e9002d0166028804f099a1302008c05500d2000402c87ef0f8a11543eb8bc90d5a2d64359863f0d6a194c24886cb009600241d9805b00a2013c026805f00c20dac1aa837506ee2e3c1de82f701861ec45a587eb0fc613442c684c70b4e0dec0778aa3024a0042034c0550f8a01a4234802100be2eec38e81bf0eaa1f5c0dc8a9280d3114c2e3878680ab01e4000805507721e1c034847308b2117c038c00100ba313c541406997520156000805b00c20ef42ee80cb0e3a056c02a40498b360b3c03a400180020972009c731057a1c7a005c05d00b6017c03086ef0da20124125828f057a1b52000c00b000201a400988570f39004e009806900f6002c5c2807080f7002c03cc8570fdd01c602e805b035a01c2034c01300d20ad438e4071809601445e040698016017c0308525075a017c02d867504a10006009800b00ba0144025804d00c20dbc290857b1a1e02d41a8836300d201c42928477022e10c45da805d00c210c41c6804b0012014402682250f561e843d385770d4229fc53e869f146229e4063808d000101c62bd805d00b6012c026805f00c21fac3c387c50aee2dcc22b811717121ec4356847916b21bbc183843880d3012c0288521016a0dbc42b805d00a2013403087ef08ee045c2188bb50f5d004e005804b05720144034836f0a4215ec68780b506a20d8c42b80130fce2fa42c586bd16861f0c15c805d0096013419c81170ca20b143d7814308f20c2c3764013857215ec02580511a1e0d8c29080710096014468783630af60ae45f48577002613142c586bf0c7e169c03c82b50df901e6598828d0e7d01c63df878116622dc42e88589050d01a600588570016012c00482b900be018403c85b50d821af4346806900e2) (ReplayFast.packedGroup 6 0x12c00a8017001e00940258d2d01b22602007c04b0002025400a800f002e015c17280051a5a2a0a00bc0570096005c067898101b2003c541401780962b24565848501b2003a009c0510096004c0aa80951a56022c1e1401380962d44000805700a2012c0098cd31766001463682f08027015c1e1801f00bd00060258b510001003e02a82b101050026004801d07da0712005c00f081e120a000c017009a016c02c859b012214ac2dc8001167e3184575807100ee00dc02e84531a2a01d4039828d00162a040678ac6801701141e2800b14d2313c013805307da021c01a400b878a08ec13683e3083500062cd80910a5616e423b85d70002175c23b80130b36095414d800b042e0fb410a8213175a2fb40b283ff02d2054c018801900060c6c20b40138bae004c12a84770b36008400d83ff03ee0a6c0db800b0055006e12a8041053e006c021802b1a0500861ad85d70026095423b859b0a5616e42728213041e002c01580850052150c1ce84bd04b6008401840298a6e00a2015c06f00d631b412482f3025e047c0158bda8053083c2cd814b068600cc01e80290075004e23b859b0a5616e41ac83b904ce1424155846705b633941808c791a1e0c9c0eb80130a8600cc01e802f0075004e07081b6800301c403b8075084a345402e8b7f06b2119c1dc8267176e0d7c16d804f05fa15e4009806304f6080411f81b502560004687808d0a85016e026852b0ce6012a02cc2a5054e0182026c091002e012c02682cf15e2016403c800d00d20afc127805b1a5a033c03e828d1549016e02c8069049e297c671807900fa2da45e6404d8d022bc402d800d014a0afc1678255011227dc6968a05049e01ec026806080b72bc402d82b100fd013600680a5057e088c146806d009a033c63680bd13ed01360268a6480db00340528223039e01b45058bf914d101b60678c6d1a69019e5358261143d010e2ab83ef0085003600b800c80ab020402a406587a20bea031c3c10b1e0a2414081090516101c323810280bf024c06983ce80ab017c229806480a709cc55e405195e2012a018c03106fe014409c804b18ce0e7c00b82e113be286c528822104ca0182028c03106fe014c1e58051012e0b8404c89de80a300c400b82e100a20a54522405380962c0c0478af100aa00c41bf8b5105c2277c148806d03fe07e405b8a5113ea014c031825280ab00c41bf8133002e0b844ef8067052207fc528804b0442053c5788055057e016a033c03105c2251c033837e81330884528409783fe0a42033c00702e205d41ee82688063297c4f0821f002e0dfc0188a1d009601846338265073e294a018ca5f13c2087c00b837f02720a440258c6d03f22d445788d4514b2068c02d400d801a019a00bc2b30122005c040809700962d440184097802e024402582b3056a025c0168081102a2f743568b590d46050c5f64097802e0acc15a8810802f024402582b3056a205422a809508ce005c02b8ae701b2121200bc7f1012e005c405409784460afc69c8d2d019e0b3c1cd408188b20202018c09105660ad440a8811103a1fc41aa82c316ee2cc42e88671006102565a8804a812302440254093879e2d34079408981122eac151409188be005202ec05d056a207a046c58704f9022610780be801b10dc0064083886e0cd2040c437066101fe21b884480fb10dc435407b886e20fa03cc437116501de21b888e80eb10dc4434073886e216a038c437111501a621b884880cf10dc3fc4065886e21c2030c4371035017e21b886280bb10dc43e405b886e203202cc4371069015621b87f480a310dc412404f886e2232026cbf91411012e21b83ae803313d410a8213003101264f1821f0009005e28f8016808f04bc5f18170803f13cc00f4045878a0452021c55706c1005e67e8509002d0106167801b026900de23382348063153c21a402f98da00a610380668047120c24284131a1d00860988c4e803f13b427280d503f500060008398803b00040e8401b80020e9a00cc001058d005e000809a802b00040f64013800207a2008c0010355003e00081e0801700040ef400980020722001c02f000310dc12e80010016000c2e585e1001e0044166800880231b4c15886ce801f0174025804d02f6313c185400b801e002c008873302b61cfc22a84530ea22bd439b40118022002c22882468023002c00780110af6000c2e5800100ba008402f81bf0012056c0a78c4f090a0eec15987190faa06e452a40118672056c3b484590ead003e15282a70ded002e008814f02a2002c0a180030026003c00b8762801f003c3b48073008a208a007c2bd055208dc1c186710f5e11e40074013801600440cf801308d2141c000805d00be0a44032853d16010046008800b0286000c2e5804f002a1b8402386e516e21af42f78b430dda10e42c2835508d61b6200ac15b0daa0a9c367401380ba016c64c401180ba016c0bd81ad02f6002c00185cb00a2012c0268011087e056c0c182b905ba0e8c001800107662ff428b8511091e1e5433b846d15ee007a008c00b002205ec00185cb00021214027804707662ff4288848f0af61eec692877c80230b0c001400b80162a1454080030b9611a42f0400b802a017402d800b02ca0044566818903590046001801102a2053c15c85cb00a2013c16082bd00261d8c00d841f0eb6)) (q (ReplayFast.packedGroup 3 0x4640468a86800b003c000804b00ae02540068013000a001c0678cb902ca0f0c08e83cf069a079c17c40078002025400780110096005c01c8057001a004c2db801907860c2c10a83cf010e00fc00340198002003c02b801302ce05a400c804900c900660008095001e005c02b82c88013000c24184850b420c6400440178002015c0068013009600541cb8169006100560b283ca8023000402b80950026012c626801718ce004400c8d2d0029006600681bb150a008c1dc8484802f015c02585b7002a34b45428057001a12141dc826706b2008c14c830a802b015c0028b95090a0b944c080cf1595003e0008057012a) (q (ReplayFast.packedGroup 2 0xe5c005815b02a6120c2428003082a05dc1f68216800b012c00380910009001e0ab8215078500160258001012a09540028d2d19c6003c008803900ae004c2db8ce1000e09e404380470b0e046c355809d00122a12003c04b04aa338c5b48d2d0072015c006830b150a29ac0b3848300ce07f4142802d07c6) (ReplayFast.packedGroup 0 0x258af10096000404a8007001a004c02b800f000a319c00a81bb150a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17949 : (runProg 6 (evenMask 217) (s17949,get4 s17949 0) p17949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h47 h48 h64 h78 h86 h90 h91 h96 h106 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17949 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5010,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),(R Z6958 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2189,Z3376⟩,⟨⟨(R u65 Z202 65),Z5536,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1389 91),(R (R Z7483 u16 16) u47 47),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2449 u112 112),Z3763⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z6090 u47 47),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,(R u106 Z1749 106),(R u53 Z2761 53),(R Z4148 u86 86)⟩,⟨⟨Z719,(R Z6448 u64 64),Z719,Z719⟩,Z1971,(R u57 Z2955 57),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5104 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1093 30),(R Z7094 u64 64),(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2241,Z3427⟩,⟨⟨Z281,Z5719,Z281,Z281⟩,⟨(R Z1498 u94 94),(R Z7629 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2582,Z3860⟩,⟨⟨Z546,Z6186,Z546,Z546⟩,Z1814,(R u120 (R u117 Z2835 117) 120),Z4212⟩,⟨⟨Z749,Z6586,Z749,Z749⟩,Z2012,(R u121 (R u91 Z3041 91) 121),Z4592⟩⟩,⟨⟨⟨Z88,(R (R Z5191 u86 86) u124 124),Z88,Z88⟩,⟨Z1176,(R (R Z7291 u47 47) u64 64),Z1176,Z1176⟩,Z2330,Z3619⟩,⟨⟨Z334,Z5826,Z334,Z334⟩,⟨(R u32 Z1562 32),(R Z7717 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2663,Z3884⟩,⟨⟨(R u68 Z592 68),(R Z6294 u16 16),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1853 68),(R u120 Z2907 120),(R Z4291 u90 90)⟩,⟨⟨(R Z913 u86 86),(R Z6662 u47 47),(R Z913 u86 86),(R Z913 u86 86)⟩,(R u57 Z2095 57),(R Z3179 u64 64),Z4642⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5360 u90 90) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u30 Z1300 30),(R Z7430 u16 16),(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u78 Z2383 78),Z3719⟩,⟨⟨(R u68 Z379 68),Z5994,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z7845 u64 64),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R u117 Z2738 117),Z4092⟩,⟨⟨(R u78 Z679 78),Z6370,(R u78 Z679 78),(R u78 Z679 78)⟩,(R u117 Z1909 117),(R u121 Z2936 121),Z4390⟩,⟨⟨(R u4 Z973 4),(R Z6784 u16 16),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u106 Z2173 106),(R (R (R Z3313 u96 96) u112 112) u124 124),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5054 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1023,Z6983,Z1023,Z1023⟩,Z2220,Z3386⟩,⟨⟨(R u65 Z212 65),(R Z5563 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1393 91),(R Z7500 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u48 Z2465 48),Z3782⟩,⟨⟨Z493,Z6106,Z493,Z493⟩,Z1771,(R u120 (R u117 Z2782 117) 120),(R Z4160 u86 86)⟩,⟨⟨Z734,Z6474,Z734,Z734⟩,Z1975,Z2999,Z4518⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5130 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R Z7193 u16 16),Z1137,Z1137⟩,(R u48 Z2261 48),Z3445⟩,⟨⟨Z303,Z5730,Z303,Z303⟩,⟨(R u32 (R u30 Z1504 30) 32),Z7656,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,Z2608,Z3866⟩,⟨⟨(R u4 Z560 4),Z6210,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1818,(R u117 Z2845 117),(R Z4243 u124 124)⟩,⟨⟨(R u78 Z785 78),Z6614,(R u78 Z785 78),(R u78 Z785 78)⟩,Z2025,(R Z3075 u64 64),(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5266,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1180,(R (R Z7304 u16 16) u47 47),Z1180,Z1180⟩,Z2344,Z3635⟩,⟨⟨(R u4 Z346 4),Z5837,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1573,(R Z7729 u64 64),Z1573,Z1573⟩,Z2670,Z3954⟩,⟨⟨(R Z621 u14 14),(R Z6306 u16 16),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u68 Z1860 68),(R u120 Z2911 120),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z917,(R Z6686 u64 64),Z917,Z917⟩,(R u121 (R u106 Z2117 106) 121),(R Z3209 u94 94),Z4674⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5370 u90 90) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u91 Z1370 91),(R (R Z7441 u16 16) u47 47),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u106 (R u78 Z2393 78) 106),Z3727⟩,⟨⟨(R u1 Z395 1),Z6010,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1659,(R Z7851 u64 64),Z1659,Z1659⟩,(R u117 Z2743 117),(R Z4112 u124 124)⟩,⟨⟨(R u78 Z687 78),Z6386,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u117 Z1917 117),(R u121 Z2940 121),Z4416⟩,⟨⟨(R u4 Z982 4),(R Z6836 u47 47),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u106 Z2177 106),Z3331,(R Z4727 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5076 u86 86) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),(R Z7015 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2230,Z3413⟩,⟨⟨Z225,Z5672,Z225,Z225⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z7556 u64 64),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,(R u57 (R u53 Z2512 53) 57),Z3806⟩,⟨⟨Z515,Z6138,Z515,Z515⟩,Z1782,(R u53 Z2817 53),(R Z4172 u86 86)⟩,⟨⟨Z738,Z6502,Z738,Z738⟩,Z1984,(R u57 Z3010 57),Z4530⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5142 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1157,(R (R Z7201 u16 16) u64 64),Z1157,Z1157⟩,(R (R Z2293 u112 112) u124 124),Z3493⟩,⟨⟨Z321,Z5745,Z321,Z321⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z7677 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,Z2623,Z3875⟩,⟨⟨(R u68 Z577 68),Z6226,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u4 Z1828 4),(R u120 Z2891 120),Z4252⟩,⟨⟨(R u1 Z814 1),Z6630,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2029,(R u57 (R u53 Z3116 53) 57),Z4620⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5290,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z7399 u16 16),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2348,Z3651⟩,⟨⟨(R u68 Z365 68),Z5958,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1593,(R Z7814 u64 64),Z1593,Z1593⟩,(R Z2716 u124 124),Z4056⟩,⟨⟨(R u78 Z629 78),(R Z6326 u16 16),(R u78 Z629 78),(R u78 Z629 78)⟩,Z1871,(R u57 Z2922 57),(R Z4308 u90 90)⟩,⟨⟨Z940,(R Z6698 u64 64),Z940,Z940⟩,(R u121 Z2125 121),(R (R Z3234 u47 47) u64 64),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5395 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 Z1375 91),(R Z7456 u16 16),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2441,Z3739⟩,⟨⟨(R u65 Z415 65),(R Z6026 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1700 65),(R u117 Z2748 117),Z4120⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z6402,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,Z1939,(R u121 Z2944 121),Z4482⟩,⟨⟨(R u4 Z989 4),(R Z6917 u16 16),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u106 Z2181 106),Z3351,(R (R Z4905 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5085 u86 86) u90 90) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1081 30),(R Z7036 u64 64),(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2237,Z3420⟩,⟨⟨(R Z253 u14 14),(R Z5684 u124 124),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1487,(R Z7587 u64 64),Z1487,Z1487⟩,(R u121 (R u117 Z2550 117) 121),Z3840⟩,⟨⟨Z532,(R Z6158 u47 47),Z532,Z532⟩,Z1802,(R u53 Z2821 53),(R Z4184 u86 86)⟩,⟨⟨Z742,(R Z6530 u64 64),Z742,Z742⟩,Z2005,(R u121 Z3037 121),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5170 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1163,(R Z7277 u64 64),Z1163,Z1163⟩,(R Z2319 u47 47),Z3501⟩,⟨⟨Z329,Z5795,Z329,Z329⟩,⟨Z1553,(R Z7687 u64 64),Z1553,Z1553⟩,Z2649,Z3880⟩,⟨⟨(R u68 Z586 68),Z6262,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u4 Z1837 4),(R u120 Z2903 120),(R Z4270 u90 90)⟩,⟨⟨Z882,(R Z6650 u64 64),Z882,Z882⟩,(R u120 Z2059 120),(R u121 (R u117 Z3142 117) 121),Z4630⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5337 u90 90) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7414 u16 16),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u48 Z2362 48),Z3684⟩,⟨⟨(R u68 Z372 68),Z5974,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1598 91),(R (R Z7831 u47 47) u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u53 Z2728 53),Z4076⟩,⟨⟨(R u78 Z634 78),(R Z6342 u16 16),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u117 Z1900 117),(R u121 Z2932 121),Z4378⟩,⟨⟨(R u91 Z958 91),(R Z6710 u64 64),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u106 Z2166 106),Z3258,(R Z4698 u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z5416 u90 90) u124 124),Z175,Z175⟩,⟨(R u91 Z1384 91),(R (R Z7473 u16 16) u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2445,Z3759⟩,⟨⟨Z436,Z6050,Z436,Z436⟩,(R Z1734 u42 42),Z2753,(R Z4136 u86 86)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z6430,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,Z1949,(R u57 Z2948 57),Z4493⟩,⟨⟨(R u68 Z1004 68),(R Z6941 u16 16),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u106 Z2185 106),Z3359,(R Z4950 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5021,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1013 68),(R Z6970 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2198,Z3382⟩,⟨⟨(R u65 Z206 65),Z5540,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1390 91),(R (R Z7485 u16 16) u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2450 u112 112),Z3776⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z6094,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,(R u106 Z1755 106),(R u53 Z2762 53),(R Z4154 u86 86)⟩,⟨⟨Z722,Z6450,Z722,Z722⟩,Z1972,(R u121 Z2977 121),Z4506⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5110 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,(R Z7117 u64 64),Z1129,Z1129⟩,Z2242,Z3428⟩,⟨⟨Z295,Z5720,Z295,Z295⟩,⟨Z1499,(R Z7632 u64 64),Z1499,Z1499⟩,Z2585,Z3861⟩,⟨⟨(R u4 Z548 4),Z6190,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1815,(R u120 (R u117 Z2836 117) 120),Z4220⟩,⟨⟨Z750,Z6602,Z750,Z750⟩,Z2014,Z3072,Z4598⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5205 u90 90) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1177,(R Z7292 u64 64),Z1177,Z1177⟩,Z2334,Z3620⟩,⟨⟨(R u4 Z335 4),Z5830,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1563 32),(R Z7720 u47 47),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2665,Z3885⟩,⟨⟨Z599,(R Z6298 u16 16),Z599,Z599⟩,(R u68 Z1854 68),(R u120 Z2908 120),(R Z4293 u90 90)⟩,⟨⟨(R Z914 u90 90),Z6666,(R Z914 u90 90),(R Z914 u90 90)⟩,(R u57 Z2102 57),Z3205,Z4644⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5361 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1302,(R (R Z7433 u16 16) u64 64),Z1302,Z1302⟩,(R u78 Z2384 78),Z3721⟩,⟨⟨Z387,Z5998,Z387,Z387⟩,⟨(R u32 Z1611 32),(R (R Z7847 u47 47) u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u117 Z2740 117),Z4102⟩,⟨⟨(R u78 Z680 78),Z6374,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u117 Z1911 117),(R u121 Z2937 121),Z4392⟩,⟨⟨(R u4 Z976 4),(R (R Z6792 u16 16) u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u106 Z2174 106),Z3317,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5057 u86 86) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R Z6989 u47 47),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2222,Z3388⟩,⟨⟨(R u65 Z213 65),Z5564,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1394,Z7501,Z1394,Z1394⟩,(R (R u48 (R Z2475 u47 47) 48) u64 64),Z3787⟩,⟨⟨Z500,(R Z6110 u16 16),Z500,Z500⟩,Z1773,(R u117 Z2784 117),(R Z4166 u86 86)⟩,⟨⟨Z735,Z6478,Z735,Z735⟩,Z1976,(R u57 Z3000 57),Z4520⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5136 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R Z7197 u16 16),Z1141,Z1141⟩,(R Z2266 u42 42),Z3446⟩,⟨⟨Z304,Z5738,Z304,Z304⟩,⟨(R u30 Z1505 30),(R Z7659 u64 64),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2610,Z3868⟩,⟨⟨(R u4 Z561 4),Z6214,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1822 4),(R u117 Z2846 117),(R Z4244 u124 124)⟩,⟨⟨(R u78 Z786 78),(R Z6618 u47 47),(R u78 Z786 78),(R u78 Z786 78)⟩,Z2026,(R Z3077 u64 64),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5277,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1181,(R (R Z7306 u16 16) u64 64),Z1181,Z1181⟩,Z2345,Z3641⟩,⟨⟨(R u4 Z347 4),(R Z5866 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1590 91),(R (R Z7731 u47 47) u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2675,Z3970⟩,⟨⟨(R u78 Z626 78),(R Z6314 u16 16),(R u78 Z626 78),(R u78 Z626 78)⟩,(R u68 Z1862 68),(R u57 Z2914 57),(R (R Z4303 u90 90) u124 124)⟩,⟨⟨Z924,(R Z6688 u64 64),Z924,Z924⟩,(R u121 (R u106 Z2119 106) 121),Z3211,Z4676⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5371 u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u91 Z1372 91),(R (R Z7443 u16 16) u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u78 Z2394 78),Z3733⟩,⟨⟨(R u1 Z396 1),Z6014,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u1 Z1663 1),(R u117 Z2744 117),Z4114⟩,⟨⟨(R u78 Z689 78),(R Z6390 u47 47),(R u78 Z689 78),(R u78 Z689 78)⟩,Z1924,(R u121 Z2941 121),Z4420⟩,⟨⟨(R u4 Z984 4),(R Z6900 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u106 Z2178 106),Z3337,(R Z4728 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5077 u86 86) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R Z7021 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2233,Z3415⟩,⟨⟨Z228,(R Z5677 u124 124),Z228,Z228⟩,⟨Z1447,(R Z7563 u64 64),Z1447,Z1447⟩,(R u57 (R u53 Z2518 53) 57),Z3823⟩,⟨⟨(R Z517 u27 27),Z6142,(R Z517 u27 27),(R Z517 u27 27)⟩,Z1787,(R u53 Z2818 53),(R (R Z4178 u86 86) u124 124)⟩,⟨⟨Z739,Z6506,Z739,Z739⟩,Z1990,(R u57 Z3011 57),Z4534⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5143 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1158,(R Z7226 u64 64),Z1158,Z1158⟩,Z2295,Z3495⟩,⟨⟨Z323,(R Z5750 u124 124),Z323,Z323⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z7681 u64 64),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,Z2633,Z3876⟩,⟨⟨(R u68 Z580 68),(R Z6232 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1831 4),(R u120 Z2899 120),(R Z4260 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6634,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2030,(R u57 (R u53 Z3122 53) 57),Z4626⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5310 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1242 57),(R Z7402 u16 16),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u48 Z2350 48),Z3675⟩,⟨⟨(R u68 Z366 68),Z5962,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1594,(R Z7822 u64 64),Z1594,Z1594⟩,(R u53 Z2721 53),(R Z4060 u90 90)⟩,⟨⟨(R u78 Z631 78),(R Z6330 u16 16),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u53 Z1874 53),(R u57 Z2928 57),(R Z4310 u90 90)⟩,⟨⟨(R Z941 u27 27),(R Z6700 u64 64),(R Z941 u27 27),(R Z941 u27 27)⟩,(R u121 Z2126 121),(R (R Z3235 u47 47) u64 64),Z4686⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5405 u90 90) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z1377 91),(R Z7457 u16 16),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2442,Z3741⟩,⟨⟨(R u65 Z418 65),Z6030,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1706,(R u117 Z2750 117),(R Z4124 u86 86)⟩,⟨⟨(R u78 Z700 78),Z6406,(R u78 Z700 78),(R u78 Z700 78)⟩,Z1942,(R u121 Z2945 121),Z4484⟩,⟨⟨(R u4 Z990 4),(R Z6933 u16 16),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u106 Z2182 106),Z3352,(R Z4907 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5086 u86 86) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1087 30),(R Z7070 u16 16),(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2238,Z3422⟩,⟨⟨(R Z254 u14 14),(R Z5705 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1495 u94 94),(R Z7617 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u121 (R u117 Z2551 117) 121),Z3854⟩,⟨⟨(R u91 Z535 91),(R Z6174 u16 16),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1803,(R u53 Z2822 53),(R Z4186 u86 86)⟩,⟨⟨Z744,Z6570,Z744,Z744⟩,Z2007,(R u121 (R u91 Z3038 91) 121),Z4546⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5171 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1164,(R Z7282 u64 64),Z1164,Z1164⟩,Z2320,Z3505⟩,⟨⟨Z330,Z5809,Z330,Z330⟩,⟨(R u32 Z1556 32),Z7701,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2659,Z3881⟩,⟨⟨(R u68 Z587 68),Z6266,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u4 Z1838 4),(R u120 Z2904 120),(R Z4272 u90 90)⟩,⟨⟨Z885,(R Z6652 u64 64),Z885,Z885⟩,(R u120 Z2072 120),(R u121 (R u117 Z3148 117) 121),Z4632⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5338 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1279 121),(R (R Z7420 u16 16) u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u106 Z2379 106),Z3689⟩,⟨⟨(R u68 Z373 68),Z5978,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1599,(R Z7832 u64 64),Z1599,Z1599⟩,(R u53 Z2729 53),Z4078⟩,⟨⟨(R u78 Z635 78),(R (R Z6346 u16 16) u64 64),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u117 Z1903 117),(R u121 Z2933 121),Z4380⟩,⟨⟨(R u91 Z961 91),(R Z6712 u64 64),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u106 Z2167 106),Z3259,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5417 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1386 91),(R (R Z7476 u16 16) u47 47),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2446,Z3760⟩,⟨⟨Z440,Z6070,Z440,Z440⟩,(R Z1736 u42 42),(R u53 Z2758 53),(R Z4142 u86 86)⟩,⟨⟨Z705,(R Z6438 u47 47),Z705,Z705⟩,Z1961,(R u57 Z2950 57),Z4494⟩,⟨⟨(R u68 Z1006 68),(R Z6942 u16 16),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u106 Z2186 106),Z3372,Z4977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5027,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),Z6973,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2210 u47 47),Z3384⟩,⟨⟨(R u65 Z207 65),Z5551,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1391 91),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2451 u112 112),Z3778⟩,⟨⟨(R u106 Z470 106),(R Z6098 u64 64),(R u106 Z470 106),(R u106 Z470 106)⟩,Z1761,(R u120 (R u117 Z2780 117) 120),(R Z4156 u86 86)⟩,⟨⟨Z732,Z6462,Z732,Z732⟩,Z1973,(R u121 (R u106 Z2978 106) 121),Z4508⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5113 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,(R Z7173 u16 16),Z1134,Z1134⟩,(R u48 Z2248 48),Z3441⟩,⟨⟨Z301,(R Z5722 u124 124),Z301,Z301⟩,⟨(R u32 (R u30 Z1501 30) 32),Z7634,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2602,Z3862⟩,⟨⟨(R u4 Z554 4),Z6202,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1816,(R u117 Z2843 117),Z4224⟩,⟨⟨Z752,Z6606,Z752,Z752⟩,Z2021,(R Z3073 u64 64),Z4600⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5206 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1178,(R Z7295 u16 16),Z1178,Z1178⟩,Z2336,Z3632⟩,⟨⟨(R u4 Z340 4),(R Z5835 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1568,(R Z7722 u64 64),Z1568,Z1568⟩,Z2666,Z3886⟩,⟨⟨Z615,(R Z6302 u16 16),Z615,Z615⟩,(R u68 Z1857 68),(R u120 Z2909 120),(R Z4294 u90 90)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z6678 u47 47),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u121 (R u106 Z2112 106) 121),(R Z3207 u94 94),Z4648⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5367 u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u30 Z1305 30),(R Z7435 u16 16),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u106 Z2391 106),Z3722⟩,⟨⟨(R u1 Z389 1),Z6002,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z7848 u64 64),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,(R u117 Z2741 117),Z4104⟩,⟨⟨(R u78 Z682 78),Z6378,(R u78 Z682 78),(R u78 Z682 78)⟩,(R u117 Z1913 117),(R u121 Z2938 121),Z4404⟩,⟨⟨(R u4 Z978 4),(R Z6805 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u106 Z2175 106),Z3319,(R Z4722 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5071 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1062 117),(R Z6991 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2224,Z3390⟩,⟨⟨(R u65 Z214 65),Z5575,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1407 32),(R Z7511 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),Z3789⟩,⟨⟨Z506,Z6114,Z506,Z506⟩,Z1777,(R u117 Z2785 117),(R Z4169 u86 86)⟩,⟨⟨Z736,(R Z6482 u47 47),Z736,Z736⟩,Z1977,(R u57 Z3001 57),Z4522⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5137 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,(R Z7198 u16 16),Z1146,Z1146⟩,(R u106 Z2270 106),Z3488⟩,⟨⟨Z306,(R Z5740 u124 124),Z306,Z306⟩,⟨(R u30 Z1507 30),(R Z7666 u64 64),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2611,Z3873⟩,⟨⟨(R u4 Z566 4),Z6218,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u4 Z1825 4),(R u117 Z2847 117),Z4246⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6622,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z2027,(R Z3078 u64 64),Z4614⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5283,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,(R Z7342 u64 64),Z1182,Z1182⟩,Z2346,Z3644⟩,⟨⟨(R u4 Z353 4),(R Z5872 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1591 91),(R Z7791 u47 47),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u120 Z2693 120),(R Z4050 u86 86)⟩,⟨⟨(R u78 Z627 78),(R Z6318 u16 16),(R u78 Z627 78),(R u78 Z627 78)⟩,(R u68 Z1863 68),(R u57 Z2917 57),(R (R Z4304 u90 90) u124 124)⟩,⟨⟨Z930,(R Z6690 u47 47),Z930,Z930⟩,(R u121 Z2121 121),(R (R Z3232 u47 47) u64 64),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5387 u90 90) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1373 91),(R Z7454 u16 16),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2438,Z3735⟩,⟨⟨(R u1 Z398 1),(R Z6018 u47 47),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1689 65),(R u117 Z2745 117),Z4116⟩,⟨⟨(R u78 Z691 78),Z6394,(R u78 Z691 78),(R u78 Z691 78)⟩,Z1935,(R u121 Z2942 121),Z4470⟩,⟨⟨(R u4 Z986 4),(R Z6902 u16 16),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u106 Z2179 106),Z3339,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5080 u86 86) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R Z7030 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2234,Z3417⟩,⟨⟨(R Z249 u14 14),Z5678,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u30 Z1450 30),(R Z7566 u64 64),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u121 (R u117 Z2538 117) 121),Z3830⟩,⟨⟨(R u91 Z529 91),Z6146,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1788,(R u53 Z2819 53),(R (R Z4180 u86 86) u124 124)⟩,⟨⟨Z740,Z6510,Z740,Z740⟩,(R Z1998 u47 47),(R u57 Z3013 57),Z4536⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5146 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1160,(R Z7237 u64 64),Z1160,Z1160⟩,(R Z2316 u47 47),Z3498⟩,⟨⟨Z327,(R Z5793 u124 124),Z327,Z327⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z7684 u64 64),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,Z2634,Z3877⟩,⟨⟨(R u68 Z581 68),(R Z6234 u16 16),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1834 4),(R u120 Z2900 120),(R Z4266 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z6642 u47 47),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u48 Z2032 48),(R u57 (R u53 Z3123 53) 57),Z4628⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5329 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z7408 u16 16) u47 47),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u48 Z2351 48),Z3677⟩,⟨⟨(R u68 Z367 68),Z5966,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1596 91),(R Z7826 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u53 Z2724 53),Z4068⟩,⟨⟨(R u78 Z632 78),(R Z6334 u16 16),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u53 Z1879 53),(R u57 Z2929 57),(R Z4312 u90 90)⟩,⟨⟨(R Z942 u27 27),(R Z6702 u47 47),(R Z942 u27 27),(R Z942 u27 27)⟩,(R u121 Z2128 121),(R Z3237 u47 47),Z4688⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5409 u90 90) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1379 91),(R (R Z7460 u16 16) u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2443,Z3756⟩,⟨⟨(R u65 Z424 65),Z6034,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1712,(R u117 Z2751 117),(R (R Z4126 u86 86) u90 90)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z6418,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,Z1945,Z2946,Z4490⟩,⟨⟨(R u68 Z999 68),(R Z6934 u16 16),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u106 Z2183 106),Z3353,(R Z4919 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5087 u86 86) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R Z7073 u16 16),Z1088,Z1088⟩,Z2239,Z3424⟩,⟨⟨(R u78 Z263 78),(R Z5706 u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1496 u94 94),(R Z7622 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2560,Z3858⟩,⟨⟨(R u91 Z538 91),Z6178,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1808,(R u120 (R u117 Z2833 117) 120),(R Z4188 u86 86)⟩,⟨⟨Z746,Z6578,Z746,Z746⟩,Z2008,(R u121 Z3039 121),Z4548⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5181 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1165,(R Z7286 u64 64),Z1165,Z1165⟩,Z2322,Z3596⟩,⟨⟨Z332,(R Z5814 u124 124),Z332,Z332⟩,⟨(R u32 Z1557 32),(R Z7709 u47 47),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2660,Z3882⟩,⟨⟨(R u68 Z589 68),Z6274,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1848 68),(R u120 Z2905 120),(R Z4280 u90 90)⟩,⟨⟨Z888,Z6654,Z888,Z888⟩,(R Z2078 u112 112),(R u121 (R u117 Z3149 117) 121),(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5354 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1280 121),(R Z7423 u16 16),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u106 Z2380 106),Z3690⟩,⟨⟨(R u68 Z377 68),Z5982,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1603 u96 96),(R Z7837 u47 47),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2736 53),Z4080⟩,⟨⟨Z637,Z6350,Z637,Z637⟩,(R u117 Z1905 117),(R u121 Z2934 121),Z4386⟩,⟨⟨Z966,(R Z6730 u64 64),Z966,Z966⟩,(R u106 Z2169 106),Z3263,Z4701⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5530,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1387 91),(R (R Z7478 u16 16) u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2447,Z3761⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z6074,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u106 Z1743 106),(R u53 Z2759 53),(R Z4144 u86 86)⟩,⟨⟨Z716,Z6442,Z716,Z716⟩,Z1963,(R u57 Z2951 57),Z4496⟩,⟨⟨(R u68 Z1008 68),(R (R Z6943 u16 16) u47 47),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u106 Z2187 106),Z3373,Z4994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5034,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1016 68),(R Z6981 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2212 u47 47),Z3385⟩,⟨⟨(R u65 Z208 65),Z5557,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1392 91),(R (R Z7488 u16 16) u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2452 u112 112),Z3780⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z6100 u64 64),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,Z1765,(R u120 (R u117 Z2781 117) 120),(R Z4158 u86 86)⟩,⟨⟨Z733,Z6470,Z733,Z733⟩,Z1974,(R u121 (R u106 Z2980 106) 121),Z4512⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5129 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R Z7190 u16 16),Z1135,Z1135⟩,(R u48 Z2259 48),Z3443⟩,⟨⟨Z302,Z5723,Z302,Z302⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z7642 u64 64),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2607,Z3863⟩,⟨⟨(R u4 Z555 4),Z6206,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1817,(R u117 Z2844 117),Z4236⟩,⟨⟨Z756,Z6610,Z756,Z756⟩,Z2024,(R Z3074 u64 64),Z4604⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5263,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1179,(R Z7298 u16 16),Z1179,Z1179⟩,Z2342,Z3633⟩,⟨⟨(R u4 Z341 4),(R Z5836 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1569,(R Z7727 u47 47),Z1569,Z1569⟩,Z2668,Z3930⟩,⟨⟨(R Z620 u14 14),(R Z6304 u16 16),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u68 Z1859 68),(R u120 Z2910 120),(R Z4296 u90 90)⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z6682,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,(R u121 (R u106 Z2115 106) 121),(R Z3208 u94 94),Z4673⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5368 u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u91 Z1368 91),(R Z7440 u16 16),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u106 (R u78 Z2392 78) 106),Z3726⟩,⟨⟨(R u1 Z392 1),Z6006,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z7850 u47 47) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,(R u117 Z2742 117),(R Z4110 u124 124)⟩,⟨⟨(R u78 Z685 78),Z6382,(R u78 Z685 78),(R u78 Z685 78)⟩,(R u117 Z1914 117),(R u121 Z2939 121),(R Z4412 u124 124)⟩,⟨⟨(R u4 Z980 4),(R Z6828 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u106 Z2176 106),Z3323,(R Z4724 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5074 u86 86) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),(R Z7008 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2228,Z3412⟩,⟨⟨(R u65 Z218 65),(R Z5584 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1412 32),(R Z7551 u64 64),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),Z3803⟩,⟨⟨(R Z514 u27 27),Z6126,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1779,(R u117 Z2787 117),(R Z4170 u86 86)⟩,⟨⟨Z737,(R Z6492 u64 64),Z737,Z737⟩,Z1981,(R u57 Z3002 57),Z4524⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5140 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1156,(R (R Z7199 u16 16) u47 47),Z1156,Z1156⟩,(R u106 Z2272 106),Z3489⟩,⟨⟨Z307,Z5741,Z307,Z307⟩,⟨(R u30 Z1509 30),(R Z7672 u64 64),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2613,Z3874⟩,⟨⟨(R u68 Z574 68),(R Z6222 u47 47),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u4 Z1827 4),(R u117 Z2848 117),Z4248⟩,⟨⟨Z811,(R Z6626 u64 64),Z811,Z811⟩,Z2028,(R u57 (R u53 Z3110 53) 57),Z4616⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5289 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1184 32),(R Z7352 u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2347,Z3647⟩,⟨⟨(R u68 Z361 68),(R Z5895 u16 16),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1592 91),(R Z7807 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u120 Z2699 120),(R Z4052 u86 86)⟩,⟨⟨(R u78 Z628 78),(R Z6322 u16 16),(R u78 Z628 78),(R u78 Z628 78)⟩,(R u68 Z1864 68),(R u57 Z2921 57),(R Z4306 u90 90)⟩,⟨⟨(R Z938 u27 27),Z6694,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u121 Z2123 121),(R Z3233 u64 64),(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5394 u90 90) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1374 91),(R Z7455 u16 16),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2439,Z3737⟩,⟨⟨(R u1 Z401 1),Z6022,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u65 Z1698 65),(R u117 Z2747 117),Z4118⟩,⟨⟨(R u78 Z693 78),(R Z6398 u64 64),(R u78 Z693 78),(R u78 Z693 78)⟩,Z1937,(R u121 Z2943 121),Z4478⟩,⟨⟨(R u4 Z987 4),(R Z6916 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u106 Z2180 106),Z3341,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5082 u86 86) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),(R Z7033 u64 64),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2235,Z3418⟩,⟨⟨(R Z250 u14 14),Z5679,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1473,(R Z7577 u64 64),Z1473,Z1473⟩,(R u121 (R u117 Z2544 117) 121),Z3837⟩,⟨⟨(R u91 Z531 91),Z6154,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1789,(R u53 Z2820 53),(R Z4182 u86 86)⟩,⟨⟨Z741,Z6518,Z741,Z741⟩,(R Z2001 u47 47),(R u121 Z3036 121),(R Z4542 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5164 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1161,(R Z7247 u64 64),Z1161,Z1161⟩,(R Z2318 u47 47),Z3500⟩,⟨⟨Z328,Z5794,Z328,Z328⟩,⟨(R u30 Z1518 30),(R (R Z7686 u47 47) u64 64),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2635,Z3878⟩,⟨⟨(R u68 Z583 68),Z6238,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1836 4),(R u120 Z2902 120),(R Z4268 u90 90)⟩,⟨⟨Z859,Z6646,Z859,Z859⟩,(R Z2053 u56 56),(R u121 (R u117 Z3136 117) 121),Z4629⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5335 u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7411 u16 16),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2356,Z3683⟩,⟨⟨(R u68 Z371 68),(R Z5970 u16 16),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1597 91),(R Z7829 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u53 Z2726 53),Z4074⟩,⟨⟨(R u78 Z633 78),(R (R Z6338 u16 16) u47 47),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u53 Z1885 53),(R u121 Z2930 121),Z4376⟩,⟨⟨(R u91 Z952 91),(R (R Z6706 u47 47) u64 64),(R u91 Z952 91),(R u91 Z952 91)⟩,(R u106 Z2164 106),Z3247,Z4692⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5415 u90 90) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z1381 91),(R (R Z7471 u16 16) u47 47),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2444,Z3758⟩,⟨⟨(R u65 Z428 65),(R Z6042 u16 16),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1724,(R u117 Z2752 117),(R (R Z4128 u86 86) u90 90)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z6426,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,Z1948,(R u57 Z2947 57),Z4492⟩,⟨⟨(R u68 Z1002 68),(R Z6937 u16 16),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u106 Z2184 106),Z3355,(R (R Z4949 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5103 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1090 30),(R (R Z7081 u16 16) u64 64),(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2240,Z3425⟩,⟨⟨(R Z277 u86 86),Z5707,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1497 u94 94),(R Z7626 u64 64),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2576,Z3859⟩,⟨⟨Z541,Z6182,Z541,Z541⟩,Z1813,(R u120 (R u117 Z2834 117) 120),Z4200⟩,⟨⟨Z747,Z6582,Z747,Z747⟩,Z2010,(R u121 (R u91 Z3040 91) 121),Z4590⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5190 u86 86) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1167,(R Z7289 u64 64),Z1167,Z1167⟩,Z2325,Z3613⟩,⟨⟨Z333,Z5816,Z333,Z333⟩,⟨(R u32 Z1561 32),Z7713,(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2661,Z3883⟩,⟨⟨(R u68 Z590 68),Z6278,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1851 68),(R u120 Z2906 120),(R Z4284 u90 90)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z6658,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,Z2083,Z3158,(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5355 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u30 Z1299 30),(R Z7425 u16 16),(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R u106 (R u78 Z2381 78) 106),Z3691⟩,⟨⟨(R u68 Z378 68),Z5986,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z7842 u64 64),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,(R u117 Z2737 117),Z4088⟩,⟨⟨Z651,Z6358,Z651,Z651⟩,(R u117 Z1907 117),(R u121 Z2935 121),Z4388⟩,⟨⟨Z970,(R Z6781 u16 16),Z970,Z970⟩,(R u106 Z2171 106),(R u120 Z3292 120),Z4702⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5534,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1388 91),(R (R Z7482 u16 16) u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2448 u112 112),Z3762⟩,⟨⟨(R Z464 u42 42),Z6086,(R Z464 u42 42),(R Z464 u42 42)⟩,(R u106 Z1746 106),(R u53 Z2760 53),(R Z4146 u86 86)⟩,⟨⟨Z717,(R Z6446 u64 64),Z717,Z717⟩,Z1968,(R u57 Z2953 57),(R Z4502 u124 124)⟩,⟨⟨(R u68 Z1010 68),(R (R Z6945 u16 16) u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u106 Z2188 106),Z3375,Z5000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17949 ok17949)
