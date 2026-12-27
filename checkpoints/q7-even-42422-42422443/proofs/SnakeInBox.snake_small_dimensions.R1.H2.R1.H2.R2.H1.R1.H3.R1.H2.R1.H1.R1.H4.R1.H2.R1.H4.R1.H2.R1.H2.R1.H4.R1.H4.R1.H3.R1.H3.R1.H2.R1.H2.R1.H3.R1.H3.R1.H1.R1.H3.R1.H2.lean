import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s34698 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 6936804512115580141582) (lf 90117)) (node (lf 1026913085091496068) (lf 927853682484691020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 927853678659469364) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 78071970103310) (lf 811083) (lf 811083))) (node (node (lf 7379454317793767374980) (lf 3178841) (lf 1153049058022850582) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1144039658604183652) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 1117010363385823286) (lf 14027448463) (lf 14027448463)) (node (lf 13577312604388730732592) (lf 1044919782925426714) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1543675923) (lf 3383707) (lf 1153025969217847332) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 1035930179480633402) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549304248486510664) (lf 8412679180088710447180) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8121147495) (lf 1022420481317765168) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008776339) (lf 1144009971319816199) (lf 8560181064089500958776) (lf 102815008776339)) (node (lf 105015911243935) (lf 1026916379263418414) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003056068993060733092) (lf 9298276031209849946212) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249067199) (lf 127550328954968) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1335431) (lf 3391797) (lf 5903633724897170210836) (lf 1335431)) (node (lf 1035923583015338118) (lf 1144026464598868044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 1135024762163740724) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 882786897469407252) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 3391845) (lf 738678305724858400) (lf 11476885643)) (node (lf 105015105872015) (lf 1135043454599921784) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858316945) (lf 1117024657037197366) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419117745) (lf 891800693793931296) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220629) (lf 95668115922990) (lf 1153025969352065062) (lf 1220629)) (node (lf 16644513944) (lf 1080977170870698062) (lf 16644513944) (lf 16644513944)) (node (lf 1126020317460381850) (lf 9298276018015710412876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2039929) (lf 891813887933464632) (lf 2039929) (lf 2039929))) (node (node (lf 846764701211852940) (lf 126452897726516) (lf 8560181066288524214332) (lf 846764701211852940)) (node (lf 4094107681) (lf 9150503890549486485550) (lf 4094107681) (lf 4094107681)) (node (lf 9076870067985174806694) (lf 138001326563388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227907) (lf 6789077436038792790028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1613957) (lf 3211583) (lf 1153024868632461332) (lf 1613957)) (node (lf 11879653541) (lf 981902375571374166) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1117024657037197364) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 1022413882503069718) (lf 16175177933) (lf 16175177933))) (node (node (lf 96217938927759) (lf 3391851) (lf 828750298540867616) (lf 96217938927759)) (node (lf 132503030849705) (lf 1080959578684653614) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761491) (lf 8412643141396086767674) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 1022418281489170468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 125354929872996) (lf 846773493143404592) (lf 963853893275631750)) (node (lf 103916399648923) (lf 1144034162723766362) (lf 103916399648923) (lf 103916399648923)) (node (lf 14430101663) (lf 9372026966613175435342) (lf 14430101663) (lf 14430101663)) (node (lf 1121531563521933496) (lf 103360737509436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014032031895) (lf 112155286749189) (lf 140750642446404) (lf 105014032031895)) (node (lf 11953832472922519257092) (lf 8486529190285791756334) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751456828358694338600) (lf 1022413881831981068) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195149) (lf 7010591487311040937996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598021) (lf 3260743) (lf 6789194535126662774806) (lf 598021)) (node (lf 12550758539) (lf 1117012563415990362) (lf 12550758539) (lf 12550758539)) (node (lf 936861435992506508) (lf 1026932871938015286) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194343) (lf 140754333909014) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 3375481) (lf 936836689329520672) (lf 5435957261)) (node (lf 31339638579237) (lf 102265185058870) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 8486529196882861523002) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056518695862450) (lf 1022418281623388198) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 95661135872005) (lf 140749300236336) (lf 12416393367)) (node (lf 1024061) (lf 95661135921198) (lf 1024061) (lf 1024061)) (node (lf 1859779) (lf 9372081014206750490710) (lf 1859779) (lf 1859779)) (node (lf 14020088513050138345532) (lf 1044942872669610052) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2617548835) (lf 139646903238710) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 117653515976756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 693632414584619022) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211543) (lf 6789077437138304417806) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 90119) (lf 3309863) (lf 828740402667782158) (lf 90119)) (node (lf 30239724216359) (lf 1026932871938015237) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159881) (lf 1117004865827602484) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 675621314609987604) (lf 1958125) (lf 1958125))) (node (node (lf 2885787659) (lf 3293529) (lf 7010555466210603302938) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 1080990363466727526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 1080983764853276726) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419363537) (lf 1022407286104293408) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5570224147) (lf 3506559) (lf 1153035864822644772) (lf 5570224147)) (node (lf 66524279136309) (lf 1144016570537721914) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495359512) (lf 9371909871923351961676) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800663) (lf 1022425978875985968) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868939) (lf 102263641554996) (lf 101161244491832) (lf 120409073868939)) (node (lf 105015844126878) (lf 1135002771930923054) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731273252903) (lf 9372026979807314968678) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002353) (lf 17181925464) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597579) (lf 3359031) (lf 720657310145576980) (lf 1597579)) (node (lf 3825541159) (lf 1026933973798649934) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 1117012562409111604) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 124804502618132) (lf 7584194661) (lf 7584194661))) (node (node (lf 5167521805) (lf 3359079) (lf 6936768493214165762080) (lf 5167521805)) (node (lf 8781442908838841073806) (lf 1144052852273938437) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948557) (lf 1144050653250650166) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 87967574720544) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268876947) (lf 10603642885) (lf 1044926379995103270) (lf 10268876947)) (node (lf 1531963) (lf 981902377114878038) (lf 1531963) (lf 1531963)) (node (lf 1794255) (lf 9298122896727891165262) (lf 1794255) (lf 1794255)) (node (lf 13872496543863466164280) (lf 124806918504504) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 103364428988556) (lf 136347495333893) (lf 140750105575484) (lf 103364428988556)) (node (lf 1441185969646010400) (lf 8486430111093989425198) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66528037642343) (lf 1022395190134030348) (lf 66528037642343) (lf 66528037642343)) (node (lf 3449251) (lf 6493974566855176880140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 3408193) (lf 1153049057888632852) (lf 319495)) (node (lf 15637815465) (lf 1080981567373705302) (lf 15637815465) (lf 15637815465)) (node (lf 59929625468941) (lf 1144050653250650164) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399366860) (lf 1022420479572934678) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 6420178585566483398790) (lf 3375473) (lf 7674692299359418548256) (lf 6420178585566483398790)) (node (lf 1080961229026295952) (lf 10603642932) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 9298086856935755857978) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 882795693562429476) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 136350046027781) (lf 855780692398161968) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 1135032461027147876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2105553) (lf 8855464093750886432854) (lf 2105553) (lf 2105553)) (node (lf 1024123) (lf 1044959920737026108) (lf 1024123) (lf 1024123))) (node (node (lf 105014031999119) (lf 119852807667717) (lf 1044943972181147718) (lf 105014031999119)) (node (lf 125907840311491) (lf 9371972905825460846638) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 1022420478901846028) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162383) (lf 1153024868095590412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598057) (lf 3359055) (lf 7674674279463350894614) (lf 598057)) (node (lf 4094042149) (lf 1144034160575987719) (lf 4094042149) (lf 4094042149)) (node (lf 44535523139599) (lf 1144026463994478646) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718439) (lf 1022407285701640218) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 3473785) (lf 140748226494496) (lf 9731956877)) (node (lf 33538661720085) (lf 119857371365430) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 8855473085556978401338) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131061) (lf 1130507971215212582) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635278484) (lf 918829990555516974) (lf 7674692312553558081592) (lf 828750302635278484)) (node (lf 1564735) (lf 963865983540690990) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 9371972930014716657754) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445872513900345131196) (lf 108858295648326) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013838499) (lf 927843783054671879) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 136347495350324) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 1022407284896333838) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162395) (lf 6789095451536813932558) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3457325) (lf 7674701296663068655630) (lf 548875)) (node (lf 88859811120682653817520134) (lf 1080976069815566412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 981897974504865844) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 1022405086275698708) (lf 1941675) (lf 1941675))) (node (node (lf 2885902347) (lf 3440987) (lf 7305739400187512029210) (lf 2885902347)) (node (lf 105015240155307) (lf 1135033558995271782) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434513) (lf 1035953265466703926) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856721) (lf 1022413883174158368) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 9060139013) (lf 1153018272770555942) (lf 12013707411)) (node (lf 66524279136297) (lf 1035940075085283404) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388745191374922) (lf 8486529206778466173004) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 7986667575) (lf 1044959919931719728) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894363) (lf 113254932578309) (lf 140749837140024) (lf 12684894363)) (node (lf 139650795946142) (lf 7896044228741662457902) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407277777095) (lf 9298276037806919712880) (lf 131407277777095) (lf 131407277777095)) (node (lf 17249067249) (lf 5534662810227242549260) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 7010555462912068419604) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1117005965339246597) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1080989262411497524) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 693636812631130134) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758505101) (lf 3539303) (lf 792721501253402656) (lf 13758505101)) (node (lf 1450033) (lf 95668115259438) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 8412634134196832010298) (lf 16174948497) (lf 16174948497)) (node (lf 958563) (lf 1044959918857977888) (lf 958563) (lf 958563))) (node (node (lf 47832447000599) (lf 112160789856261) (lf 7305739412282139934768) (lf 47832447000599)) (node (lf 94905178124558541550665770) (lf 1117010365936238678) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2089175) (lf 9298140911126400680014) (lf 2089175) (lf 2089175)) (node (lf 141303956299961) (lf 140749837197368) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 105014166282395) (lf 138546787024901) (lf 1153030369009254462) (lf 105014166282395)) (node (lf 1597507) (lf 8855401021365870575662) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 693631315072991244) (lf 66527500754985) (lf 66527500754985)) (node (lf 3383707) (lf 720652912099065868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3178821) (lf 6789122477532624715798) (lf 1368199)) (node (lf 352291) (lf 1135024762902249558) (lf 352291) (lf 352291)) (node (lf 114912724082885) (lf 981886979388424246) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 891795196235792406) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842271574514024582) (lf 3482023) (lf 7674701306558673305632) (lf 7600842271574514024582)) (node (lf 1466419) (lf 117658348077108) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 9150548933142830039098) (lf 16443285653) (lf 16443285653)) (node (lf 2023635) (lf 124805576327204) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 138549069406332) (lf 1153029268558086192) (lf 2214797333)) (node (lf 4094124085) (lf 1135033560538775654) (lf 4094124085) (lf 4094124085)) (node (lf 17181573280) (lf 9150621006130030886998) (lf 17181573280) (lf 17181573280)) (node (lf 2072827) (lf 1022425979815510078) (lf 2072827) (lf 2072827))) (node (node (lf 7010483411371519295630) (lf 125353386082358) (lf 140751447720016) (lf 7010483411371519295630)) (node (lf 15369576645) (lf 9298239972726016966702) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404841) (lf 1022425976460066828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326223) (lf 1153030365653811212) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384583) (lf 3490127) (lf 1153024868766679062) (lf 1384583)) (node (lf 11068316686594471133196) (lf 1080989262411497477) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 12322920480632667160590) (lf 1080977167783411766) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 1022418280818081818) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 3375485) (lf 6936768495413189017636) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 136350046027830) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 9150666026733141884986) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 124805710544934) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671579275) (lf 963865986829303854) (lf 1153024871048380472) (lf 10671579275)) (node (lf 4228309039) (lf 1116988373152989230) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076771388835266596) (lf 9372026973210245202010) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 2089087) (lf 140750776721478) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 1080966172666970117) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 927843783054671924) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 1022418280012775438) (lf 909421) (lf 909421)) (node (lf 3178785) (lf 7010483402019495477262) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 1153030365788028942) (lf 1138821)) (node (lf 783718705347707014) (lf 1135019264605519877) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5302231115) (lf 1135020364117164084) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 792714904921833492) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 3277149) (lf 1153022670011826202) (lf 13624254603)) (node (lf 105015240155279) (lf 1135039055815114757) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540187664) (lf 1144039658134208566) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057660081) (lf 846764697520144416) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 131950455947269) (lf 1153022670817132582) (lf 14161207443)) (node (lf 8120639513) (lf 1144026466142371916) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388194831515674) (lf 9371972922318135263308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783975) (lf 1022420481854636088) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747853) (lf 119852807651333) (lf 855787289199493180) (lf 10805747853)) (node (lf 4228325425) (lf 8855274920576303972398) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 137998105337868) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 17249018097) (lf 7674485122781442850828) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 565253) (lf 3440955) (lf 828743701202665492) (lf 565253)) (node (lf 11342766245) (lf 1135020364855738446) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140427) (lf 1080990361923141684) (lf 51132727140427) (lf 51132727140427)) (node (lf 1024109) (lf 1022407285433204758) (lf 1024109) (lf 1024109))) (node (node (lf 9961448974183116652550) (lf 3260777) (lf 7010591498306157215776) (lf 9961448974183116652550)) (node (lf 401449) (lf 963865988372807726) (lf 401449) (lf 401449)) (node (lf 5839151171) (lf 9298077849736501100602) (lf 5839151171) (lf 5839151171)) (node (lf 974931) (lf 1022408385884373028) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 113260301967438) (lf 8560118009296671146032) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 1035947771666677850) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2089119) (lf 9298194954321929224270) (lf 2089119) (lf 2089119)) (node (lf 141303956185273) (lf 882808887701962812) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805829783) (lf 139646903238708) (lf 1153049060707205182) (lf 10805829783)) (node (lf 14161584323) (lf 8855419035764380090414) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 738667311346778124) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260681) (lf 6789194529629104635916) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335879) (lf 3342661) (lf 8560009908611962896406) (lf 335879)) (node (lf 11745452195) (lf 1035947770123173978) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 1135009369000722486) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 124804636803094) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 3424627) (lf 1153029267484344352) (lf 3288473615)) (node (lf 3691405331) (lf 131951999451188) (lf 3691405331) (lf 3691405331)) (node (lf 134154513055892) (lf 8855419042361449857082) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056371) (lf 140752723410980) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 139648581034110) (lf 8560181059691454447664) (lf 5972959257)) (node (lf 68723570860085) (lf 1144046257351671920) (lf 68723570860085) (lf 68723570860085)) (node (lf 811075) (lf 9298239994716249522262) (lf 811075) (lf 811075)) (node (lf 2072701) (lf 140754334236734) (lf 2072701) (lf 2072701))) (node (node (lf 10805829777) (lf 136347495350279) (lf 140753058463832) (lf 10805829777)) (node (lf 47834058006599) (lf 9372080992216517935150) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388489) (lf 1044959917515800588) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277077) (lf 140746884349964) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646737) (lf 3260753) (lf 1153035863883120662) (lf 1646737)) (node (lf 11068532865974057336844) (lf 1117018060974129252) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 14027448519) (lf 981902372551442486) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488510992464) (lf 1022431474957811738) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027071633) (lf 3473789) (lf 7010591500505180471332) (lf 14027071633)) (node (lf 31339772698647) (lf 927843788423544890) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 9372062984415078187066) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 140754334040102) (lf 2072821) (lf 2072821))) (node (node (lf 14698111123) (lf 1135002771930857477) (lf 855785090444673080) (lf 14698111123)) (node (lf 69823216705591) (lf 918829986595913774) (lf 69823216705591) (lf 69823216705591)) (node (lf 134706081079493) (lf 9298194966416557129828) (lf 134706081079493) (lf 134706081079493)) (node (lf 1720444884832075838) (lf 138002668650576) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 6778429477) (lf 1116994971229945914) (lf 6778429477) (lf 6778429477)) (node (lf 5436416071) (lf 1080966172666970164) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1022425976594284558) (lf 892971) (lf 892971)) (node (lf 3293473) (lf 7010510423617259749390) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 7010591488410552565774) (lf 155653)) (node (lf 125355399856260) (lf 963882476215304197) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047028805) (lf 963882476215304244) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 1044959917650018318) (lf 811051) (lf 811051))) (node (node (lf 1138699) (lf 3211609) (lf 6789122479731647971354) (lf 1138699)) (node (lf 34637904994319) (lf 1144039658134208519) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198023) (lf 1135024762163740726) (lf 13893198023) (lf 13893198023)) (node (lf 141303419363561) (lf 1044959918455324698) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812111379) (lf 3408255) (lf 1153029267752779812) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 1080966175754420282) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549287205854838808) (lf 8855401037858544992332) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8121147479) (lf 846773495223779376) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776331) (lf 1144009971924451374) (lf 1153030368606601272) (lf 102815008776331)) (node (lf 140200551866543) (lf 1035923578652377134) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 9372063007504822370404) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17114783935) (lf 127558583386200) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1597575) (lf 3424565) (lf 6789077440436839301140) (lf 1597575)) (node (lf 1384489) (lf 963883579015348302) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1144031961552699444) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 891794096724164628) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 3424613) (lf 1153011675298037792) (lf 13624369291)) (node (lf 131404458745999) (lf 1144050653250650117) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948559) (lf 1135039055815114806) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014928) (lf 1022425977802244128) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1243006692703223812) (lf 10603626501) (lf 8560181054193896308774) (lf 1243006692703223812)) (node (lf 136351858360472) (lf 1117005967889727566) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725718605901) (lf 9372062994310682837068) (lf 68725718605901) (lf 68725718605901)) (node (lf 66528306077785) (lf 1022425979412856888) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 87971266199692) (lf 131948911951877) (lf 1153030368875036732) (lf 87971266199692)) (node (lf 4094042145) (lf 9371864819434403758126) (lf 4094042145) (lf 4094042145)) (node (lf 1908841) (lf 138001863434308) (lf 1908841) (lf 1908841)) (node (lf 3260675) (lf 1153003977374351372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3244351) (lf 1153029266679037972) (lf 1105927)) (node (lf 12416524453) (lf 1026938371845161046) (lf 12416524453) (lf 12416524453)) (node (lf 59929625501773) (lf 1135039055815114804) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484325) (lf 828744801452490774) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938911371) (lf 3457387) (lf 8560118000500578123808) (lf 96217938911371)) (node (lf 132503030849681) (lf 1116988375703683118) (lf 132503030849681) (lf 132503030849681)) (node (lf 1794259) (lf 8486430117691059191866) (lf 1794259) (lf 1794259)) (node (lf 2023669) (lf 846766896543399972) (lf 2023669) (lf 2023669))) (node (node (lf 963857191877664902) (lf 126454441500774) (lf 1153024870511509552) (lf 963857191877664902)) (node (lf 105015911276699) (lf 1035953269224816740) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114521759) (lf 9372081009808703979598) (lf 17114521759) (lf 17114521759)) (node (lf 1153058410315186360) (lf 124807186939964) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10671579287) (lf 112159246352438) (lf 936857580050448454) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 8855464071760653877294) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205353373736) (lf 828739303894351884) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244301) (lf 828739303424589836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335889) (lf 3342663) (lf 1153018271696814102) (lf 335889)) (node (lf 3288686629) (lf 1135026961187028997) (lf 3288686629) (lf 3288686629)) (node (lf 1062963875027697804) (lf 1080976068271767606) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114734831) (lf 720660609418657818) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 3408249) (lf 8560226086891635212320) (lf 3288604689)) (node (lf 33538930286629) (lf 112160789856310) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587159) (lf 8855464078357723643962) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 846767996055027750) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 95661135872007) (lf 140749300269104) (lf 10805780629)) (node (lf 8389107765) (lf 837765192095268910) (lf 8389107765) (lf 8389107765)) (node (lf 1859747) (lf 8486529214475047567450) (lf 1859747) (lf 1859747)) (node (lf 114852565098911132447113276) (lf 140750642503748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2886000675) (lf 139647037456438) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 119852807667764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 720654012348891150) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227927) (lf 7674521152677973508110) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 828740402936217614) (lf 155655)) (node (lf 56628540203047) (lf 1026932874287022156) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1135019264605519924) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 693635713119502356) (lf 1941731) (lf 1941731))) (node (node (lf 5033271307) (lf 3342681) (lf 1153018271965249562) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 1117019159478976517) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1117012562409111606) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 747685505717813280) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5570256915) (lf 3539327) (lf 1153049058962374692) (lf 5570256915)) (node (lf 3825655849) (lf 927853684028194892) (lf 3825655849) (lf 3825655849)) (node (lf 1549304248486395928) (lf 8855419052257054507084) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8523800631) (lf 96763667742768) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618172539877081226) (lf 112155286732805) (lf 1044936275599753272) (lf 8043618172539877081226)) (node (lf 139650796044462) (lf 1144009971319881774) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 9298276032309361573990) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249067261) (lf 17181925468) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335443) (lf 3408183) (lf 6789140490831622602772) (lf 1335443)) (node (lf 7046766631) (lf 1035941173053407310) (lf 7046766631) (lf 7046766631)) (node (lf 14698537163) (lf 1135026961187029044) (lf 14698537163) (lf 14698537163)) (node (lf 8389533805) (lf 1044916484390543380) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797105876965343236) (lf 3408231) (lf 7010555469509138186272) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 1144052852273938439) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 1144052852273938486) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 124805307891744) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1220755) (lf 10604306486) (lf 140748629147686) (lf 1220755)) (node (lf 34638710399003) (lf 1026938373388664918) (lf 34638710399003) (lf 34638710399003)) (node (lf 2089179) (lf 8412697195586731589710) (lf 2089179) (lf 2089179)) (node (lf 13872496543863466033208) (lf 124806918537272) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 103364831641740) (lf 136348368306228) (lf 1153049060572987452) (lf 103364831641740)) (node (lf 1441185969645944864) (lf 9150512897748741242926) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454243913) (lf 666609717308719116) (lf 62129454243913) (lf 62129454243913)) (node (lf 3482023) (lf 6789122472035066576908) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 3440961) (lf 6789095455934860443670) (lf 581639)) (node (lf 15637881001) (lf 1117010363385823237) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 1144052852273938484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 855766399216762902) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 3408241) (lf 846764696781946912) (lf 7600770206283894702214)) (node (lf 131953275027600) (lf 102265185058868) (lf 131953275027600) (lf 131953275027600)) (node (lf 14698569923) (lf 9371873833230728282170) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 1022425978070679588) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 136350046150776) (lf 8560145030894435418160) (lf 2214797335)) (node (lf 9224218816401005428890) (lf 1144039660281905252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1712289) (lf 9150611998930776129622) (lf 1712289) (lf 1712289)) (node (lf 1040507) (lf 140750105632828) (lf 1040507) (lf 1040507))) (node (node (lf 10671546511) (lf 119855827861558) (lf 140750776631366) (lf 10671546511)) (node (lf 15369543875) (lf 8855473078959908634670) (lf 15369543875) (lf 15369543875)) (node (lf 128108608659625) (lf 855760901658624012) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211535) (lf 1153029266142167052) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014184452) (lf 3408207) (lf 828744800714293270) (lf 79791760605869320014184452)) (node (lf 3288637453) (lf 1144034161180262490) (lf 3288637453) (lf 3288637453)) (node (lf 44535523106831) (lf 963883575726948406) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 747682207182929946) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 3539321) (lf 140748226527264) (lf 10805715087)) (node (lf 93089501971846011145191444) (lf 125354929586230) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104419007622332438) (lf 9150620990736868098106) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 882796793074057254) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 927837185984806917) (lf 846777890921480248) (lf 1269787)) (node (lf 4228341815) (lf 981880382318608430) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 9371981937213971415130) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1153060609606975676) (lf 124807858028614) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11476983971) (lf 927843786880041018) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 138546787041332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 747675610113163278) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195163) (lf 1153006176531857422) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3506477) (lf 1153025967741452302) (lf 286739)) (node (lf 88859811120685952419553286) (lf 1117004865827602437) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 1026933971449659444) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 738671709393289236) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 3473755) (lf 7674674281662374150170) (lf 9597722763)) (node (lf 97318524510351) (lf 1144040757645852677) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 1080989262411497526) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856689) (lf 1130500274231050272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 112159246352389) (lf 6936804525309719674918) (lf 14161191059)) (node (lf 8120639541) (lf 1080976071359070284) (lf 8120639541) (lf 8120639541)) (node (lf 12765696388745191374874) (lf 8855464088253328293964) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17114800375) (lf 140752723509296) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094669) (lf 113258757996596) (lf 1153049060304551992) (lf 10403094669)) (node (lf 4228358201) (lf 8043618181331607306286) (lf 4228358201) (lf 4228358201)) (node (lf 128108608413863) (lf 9372063014101892137072) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751857) (lf 5903597691702104670220) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 106501) (lf 3277113) (lf 1153018271562596372) (lf 106501)) (node (lf 3825606697) (lf 1117005966346223694) (lf 3825606697) (lf 3825606697)) (node (lf 8043708269824413548682) (lf 1117018059967332404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 720658410395402262) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 3178857) (lf 792721501521838112) (lf 918813498284261508)) (node (lf 401455) (lf 837765198806204462) (lf 401455) (lf 401455)) (node (lf 8855378520966094717072) (lf 8486421110491804434490) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958547) (lf 1130531060557086752) (lf 958547) (lf 958547))) (node (node (lf 47832446984211) (lf 112160790339660) (lf 7674674293757002055728) (lf 47832446984211)) (node (lf 94905178124558541550665754) (lf 1135024764445753430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761439) (lf 8855464089352839921742) (lf 1761439) (lf 1761439)) (node (lf 136905775456441) (lf 140752723574840) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805829787) (lf 138546787024903) (lf 1153035866567475262) (lf 10805829787)) (node (lf 4765294659) (lf 9150548926545760272430) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 1022401787203895308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178761) (lf 1153009474932572172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3195205) (lf 7010483406417541988374) (lf 1630343)) (node (lf 483371) (lf 1144031961552699397) (lf 483371) (lf 483371)) (node (lf 114912724082829) (lf 1026922976333217846) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1022425977131155478) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3539313) (lf 855771896036704288) (lf 1187857)) (node (lf 3691421747) (lf 119857371365428) (lf 3691421747) (lf 3691421747)) (node (lf 16376283332) (lf 9298122885732774887482) (lf 16376283332) (lf 16376283332)) (node (lf 2023603) (lf 124805576359972) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 139648580960261) (lf 7674737344151785357360) (lf 3825410069)) (node (lf 499771) (lf 1144040759793533030) (lf 499771) (lf 499771)) (node (lf 1859683) (lf 9298194958719975735382) (lf 1859683) (lf 1859683)) (node (lf 2089211) (lf 138001460723774) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 126450682740741) (lf 140751447752784) (lf 1318945)) (node (lf 15369609413) (lf 9372026949020989390894) (lf 15369609413) (lf 15369609413)) (node (lf 136904835915977) (lf 76972458442764) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178773) (lf 1153035863212032012) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3178833) (lf 1153025968278323222) (lf 1646727)) (node (lf 11068532865974057386020) (lf 1080989263955099748) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 114912858300615) (lf 1117005965339246646) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 846761398985261082) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 3391869) (lf 8560081973902582349860) (lf 11879456909)) (node (lf 93091568025198314593222676) (lf 138549069316150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577650887) (lf 9298239979323086733370) (lf 16577650887) (lf 16577650887)) (node (lf 16712114405) (lf 1044926379995193382) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550660251) (lf 981880385338818606) (lf 7305766438277950718008) (lf 12550660251)) (node (lf 8523341879) (lf 1135002771930906670) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132933) (lf 9372063002007264231514) (lf 130307766132933) (lf 130307766132933)) (node (lf 1720444884832141422) (lf 140752723689542) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1351717) (lf 1080966172666970119) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 981886979388424244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 846754801915494414) (lf 893027) (lf 893027)) (node (lf 3211553) (lf 7674566188674247294990) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1044913185855569934) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1135019264605519879) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996995) (lf 1144027563506122804) (lf 5167996995) (lf 5167996995)) (node (lf 1859787) (lf 828743701940862996) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 3318163) (lf 1153024869035114522) (lf 10403045515)) (node (lf 131404458762415) (lf 1135039056553410672) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226405969936) (lf 1117019159478976566) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419314385) (lf 1022420480244023328) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013756563) (lf 138547525812229) (lf 1153024869840420902) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 963883580558852174) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698569931) (lf 8855473095452583051340) (lf 14698569931) (lf 14698569931)) (node (lf 17114783959) (lf 1130506872911527992) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684894357) (lf 119855827861556) (lf 8560145037491505184828) (lf 12684894357)) (node (lf 4228325409) (lf 9150422825756193669166) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394278) (lf 137998642208788) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564759124410608) (lf 1152999579327774732) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1155205) (lf 3473723) (lf 828743701471100948) (lf 1155205)) (node (lf 11879653543) (lf 1144027563506122757) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 1117019159478976564) (lf 44535388921869) (lf 44535388921869)) (node (lf 893005) (lf 747680008159674390) (lf 893005) (lf 893005))) (node (node (lf 9961593089371192508422) (lf 3309929) (lf 7305739403486046912544) (lf 9961593089371192508422)) (node (lf 401425) (lf 981880386882322478) (lf 401425) (lf 401425)) (node (lf 5839151123) (lf 9371864826031473524794) (lf 5839151123) (lf 5839151123)) (node (lf 974899) (lf 792723701014855716) (lf 974899) (lf 974899))) (node (node (lf 10256777044238889312262) (lf 117658348077061) (lf 1153022671488221232) (lf 10256777044238889312262)) (node (lf 105016045559987) (lf 1080983767940464730) (lf 105016045559987) (lf 105016045559987)) (node (lf 14698602655) (lf 9371981930616901648462) (lf 14698602655) (lf 14698602655)) (node (lf 1153058410315284712) (lf 891816086956720188) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805829775) (lf 139646432870407) (lf 1153030369411907652) (lf 10805829775)) (node (lf 13624729795) (lf 9150566940944269787182) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 1022407284762116108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293449) (lf 7674638245168773726220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598023) (lf 3162439) (lf 1153009475603660822) (lf 598023)) (node (lf 12550791339) (lf 1080983764853276677) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1144016568389681206) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 1044917583902171158) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 3473779) (lf 7674737335355692335136) (lf 5435957263)) (node (lf 12550824099) (lf 136350046027828) (lf 12550824099) (lf 12550824099)) (node (lf 134154513055892) (lf 9150566947541339553850) (lf 134154513055892) (lf 134154513055892)) (node (lf 1859795) (lf 792724800526483494) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 95661001654277) (lf 1153030368069730352) (lf 5973155865)) (node (lf 8389107771) (lf 1135043456143425656) (lf 8389107771) (lf 8389107771)) (node (lf 811043) (lf 9372026971011221946454) (lf 811043) (lf 811043)) (node (lf 14020088513050675347548) (lf 891820485003231300) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1319071) (lf 136348502523958) (lf 140753058463836) (lf 1319071)) (node (lf 47834057990211) (lf 102258474139700) (lf 47834057990211) (lf 47834057990211)) (node (lf 132506789388457) (lf 666610816820346894) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293461) (lf 1153049057351761932) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384601) (lf 3293521) (lf 1044917583902081046) (lf 1384601)) (node (lf 1433647) (lf 1135032458745249797) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 1026938369496236086) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992432) (lf 84669039837210) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 3506557) (lf 8560118002699601379364) (lf 14027202705)) (node (lf 34638307581975) (lf 963872585442574394) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 9372080998813587701818) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007269) (lf 828759095103651888) (lf 2007269) (lf 2007269))) (node (node (lf 12550627467) (lf 1135002771930857479) (lf 8560145035292481929272) (lf 12550627467)) (node (lf 69823216705583) (lf 927837185984872494) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 9371981942711529554020) (lf 130307497435301) (lf 130307497435301)) (node (lf 14093884496544902529086) (lf 1044959922079203408) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414891845003001860) (lf 1135009369739460666) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1116994970222805044) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 1022431474152505358) (lf 909411) (lf 909411)) (node (lf 3326241) (lf 1153012773601722382) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 7305739393590442262542) (lf 286725)) (node (lf 125355601207428) (lf 963882479503720524) (lf 125355601207428) (lf 125355601207428)) (node (lf 5973352521) (lf 1026932871938015284) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 140752723230734) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 3227993) (lf 6789140494130157486106) (lf 1006739467)) (node (lf 25841409253391) (lf 1144039658738401380) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197967) (lf 1144031961552699446) (lf 13893197967) (lf 13893197967)) (node (lf 132507192074449) (lf 140754333941786) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 3441023) (lf 891802892078989348) (lf 3422724115)) (node (lf 1515577) (lf 1116994972773449786) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510616) (lf 9150548943038434689100) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8121147447) (lf 882802290632196144) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073901723) (lf 9060139060) (lf 936849883737489464) (lf 120409073901723)) (node (lf 140200551866527) (lf 1080959575597170734) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 9372081021903331885156) (lf 1892455) (lf 1892455)) (node (lf 9445881521099734106302) (lf 17180680280) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1204363) (lf 3473717) (lf 675621313871790100) (lf 1204363)) (node (lf 2751782949) (lf 981897977524863054) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1026940568519524404) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 81370504953876) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 3457381) (lf 6789149504627947126816) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 1144050653250650119) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448465) (lf 1144046255204073526) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464107210014896) (lf 1022431475360464928) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182836929063844724740) (lf 10603626503) (lf 1153030367398641702) (lf 10182836929063844724740)) (node (lf 136351858360472) (lf 1135020366399242318) (lf 136351858360472) (lf 136351858360472)) (node (lf 191323345494092) (lf 9372081008709192351820) (lf 191323345494092) (lf 191323345494092)) (node (lf 66527500640313) (lf 1022431476971077688) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103364831690900) (lf 131948911951879) (lf 1153035866433257532) (lf 103364831690900)) (node (lf 3825606689) (lf 7896134300734210031662) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243941) (lf 138002668740688) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293443) (lf 6493947545257412608012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122887) (lf 3350935) (lf 8560181044298291658772) (lf 122887)) (node (lf 15637749925) (lf 1035945571099918422) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1144046255204073524) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 1022418280549646358) (lf 15906676941) (lf 15906676941))) (node (node (lf 113811198697611) (lf 3506539) (lf 1153022670414479392) (lf 113811198697611)) (node (lf 97318457376912) (lf 1135002774213197870) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728707) (lf 8855364999165921312826) (lf 1728707) (lf 1728707)) (node (lf 2056437) (lf 1022420480512458788) (lf 2056437) (lf 2056437))) (node (node (lf 963857191810515078) (lf 131951999451141) (lf 7674701315354766327856) (lf 963857191810515078)) (node (lf 9224227824150620029098) (lf 1080989265498603620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114456223) (lf 8855419057754612645974) (lf 17114456223) (lf 17114456223)) (node (lf 1153058410180968632) (lf 124807186972732) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10671579279) (lf 113258757996598) (lf 8560226107782356140102) (lf 10671579279)) (node (lf 11953940561512800755716) (lf 9150611976940543574062) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789404901) (lf 1022418279878557708) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260685) (lf 1153022669072302092) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598033) (lf 3457357) (lf 6936804516513626652694) (lf 598033)) (node (lf 3288686605) (lf 1135026961925505114) (lf 3288686605) (lf 3288686605)) (node (lf 1062963875027648652) (lf 1117004865827602486) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194319) (lf 1022405086678351898) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 3424633) (lf 1153035864554209312) (lf 5436088337)) (node (lf 33538930286613) (lf 113260301500470) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 9298185936127558189114) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 1022420480646676518) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 95666571755566) (lf 1153049059767681072) (lf 12416393365)) (node (lf 16980091067) (lf 918829986595897390) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 8855464095949909688410) (lf 1876069) (lf 1876069)) (node (lf 141304224653501) (lf 140754334285892) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11208532131) (lf 918836587625283642) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 125351036895284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579048063176) (lf 1022405085873045518) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277079) (lf 675618015605342222) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548871) (lf 3375405) (lf 1153022669206519822) (lf 548871)) (node (lf 88858040197222780681601030) (lf 1035940073541779532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 1144026463994478644) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 1022401787740766228) (lf 2056429) (lf 2056429))) (node (node (lf 1812062219) (lf 3359067) (lf 6936804518712649908250) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 1117019160485757030) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 1135026961187029046) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 1022408385615937568) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 10604306437) (lf 6789194543922755797030) (lf 10134659219)) (node (lf 3825655833) (lf 963882481047224396) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 9298140910026889052236) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 124806381633584) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797013) (lf 112155286732807) (lf 140749837107256) (lf 10805797013)) (node (lf 139650796044446) (lf 7527109347266800336942) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563847118798886) (lf 9372063008604333998182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969585) (lf 140753059471464) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1597587) (lf 3424567) (lf 8560027921910960783380) (lf 1597587)) (node (lf 3288670245) (lf 1080977169192976462) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 1144034160575987764) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 140747421278228) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731940491) (lf 3424615) (lf 7305703374689027883040) (lf 9731940491)) (node (lf 8781505959783715618958) (lf 1144052852877934716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 7600977394952135344186) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818463007429755056) (lf 124805307924512) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253525) (lf 102265185058821) (lf 6936804530807277813808) (lf 1253525)) (node (lf 33539064487979) (lf 1035945572643422294) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794207) (lf 8486484171881704013902) (lf 1794207) (lf 1794207)) (node (lf 13872496543862660726840) (lf 1044936275599843384) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521357615255) (lf 136347495333895) (lf 7674737351848366751806) (lf 88521357615255)) (node (lf 1441185969377509408) (lf 9298086850338686091310) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454243881) (lf 675616916563476492) (lf 62129454243881) (lf 62129454243881)) (node (lf 3514795) (lf 7305631306099873546252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3522881) (lf 6051252714582900473878) (lf 1171591)) (node (lf 1400875) (lf 1117010364392734806) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 918836583665713206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 1022421579084578838) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 1153024869437767712) (lf 7600842263877932630150)) (node (lf 1080961229026295952) (lf 112160789856308) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569875) (lf 8486466146488078221370) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 1022431475628900388) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 138549069316101) (lf 1153025970023153712) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 1080990365010231398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2105505) (lf 9371972927815693402198) (lf 2105505) (lf 2105505)) (node (lf 1007707) (lf 140750105829436) (lf 1007707) (lf 1007707))) (node (node (lf 12819095703) (lf 125351036895237) (lf 140750776664134) (lf 12819095703)) (node (lf 13758963909) (lf 9150620984139798331438) (lf 13758963909) (lf 13758963909)) (node (lf 136905372803303) (lf 1130507969470382092) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244303) (lf 891789697939456012) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187975) (lf 3440975) (lf 828744800982728726) (lf 1187975)) (node (lf 4094042125) (lf 1035953265466703877) (lf 4094042125) (lf 4094042125)) (node (lf 12322920481182758551622) (lf 981897974504865846) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911023) (lf 792718203456716826) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 3187075) (lf 1153012775078117412) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 126454441230390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134471) (lf 9298194943326812946490) (lf 14430134471) (lf 14430134471)) (node (lf 8389566517) (lf 1022425978204897318) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270046982567772170) (lf 927837185984806919) (lf 846777891189915704) (lf 1270046982567772170)) (node (lf 4228341807) (lf 1026916379263402030) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 9150666044325327929434) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1153060609606910140) (lf 1044943972181237830) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12013854883) (lf 963872583899070522) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 139646432886836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 792711606386950158) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244315) (lf 6493974567954688507918) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3522861) (lf 1153029266276384782) (lf 548883)) (node (lf 127005338443943) (lf 1117004865827602439) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077641) (lf 1080977167783411764) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 1022407285298987028) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 3490139) (lf 828746999737548826) (lf 10403029131)) (node (lf 105015240155303) (lf 1144040758115811430) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396576851988690042896) (lf 1117018059967332406) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419347153) (lf 828750299010629664) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403111059) (lf 117656804573189) (lf 7674674288259443916838) (lf 10403111059)) (node (lf 66524279119913) (lf 1117004868378099788) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765696388745191309338) (lf 9150611993433217990732) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16712130791) (lf 140754334122032) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684845205) (lf 117653515960325) (lf 7305766440476973973564) (lf 12684845205)) (node (lf 4228358193) (lf 8412553062806469427246) (lf 4228358193) (lf 4228358193)) (node (lf 131407143297191) (lf 9372081028500401651824) (lf 131407143297191) (lf 131407143297191)) (node (lf 17249050873) (lf 6493893502061884063756) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 172037) (lf 3359035) (lf 7010591491709087449108) (lf 172037)) (node (lf 7046832169) (lf 1135020364117164037) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 1135032458745249844) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 1022405086409916438) (lf 893029) (lf 893029))) (node (node (lf 1171471) (lf 3211625) (lf 1153018272367902752) (lf 1171471)) (node (lf 7583703087) (lf 918829992099020846) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 8855355991966666555450) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 140752723378208) (lf 958515) (lf 958515))) (node (node (lf 10256632912558071889926) (lf 113260301500421) (lf 828759094365454384) (lf 10256632912558071889926)) (node (lf 94905178124558541550600218) (lf 1144031963700510806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2089167) (lf 9298185947122674466894) (lf 2089167) (lf 2089167)) (node (lf 141303956283577) (lf 140749837393976) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521357582479) (lf 138547525812276) (lf 140750239760446) (lf 88521357582479)) (node (lf 13356277955) (lf 9298122879135705120814) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 720652912837263372) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211529) (lf 1153011673955860492) (lf 3211529) (lf 3211529)))) (node (node (node (lf 139271) (lf 3227973) (lf 7674566193072293806102) (lf 139271)) (node (lf 352267) (lf 1144031962157006934) (lf 352267) (lf 352267)) (node (lf 112713566560397) (lf 1080966172666970166) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 1022431474689376278) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 3359091) (lf 855771896305139744) (lf 1140973581)) (node (lf 3959857203) (lf 125354929586228) (lf 3959857203) (lf 3959857203)) (node (lf 14094467220) (lf 9371909862027747311674) (lf 14094467220) (lf 14094467220)) (node (lf 2056419) (lf 1044925280483565604) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 139648581017726) (lf 891809489148756016) (lf 5972893717)) (node (lf 8389107771) (lf 1117024659587399792) (lf 8389107771) (lf 8389107771)) (node (lf 827491) (lf 9371981935014948159574) (lf 827491) (lf 827491)) (node (lf 2056411) (lf 140750239850558) (lf 2056411) (lf 2056411))) (node (node (lf 158331889188880) (lf 126452897726518) (lf 1153049061915164752) (lf 158331889188880)) (node (lf 8412634141899923931268) (lf 9298276001523035996206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915945) (lf 124803965714444) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195157) (lf 1044912086343942156) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253521) (lf 3211601) (lf 8560181045397803286550) (lf 1253521)) (node (lf 11068532865974057385996) (lf 1117018059967332357) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 14027448523) (lf 1135020364117164086) (lf 14027448523) (lf 14027448523)) (node (lf 62129722695761) (lf 1022420479841370138) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940557) (lf 3416479) (lf 1153018272636338212) (lf 14026940557)) (node (lf 34638441930791) (lf 139648580960310) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430036119) (lf 9372026955618059157562) (lf 14430036119) (lf 14430036119)) (node (lf 2040053) (lf 1044959919260631078) (lf 2040053) (lf 2040053))) (node (node (lf 14698143899) (lf 1026916381612605486) (lf 7674701319752812838968) (lf 14698143899)) (node (lf 8523341871) (lf 1144009971319865390) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 9372081016405773746266) (lf 134705812644005) (lf 134705812644005)) (node (lf 14093884496544902529086) (lf 140754334302278) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3557072931) (lf 1080966174210916410) (lf 3557072931) (lf 3557072931)) (node (lf 1646665) (lf 1026922976333217844) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 882783598934523918) (lf 1007725) (lf 1007725)) (node (lf 3244321) (lf 1153009475066789902) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 140747018534926) (lf 1138823)) (node (lf 1035920284480454790) (lf 1135019265344110668) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 1080981565829988404) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 846758100450377748) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 3514795) (lf 8560181047596826542106) (lf 11476787339)) (node (lf 131403519221903) (lf 1144046255808168048) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 1135033558256894006) (lf 14027448525) (lf 14027448525)) (node (lf 141303419314353) (lf 1022421579755667488) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161240211) (lf 139647037456389) (lf 7305766428382346068006) (lf 14161240211)) (node (lf 12416516248) (lf 981897979068366926) (lf 12416516248) (lf 12416516248)) (node (lf 14698569883) (lf 9371981929517390020684) (lf 14698569883) (lf 14698569883)) (node (lf 16577781975) (lf 1022421581366280248) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894349) (lf 125353386082356) (lf 1153025970828460092) (lf 12684894349)) (node (lf 4228259873) (lf 9297996778346138517550) (lf 4228259873) (lf 4228259873)) (node (lf 8781695141208057757862) (lf 138000521257008) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162371) (lf 6789068428839538032652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3506491) (lf 8560117993903508357140) (lf 1220741)) (node (lf 12416524455) (lf 1144027564110495822) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 1135033558256894004) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177957) (lf 1022408384944848918) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593105863934074886) (lf 3342697) (lf 7674674284960909033504) (lf 9961593105863934074886)) (node (lf 925745) (lf 1026916383156109358) (lf 925745) (lf 925745)) (node (lf 6107586627) (lf 7896134307331279798330) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 1022413883442593828) (lf 811059) (lf 811059))) (node (node (lf 711652314142883974) (lf 117658348478550) (lf 7010609521500759752752) (lf 711652314142883974)) (node (lf 105016045559963) (lf 1117012564959494234) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114554575) (lf 9150666037728258162766) (lf 17114554575) (lf 17114554575)) (node (lf 9445854497302812360888) (lf 1022425979681292348) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12819112095) (lf 139647037456436) (lf 1153035866970128452) (lf 12819112095)) (node (lf 14161600707) (lf 9298140893534214635566) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 747674510601535500) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 1153018271025725452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139269) (lf 3211591) (lf 7305658333195195957270) (lf 139269)) (node (lf 11745452171) (lf 1080983766396960858) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 927853678659469366) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1044959918186889238) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 3539315) (lf 891800693055733792) (lf 2214731789)) (node (lf 12550824083) (lf 138549069316148) (lf 12550824083) (lf 12550824083)) (node (lf 16376168596) (lf 9298140900131284402234) (lf 16376168596) (lf 16376168596)) (node (lf 1859763) (lf 1022413883576811558) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 95661001654279) (lf 1153035865627951152) (lf 10268893333)) (node (lf 499765) (lf 1144050655398183032) (lf 499765) (lf 499765)) (node (lf 1876195) (lf 9298276023513268551766) (lf 1876195) (lf 1876195)) (node (lf 14020088513050675347516) (lf 107758784020548) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1319065) (lf 138546787041285) (lf 1319065) (lf 1319065)) (node (lf 56630687948871) (lf 112155286749236) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 675618016075104270) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326229) (lf 1153002877996924942) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646745) (lf 3342673) (lf 140747555405846) (lf 1646745)) (node (lf 26941189349391) (lf 1135032459483644004) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 1035945568885194806) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 124804905238554) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 1153022670682914852) (lf 7674638256168252850316)) (node (lf 93696104730989123407855654) (lf 981886983952089146) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 7896134317226884448332) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 1022418282294476848) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 1135002772669693998) (lf 1153025970560024632) (lf 14698111115)) (node (lf 69823216672815) (lf 963865983540707374) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229124) (lf 9150666049822886068324) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249067255) (lf 1130531063778312272) (lf 17249067255) (lf 17249067255))) (node (node (lf 92370051022980) (lf 1144016568994218042) (lf 92370051022980) (lf 92370051022980)) (node (lf 7047028807) (lf 1135009369000722484) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 78071970070542) (lf 909387) (lf 909387)) (node (lf 3178789) (lf 6789194530728616263694) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 7674674275065304383502) (lf 548869)) (node (lf 1368103) (lf 981896878013235276) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1080976068271767604) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 140754333843470) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812045835) (lf 3277145) (lf 6789194537325686030362) (lf 1812045835)) (node (lf 34637770711055) (lf 1080990361923141637) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893165199) (lf 1026940568519524406) (lf 13893165199) (lf 13893165199)) (node (lf 132507192074417) (lf 738678306463055904) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 3473791) (lf 1153030367264423972) (lf 1812127763)) (node (lf 3825655861) (lf 1135009371282964538) (lf 3825655861) (lf 3825655861)) (node (lf 12691900403601495359512) (lf 9298122895628379537484) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800679) (lf 891809489886953520) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073868947) (lf 102258474123269) (lf 1153035866164822072) (lf 120409073868947)) (node (lf 140200551768223) (lf 1116988373153005614) (lf 140200551768223) (lf 140200551768223)) (node (lf 61029942616103) (lf 9298240003512342544486) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304359002361) (lf 17181728856) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335435) (lf 3522869) (lf 6789122476433113088020) (lf 1335435)) (node (lf 3288670247) (lf 1026933971449659397) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1080983764853276724) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 124804502585364) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3539301) (lf 6789194540624220913696) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1144050653854679160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 1135043453861691446) (lf 14027432137) (lf 14027432137)) (node (lf 8892402629997261095088) (lf 1130517866417356832) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243022086067363844) (lf 10604306484) (lf 1153035864956862502) (lf 1243022086067363844)) (node (lf 136351858360472) (lf 1144027565653999694) (lf 136351858360472) (lf 136351858360472)) (node (lf 1794263) (lf 9150548944137946316878) (lf 1794263) (lf 1794263)) (node (lf 13872496543863466164312) (lf 101161714253880) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103364831690892) (lf 131950455947316) (lf 140750105542716) (lf 103364831690892)) (node (lf 1441185969646010416) (lf 8412643134799017001006) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500755045) (lf 639588119544446988) (lf 66527500755045) (lf 66527500755045)) (node (lf 3416479) (lf 6789095450437302304780) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3375425) (lf 1153035863748902932) (lf 188423)) (node (lf 12416589993) (lf 1080981565829988357) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 1135043453861691444) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 846759199962005526) (lf 16980484301) (lf 16980484301))) (node (node (lf 113811198828687) (lf 3285391) (lf 7010609512704666730528) (lf 113811198828687)) (node (lf 131953275027624) (lf 1144009973467955246) (lf 131953275027624) (lf 131953275027624)) (node (lf 1728659) (lf 9150512904345811009594) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 1130506871569350692) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 131951999639664) (lf 855780692129726512) (lf 1253401)) (node (lf 9224227824150620029082) (lf 1117018062517633124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144034166482518174) (lf 8486529212276024311894) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 2056315) (lf 1044938474623098940) (lf 2056315) (lf 2056315))) (node (node (lf 12819095707) (lf 117656804573238) (lf 1153035867104346182) (lf 12819095707)) (node (lf 13758931139) (lf 9298185929530488422446) (lf 13758931139) (lf 13758931139)) (node (lf 136904835916005) (lf 846753702403866636) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326221) (lf 7010609501709550452748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598041) (lf 3490125) (lf 7305739397988488773654) (lf 598041)) (node (lf 4093992997) (lf 1144034160575987717) (lf 4093992997) (lf 4093992997)) (node (lf 1695823) (lf 1135019264605519926) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 738675007928172570) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219409) (lf 3449251) (lf 1044923081460219936) (lf 5436219409)) (node (lf 31339638464533) (lf 117658348077110) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 9371972912422530613306) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131109) (lf 1022421580158320678) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 837765192095219719) (lf 7010609525898806263864) (lf 12416458905)) (node (lf 16912982202) (lf 927837185984856110) (lf 16912982202) (lf 16912982202)) (node (lf 64328477483045) (lf 9150612001129799385178) (lf 64328477483045) (lf 64328477483045)) (node (lf 1153060609606975724) (lf 1022431477910601798) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11476967587) (lf 927843783054671877) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 131948911968308) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063144) (lf 738668410858405902) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326231) (lf 1153003977508569102) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3440941) (lf 1153024868229808142) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1080976068271767557) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 963883575726948404) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 720657310883774484) (lf 1941707) (lf 1941707))) (node (node (lf 5033287691) (lf 3391835) (lf 7010591495007622332442) (lf 5033287691)) (node (lf 97318524510375) (lf 1135033558256893957) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434569) (lf 1144034160575987766) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347177) (lf 792721501991600160) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403094675) (lf 9060122629) (lf 8560081975002093977638) (lf 10403094675)) (node (lf 8120639543) (lf 981896879556739148) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278171) (lf 9371927886321861476428) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986798647) (lf 1044931877553332272) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797005) (lf 112159246352436) (lf 1044936275599786040) (lf 10805797005)) (node (lf 1144019321196232862) (lf 7600896323561772761134) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563297027211302) (lf 9372081023002843512934) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 17249067257) (lf 140754334580840) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597603) (lf 3473719) (lf 6789194534027151147028) (lf 1597603)) (node (lf 3825541157) (lf 1080977169327194190) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 1035953265466703924) (lf 14698504387) (lf 14698504387)) (node (lf 925805) (lf 140754333892628) (lf 925805) (lf 925805))) (node (node (lf 13758472331) (lf 3457383) (lf 7674638256163890004000) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 95668115243054) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948553) (lf 7896125300132025040954) (lf 16174948553) (lf 16174948553)) (node (lf 974965) (lf 1044923081460310048) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 102265185689658) (lf 7010591507102250238000) (lf 1237015)) (node (lf 32439015923739) (lf 1080981568917209174) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761487) (lf 8855419053356566134862) (lf 1761487) (lf 1761487)) (node (lf 13872496542763149099064) (lf 1044959920468590648) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88521357615247) (lf 136348502523956) (lf 8560181067388035842110) (lf 88521357615247)) (node (lf 1441184869865881632) (lf 9371873826633658515502) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66527500755017) (lf 1022399588180606988) (lf 66527500755017) (lf 66527500755017)) (node (lf 3547567) (lf 7674566187574735667212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3547567) (lf 6493974572352735019030) (lf 1237127)) (node (lf 385067) (lf 1135024762163740677) (lf 385067) (lf 385067)) (node (lf 100344827939107644646129676) (lf 927843783054671926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 882787996981035030) (lf 8523751535) (lf 8523751535))) (node (node (lf 7600842271574581174406) (lf 3457393) (lf 7305766425083811184672) (lf 7600842271574581174406)) (node (lf 131953274978448) (lf 113260301500468) (lf 131953274978448) (lf 131953274978448)) (node (lf 14161584277) (lf 8855401027962940342330) (lf 14161584277) (lf 14161584277)) (node (lf 2023651) (lf 90166597976100) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 138549069316103) (lf 882802290162434096) (lf 5972893719)) (node (lf 1548349) (lf 1117019162029260902) (lf 1548349) (lf 1548349)) (node (lf 17248690337) (lf 8855473100950141190230) (lf 17248690337) (lf 17248690337)) (node (lf 1007675) (lf 140754334220348) (lf 1007675) (lf 1007675))) (node (node (lf 12819095695) (lf 125351036895239) (lf 1153049061244076102) (lf 12819095695)) (node (lf 125907840344261) (lf 9150666020136072118318) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 882782499422896140) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260687) (lf 8560181039900245147660) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253511) (lf 3457359) (lf 1153022669743390742) (lf 1253511)) (node (lf 4093943821) (lf 1035953267681312868) (lf 4093943821) (lf 4093943821)) (node (lf 12322920481182758551566) (lf 1026933971449659446) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718383) (lf 828747000475746330) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 3219847) (lf 6789194542823244169252) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 131951999451190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134423) (lf 9371981919621785370682) (lf 14430134423) (lf 14430134423)) (node (lf 7852564533) (lf 91266109603878) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671579283) (lf 927837189810274350) (lf 8560136028093227171896) (lf 10671579283)) (node (lf 8523341883) (lf 1080959575597154350) (lf 8523341883) (lf 8523341883)) (node (lf 107598382910851810972958756) (lf 9298239996915272777818) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 1139548161054703804) (lf 1044959921408114758) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013887651) (lf 981886982408585274) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 918836583665713204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052578913616040) (lf 828740403405979662) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277083) (lf 6789122473134578204686) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 8560181040999756775438) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1117004866834595916) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 1117005965339246644) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 747678908648046612) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 3539291) (lf 828747000005984282) (lf 11476770955)) (node (lf 97318524477583) (lf 1144040758250029158) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 1135032458745249846) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347121) (lf 1022418281220735008) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013723795) (lf 119855827861509) (lf 8560118003799113007142) (lf 12013723795)) (node (lf 8120639529) (lf 1135019266887614540) (lf 8120639529) (lf 8120639529)) (node (lf 104576584816600607743361050) (lf 9298185946023162839116) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130775) (lf 846777891659677752) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684845197) (lf 117656804573236) (lf 7674701321951836094524) (lf 12684845197)) (node (lf 4228358177) (lf 8486340039101441851438) (lf 4228358177) (lf 4228358177)) (node (lf 135805189808295) (lf 9372081032898448162936) (lf 135805189808295) (lf 135805189808295)) (node (lf 17249050865) (lf 6789041407241773760524) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 303109) (lf 3391803) (lf 7674674278363839266836) (lf 303109)) (node (lf 7046897705) (lf 1135020364117164039) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921925) (lf 1144039658134208564) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 738672808904917014) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863553039) (lf 3228009) (lf 6936804522011184791584) (lf 43433863553039)) (node (lf 7583703087) (lf 927837191353778222) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 9150503897146556252218) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 140754333990944) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 113260301500423) (lf 828759094633889840) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 1026940572411920474) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1695903) (lf 8855473096552094679118) (lf 1695903) (lf 1695903)) (node (lf 136905641238713) (lf 855787289937690684) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014166282391) (lf 139646432870405) (lf 140750239793214) (lf 105014166282391)) (node (lf 13624713411) (lf 9371909855430677545006) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 1022405085738827788) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227913) (lf 6789149493632830849036) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204807) (lf 3260741) (lf 720658409657204758) (lf 204807)) (node (lf 3959808043) (lf 1026940568519524357) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 1116994970222805046) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 82470016581654) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 3391859) (lf 1153025968949411872) (lf 2214731791)) (node (lf 3959873587) (lf 126454441230388) (lf 3959873587) (lf 3959873587)) (node (lf 16376283284) (lf 8412697184591615311930) (lf 16376283284) (lf 16376283284)) (node (lf 2056403) (lf 1044959919126413348) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 139648580960263) (lf 891809489417191472) (lf 3825475609)) (node (lf 4094124085) (lf 1135039058096914544) (lf 4094124085) (lf 4094124085)) (node (lf 843875) (lf 9150666042126304673878) (lf 843875) (lf 843875)) (node (lf 2056379) (lf 140752723623998) (lf 2056379) (lf 2056379))) (node (node (lf 10805829785) (lf 131950455947318) (lf 17180622936) (lf 10805829785)) (node (lf 1630279) (lf 9372062977818008420398) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1044912086344032268) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227925) (lf 140746884317196) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384593) (lf 3244369) (lf 1153030366324899862) (lf 1384593)) (node (lf 11068532865973654683660) (lf 1117018059967332359) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 114912858300559) (lf 1144027563506122806) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 882790196004290586) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 3441021) (lf 6936804524210208047140) (lf 11879587985)) (node (lf 34638441930775) (lf 918836589168787514) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577650839) (lf 9298276008120105762874) (lf 16577650839) (lf 16577650839)) (node (lf 16980549861) (lf 140752723427366) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 1080959577141149742) (lf 855785090176237624) (lf 12550627475)) (node (lf 34638576148527) (lf 837765192095285294) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474179749) (lf 9150621013826612281444) (lf 128108474179749) (lf 128108474179749)) (node (lf 1720444884832141374) (lf 124808529117264) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3557105701) (lf 1116994970222804997) (lf 3557105701) (lf 3557105701)) (node (lf 4899528773) (lf 1035930175722176564) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 891790798189281294) (lf 893003) (lf 893003)) (node (lf 3277089) (lf 1153011674090078222) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1153049057485979662) (lf 1204359)) (node (lf 1035923583082487942) (lf 1144026463994478597) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107553867) (lf 1117010363385823284) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 1022420479438716948) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3375461) (lf 7305649331493499338784) (lf 13624270987)) (node (lf 96218744414351) (lf 1135043453861691397) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595533) (lf 1144040757645852726) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 882793494539173920) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 95668115193863) (lf 7674701309857208188966) (lf 7748434236364146507923)) (node (lf 16644513960) (lf 1026933975342153806) (lf 16644513960) (lf 16644513960)) (node (lf 14698504347) (lf 9372026965513663807564) (lf 14698504347) (lf 14698504347)) (node (lf 1144050661371723990) (lf 882806688678707256) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12684796045) (lf 126450682724357) (lf 1153029269363392572) (lf 12684796045)) (node (lf 4094107697) (lf 9371783754641110941742) (lf 4094107697) (lf 4094107697)) (node (lf 9076843046387410583718) (lf 138001058127928) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195139) (lf 5903633720499123699724) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3522875) (lf 1153022669609173012) (lf 1351813)) (node (lf 15637749927) (lf 981902372551442437) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 1144040757645852724) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980517101) (lf 792716004433461270) (lf 16980517101) (lf 16980517101))) (node (node (lf 96216999387275) (lf 3359083) (lf 828750298272432160) (lf 96216999387275)) (node (lf 7583703057) (lf 1035923582410866734) (lf 7583703057) (lf 7583703057)) (node (lf 6107586579) (lf 8043708259921224646714) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 828752498033885220) (lf 679987) (lf 679987))) (node (node (lf 7895918115861830975622) (lf 119857371734106) (lf 7674692308155511570480) (lf 7895918115861830975622)) (node (lf 103916399648939) (lf 1135026963469008986) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698537119) (lf 9298239990318203011150) (lf 14698537119) (lf 14698537119)) (node (lf 1153058410315284664) (lf 936852083230507068) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87421577519247) (lf 102263641554998) (lf 140750642413636) (lf 87421577519247)) (node (lf 1613893) (lf 9371927869829187059758) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 792710506875322380) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178765) (lf 6936804511016068513804) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335877) (lf 3227975) (lf 1153012774138593302) (lf 335877)) (node (lf 12550758563) (lf 1117012562409111557) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697860) (lf 963882476215304246) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449731119) (lf 140752723296278) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 3252619) (lf 8560181050895361425440) (lf 3288473613)) (node (lf 102266595197074) (lf 139648580960308) (lf 102266595197074) (lf 102266595197074)) (node (lf 1761367) (lf 9371927876426256826426) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 828753597545512998) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 95666571739182) (lf 1044931877553242160) (lf 10805780631)) (node (lf 8389107765) (lf 1144052854421438588) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 9372062999808240975958) (lf 1892579) (lf 1892579)) (node (lf 14020088513050675216444) (lf 107758784053316) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1319057) (lf 138547525812278) (lf 1319057) (lf 1319057)) (node (lf 98530627489893313900199942) (lf 113254932594740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 1022399588314824718) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162391) (lf 6124994650483552600078) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646761) (lf 3424599) (lf 140747555438614) (lf 1646761)) (node (lf 34637904994343) (lf 1144039658134208517) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040730831) (lf 1080981565829988406) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488242360368) (lf 84669039869978) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 3359103) (lf 1153024869706203172) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1026922980225876026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 8855365009061525962828) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523817079) (lf 846773493613166640) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698373275) (lf 1144009971319816197) (lf 1153029269094957112) (lf 14698373275)) (node (lf 11732696719070832541742) (lf 981880382318624814) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 9003074085041039229092) (lf 9372026978707803340900) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067247) (lf 140754334384208) (lf 17249067247) (lf 17249067247))) (node (node (lf 1026913085091496068) (lf 927853678659469317) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416069) (lf 1144016568389681204) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 124804099932174) (lf 909355) (lf 909355)) (node (lf 3195173) (lf 1153018271159943182) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p34698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487e210845e9eab104c04048c18ec218dc604881b884a477a274c75723ba0d2c8f082db05ba4aba098c3750cba1d2c5f4870b0ef6240c3d3888f026213a23d5c3650eae191c8f244e98a6e14b42998c171852307c20f84b70a2104ce3ab876b0eda1b2c90f413189d21d2c32e837517d21c2c3bd89030f4e230447f87b1108e223c2968c290a66307c25b8537182e107c28c816b063e241c3d5881b101a0ca412782b324da3d5414581bd039a023405b82b302d609ec0d380a7262e0d84623931b075a4c64098813303aa4c760b687f10fd323b43f45319a0c24c64837531b85f20e8482d904f26331e5c16353178566093c385874b23de09d417c862f0c7241c462087a98f2e311a274c74b0cba0dd45f4870b0ef623fc3d888470a5a30a42998c1f096e14dc60b89070f56206c48287a910fe26b44d4834f049e0acc93691ef05160eac10482f9061a02dc27484eb262b07541fd87f72627493c0354f558eae26bc4d5834724360d2416d82dd188e184431182610c72148c018860718123d541e3854908bd47763ab862304be09848ee5311918223d4435530f896e13a2986c7b110194c2e32086a2a6131b4c1a253078c9e1dca982c8c30c0d4c0e33382a6a6031d24384877691e71e9c47952ff891a19f2947c74d083a18dc94752fd8eae15742af861d0dba30cc61d834b0c6a1c1c32a834f06ca1dcc62388ff0dd64bee3d888f10eb94be63ab864b0cb6197460b8b7108424bde12d8624a5eb18e440688f10eba1b8c3758c3307a611942c180a703e609e2979c3d308bd4bc63ac879aa5df1b2c36f84d6a5db240444652a38e9a145428985fd25451de693c8778a5d71d2c3bc52e986ca1d5c973c6f90ed54b9696f8be8a5c7196c3bc521b8eae486a970c8f311ea212296fc70b0eed4b763a488ff12061ec43d388f1111e145428985f70d661d6a96dc11502894b6637c84d6a5af131426380308597092416242c7859601dc16352d58cba1d2c385837d0ee94b4e21684290061499e9338c28a5a305cc56d52cf8e961d6c966d27f25971d2c38386550ee94b262af866b07d21c742d052c7a4fe1d82962c7890f094b0e1c18784a58308fc11c857ea57f157c2b1821aa57b47ec3b952bb8f6222fc30352b98c0e0a2446088f51031225630388f1120222fa3d6c7ad11294ade31b85230e9648843ad92b591e21ec444688ff2429488620f865b0e961abc359877324421442959c8f5111d4abe21892aea5630e0456d52af885e00c2211c427084600c2956c7732443488444752ab85ba00c2954c62f11fe1ec446492a7857a19ea93ad27512094a963a5888d11fe1464951c6b90ee54a862b0856300614a663238645188e4a64619529fa4e21dca94ec7090ee54a6e47c886591a2219294cc6eb0eb94a5e47988f511954a568f588c8a527130427d529192022322947c9030f4e223c47f87b111e2148c3ad86b30a214a36327928b8e961dd2944c2bd0cf94a1e0bf8c090a4630a2942c55d0dee190c2bf525d8eae4972941c0c704b60e04155528184b60aaa93fd25911fd49f61b0875c903b0e1456d47af8f5e207293dc671182d49e61b98be8a4db1d2c9365277873e0bf293ac8e7115949ce12b828886430c84303458f87ba163a938c70b17d149b6127837524d949be303889311a2230a936c77b120e1eac40d82b30511497e127925ea4d714b456d526985ae0cc2933c18515b50ce612b82d706714996134867aa4c731243b9c74b0ee5498637c8766a4bf0adc144525d82e60d3292dc88d24b3240447852558e961dec92a828ca4af234440d525590362344483525381a2033c0128075027d494610c866d043920ce0358833249f231c3dc524d876a0fb2925c0410132115405941ff807e08e40ff524980a208ec14a8218a48f1f54922c8ef0fe5044e08981110dc1490e206847b096549062a6854b0d51437692090dd07f24382871d0e321ce101c87050e388121014871524187f6101486d523f807a0594040523d8b26103c91a41ff83ca07fa91dc053077610841f5448389060eec1f5523580a248d291cc051047a020291bc4250c4948d610e802f07dd48ce27984ed0dc148c6029840f010148be20a87390d3617b23ffc8ef0ffd48b611c805103ca0872915c0510476087a42dc8ed10b5129e2538080a4531054040522791e21ec441a88d50662180c36052258be617e4360833111b2239c41c5223920220d2910c7a71205480e2aa86ef0c6a480a90fc61106891dbe3a8876ea43b15742be521b868e0d2436586110edd48660f982b104e5485e1588274a42b1d2c32d841f0ee61ae4288521392160eac426c7af109948463b085f90661483e2ae83d30b054836376863906c61d72903c74b241948063a592070f6223c490088370f4e240c906c7770ef21abc2f8875ca4030ccc35a9200a417240c904c8f5106d481e3a5883511fe0ccc35d8776a40b0b54198520383f215c2900c3350bf21d728ffc5a30e5147f63a5865d049e1dd48fdc60723f3240c190c8f511810c7e190807b063d47de37286370eb947d616b8336a3e70b6c10e51f18dd20c4c39551ef856619741ba83a70eea47b642391eb920223fa8f4c63923cf0d843b051e58df21dba8f1c7ad1211478629086df0695477e2618520a3bb148426584cd0061179e03a807b059d17962f2807f0bcd) (ReplayFast.packedGroup 6 0x1b1439d52158c42185491c808123f3013415751e5a3da0e9a47fc9071356144a461c36f1eb113763a891e489ab135436484dc91830ef41da84d2917f0b7416d8422911b1d4c33792c2907f20fc427889690ff1d4c38c86690f0920763a7837925bd10b63aa926085571d449304131855610b45fd813125d2311a098d26b18521d342168bfb0262312440e834f117e190447f8c0911e2230420e8901111a21fa45fc81d069e49ac614874d085a2fec0988c490556189c3068609188222fc2918c090c8a4a6429a8c3311f2305c2aa88d1057a107c32888c3119e19ec30385a5049e30ec5b88719258522fe40e834f24d630a43a6842d17f604c462486270ec223c4480888d10fe107c938487fa4d630a43a6842d17f604c46248511096e14c460f481d885a2fec0988c49055618443068609103a4c243c247b191ce21fa216c7b1188e191c6049215185222fc20c842c917f1ec4623863f1882190c6198647181247e460b848d0ca2189c2aa82530e9e181c45f8901119219e42d28c3b0b46230c46889070c16182493483d70b321bf438c9262a3f3485461487b1188e094c3218c330aaa18fc620874f0c4e14f4624864f0c0e47e494f5215a42a307c93c852f182d49e690a8c1f0f62311c3238c09083a094c3218c330aaa18fc620874f0c4e182c3048651091a49a430383d7117e240446486790b46169461d871d0b3148563d88c470c8e302420e82530c8630cc2aa863f18821d3c3139215189249e493d8c170ca212343038679252222fa93dc6270e9e1ec4623863f1882190c619855504a6191c604841d242a14d462452798f62311c3238c09083a094c3218c330aaa18fc620874f0c4e182c30485a30b4a30ec38c859907ae49a4938c535182d49a6328848d0c0e4c442365267913a21c290ac64f0e124af28fac84f107d26ae46888ae91ff189c320863d181230cc37587631183148c4d547b195b6230448088f106b61d3c31387b125323024291852d18511de63a7837924d11dd6159828a8557189c30886090ef231243a5813117f649ac61487751882190434b863f0c7a30246238c33083a094c29192b70aaa1ec460b88f911e2234448088c311fe181c32e8b7124e22b6c06382ab06d21dda3bac779189204c45fd874b0c4e1dd447f890111e247d43ba88ff120223c490a8c330aaa241c46888c30ef23124327926b185204c45fd874b0c4e10741298606a42b49ac6148779189204c45fd86450c86302462385230f611dd63bc8c4924f2193c3a592710ee947d6604864725320d6c62351e791fe20d48efc74b0eea1aec19847798ef226ae2958c288f4f488c47847798ef22fec3d3878b188e1ec44788901118320d41aa825317d221a63a7836b24d11ec63a7862706b61d823d3c77917f61d3c31387910f16310462383550a46302494c836711f223c415e825311a22404408883504ea029c56d81db034e05ac8fa8be88ef3189c308860d0a7e49ac3c08c4718521d243bc85231812191429885351866307c60b83610aaa1bac25b841f253223dc47888e712022364446851902d60d341688be90e221b023bcc53f188e1d249358c290c4e14d460b841f0a62307c25b91e724b614422c7c3dd1ee514fe0988c490f164ba2151c90110d106262ab858e826304c444787a712061d2c93c92e482634ac4623874b03123024098929f0bfa196c60b82a30a7e30a428884b7255d14fe098929f0cb610b660b853f15b50a8e2918529185104c60c48c09054604c430792b1188e1d5c94791df18510a8e9588c4702d60a8c93344298e0e19543b942a3a562311c94381898262189c9588c470e96190462083610c9e4a6493f8778830f03b40654131a562311c0988b7104b61d5c1518187031210a42ae855f0dba30cc61d834d0dd618c41b492ce88531d2c151834f030e06244608c290eae04c45b8825b24f6144435c86b32562311c4d789ab0ebe23c43d888ff242a4a7c3bb8c170c960da4312834d085210b416d92aa91834ac4623813116e2096c3a5875724fa4a7c47f87b111e22302951c61b0db6148293ec64b0cb618942158c168313062428fd26b1851144e1ee858a83130d3c9588c4702622dc412d874b0eae26bc4d58523181218e497e92f90ef223fc3d888c911e21d7437186eb18660f4c2c1857d0b4609140fe802705b607941a68381254e310433384a90c4a4bd42328421056202c406582a8830f0a8c1a792b1188e04c45b8825b0e961d5c4d789ab02d6061c0bf8c290a4630240bb817b254218e493d92f90a324a9435992fa830f05ac151834f2562311c0988b7104b61d2c3ab89af1356144c614851f0312061c29392a1183e18943848667188218ac9639306a4cf499c96e92a285470a8c0b592b1188e04c45b8825b0e961d5c4d789ab02ee05fc0bd8c29254249ec28a85190a4612d435986b918124be431c9321068a0da43bd88ff0f6223c493e53218d960b6c26983c7006149f69588c470e9649f2151d2b1188e04c45b8825b0e961d5c4d789ab06920d2c1b486cb0dba1b7c16d82dd17d24b7c2748c29251e302421186250546134c1e38031015e029293dc417083e49ec31252b186ca4b44958531f8b4a19ea958c13116e2096c3ab92b106914c6e2f39319848e0c9a98bc49f0911144e28a8513083e12dc60b92af8a5e307a098c13115b5)) (q (ReplayFast.packedGroup 6 0x7c62b181f0819b013406640d1809a03422cfc55f0b4104fe027813e8283013c0a04145809e05120a1c04f0285033e02680ce8193013406440cb809a032a059c03b016504f6027813c8aff15742bf45818aba16022cec55f0b3d166e2af859c8b33157c2cd41fd8abe166201fc03f03f9081601f8204840300fc1004203807e080a1eac04107a90d163ab8344868f1d5c1a343498eae0d221a5c757069548363a4920c8b0715742c1476d8ea21db23b4c7510ed11d9e3a88766a57f01349af52a38e924d4240dc7551035433e01f90ce8afb18f42be4fb58eaa4a8a136c051257d09a613682691f691e763ce8016a6cf0fe47305365819202749b1c09f0c494d8615e82b317a10ef61f78561077a1b828f1c61d0c3602949504871a19a45c41d29142835706ac0d280950165163632a858c8ef71d2c32d846f0ef6478c438535f81de11dc9ac535d88e60eec1f6535b8d8e1b3c39d5359813e032a9abc04d00a20aa29aac6f30bae1cea9a9c63503f209ca9a8c74d0e9635d29a7c5550aae35e29a6c7070e12354a9a5c7170e8b1bd439f44d98dea13623a1c7430d861d129a4c6f509861b82867c071004208027f8d0cf1fe211ac86853478cca127c35453458dea1cea986d1eb113d479e3a491e6906b4c3441a53438dd618c43aec7490eb94ce62af9338a6831c4c988533f904a204646888109c3f00f401f8e1f1d8a0b9c78c51eda3da0ea299ec7e902d94cee12b88688ebf1d243af520584ae481299cc5cd0e2a4c2292cc66509461aa28f3c75d24b2479a437c8d110dd4cde47e884d074d4b363a492cd0eb94cc60fc9330a66b0b54176533385be1b82998c6350aaa1bbc1ae82d3060e15b4997c2ed114b22944688824a65b00f402084d4a657094c1a98868a653228c473880ea64f0b4c18382fca64b186435448179202205a991c1f91d893bd61128ef4a623198c3c253098cc2166a97ed223108d49e633284a30d4522b638b873a8afb15742be4747915a239c436457d8de6175c2be46c58e8e1b5c3629278a54b23444525279807a010426c47c9808a23b43e480baa4c719542c547b791be1edc035526190fa075442287fa9cc31264717d26300d51d1e71792a524c2178c30a87470d5249e43398e60a5f3228c47388f6a5eb021402280bb1eff1f244768f658fe20752730cf7f0d8a1b3497d8eb701ca1c847c4840502b2126443b888591be22142854e2f8d8a1b3495292610bc618543a386a924f24bec2e686730e42119c7bf8eb701ca1cfc7c4840502b23d941f892f51eea03b40258081247e058471792f91cc13d967bf8f89080a119c36b86cd09be142444288df10ee126c7b292f509f603b47c5c16101013d969268f65087e3e2a97dd2ab0e7d4be608084e50a1204dc972c8810fbf23b43ef52ab82ce4aaa93cc6150c3e0134029848924f24bd497248d791ea235c36052f59efe3dd42358e06a5cb1b5c02780530d9a13ec5118f8909ca3dd293cc04f1cc13be623584e514451d1e93085e3254a1a7c3a38ef90d9a1b1439f86d7247e135a3dcc7b900d53b1e0ea8ec70fc53be67c48f150dae1b343108615009e013402880531cc2381c77c82a91eea13ec14084e512e120de44187d591de1f523a3d27924c220dc34f85a301f21d1a958c4010a151d1e78a8eb70dd618c42aa87470dae1b1426983bf0ad6228c47388f707461d72922c101026d20de36686c5106e1cfa3e0d2450f813ba62588080906f3ba441b4f599eb233ec1ba8b9c9eb30dbc9584ee98ea61d5c47f8cfb1d0b0dac65548c393f60de44ef48af8e0e1c3c655482d91ce20b241bd261106e17342f192a525ca3ba40a38167115e230c3ab87531eb20e340e38e84a5cb185441b84b10d513ba63a986210c2a020491c804d155a0aa477452dd8dde236647388d90d81208647a88209d0b09ec7ac82a11d0a3ada963c8df11093a1678a8e071d0a038c961c045011a075405c87f1252323b43e45215910a3b1e46f87f491871d4c31086150eae0aa415381cf071922be3a98757115d20de93085cd0bc6168c93c92a50d9a1b1434f873f2586230c03a8161106d22be1c58f58906f1d5c47f8565058a081441b88ae91ff0dbc1b98c58906f3d6414c8836915f1d5c1b38ced115e30f241bc5550e8e1b5c366861f0c2a1d5c7639215106e23fa763c7070caa3b1c27d52158e0e19542448ec787ae1dec93a858a91ff1d5c1b38cd3184222be1a88ec6906f1c1c32a877b120e240c46888f5115e20dc2898cc918ea094c1a987789187178c2e686cd0d8a1cfc961869f0b4615543a386d70c3e185446182c3242a020491883690532013c54884fb0912195438388ff14a1230e2f185cd25861d5c9158ee9118633b45ce8c5906ea4a42461c7530eae0e2c4614ee98ea61d5c1c58a9112fa277c1ba8ee8a5871d4c3ab8cfb0aca0d4c1b3820518963b1e0fc8ec6a5630db45ec48ff8ef623fc51c487590ea4abe47787c0a55703dc0404f8f9f1e3be42c48f749dd3082c77452a58d9a1b142f0873aa53f03e40405279a4f21d5c9308f4f0bae4a7c672835118694a7e2eb929986be0d545fa529184161d4c3ab838b043e3ba2943c6d70d8a135a3dcc7b90246231c3ec527d87f649ee285924f80d6493c44352798eae0d9a931d2630f6d49c620281590a16126c934c88524c7237c43b52618d9a) (q (ReplayFast.packedGroup 6 0x51a635b86bd28cf4a2ca32d20b0661518e169830705d93d560208f549cc310140728e60a8c30d4c5fe545f812602caa2ec8a30e51516e2f8928aa8b34be42b554578d760cc2a2ac08d0175514e2028f7a90f7226c43d4497844a125aa28cf6b1de216247c1544f86c20d4c67b544d8e0e4b2c93a88dea89701f419252538816494aa24c70725964e2ca23c8a31209511614c80ed0589510e8da918d07324582717c34b1c5e0d1aa20c6390ec150fe0af8142a87b03ac067543b8cd61892a1cc82305dd50de308834aa86b08c498954338706096c44686d3069950c61a383490da618643c2542f8f8a1f62a16c2d506a20ccaa15c075059950a612d834ca84f4c4ca1054258dfe1ddaa11c16b069550864438506a83f1bc439d541d8c6e1d82a0dc115027d5066183941785a60bfaa0ac90911f64bac3bb85f10d5e1d6aa09c66b0e3a0fa40fe541183f21bbc2b6540f85a62362a06c65d25d5502e38088d8a81307e417654078e261ceaa02c30f0e550d061a086e0a5a74b4c31254038eb649fc3bb53c98de64f22300c6010a214fee376863927f5500638a859ea7e30b5c9f853838c6e4e0a9ffc70f0e22353a9fec20b05114fee1b18762a4ab197c92a53f984c20d229fbc8a30e554fd63dd88f0a7e7496c9af53f185a62fe29f7c2d706654fb641386c0a7d7168c2bf53e989ae135437d83d4a7cf0acc1d353e58982135a9f1c3c709a54f860af813ca7bf1f543d953dd82fe13a219ac35304a60cd29edc8a3107138be12d8390892f38bc24b53d986260bba9cbc12d272d4f5e1b2921aa7ab027406853d384be4f4613092d6a7931c549e452638b8e498a9e7c639279b0d843ae53cba3d614442fe8772a793171c9dd53c7a306139483753bb83fa1674304866d25824eec10c53c58986134a9e1d27f0eb94f0633681fca77f07a401f53bd8c9218929ddc1e50afd4ee61da83eaa76f1d743d38332a76b066c26a53b38cd21c642cf81fd047e17ba9d8c1df0aa14ebe26084d2a75b08fc10c53ab82ca0c729d4c3d509a54e9e42a83c4a74b4acc28853a38782211403553a186ca0e329cfc6e70ad54e7645488e0879f19141e7921ca737235c481539984b60aba9cbc10d02794e5647988e2a72704549c8c16102794e3e3789364a71b092c2f4538b8dce169c3945389848e0c729c3c25b06894e1604d80d0a4c719149315383a4b61d8a9c0c237045216329bfc4c326fb0f4c269537b8f3e1f2a9bcc7df0f454dde1e984c10df6134a9bac49d26e71084979c64525e54dc604d80caa6df18dc3ad52718c8a49c29b6c64705554dae32182aaa6d31b949b3c6370a464d7c92d875aa6cb191c3b3535f896e148c9a4c41d0a214c861208204a60b09242f452df883e1442962c11502794aae20e8514a4e31bec931c3d32439139e3d884e6a4bf03b40675255849e2312895d12b0b12472a929c3b507dd491619088aaa44b1e743d1521185ba4c82902c04b26cd47be3a49210a3d301349b251e18cba49522fac5f5244924063a591ee91eb039493845138e1a144a477c75723c116362ab858c91db1d549a448e78e9e4812472c0472489237e2ab926291bb091c95548db8e9247a246ac16106392346329925e919f013c92948c78ea64b1219cc377067122e63a592de916f03cc16743358e9e0cd22b5c5550ad5162e2ab858a83f700dc0fd43c180720f021e1c039078502ae01980aa8273011c09c4137808e04da09dc047027504d60238134824b00d409240b9808a02e205dc045017502f602280bc841f0124107421180920842106c0490419049e01a8126878b00e41e242138092084a091c03502450f8602583e087c7012c1f143df80960f7a1f2c04b07c91dde3a58776914323d445047bb92021eea454c901115120a64808828802f231c00b4857918e215a400c8c710011f1646387c4913b231c45c47cf918e1f3a43cc8c710f1218646388608f43237c3d0485f91be22da42ac8df10a9201e46f88068fc7237c3f147d791be1f5a427c8df10bd20c64278830904f213c4134815909e2052433c89d10cd23164689304917b234446748a391ce2392411c8e71045216647388a2908b211442c48bb908a22f2445c845111521f6422887c90c72114431489b913622ea404c89b1011200e44d88028f3f23bc3cf485391de214a3f5c8ef0fd51e76476879c900b23b440246c191ba1b023dec8db0d811eee46a86c08c0f2314303406b8f7a01aa3dac7bb00d51ece3da806a8f471ecc03540178f46005a3d2c7a5002d1e863d080168f3f1e7c00b535d9206223e47a888f0a314b8e3a592e286631d3c19843338e9e0cca19bc74f066d1d6e3a4875a8ec71d243b147618e921d828fbc74923ed14563a685148a331d3428c45118e9a144228bc74d0a2d15b62aa856c8adf15542b745718aaa15c29acc05326b94d460269358a6831d4c9a053118ea64c420c3c04d030d4c262af9308a68f19049a346c58ea21b12928c05124a14b9e3a892e6a5831574960524d80a64932941c67125054b6e02792daa47b196c94e448380a6120a917c23f247947ce125922e8433014410c421b80a2086a10ec05104390886028822087df014c1f743f380a60fca1f6c05307d90fae02983ea87e3014c1f847858ea61e1210fc051043d1dae02891f2869b1d5c1a645218eaa14822d0c7510ed5) (ReplayFast.packedGroup 6 0x4a2a93cc63d24f10a4e149829d0c49531e08194c68387070ca0d55a189ca04daacfc0f508a60264059412582060b9c092427980f601f42c985ec84e309c42fc8278a917104ca45521583aa485428153518296041c7638134906f040c277c155024620dc281411989de046409f4485890a4d42acec48707d5566e11281e103f5566612582430afd565e2439370ab2b0524a41409d813a0a4c066524783aa491c09155938816121c9dc522981f648a2ac8c03908024c4a7e3c08d01713efe7df83a107363f1a7dfcfbf072e3f02ac7c4e51cb9228645088aaab1b026c950558b809e04549508171027937ee06b8dfaab1319dc7525587829256160808134a94715742af8c2f186616a46184ef5ab0a3bd476b4e2782b205447134d578fb2048a6a5c55d0abe355ca518d4aaaef55dc61d5585846208ac75c558381260332ac0c69f271955fe462883b066d55f603b8075064d55ee03e807f064d351e2ae855f1a8e35442d98d4ea9a318a4a685579826e4b9428155778b4a3102abac0d526251f063e081d4a45b15742b1922caae7488c40f5571829604daab7c04b008e394aab6c6cf0db6157c2b084fb08f20fb2ab5cf8d1f0e1c9479955698aba158cab3c245040155962409470aac7226c3da556188220f5253bc03d14ed0cce4819209066555762f086a2a49f20143d1522d848608022b4c6ef0ad20bb280fc24b063929de0878095254127662ae855f135b01f403d85e88b2f0f747b7417d8dee1dba0bcc17d02f200c2278c64f0dfe4a2a02bc04700ae3f9a191d24f0a05016e430888680af012c02490191ff613c42c9859713b21cec80e89ad0aca01247fd8323201a012c80c84f10b26407c2c2805b00b21c942e0889d110e015a4d6c0491ff60c8c806804b203213c42c9901f03fe3fdc80e8725135a07e453b501583da0b7a4ecc04b203201247fd84f10b26407c37a86fb064607fc8068ff7202a4072278c0491ff6012c80c8e071c0a276410e802b03da48b4278955d028148b6025901900923fec4ec901d245a3fdc37a86fb0646403480a901f081e17aa80ac6fb0dea55843929015135a13441738fdc93b340740248ffb047a403411f901f0e4a1d0c4d6830713b1015e02b805b0a164072ab0c7250ad229da27cc857110d13c627884f90dc1557e3f987d50249557603e807b2469556e11e821caab33f74173900caaaf079401f4b6d8dda1bac5b6555585b6097c1a253ad8b3e4eb40fe55538b06091490e54e58dce5392aa8c6990d1a1892aa7c4b70a314fde1b988b9061e4fdc482554d8e164a2aa6cd4d911c1552e1218204aa9314643d6890924794e0e9af85232705551e9e187728d5b07e4a8746ab8d5a182435555458c8212a435145138aae144aaa1c15f027d147636f851d23ba0d3292dd25b0a2d55069e79297254d54fe16987110f7554f60158218aa7742bc8688399217954e60b08142aa6f4e543955535915223c2a99c8f9117a19e2a98c8f30eb954be2d98726aa5b0b8c2b6552b877e15aaa94d1f512164a2a907c6fb241d53a631a831303f253a2a93c373251554962d2864d254d548e12082c4aa434a2c2ff8330aa3f1ca445188ccaa3b0af4139533586264cd2a8dc71d03f94a9e31792a6aa33171433086a2aa2f4aec4065515918a1ef2a89d4472515544618982d511ae238c394550fa8c60b4c9f6550d848a0812a85c2d30f75542636884c50e76541e20983d4aa0b193c1b7946caa070f7491e89072a0321bc23654ff861e0dac99592fda5fa0e9aa7ec2bd074d53ee1298330a9f3168c158867aa9ef0f4c2be54f58b4649c2a79c1e5043153c61258324a9a3193c37f85b329a24a2a9e8c6df29924f441a5521f893a487aa6ed4dd120d53be45088caa9db517448254eb8b6653a62b694e7a9c61ca2a72c5b30ad5538e45088e2a9c347ac94554df8b4a15aaa6ec8bd0cf5536e3688740a9b347ac3b954d78dda0d643ae54d5a52a1dcaa69c17f1035534694a8678a99f178ca1dd32d010148ee1f783eb247650eaa66c14110c7046408b86e0802b0054007846b01760f7c43187d0a99719b415354bda97a1e8a232c5e9280217ba230c4650c1e1182930c0e524c21252a64c2db04be0d2aa63c3f70766048ca5383c0a98b162410754c3804e02caa60c7f503a90c8e0b0823d064552fe2c4820f07ca202e431880aa97b1f7c09a54bb806603843d154b98ae6115c1ea54b78c22188c23154b58c7a17aaa48c37506da0dc462d47fda9221ff28ecc3c1108a1f1a895d12b23b150ae03d942a8027004c10654b3a94e048aa58c2cd048e09243a154af8f8602aaa56c40f07e152ae36186d109ad52a6304861708c5529e42287dca94b0554a4354a38b4a3542a50c8470751527e04687c8a93b0ff43db549b80fe0b32a4cc62b0dda0d7c3ae549788a6116c312549588fa0332a49c02901655246402820ea91f03a4a2f411b82361b82a46c1010245520e08094828aeb15d4100548b8aee17baa44d42f0245521e0818122a90b11e427a83eaa8fb0b9ca3e548391ca52063f087d5024551fe00780aaa8fb019c03481fb28f2049aa3dc8050ff951e640187daa8ef0be40f08210a8e70214a395475a55e1f2aa39c0bb0f964abc0555471812603a406551dfa3d6488c8ef546f9092211c90491eb23bd51b63a7946928d7231441d890723bd)))) (q (q (ReplayFast.packedGroup 6 0xd74878569d8b4a363ab4dc6290b4a5494a779410ad330a9c152867126e15a5e12482ce97a70af41598bd2ad275a4c1cc839b21615a562d48d7a83e319b410b81f12a1a1662b49d135073a42fab48c313061e2fb2b47c0fb059d172e2e582410afd061e1538187055d4b06960821cad1b00a4065568b8bda15fab44d67900fe104cb43c03f0afd5a160b98348ad0718bc13a568188c2118c0208422acff0c4c5f5567d855e59ee07682ceacf3160caa9803eacef0dccaa6567584b60e041a653a5a53a12dc9d28902ace74a9c95d88c8905f0bf41449257105d499695288bd24ca15b2b38c161027d53e633682a729f21662b37c10d027d59b638591eb24464a2c2ff8868acd718c4375856cacd316cc99a545b8dfe1b94424884711e647aca2d875cac0b194cb0253358e0a4cd2253c4ab094d599e2d99665a9da13c2abfc74f2afd5376327862909e216cca6e557386a207e4a7d957303b1597e1a886292cbe20d4a7d56638c9e0d7415e95a2acc30d74159824f26a5597e0fc82532a3959761aa875d11e2488c1b7870b10d217fc9e1563f91e217fcb1f565b881e0faa98fc2b7263d596637785b32ca5484e32e82b724264baaa8bc2b5049e545c13a551faa3e19eab2bc6350dde16ccb2994e32821595640a88fca7874f0c9454ee9895e3ba2a7dc2d506ae53eab29c3090e0a1ca2a67c5e1299d484636f9210a3f71d2c8fd56418c56590290ac159242948ce2059232a7ef1bfc9fb524782a2491aa74c6ef29d139860ac8e60877b014c1de47798e161de2af1c4092bc558263159608ac0b18acb0251df86a6477a763c1071d8d57d637f95f4ab7b0374ade56518296075200ac0db0029540e32d9502a8d317eca34564985ae5922b23c6692c8d5536327954c90ab102442a562182a6588294fc04f253d04960a98124abcb036caf255ad81b656b2adbc40b2b6d56860a795a0ac9f0544091547381aa51caa62c22b29894e2e380938aa80f1e3ca03562b81e658e2268c24509a1588e207962aaba70914b1154b9882a52e22c8c40f0b2115ee208857a8aeb09142ba545f81d2517aa45c245291556ce20995b2ab2f08fcae954e58c5253920e2c1c52b2d144e32b8512aa3318f4a8c5485881a5212b26c24104014e063839380a4c71bcc931537f8df64dfa2c6c7070b1923960a488e491bf1c1c46f48c78cc6231a19cc74f06714e3e3ca938eac971e5c15654f3847253ca04ec0ed0139015e0228056ab0703a4ac155298c8e13729dcc40b27714d6620693588d8b1834362524d881649323bcc3792a521de2b24c25306f20cc2b23c719275947ee2ab91fb259559161af82b7266e5262b21c423117e05dc1a55641a786553299ac30f0e510766374933483af07640eb8080ac7f488c19854678be217e4a33563d8dca1ca2b1dc66d0b35524ea4983d4ac7309041675637848200fa282c4150d3e09242f7450191ae20ac17e40678a02019c28256358df61602b19c6470edd58c644e8886abab103423c83f089a3104caea44cf899e1344370405b80b6140ab17c047029e1edab16c6f30afd4d8e07680cd013a4d8ab15c59307d958a607784812c4f07149b856258ce21222b11c5770401578e11b815b0f6d21560ad95e2801b00e442a87b7001a0f02b10c2e7024d587e1408fc6a45303bc06640a3849248a2050c0a301421892b0ec6fb2bd90b2607d82490d3e0b222c8c59108f60fb2adac0f52b69586e23394548af7115c2bd83d4ac33025c0595617805e0802b0ac665084219043125613aae60bba225c637083a148c225529f82be4a7ab08c71b2621583e33783870f0958361af831326864e549c554ff86a653fab05c17b02ee4a82b04c2bd279e581e94b867cac0b0adc33d56038d921b4439f42ad8c7e0aaa152c2ad0c320a92b00c653051505f6321817cabff18443b755fd8dda551aafdd2a10dea0ed437082db0061537e31494deabf303ac9b855f78c56535aafac6e52a8d57ce33081fca1e307e4878548182025202a46c149291948ce91993b8abe313d409f55efa55e5712af6c63d0afd56d622c80b2a97f032c064846704f652fa08ec3eb2b6a0fba08dc11d023557ae22295e9810a57a2907c645241d57a606a80aaabcf078410647c18f8202aaaf2c08d2b5955960e59564abc71c9428555e1881a11f41f555df890e06eca3855dda6261fdc0ea55db890203bc06551d988824764ae755d98e420c7aaebc7f303a957562bb85ea89f313e4281485d87c621741e15251843a49440fe55d38b260872aafd55f03a95746206847907d5573e0708441015557360dc8142ab9706b409e55c981c2571e22280aaab8b021c05555bf82a256fa763c14b1d8e04daae1c24b010156162618520a9030524a409584ab8308f418e541b835a506a9a0c08501aa02ea3c6c78d268156fe0809246ab7b4abc42995bc92b325644aa8080ab7b111c1e0801101555276025949c8037006c00f8080ab7707a416f40198032007404055b9876e0f52adbc3b524a60facadac66b0b3102660a89486812f025c04c8624ab6715dc1ea55b181ca036c7f755af850e02e2aabc2392aad56b623580baab570a0405c47b9806a1ee2ad4c03502aa10143dc55a7807603c4040545f88b6517a42ec85310b9239e1a8836d11cd5696372875ca3bf0dbc12991deab471c2c1b9830723ca) (ReplayFast.packedGroup 6 0x169c6bf57fdafc25b346c457fbaff60d4460657fb869e54a2bfcc09f076d5fdebf08c0d2e6e3462b98c7192e615fd625495450d56199cb5f57f389521aa2bf8c48b08c55fbe2d485a718615fb63c5936a906b20d419857eb8c1e1dbabf4c7050092011c4dd830906015f9e12b8330a5ff18b497f57e5881255e2bf1c40906455f8640e890324124caabefc63f0f2e1db2beec35105d95f6e1da83d4afb3199424457d78c9e19e2b77c6612ddd54ae353845f0b4654aabeac6fb26f94b4e33292d2aaf3053cabc43038092011c18157d383ca574ab81c6372e05594e3749652afa31d3c129862f11895f3ea7297cd877e134aa97c6e72a5d49963739264af971b9c319856caf930c3c8be57c788121edabe2c30f05fd5f0e94592cb0cb634e22fed1f5121620f43d684b7251617f428c57c18cce0aa2b92d72529195efe31182a8af7b16a428947fd83c21ff40fd57bb85de5ee609084d6af6f4dac3b3863f18615ed632d928aaf67038c763565d85ae0de4b2e57b18e3a19b42cc57af89521aaabd6c6610b355e461039790af574ee42cd57a98c9e196c59057a7815e05c40d357a5815e109c23143c98c8a108c1e48030af4705740a043c98792117aa0bc309282d5e8633386a2af3f519c9e1551b8cda546abcec28508e15e6e08b8144aeef1984bbb56418c9e5902b65c6690e325b2a932c5b324c95e6641182ecaf2f091c91f5795809e01340e85439a87223dabc9d77909e1231e36188c6aeff169c31a977e8ef3094c3bc5791905a0bf2300c8f711e223649768600a9f30964a7c578f82c20502bbbc63d2eed5e3612d968586ca5a12b5ec74f04a61064b5e578b847e087abc4c5a90b155e1e37f9306af0b193c94e57838abe17947c65329a6524d4abc0c2d505e15dfe0fc9411114a0bc2170c56d05c21ca2bbec0b5055d5dee911889eaef3240c90494faaeef17143524833883e20ca273c4e71209538632e94e0aeeb1974afa521d8c7a4872bb9c2d527ea535ab45c62911895a2601f96892d155dc607580caac3f0364b0f520186de480286cc3a321b15dbe8d391ab0e4a45c2bb6d1df10195dae31f87890ecd5da60f982ecaecf196cba4576586261bfc4805763ad2645dab8cd2092e320c829fec24f05664ff2bb0d2e127dd5d7e15994feaebb488ca7d566f82ba59ba1f4c3e90e3a19ac9d6575b86ea5d4a8fdc65523f523ee47d936ea573155c32c820b25715d662e29412aeaf199424f86a6aa431d2ca90565da8ce5972baac62f25115d4e32e928a89973ed42658520aea347ac278574f8c9e18ac9e1490186ba2402a34c83928d1548630186c111b247d4a34c9052a41180e3019468ae9b12b491c574b8186029297bc66725ed5d2631c836127855d1e11d82c4ae8b02c423157438ea619bc97b5741857a4bf2a4dc07929355cfe1b2876cae7b05fc8ee573b81620b12b77c5c50d4d13361b4971a8997132c26696ef0c495ce6320849f2d894fbe1b09720a7b74fbc9ed9404ae6f0dacab95735ae6a5012b96c3132e595cd6a8588e0ae670e0c9c3550b8e0a542ab98c66903f95abe15b96aeae5f0adc329867cae5b0d7499754058e0a5012b95c4a92e531904b93c42508c553ae31c93cf0566093ca7588f8a817155ca055219a43215faaafc0d72abd5c9600b87d8ae47209c47e572186e24f9ab8fc7d710ed5c7611a95dcae370c3c99a83a7244f168c15886a68beb0d543a4836b05ae1c442fa92270eb95c6630186bd066153e610b94f8a26f42cc89b5717880e5772b8acc8f06e22efab7cd6f90155536e36494daae27101c3db5711880e1252b87c25b2e1b0e041a4570b860e53f2b84c71503f95c1e0ab95dc851b0124022828cae0b1b2c36987408f4f1e9c9e7570388322312419c65f11890c6e419831aae030c1c17756ff80a2014c2cf56b98c9a5ae2b7ec7eb02d95bee1598ac0a2930acc5b750b3a1664522b7cc87509295bde0f2821aa9fb4f3c97094fc8f83021c06e87c0a1ab0e641d290d4aabf040c0a8955eadeb16a43808728972f2e3c5c89413172d53f61b094fcade7194433d56d38aae5b4ab78c8090f494cce016802f26655bbe12e8259006142ce1cd90b2addb0efc0538460add751cc13a56e98d761ca2b73c6350ad55b9699593db26694fbe1b593eeadc7155c32b88c4adc300bc1e4967883b3094c1a88273267e0762adbd5b70b395b7e32896d4adbb22f441256db81ca4d42b6ccfc3226e463c0799696a9d7204413a532f8c5e07e42d994eb0ada1aec99756d78c5216cc33c56d5891a19e297ec35325fa53eab69c70d11b15b4612b82b725fa0cc2b67c6690e321662b66c2bd29fd5b2e1038598887710ec33e56c991464cd268bc62d0c52345ab63c49d2d8b108423156c386a62c1a91bc641246d503e382940ead831c7498456bf80f601d416256bd8c762312b5dc24705890ede1db8432a5ff194497f56b98b5219eab3fd67f188e0c1c653567f861e59fab5bc25b069111765a88af304162b1222ac45508ba1892a14c38328515ad62ab870f04161402a75c62929d55ace8b3912f074642e23ddc7bb113d487e323921ead63104c2f755ffabfe0d2ab57c6530cf55ab641082eead57171cb54c7150b315a9e5ae831315bd5a962d181f30afd5a8eb488c49060e32a2b50ccab06e22f621f3c05307ce00c2b4fc2bd21e3)) (q (ReplayFast.packedGroup 6 0x4a9a675c3130dd21ca2670cbf7271e33acb258ce119d15ece3ca936aaf33196c9d257258c9e4e92b52c63f0f261d6a909c2bd25fd33b61ba921297ef33b45fb853919dd557e1b0954697ef2fdc29b8cc297ef14cc666865b0e121dcc48188f3241a2fdaa93c6ff0ee5425e37d857ea07718f421083d32e493f0e385952699c3168c2d9927119c123a604280b88eb71bc43b342d98dd2208c45194632d4a594a054d799181a23a462590972f32303439088e91f86312c31b86e5063e0c3c3ad88f910ca02a416c844f077e13527e1c41d083230b42948c1a85b3425c7e1819f06c245b2054c8e918961b940889799181a5ed447b88a3280a4cd441687212abe1e6c18f830f0e0a02a4095812d2076425cbd982d901ba430284bc523185a14b456f42d9881226ec4db8bff2f66430456f817303aa425c3f887f5010e1fa43db816d04560b640838300af67076c56f503b89fe05640a78c230a4e30b429190c120da076c09e40a9a07602a40aa97b2af6b1b949e757b3a95610242d189bb136e049c3ec93130b7216c461b8c3f0df64c2631e857f2aae4c2281dd03b088a152481b555f91d2312c3729799181a26ec4db8721063e0c3caaf8fc5279e02a447b88a3266a501420497b3207e055409387d9262608c411590fd2aae4462bd9c12b2322148c2238c2d22fe149c2968529184605149dc93c6aabf23a4bcc8721063e0c3caaf56d9873a45f2aafcc4b291e0d848069171033a065c0cf90c52132557c81f48e9af3230340888bff0e420c7c187836509ba05f4313863f186e311437396690b660af447492a5117a5394340843f08825b62bccc11117fe1eacbcc8c4b0dca0ac49e782b3057a23dc5ba8c451146199c99a85a32ed15e66625811117fe1c8418f830f2f661e6cbcc817b084e02bc56f974b058e44eaba5c25b2e955ece0888bff0c8212a4bd297998dca26f44dc830f279e23f442693ef16ea484456f978382e659d2bb4c64109521a9abafc23b055d5cf61e984608d5b0d74356573788425c9624f845e91df5cf4477570d802e1fbc0b656ef84b605ccb8656e58c8259d436e88bf25ed4fee9fd836303f25e6447b56e1893e199498548fb8f5a23ea96fc4b725bd4f6e0539216a6f30efc09084da800755e40018322a43318f4bbb85c52431489e32097f290d3135426283d482231b0408847a782021ee2088c30f06d60ca4088838b2fc21c843d3964b2fc25d7c5ec47a7858e2f4c18f912e82230444360c6e5097513861aa978289771e9c9954111a44e5f8408886e92c96312a0f1c41d11890446390831f061e489cbf0811110d235845548aab18964de46c286fb0c7a1b0425b84b9097635d40f1852909c1078e1a8830f06d60b5c38281e289c3358425b8d75096a138c27084d709a604ac9dc852d028a419a360c3510e420c7c18782d70e9e0ca438286c106ce3c5a9bcd7e110d25cdc6254869ac96489a0f1d40527b6238c4709209104220a443482ef264e0bfc04881e32e49489eb7792270eb20ca4390879b2fc20c3c1aa831f1e621b9416b874f0e0a0dacbc8917d071a5b84315875d276e23dc47e882d1146236442697e905fe4cd408583a9074e138c0a785bb0b7a55c415f8a5326f15b8637297e10a5a356c6b89613896e17d2360c6e90d82235c41388e32f65489ebf092270dd25b82913d2272c265ed41a7830f2d9a5f8416b8d7f188a5b9499585a310724a144119768a44f5b349135613afc2584abdad7e12d9a35fc0be8d94addf0ca439096ef0eb21e6c18f830f06aa0d9c8b857b385da5a9439457918dca50144719783a41223cc43485f90eb95bbe08886e92fc25b86b668c448ffb08943fe56ad8aba5e0a97bc75725ed57ee32296e0a46f1d5491b401587f20052a5fc63d2ddd52f638497b49a2f18ac68b54118c6a5042a03c6f5280d23be1b2817f06961b2cbf588eea85b0124a5e537d80a657ea44cc22b297d0446bf0811126fa22646c286fb06d60c3cbf084c109be1c1416b8c4b09ae0d4409082ef103e208c4149223109650b244cd6ad02224df444c542da85a0bfc1d497b3074d22661b5830f2fc21c1416b96e52656168c2d388391132363ab56d7e102224df4b09d6cd1b294df6bf087212c261be426082ab25ce4dac31f830f063e5ab49be96cd1afd5ab68c883bf088e136c0cf8fc4ac271e5c26086f92fc20c3c26b81212d9a0b5c62283512c264caa9bec30f0e0a489c2d994e729c9489ebf097371889149603b85ee82230444bf085251a4a4dacbfb4525a6da5f84292866d29fe5b94b6682b10b46365432086a48a4b5f849b68d8f2dca168c2d392711b09044629281112fc21c1416b830f06d65b9499596cd0b4620e444c8d1e9a3b171493841118cda1c84088879b0c8212a4a7f92272dc904463cb811091335e44b6041118c8e1d4438e866d0abe1c8419484c10df24df437084d309ae044416f81ef079a085c31285990bde01dc1248533090a0aa2292d7e10a4a349468e97e105ae0c3cb2584c10df2347cbfd96f5181a135c47181212d591496c0097e10e420ca4bfe867306a6600c6c7830f0952149418f889910f20d9ca7f96e522d20aec2d7849ab0071e5cbfec7210f365ff437b937caffb5ff4bf096e52d9a5ffac00c72106520c3c1b5831f22f214cc1c654e38c6a169ca0894e327154df6260937cafff) (q (ReplayFast.packedGroup 6 0x182c9ad93190d495ffe6c6855d0abe2d54bff8d88a8a7514c20484071eed514ea298f82b12f0ff41fd8f82b12b3a342c48eb0aab7157c2b1955ab0f72764b3a58318db61b1c26957cd93c62a5c1058982a897163c5804f13848e5a3a4ecc18103064a8226cc24b09b2276418e4eed9afe07e4622458f8c3a1b74c3d44d9a8961ce426c8f131dda1b3c309861b0db6157c027804d00a62a5c24484fb147a163c52a4eed89b23c4ca2587391dda03dc2a84eed89b23c4ca258739299e059c2a844d9a896178439c855f0ac6092c10e86130db6157430585610d52489c92c84b107aa60c4be684d90abe013c4f18a97130655b41058a551de238f42728eecaf9b15742b0944b0bc21ce4309922707aa1b6c125860b0d5212c430e935709b348fc26c5581af9a19ea789c55d0abe1054ac0427f84fe3c4aa25c55f04961574a2585eaaef75044bbd94fab127101424d589191e64d0ac47c35119f562361af835517fd622e6db8e9104d63a22b06c7012c19086e11f821a979f2f3c47b58898d3a3ccac43c19b09ad621677e8ec104d63712c41c22f04663af2c40cee10b123c8ac3fc45907a953ae1b094eaaed3184c36d855d0ac21b1cbb493a8b0fb1b6c363931902ca135ac3dd60b069561e60cc818d23c561de243924cad3b5a746c258759dae09ac6ec587383f236127dac5630ac23ed269dc64d0ca234eac38c60b0d8e1d9abe6c8cd10b21b6c36386eb2f9a15aac37c2d506b20bb2c36c60b0d8e06743b7586b8aba157c03c80770bd161a63269540b063157c2b098309b1b157c6c64fb582f23ed2c33c1950256067c8f1569586ca2c026c6d6950b6616946c656958aba157cb4a8d82ac9b15742b1964cab133ac4ac48e90b0cb1b3c3638740906b094c16a83a5073620d49a9586385aa1bbc12981f926a64cfc17658618db61b1c26b585f801e593ab56c5a72d59563608a958cb0bb0b4c17e585b89824b62c2acc49186e169c61f58538c221864352585181ee5aeaa2ed45d11ed60b631c95a4b033458c8db839d21d56006a1c8762af1b0d543b0577d8f2a0aaa98bc66500a601342109316ada71064a8155278cb6549ab32c285064119a633487192dfd11d6332860f08ea1a8a9bdc6e50c56193c37f937b2cca0e4c1ca951eaccb4dec372862b0c9e1bfc27896653002241a9bdc62b0dca60b4ad2533b8b9a5c2293bc639303149ce127863906ea19743a58523083a236c47c88f1118a47ac35b97528eeb093c3ba52438e160dcc9934a2d945e28b40184d93a6f602ea6c8c3a3073a4672239c40d248612cc239862491630be410847af8cbe0b5c1b587110416062445588b124121ebc418933b24ee49ca6bec2072ef935b60b081c29a7b0dbca7d4bcf896e5b4a5aacbcf16a933c61df812109a93286210849d091114061838500979f2f3c6c94c4186b60dee129837b0cba479a2fec7090bf92f3e5e78cf106de61444819209179e33c4a7d8c40979f364c5e78381194234f4620877106e60c1c3cd831f22f934f65e783812f192f3e6c998551b222f3c65092d5120e1974c298d6d0e9a14dc69e841f0566608c6be817d069e568c6204d938a72364ac2acbcf194219741be9855194261663859748b0af148c9b758558dda3102c29c52d16a9416e3c0905ab0a322e4650584fa59649d42c6584d8b46144ac25c6b50eb906263868188b09353ec905d20b29795a2e2aa968aace718bcb3948958aaa18c444a9342b08f157c2ae85eab05760ac4785845a54a5042a32c25306b60dbc8f3d1e7308a1ad4a325845a5161abc8f3564986b65922c21c62b0eb9610631986eb307f148c3b148978f5a242444b91f530390eee2cf85990776596a12fc2db04be0d32c1ec61109b9136e1e584da8313195c0c453eb8eca4fac33d583b8e0e551ac1cc7092a8d145620f8514ac8b0dc4b224095812a00c2c1bc6bf0d721acc1aa979f86de58fea33979f2c7e1d72c02c1ff0b3e60142cc53118f224c42985c66326155e461aa9790b06b169c28958338d7e1462b6ac6512da960c620783ecb0471554c11582f884a117ab64d6c911ed57e6311845e835f06bcafc582d8c9e1bfc47c88f711e222f445191eb0cf61ca41cc84f0aecf0dccbb3582ba3d64b52b6ac5b32da9600645e9800b05309dc06f8272b04f08bcb35582581ce038413a4cbf86aa32fa9e5d2ed2795608e31a9254ae73196c32e8b8eaa5f193c95442cbadc25ce49a380f30595493e37f9787288e54ba109d24f04256086330866d17a1607e1b988b8b03b0dbca2b581b8cba0dd4975527fa4fe4baac0cc24f0641605e9658b00a8af4bac3bb85ff28ad60562548550b0270394aee546b8e96196c20c946ab02316945a7580fa4fe4d0ac06c64f25d5580615a9600b0171694289580981f612cab2ec70b2cb9601ebb093ceb00b103c12285eeb0071a4c3125801873e19ea99ed33d0fa55ff632092f6a8b70c3ca2d83a8af930dccbe457fb8cb61dcabccc41f2f3153b637f94ed2f0d5fde339879aafe723e445e96049b0316a42d28d80afd70adc97f57e98e2e1d02ae1c0f7059d33be09684d499d31bec16c4ce18dd64f3a666c55108b21352661c6fb07a61184aa984a6996712a42304bf7882a570a580cb010a7214dc6778cc30a6633345fb964b19d2194491e8907117a33849098cb299c32fdcb258ce919c2) (ReplayFast.packedGroup 6 0xf4c3c42898c160aac5aa855d1f1a047c6c092991e0109fe01e9866823f169c2d28b54815309fc05486d51dca154c6c687991c3d02a605483690c2618743c98289158e0abc4ec811f077a1b7439e895515be0d34183958d1c8a0bec77049d98c2618744dcc04d00a20aba144c0a9023e26e41b58bff060e0a224dcc0a906d2187436e925c8f27047c1b880a88ed319ec94b98428e7b0dac584459785f63912144c55d19ce0ef42b1820305122ffa13fc27f0b2e047c054855d0ac6080c3b4879306ca1cf23c9c37116e91da613f876913722ffc7298ade8ed3158c2ae820304fe1cf408f83bd194215745408e5316951cf608f83bd0aba32846734597823e02a41b483bd0c3a1b742ae8563068a339c1018ca117fd09fe054836b023f165c13f8cab0aba3264375811f1c3e4f3c47b88a30abe327c3cc8ca90b4e1c04b488728823f157464c827f195618c408f82b10abe327c2d185970d3a329432695808b2f047c2ae876884ff047c13f8bcf30e109fe776855f193e157464c83bd0d9e1b1c2d185a50b4e329465487930e79047e2af8c9f0aba326405483bd04fe047c2cb85a50b4e32944ec8ca90f2632aa4ecc11f077a02a42cb87591c79165e79783991e21047e05483690c26187436a82a7023e2e2a13fc0a906d2157c2b18597044209fc5c54597877a02a41b486cf0c26187430586c7054e1b5439e86a50b2d047e4f089e301520da430e86dd29220d344ec8af481530ef40548f332d4602a41de811e8ed33264b2687691db102a62ae80a919323bf46558ef70b4635ec1a7934311f24a94a088bec9dfb3bdc054855d1932158cab38bcf1dfa1da475e4efd9dee02a42d1855f193e157464c82bd194a1e4c654870129d22fb25e7c69d179d35ee77b80a913c6157464c85632ace2fb46bd93229def157c0548c9f0aba326477b85a50b4e32943cc8ca89def02a4776c55d19323b9c3b48ed69dcf15742b182028ed307e45f645978abe327c2ae8c992d5a32a2054c0a9077a1b3c3a280a9077a5a8c799411f8d9e1b1c39f40a98ed2165c158811f069e3bb41d3884911e63b9c1de964d1d8215743cc80a9241a61ca776c11f0ed20c1c05487991dcf2f3c70f4ee58abe158c11d821c9ca73b9c02886130c3a0e048fc8ee69c3f3b943cd47699ca60ef43b48e1f0d9e15742af86c71dda30fc61b86eb30d231143cc873e9ddb1da4054c0a918913b9e36e987a9dcb0ef4c324e53823e38f61de85a330ca38f2724c12700960ff49ef4e3d8b46363270fc11f18961da608f83bd0aba158c3b48d85040632823b4c11f077a1da4c328d8d8aa6184c305879b0d4e12bcbb44553877a1b3c309860b0d8e1cf435285528ed31da4ab485a30dda0ef42ae83071d8236340fc93cf2d92360a6c6d569077a15741838ec1060e1bb4a7e87991dd91da61de83071e6506c601e85630ac2026c0878030823f15741de856304061da476081b11c3e38f478e85971942363408f8e4905624e841c092fd19cd3926309860b0f2e1a9208fc55d150a2a042b18203077a184c36d861d0dba158436a8e49310a0aa40498365033e065c018838d0392047a724c3bd311136362ae83bd0ac6080c7608eed057a3bf45e783bd0d9e1b1c79787411b1938f60fc8bc89c3f1da41de80a91892387c3c98f329c3f15741de8c370abe30fc62285a5057a3cbc77e8bcfb0d65a5a3b4c5970abe2f3c30586c70ece157418383651ca51b562af8563047e08722cbc3bd0daa38f478c8e1f0b2e3924363860b0ed21574729cbff186e5a8c99587931076311445e95248b2f38f41de8f190b2e0c1c7724e1f877a3c642cb8e531dce387c2c74ee7877a3c642cb8ee59372163a729ce490aba30dc6258bff1c9b1bac25d4e49877a0c1c78c4597809e01442cb4e3d8c1635ec4de84dd06c62ab26bdc35d13720d4c2c78bfe952b38f472e85891ca51b5636a855f077a2f3c78c46d58abe2a5454b8353289506c62af856304f608840d8838b1dce082c1de8bcf1e3906c636a964d0362082c2af855d1af60ef461f8ca1860e0a260fc8ec083631b7430e81b106960d3c36a82b10abe158c13d8221077a1574770830706ca30fc61b8c4b049e19641449891103106c62af856304f608841de8ca11dc23b9c1c8833d03623b941d08e8c994309ec2af97cd04162a54b0546d58daa157c10583bd05663bf45e7c307187d1b562af856304f608841598edc8b2f392417c8ee489b3393417c8f1c84ff3bdc13f8f56877b1364309855d0ac260c41de935b0aa65514c4c807d07a9154ebff8f8c877b60c402086cf0c261b6c36e86d50aba182c2af85630ac21b1c18f879931360f5426b8165063a01c47da85532d8e14bc1de8ca1012604ac0184553b1361b3c36d855f0ac20fb42a984fb0acf14cc9cb455389b2157cc4d856107da165cbbe85530aba4a8c2b38c9f1af6363c6b58d5505a61bbc67084b70e224fd22b3c4d90abe626c2b083ed0b2e1574c18977d245a0efc2b38d5b1a9a35842d2862929321bbca2c45678aba2f3c2b381f91dad159e2ae8bcf0b4a159c6a083dd1d952f3e9518d7f193236146b4949905a61bb45e74567a546159c2d28d95194a35c467082d3179d165e2ae855f186e30fc6228c1b184616942cb589b80fa01fc18e4f019d8a3c041358dc8aefb0c7c305977cb12b625475158998c26))))) (q (q (q (ReplayFast.packedGroup 6 0x3c42062c6130c161a9c36786db09f61b1c3a0855d018a13646a58d470b4e31ea062c6cf0d8e1d0436d84fb1766165c0e78781197e03141c840a980fe02a430e84d9288a165a30ecf832b1e3dba2cbc6cf0d8e1d042cb830f0c39165e77085971e3918762af861d060e30ea30ed451152a139417b8f5089b31b3c36387410aba157c26c8c6519362fa464a8c8b31021bbc08f93670f2e59fa26ccb7709b21c9479184e51c8913667bb96db1cb102a636786dd0db613ec03f80790d8e1d04a29861d0abe36dc1a68a77015231f45f08c8106266202054c0b50152136406280c317661e442a34bb383c2352c6a3830931011366a4d8bb317221e4408840a9856209eca4d879101521c2c1be84d923c136de14c82c49aef072c9cb4d2b80821b6c2ae860b0ac21b1c1ea84d72f4a04ac950403d8abe61da01dc03d0a9a00ea68dc093013606a25bbce7d1d061c947384a779f063a0c0948e5c83c3157ca518a77023e16cc61c4129820e55e201dd831007a00ec6f298610aba15840f0841307aa0134020861b0c16158c7558b771d4a118c20280e9012600c407f810d025238d47aa9569029e088c125823f04923a2474b8e8d1d2200dc17c80e728592dde0f084131b1a0ba469541e1809a078420880ef1a366184bcb8eab0abe0a2468d8b77312a3b9c7448eb10d9e15743638e970e821c946bb81f91875346e6c68ee7311507867588ee71d1208c401b804d00823a9420398611d560784748958901ce346cb178e35021a4a84049988a9a37039c026804110ee3ab4095849b254211140498db683c361847558ea51d62013402086cf0abe158c2b086c716ee3a3468d80e11b6e024c018810d1c6a078474b87410e4a0be464d987731290786c30804d0ac2158c0208ea51a3603846db80930062043471a8eab1dce3a245bb8e8d03c203b404a8eb1080e187436e855f048e48fc2058ea3312a139444c8539039e02a474e834d06de2c0268dcee71d122ddc74680ed30c23aac04a8eb11d4a101c1188037009a01042b185611a3636dc049803101fe043471a814f285a0be474b8d8b848e4eaa68dce8d00923aac7588ea5080e3a2411880371a364c4c4438d8b10aa3a5a6c5ceb1080e3a241188e8d009200dc68d87b510120784123923f08163a8ca62827b0589346e74681e11d563ac40ad8e97048e48fc2058ea3312a0f347328087014e157c75684450156069cc3e878f0f860d3c3cc80a9100e346c67694c4807b00ec01e8eb49a5b092c91f4d2b8aba158cab3988a851311f4926403db06200f46968413051100f6c18854b1c0a06ec9ad803d051214bc243957b26b6182c30986a32ad63dcc7c38f8d1a961394a1f8e5e94ef157cabb94a28513186c36d855d0c1615843638288807b186c36d855d0c161584363803d05130f5426b819908c500f670281db28e2182c30984130d464d6c03f807303be61c4020855d0abe158cc30819b0b1e0804abd82cf2ad63c0414483611b1500eec18803b007a60c405a8e0c8a0f3dec2358f6e807b157c233924d1d4611ac752855d0ac210441ea84351b1a36dcaf487c30db61b1c26b92c71b1a36dc06a8033082201042ae85631d560fec01e8e3509ca58bc0a782230a0e08043908e89308e08c4758403d825604b405a804f2b16478a01dd8310aba157c2b0803b007a3a8c926840b07aa12742ae856108160f5421a80530db61b1c7528eab080a34ac26b8a771cc23992695c61b0c16118a01ed8310aba158401e84111b1a0f5421a8d2b28e63742695c55d0ac210441ea855f093a493201ec03d3061330669a835b198100f605a803c807702d4c18803b1a5638362a5803db0c2066401e4d7b90aa3dda3d3c1490f4d0ba62ae855f05d134b62ae856108260f54254855d08261b3c2af86c70bca4e342a7873e9a5715742b08ea5082236341ea8db7086a51ca174c69f260900ee174803b1d590ba601d98310c360f5c30980b509161224174803c979f087477a42e98c3a1b740c7986d033a06641a58f451c5215742b1820305d23b4a01dc61b07ae184c05a848b09120fe4c18861d0dba15742b18d2b007600f40c7986d033a06641a58e751c1a080c73482e985d205be5f8835b183100f630d855d0c16158423183d500e66184095803c8077399401d80db1b6e021422296f88077186c30980b509161224020860b0d8e065c3b78bcf147200ec0b78b24997f1b3c36d878109f6151a5e7cd7b1c6a064c708861b0c2602d4245848901b6158c2b08bcf02f232fc291948d2e3e125265fc1971d362894b058cbe9a571b6c30d816b0a4202341eb8613016a122c24483f901b601042ae85610d8e3b6421a83d500e6104c26b95ad0fa221f424c8d2b0a461574305855f0d8e619c095876f007a34d47728d389a5715742af8b1d1a5634b40ed8ee58b4a3ac276cc3f901b6125443992912bc9398606d855f249a119c24a949f10e538f617c89c69c3f1954aa34d8d8aba1584208987e9b03057ca0d4d7b809e045401d4bcf9d4a3aac05a86130c36013c0298bcf1c6a122477c8ea2994313947634bcf8d9e1b6c0d8c04f00a613ea04ac04d036100ee2b18561007602525bbc23b052e09b2540c7d5291927861b98b8493b3137c0a1495581ca07523c9c37316ed154e7978ed705c63d221dec04b1d823ca46f88f25006e08c42358e60807b) (ReplayFast.packedGroup 6 0x1c5c9a240bd86ae094c16a81f90dde18d447c88f711e24a9440888232446480c139982930de0bc419b84030466054c05e4e0585a60c246db4e039c06435c1cc90c49c070e94b6c4dff81de52520e0c1c1272537ee01b94349bf3057c08a95ca9be3053c09b4de98f325eba6f2c19b032a07426efd0bd1fde11ac85d4dd98c7a175cb164dd5a65a013c7c54dd18b9e1a8a6e4c03908820ffc9d14dc5afe6526228bc4b70a2d09be8a18fbd04de43d26e0c26b21f936ee3c286090ecd36de37794089b67082c0c4461b8c6a186a6d7c34f1b531bc43ca85a09b1b18a41ba865d263e4a549654d7b91e6610a6bbc15b0645352e330933a9a8f0d7c9e14d2b85a61b52660c6f30b0132fe1b982bd23ca59da650d1e525d531f6327867a9877193c95345cd8e2a17345bb47a7808e1e9a600c64f254e4a54b3b4bcf8e2a173439d4bb386be4d0a5bbc6f50f321cea53bc64f0c56551a47ac36f2ae51b7620e8523274915a62b492028db70dcc18783a68dab155496e46cf8c561d82363c7112a1d18760ab90388c37155495d880d26a5184ea0883572651182e3ca941e8bd3014402686230c2e0aba2afc0ef0abd165e20597da8b1f060416e96748ac30a5c166455f881a11f4259455d80660114aba45538b66193c31886ff260e241cafa94ed254a54b2283c6a11e25136624e948e8533072414c80c883c34abc3ea81e0892f50bcae243bd8206491a174c3f9262509feaf787b284db03b4b1341e1b0be02aa05ec1030f7102562048725046e49ea020c24b1ea900f6202849524d2140a01dc03b3062010436d855d0abe1584363803d08260f5426b812d086a55a404a8d8d032602c42a98d2b308e17a4918804f009a010c02887210ce6078426c80bd1eee3b447b58dff1de20fe401b846b092d02f647a8e791ece328472a4095807a1b6c2b098310aba55a436384d7025604b420983d50076186c30584630dba0ba428380951e1a3af40ac86d5017a089476e40bd88260ba478680410abe1b5405e8edd2ada3904024925304da3c2204ad8310db61b1c26b812b025a010405e9831008200f4209855d0ac20f5436d86c709ae04b4ab4860b0c36118c1de809500760ba428386dd0abe55b40f0925304fe163c1d28f288b1f157c8f98f86877b0ba42ae855f0446620c11682270bd23b04ba68eb884ff55bc1358e3904da3b2a04ac03b007a60c4209860b0aba15841ea861b08c60ba428386db2ad21b7436384d7025a157c6ea8dc11b76056411680952ada36bc92980471ba209b61fd80a8812b60c420982e91b8200ec027809504fe0e8c6e44095807660c420982e91b8203bc7aa824b074a371201ed83100821b6c363803d1b1a135c096812b012a02f6027958b027a072c8f14095807a15742b18095040600ec06b855f30621044ab6925304da0784ab78d8d0dba02f46ec8dd51b5e37446dd84e504620c8a05ed8311b1a1b7401d80d70aba158420883d5086a157c2b195e90f861edc1118bce812b157cc18803d082255b492986db0d8e135c095812d1b1a00ec2ae8563077a025410180bc877b00ecc188d8d08221b6c36384d70abe55b4929826d0b1e01042ae83bd017a433c8f143bd80760374019855f30621044ab692532ade010402680ef0102088c1de458f9b5237546d78dd1012a13940948db28a0f038c06e8dc0877b0784aee426db12e3dac2048f6e83c305640a58e58817b1b74ab78e031bfe37a46d48ddf1bf210240ac823101ba02a62728322807b00ecc1894530aa6078436784d9017a00f46ff8de9077a056401b82312bb900f601d81d30aa260c42a981e10d9e00f402086130c36157430585630ac202a40a381591c4e052c2cb8f771da23964086804f00623ed469597a5081612247b5986708d63d0c2c78cc103f229da054c03b3062154c0f086cf09b200f4a29861d0152556c77a40a9b062154c0f080a9008a577401d40a9806e02a436e81931cd102f601d86cf09b260c42a981e128a6380c7c18ed7008a056401b81d50fe21fd494887b71dea09b4028827b1a5602f42058506952b0dbcb2f46cfb0620134695989b0079165e3ca8326818b14e429a9470807b60c42a981e10076074c062803d0aa1154e03f80711a5507862ae85630401031601d84d903c2514cc1880c51c0637c46f48237006e57741dec04b008637e42058d2a818b618401d84d903c2514c022861d077a031473e8e831cd208dc01b9313110e2152062d4530076078426c98610c3a0ef40628045032a064c2a986dd046e4c4c44383a110aa3d0a1dec0451e4a3cac7978e711d8208c40c980370f66371495795ea83c305640ab8f28818b0114c30803b09b21b3c363874128a660c402086130c36157430585610c3a165c0ca81930ede118c1ea807308163ed4b0584890dba031453b850703c208c43399313152a221c1de846b1af52a5679e83a11e4529de30586c70ede30040b78c191822148c7a240c59d9a3b2c0628ec48dbb00dc0198dba8c3b011401d98310abe4b0c0ea827b0fe21fdc948945508ce49341369313006e3b34af28eca84db088c1368ef48b2f01147418e711cd208dc01b95dc89b303946fd40c588d605ba054c035006e385201ed861012a60c40268d2b00fe00f40208fb50076157c2b18561079a04ac0188d77043a024c2b1807f0aba080405480c530ea)) (q (ReplayFast.packedGroup 6 0x24a448789951322268c1ee899f299e441c3a1892d84860c72494c52b0a5a1bb449489d3103e47ac2148952925314b4486852710ce130c713852d0a52245e019892d127624d47b983dd033e3f42433c52d0f32251448b834f06aa0d7c43349178a5a248c01b86ed12525262453c789130e389c4cc812d0dda0d7c48b878f0f32299c52d862b114e4b3248bc99906be1bb401b891714b6526447b882328c6272248bc99906be245c4cf94cf0e860c741218fb51bb2295a4cfc4b12761261e3a487890aae00dc25a84c1147e1c344cc86ed06be543c4e449498c621bac2b8885911ee4f3a494c8f71046518c49448db86aa0dbc9458903241223cc3af86b523dd235e3a489d305aa4fb2453c3731391219e4878f73130d20561b696d0902715bc3c48949102614b452f481386c218e42278a1310263ed43ae8a7511f214dc9bb9271135628c4c268a4a90271bb44d4444f8c72148c227886511f2236a2b7c78911ae15bcb258b55057a1be44098aa30f165fb42d08a7506ca26a408f861313ed204e40984dd069e0d944d4899f13ed204e31f864316aa3e2c53a456f9b5e5a9451a863b0f2a00cc01b97b30ade29c49738813114e205413b825306ca27c2409c0392406268a2b7c033006e0af4138880f101a204c42c88670ade433c8f58a270a6a29fcb3b89cc946b1e549c78033006e283c6d782bd04e24dac4078a0910b215ba4eec033006e00e4881962b1f95235e54f8789006600dc51a85351552235c54c82bd0852241c40891dc91af14bc52789dd0f322a1c53d852914c612dc29a8aa90e0e1d2c792890311ae26c28eec27106ba26c27c5c56f29de54922b7c6290add3c9629a8aa9151f0dcc9654a358f1228d47928a8f1f16293c4ee91dd14f600e4a038aa921aa241c9529203136147761ee865724e2501c50c8aa9083229b486a8979120e219443790cf08da2a6424587990c7a5e8286ac37329793e2e79287171f162ddc54c4f8b9e4a1e2451a85a514f61bcc456878f15523e2c4838865219e4ddc50c50cf806600e4226c4190c5a12342264f8bacee2772792c5a3151f2a3c4ee4a938a2649d491e4a8f929a2a3c29c8aa8951f1e2451a894d06e651341ee8533149d2a2ebdf9624950f175c93c4a6d86fa3c92227c03300721074291844e93a700dc01a83592f0115be01b80390b4a15ba4cfc25305aa00cc01b80351a7a0dbc41d88391022208c13b82f10d5e519a3c4c9d3151e00e437c878902fa1dbc9738a6d0c7e2a1c3c58da915263a5c5454789933e274c54787890dd21bbc54597b314d91e261a789d3151e00dc01a878905e20b54b4a4789869e274c5478037104a207c952881124463e2c536936b06ca2c041298d3d1d962a4c3c48a869f1700e490149d3a19e23dc41180371f16267c4e986ed28c5433e906899ea1670f4c26a4fb58c624d0c97c85709e9355741248f489f1b05fcac24571806e00e437585709f170d8c4cf4f87820e05b27c1c2831de1394e9968e5283af4cb40eb4cc3a65a330a7bdd32d2dc923be99688ee9eef4cb496943c9a65a0f22265d32d09950f9e99683e6894f4cb42534f73a65a4f72774d32d1dd13dbe996929e9ed74cb4b214f67a65a4df20bcd32d02f1028e99680a28a3b4cb428e4f57a65a4f4a7a8d32d27a106ae99681aa9e934cb497d48dda65a237245fd32d117d3d1699691dc9e874cb490844e9a65a13a2211d32d08453cf699692d69e674cb491c4f2fa65a48c2018d32d006102a60a780a89e4b082c7924f2b9f9209ac87f4f29aca63b144704f25831249d4a5e48d78aaa1bbc16988d69e4749fcc214f1d8c6a4992770c6531dc10ba602582e883c303740f04f1981ba594241ac35310693c463a49276912b1d2444a4f0d8c525b52784c7052f893c0637693fa9daf18a476b4dfb809637ea706c48d1c19184e12986129dfb0d5cc314ef98dda61ba39ec3730e790eee30b83ba9def060cba54eb98dce3ae2720c0ef1c810a6607682989deb0894af34ef181ae3f1a474c0d511d13bb60b287429dcf1904a954ee58dd25cd2770c62f2a2d22661fe88989dbb1ba4bbf46018e9a18020f8c25903e13b66374932e9daf193498f4ed385aa5f72768c7492e0520ce3a688329d9b1ba4b964ecb8c5e5472762c6e92a153b06374940e9d7b43548594eb98dfe599a75ac6e72cd13ac61b9966c9b931e643a140118d925422006c441001a1f0c055800900223722174c0e505d13ab61b096c29d5743341cd91709d4b17e41984ea3b0564dba74ec7092f3d3a6e38e96fe9d2f5e1c98694e49d230d940be4e8d8982389a744c053009e1c5c9494e838c12183c2444e7d92965a944a34e798d861b2427d4e75807e4a12738c71709f539a60ac81570e55333666685509ccb104c1e985ea999b066426a4081a65a02c40408d2d03ba333209fc1cd027d398639a873110c5397e0ac81d489ef058409e814309ee218a5fbd32d17ed37ee1fe8dfa84ff00cc13f4e5d81ae0ef272cc0d7258539567e28fdb0e4a3f5a430c7cf10c202ec00883de87ef0ecc1fb83c29c8b00cc07087b49c8311f40654e398626049a71ac07900ee17b22c5c58b0e8f1d1c2364e29a65a028c34f85e6818f031c33883812731389e37a84d69c2b0374ae24e11914620b438283092ca60bf42d196ca9c1b1064328846c880712cc20884d4866f) (q (ReplayFast.packedGroup 6 0x1844afc4fdf808e3f7a82ec04720b9494e07280d7200d414e1d2839d20693f8e0a88fe2943f0e648294563943e080c2b186e0a1e708bc11b90f2a187429c33b90c2a0bb012c024905c9fbf01240228fdea07b1ffc0fd502d80a208eca1d502ba05a40f4118902aa05b08bc11b902c9f4b4d04a2a8fa4a3b3070c845400d8882573c00687c30b6e4e9a30ecde90c39452e1ff91d8a28b054c0a8814920a128ee0268a3aa15f00640594ff385f652027f6d0b522860e8489d4fbb9f7647541fe91c69f77101c1fc91ce9f333e6406e80e51f753e667d480e1215d3e567ca8fed01aa3ea27c9cf991fe6038406d8f929fe73ebc06a8ff29f33037407280d71f31408e811902ea26744cc1cd9144a023401c1cd9010a06344e41cd914aa0470e6c8184fe58296204a7f1c1570296408a7c8cf911fc6571c7f2464987a20f343244f9581ba035c7ca523983ba077ca1d46818736421a33fc6810be219fa3b4c62b0dca1da2918d13b216a0e6c8a643ed88260ed42cb85c707d948b60378324a4234d0c375945890e30ac443852058cda5bfa438c87107460e7c86250e5a30e0e9487251ed82a247b28fcc4592b6547ce029840b2875218e01d88629c9300d411a80e302a239228f7c0d901be3e4a826cf9f04d64132054c047015147b60aa814920ad40960a581592049478e3209736a3c300e49d151dd85f227528e0ccdf06d6323a88bc43f298d0ece1ff83b323b1043608697a2a21f04340ae84df028144360db9396a217442c8868235044e445a886d10b221a08ac89c510b845208dc119910ea20f525c0595103a94e0fda876c2372e25436611d8218a19f4fe401850438e3a13ea7ebc1530f713f2e7eb90431fb210fc7e547878f0e1bc4389873f0e76092c0b3831ca087110422291c09faf46f47e9844723a53f467ff846b22b53cae7cd846b1fa109be1ff800c84d309bc1348f2a9f6b0c3c65f4fa387b211b27c5c3cb0b010cc61ad82530c72612c1984bf782ce03e45fb4f7f883e194444a4f2583ce00fa74ec6cb0dbe134a6f4c15502b2056c8134323881205641914daf8aee585cad943e589ca053c025803301c252eca13920510b616a41f24a9f81d606ecace84872d192a6627a81d0950f03ec34f8415096529ee08a967094eb218caa14a718e925dca531c2d506a21bb474e4a5f914633aa52dd5030cee2a4a52bc55505aa1d3c38687bb1351294ec228824949f07b410e4a4b85aa0b5c5f6442d885a183cac24a3f97ba0b5c5f74a3b81da50ea51ac5772a1928c6a83803b26651226210866b0911289e028823f2875287e0f482029427194c328864d175115a61ab8568914b36dc4529202941f06fc0d049b98c2218244dc4a09840e280e38582fc8ad30b54bbd94fb0b4620ec41c8743254a208c182856885bf00b401782de93ff2fcc1698c5086b31bb41ac965c93ef1bfc67549dd885e10c401849d38df2134a4e4c2d506a20cc24e0c03b0dc1224ea808892936f01d418e49a98b4a50420c0c2dd03020d1a4ccc3090e0a1caa4cac5a10eda1b2ca1b443b8c9e094c15e836f06a6477c2ef946d119210ea4c3c3730e160d5416b8eb128ce23c4bc649499d061aa24a2c63b251124ee20083c292635bfc546492985aa1b5248cc1cd272d2456043816c922718b445e843b118914260a7850925ca37c2486c0e12b89237e1b991ed303d22a611b982690cf00d40a880e30f4520d60dc966e902703547bf88e890171c542e993448bbf094c32782bd2eda5a0a2c6d6fd0f9515f620e98570a46496a2b7c6b53085117e11c96f6889f1bbc0fc88351dfa3b4c1ce975d103d078e3a681e287bf19143ab862504c257ec01840818bae1a8a002c56f1026001443340078a465072002c789000a001c22780370102168c1ef85e10bc615f4383858d2ff6241c22f92a52cd628222c6c799089e117c48989ff0946267c2a881dd287515f6227845f143e14e4498445f8f32267cc0a81dd03b62434a1d43df800a001c1ef4081800a001c04083df929229c2040c789000a001c01b879907be12a43208de92a8a0204b7086170cce52a422f80b1249a5d1c2b8d10b220e162487643df889e28243188571113e47aca038337143e280c32a929c81031e642548de92a8a52a412086672e75001e2278007141e244c3cc857d1bb2175c9aa899f0e860f44a558243247d001e37983d324e21914a7b955309aa177448c812d287602c46614005800a20341b08916800b1e243398039006600d400380050f1e501c106938d0826410c7e589dd033e45440cc90d9233d00160028a7f1f6a0d7c4db4005a3d659dc00285a51399001e8f5844f000e501c9388a1f2cee2702003c8a9089e168c2ef85dd000a001c3c7820d07be02042988a0287bf083429a851313fe0f4c9d584d4810300cc01c83d326ee3f2c48a8080800b47ac32696770009083637a878f0e261cfa003ca1f26ee4dd452985131475001645491eb000e0014030805f0e0e5fec94e975b0b1a237c1ef880b0419245e0198037057a09c2487c0f50965235e7d18fd709ca3f42453c4110965219e40986f50ade1e244538529278a4934296852710ce14ac487864d0c56245c48688d6922f265452986ed06be60ea46bc52b0986389c293852d0a52155c38689531246245c376983711ad243e29388670986389c0968529006e) (ReplayFast.packedGroup 6 0x54963728c490dda365aa8ecc29060e322aa8bc62f056a093c13a55118c7e1e5c3b3539b8aae4e6a9ced39d2de95416a82867d014e105cbf84333883e0cca742c8ff1d0922be457934d1b1d175610a85d52d5153de1b594f68e4f1b94393479386ea1e4aa87c6ff190153de37294f68667225cc198332aa1b5f845f5550b8dfe5d4aa7bc2d729ee5e42a84c8f123d610a2a80c66d042e167a170c8a30dd218a42d982e10da953de2fa84e109c620ac78453d1857a4f42a77c6e92a2138461698e10a98f1914a6354e5896a5eeaa6cc3072c8953561ee8e0c8e7f1b4c39f4e539ca60e04bfe85e91ef549be20f926f25bd4f8e26293e2a943394c2c7838129424bdaa67c3071201528612f94a0a98f0f4c37d9678a94310c421785e90061527e24696d28b170f742c554818c721d723b4c5a90ed123161e588c4a6bb1bb4c1c4a718dda29c289cc41f26b921ee12d82c48b87101c2e1887b09350cce1b7833325d53aae755919c9eaf1b7c7ab50fb9d620c1ca5050f38c1e185c351447588ea5f620ffd0f303fe43ec1169138943f414450f904ea77b40948f69028a6b74be406a8ff48aeb079c2ba4fd7846603647eb52d98d320a6c1624279881e09e451341ff846a07fa865d35b2195434e189830715e1432e559836b15613d5e7ab834ca1135204a468371277a1f4a28ec51d0a4121a643492d88d27527c86590d3072642fa2edc6931efd17662ed85d928753e6e043808d1f351a06844839d0d01422684483a5211d097612e80a4a98b135420893e88edb18fc3b654a38826289a8a3d7632d26434c1d29146a29b390401495e08dc31cdc39986e0a153184430c86a6873f0e7c86390a9216d36466c89143072e4532a4fd49f23320e6c8b5549f872e0e848bb54979e7a4f8c01853df90f2624a4ffd3df13fd0bc617897230eb952560a7949487730ee4ab0549582b64142a3fc157029641aaa3bd1d720fe13948e65475896e107caa454738da2134aa36c4c31c4d149603c8524a3870d8c5fc48c58c2259e2045c3fd238502260458089118951960a690568997199c26554598dce512aa29c6e92895514630882a8a8971bfca6c8728a88b1b9c39447bb8aaa1d3c16a87bb240513a60c284e8a86f32d45f79663189924a63a78928a86b18ac3279464a85f1bd49e2542d8caa509e31c94648663240c90488f306611b2636486d10e75506ea67873aa1571a24a0d439f873e0e541c990a6873f5acc1cf90aaa83f1bd49f1458d820e1632a0dc695281f03d4b0c52178dd6551a773d2171dcd50261b98c50a7f7183c30b86a8a6f32c1cbf08af2a26f2d5467a811119493af675e9137218142064828823120e4a940fc920326f20bc282fd0772102162482f53f98cc217440fe53f5861e0c4c5ef4f779b2e33ec0888caa85870b7419f8f7685830b04161943aa7db0dbc1ba8ab2a7371d2c383939b08514ad63209756a4430db4bf3475fa4424ad43af53eb860e237a9efc2d705aa2f8a05ec8f9017a61129eec241277d4f4eaf4947511d10a6e148829b0c494f4631596070d9d4ef694888e8a217216c1f141ff846208dc88581ff21dd4ec63f887f30fbe4abca3f8136a74f041cab853a3a55e573a137c0e104dd3c8e3278f22a5eb054497a51458476451230ec1510c3948b6038922ca42318c490853a18c5e5aba21dc62d087508961129476a1e708cc8794f8b8df63e2a812c151204936be1228daea733090c01f460b8e2e182a9c6c0d703a94df637b93ea8007053c001458b8cae162a13fc0dd04fd154e3748552a6df1bb4c0052f581ba4bd2265c75509953d9e3ab8f669ed7188c7b54ce596021694672535b86e20db457052319c0648c21a0c75706814cee1fe95dc892f038424b5333a51a4a5463e50c3a18642f2997d529291d3ace1cd839720010d0e1a1838c93bb2774ac24e939d4e3a4c33b8eb2a65b535433e532988b2229a991c0db01ce3ffa0b7c16f06a2332298fc0df01c24572972d2e522494c36315960730853e568f78f94a60b05440ab903ea5f7035cadf52f981ae03747cd52e585f241da7f9d14d20c644447f99032a5bb250c105892aa3df038c8f752d7a102418c33b9078a0930bec17c917c9fdb41cc82f82f520dd21c64388fec9fb73ef47ed86771fa5411e81990490cee411a969c6ed27054b0e12293bea1cb43948ae52bb8baa50ea213c4210c8e118a052c42701494a863769608a32f483c8cb92f28543289c15080fca32f555c1dd41e183c2575a854c3992151433eaaa8181219d451614a82cca26f44dc75e839d22f143261ce83a51f8128ee1248a3a9fc7465c8644a4f8476293a00dcf3d003531ce7f191448e5f0c1c639472d8e5a1abc397529f84a655fa7bfc2492cf51cf639e8ae106de2bd269dc64f1a75136e129835b1efd006e37d84db0061006600d8019031530be33997ef0b6630ba8cbd19722ea0e5c8b4529986ce0692899d53b22660e941ce9174a52f16cc60450538ce60b1a811d05320454a26315953324ef1bb4c21527584860c9a7d7c2412cfa0b1a7cccf991f5d465e1cd83a1232d45168a29021029a409a818d031073a0e948bd50d1807656e49de421f8446087c88550c9a1a242f41c990c89f33038c7cc4faf9f32039c06f8fae9f23011c02280091f2149961cb912ca4bb49745a385a9168549762d99810a4b7)))) (q (q (ReplayFast.packedGroup 6 0x23d468056fb980633f468396fb2d4a340ab7dccaf06a22c34684864f0ef2317a586c53916195be637286ff2e9d5bde183835f0dda568c1d385f12a62212267ecb0d18be14e4684870b06e6300c37697490cb614dc67e56e58ca25822b6dc37318bd488697093428adf4824479856f24415b66b42836530795a4e38b86f509822702a48d4912d2550e6376920d06c650e2b6acbf902222f9a645d6631915139e384929d096e139ab68cc05087630da9bed66318ad487e21d8b1497972b3421d8ade978f582c5774abd8626544a213cecb03e64df2165c537084e4db45628537084e0b2c29a852f26ea2af2213c52f084d2f061af9210884f2f04b2587910f324dd42138bc717922f14bda88f123d6607c5c044279782478c1df84212a86029c3c884270c6a2f2c1b09343242223e447885a3102247ac95a82b104ea09342ff96150eae2e7c94e8b9097972f048f183bf0f22592c5ec8bcb113e47acc0f8b889797480c5b94bc197822f2c29b8ac49797109c9ba938f243e1e2c1df87ab17322e7c5ca8e9717352f069ba85350a6e2af656083610c722af45638ab90dd65b4208fcbc1023e2f2c2d98bccada3193cc1c4bc1978a2f045e144278a6e109a48fc3f924c1109e48f8ac52da21274213936d014e1e2c56385df15815b4648f964b1589247e9ba835b123e2af49a180bd155d5a4e3c99692ad9712b429256c788ae1144312486181b611ac4305483829e520ab61d32505515abeb3781a0ad3308f4b4c43ff810a0ffab56c65d06ea3282354c29b0d515a5e31e85d90d455a5606e9214ad272e2c1b58b9ea8130dbca044ea39d4647f635891fc9e030c1c780569186e62ba2b46d67718a159f673495dca82f0c2c1158a0297071c14a0b43e996f62df41f48b82ace3026c914566daea22322b34c70d0b15599e43d95508d0f0fec90a403b80761a1a04bc03b012d4b6601d92d88dc300ec370540f8076503a855c03b21550b0e01d82c2853700ec14d434180760d02a66c03b2999441e01d910694eb00ec53a5619807658621efc03b07bd13de01d84f69cc300ec7304473807611ca97bc03b25ed028601d80a0acbb00ecba15237807648da267c03b099d4d8e01d9362ac2b00ecb0a429380760a4a08dc03b023548ce01d9232aaa300ecaa8523b807648ea8f4c03b23d123b601d88ec822700ec089462580761892300c6010ec5593630886190d4521d643a8b58a8432274a10564582c23cca27dc03b0a5e1c5c9a5833709ee0fb427d5643aeb63f0c5c44183aaaa060a2d8c63d0d4d0c5e38083170b621ca2784cf09025250125d4c65b0caa2ea2b12c6ed0dd630129ced39d2c4949fe327927f0d9d58963809624ac5b0dbc57e56258c9a5e22b0bcb31247a2c8ab05c30f16a9573e582837915e155fe665848d1975507e37f8709166149b637f872890eb2c642468b268e7f1b2c39f473780761cdc27b43ff87fe21d260fd57f183d480632e926c8f771bbc3dd5197898a507a47dc3552401177e1a985de8bab19b42ea45118a464a3c98386af083a1ae447d8510a0b74dcc8cb400d87fe0032150c29505410f961fc83e4943f416c50f4f9180aa3e4252bc6ef14ad38e60a88e3881530fec0544cc38c8a330a43ac44101c2573c43a849aa217442c3d15607887e126a70fc70d1c3d57e627a8142abdf0734a9c546186c20d74a3045678ace0432545c6711515579e0e6966ea6b71f946f85057857a5bea7f6cca906d633e2343c68730050bde7f682f726b51a3e0ab90568d073cf426b40978d061a3c04b55e597a60af45aa8ad92eca2b02aebd0d315920c3c56d55cb8c7a59e282bc14d02b6415aae3d5c70e0a1c2c5ae55c795e21bfc57a48c7918e5daaad6c72523b5563e890904920e551fe9b6947ea96b1aaca5a86a8a7d34fa420984d4a8ff1be49b593a8a8cb40a4a3f9465217d115601d8454ab1b2bbc867cb592fc22c0a0c1d0cf030600c2a89c6ff2a261caaac0d68f00fe60229adc2fb22313ece97c935b1f65525632e828aa7eb1c5cb0184faa64b1844992518b880a101c8c553bd89f6165c2695269846e08c487b421b8b26086a864c5d924e122fea5b8463117e0d327cec03500663e7224cc50324d2126264dc6ff0e16326a7dcd0c91f7147b601a87b6a04b0594a78461da04a1872810c2bd16a937a65b08313170d326e3838c9a8007011c001472fab024fd4397461da3da4ef40a7902084f309e42c98e3482a718746f48152a0530564a4a4153a17e054c0ab9028ab175aa495dc5d325751e4e1b78792978316a42d98bc0a00b012c0229004a2930af48a455898986135a60fcbe1061e307aac0d3f5182d26de03b89b688ab115426a557f860e0c4c64054a186ea0dcc5b04185830a52824ccc6e913314af63a5865d049e4af2040c63d010117766ec8d68879f1bcc2ee83ce981f303cb318c6aaaef0c4c76c557586262f9a89cc4b7227155c66068ecd1a311a06340908293c30dd44f0556d861e55b2ab7c5570cb2078a1f7c02f07dd5476a8e8be3061e30a2a87c7092a1d55b61b883a6aad712dcaad556986ea0dcc5bf55678dca1bb460f555d8dca601aaadc7111a550fce46083f2a7fb0dc432c93fcaa930acc1278272aa8712a43208462aa77195c6bec3dd10de26ac2388d7d031154b618f917d2a3b0c4ca8e552b8cda5c22a87c70b2a1d) (ReplayFast.packedGroup 6 0x3c42798495082a3dbc5138223048a444487a804905ce566cac8856522a21164a494495801a418c0af87dd11164574202849489e70034831815f0fba222c03284958a060f1626f95cc82771f543f9813b092a03741e2449583aa0f162a590b482771f7444587d90f8a458c006906322ba1544202844502be140c48680a189be4762006c0a10a9613cc8b19161078a40cc006915d080a04ea006d15d080a053c84584df09ca456c0cc8fbd263e021c22280ab0f7e1f1c948887d1b22125424d915108ce452c00683b12cb645921e2c4f32116458c0a481070a96457409187d30fb24a443e29161080a13bc26f84e522b636448a8843f121a3ef407895df26461b141e24d91ab264ee47ff93232c3513ce279818d206513ce8b1854b22ba36447ff8149020213ca6c8c54b22ba063c0d78fbd08ce063498f9033029204046c8915b07f2458c22284952e3e048a6c8c487035d13ce14f84eda91257aa14fc18f1f7904ee094908a814342d42a8813b22c245440508f492342456c81984e5290504ee01c90b50296011c8b19161080204ec7ff80d72b7e075490a95dd20661fcc3fa84e5044638e4963915b1f7a4ac4029840d01ea064c91f908b22760c449a8413ba2c242d40978f152c5203bc240908b213a04a47de84df09ca024ca38958322b6073caea866d02763fcc14f91068277067c6c8410f876a5782050c5330a5e149c26f8f150a9642d40ac924100ca10241fd885703aa45948ad90630fe20ed427984ed29063b1c3ef96230b2252e4819908b02764444050810f05f2062c89d8f67204949062a590b524823ef4a3889dd1ffd49062a59695216946868d08fbd0326422c7a4915b07f647262728128a343056406e909d03aa422c3f8962925223ffc9a084672772456c8c0c3fb09ca485284ed16302b203740ea87f31c7245443ea87f10fbe5294819856720c6041c76395a109be456c7a4c479277138e620095bc93bb035c90a491581ca037406b915d1f7a55947ff485788020fec8a8915b105f0ed4a4247efa6261f6471c927a8fcb30d4612852318091e16b0c863d29251b16037807b00fa48e21e2c14902021e9c09182230fb21f7479791f310ae222c8b29151078a16e4958427f888a09fa27dc20b0566093c417445583ae1e6436286f509820a4437a93ae852314cc27d41d78f32075c0ed981483af1e142f085e30f32075cc0a923903ba013c029901f27e9075e14881d70f0a17842f184a90f32154491c818f262e206c2a342918f32605438993110f32198c91381d70d8a1e142f1819901e60b14148845483af1e6425498152a864fec0eb820d02ce4e220ebc79909525ca432096c5302a075c74481db0a8d075e3cc84a92e5252a432096c5302a1bd43c285e10bc6075c7a487170a8d1f3e07995228f0b1e143cc84a921e6550c5bb819929551e163cc981487470394b8b439382fe2772195c66f0f0906ee22287c0836706cc83a81b9039a437c1cb91ae83670e4c3f087e50fd61f3c0d990df072e46bc8e781c7039e1e0484e9017020e0234778816d04f60ca41c541b387261f843f581bd036606ec8d7909d202e0cac1cac107011a05b21c9c39323020e8c7e791a121be06f40d981bb235e427480b832b072a041c06a891522b21fbc3e78fc704f661428d0c3a31f9e0e5c0a591af039e405c8d0827b102546860a58397235e071c84e810707463f3c0e79017286e24543f590458fe64e321d1d1a121be0e5c82291af038e073c84e83a3202d46860de81b3037646bc84e9017011a46848e45045872e46bc0e381cf213a405c06b8ef125221fc472f91c887470e4c8c0827b286e411486f83a322b249048e780f3048e471435082cca4830234083924102d950de194832b235e473c3c0838aa483036c3f687ef0fd61f8c3e787f31f8e4114b2890dea08b06f48d783710332561c822439387420e4c86f81bd235d0bee08382fb026946860ce81992342411419594a502064cf27fdcffb05f23f9a7a4d2410a963d2435143199cd20c641d4533f8df232ba984c3631b6d4a5e31c94812caa09ca769d3912e09138e8e584e320ed051643181449a130d74b30933f1b6d341e159927306c25baa65ac43b19690c8e07183229a0b488c8f5835530390cbe19785189a070d443a78253057a186a680c62f057a109e40888bd084d33f61b78cae996317149844c5f81ae039423747698c9a1da2601cc0318be0d946588cfd1b523a446328c61057a537267ecc5f1d222c343848cb118064a3448388bd18be0d94b318c051b524a5c61d4cb787220d22658cc5f06ca300c58697df0e1228444778d0b06ca1ddc48284b70e9636a47488b551a2615546038ec118c5317e6588c5e996b193c317835304a6177c15e83351d960e9c33e83ab045e101c0ab827e996332c4bf08bdc9963300c58687091a7a47d44858776995f0b541a8946910461ba418994e52a41317e5f78c03195e32dc62f83131d7232c40be8c4d069e32fa657d6a5286d300e1b9836f06ea300c6264c5fac9632d2601c36515c65bbc5bc4b0d961a3424b6d8c0319fa341c3b687951a0a1e5c6818b0d1a1213c448288a310461bfc374831319d63ae42d18d01250a3a440f98ed3195d1db6b7d8cfd1a0e0d946018e9118be36a43b68d011a0a595c68156fb961a342467e8d07195e5bec6828c0326d6)) (q (ReplayFast.packedGroup 6 0x16742cd97ad064a0b3436186090f361dbc1b29491071644cc8a38ff120621c947bdd17308d6400a78ac669154e196c78a8aa10f2e2d544ed9663026127e65aa807100e6168c2f78e9113f23d9e8ef88c918753c563348aa700a601443ac879b2f5a276c2e283730e163d9c53c464b8cd2014c02887950f32340c38a859f0b3a192c2d185c71e2a2ab454e89831b8a26f278acf151ef625dc60089649ef70dd49718907117a58144eb8a730e163d9e37597489e2b2a6c53e89df06e625f4314870b056e4cca784ca2126d229aa76ec06f00a60134027807106260c9c834906708d63f82751c053009e2a5c7518a549cf3014c0278e7909824ebc82183bf151a2a4474b92b714de4ddc5064ea38982410a71cc1730a8d38be33b90609b2319a429c89429af701bc036807100e6076c4ac4d3b9a962a42683c3dd1521340e38a920499fb190c37b802100e25a2265ac2bd134d0fbe339806d00e209ec15b83ee8dc31b84a784c498df6165a623c2c717a60032619c5c52d9d30a618783070261305e1d392e123ed2ec61598bb0981303d40594bfb86d64bf25f4c4092e392f2e16b83550c561b94a7b84e1276e20ac47193350b763c2240ac355102a0e9c35a8d7b10912dc627e95dc95b70b1c00649af91965cba4a2c48d128926262968eac8f9f6234c4747abb11a312a2c1c9b506aa262229fd4ad0e7504c629f80f3188e04c415540f381e62f2c62440f381e62fec56d8537182e0df632d942681e72fa49358c2915b605cc098853f2e7e311c0798639179631241a7870b06e60df429b8381182e097c32d92b7278632d4604437d826214fcb9f8c471796312407983730e1649ac6148639069e26bc5b8865d056649cc9e1800d18121bacb5f82c7186633f466140f3a5a204c429f973f188e26bc56d96ef03b606940d3812d063e21c407987cf06fa1b8c3758c330afe160c1248f5486fb04c429f973f188e2f2c6248be92dde2dc432e837d30b11ea61ee91b08a7f14fc5aa8d030a7e2d543d48adb1a0e30249358c290a4634ec31d841d0f562fecb778be916e21c2c1be8ea29a77341c604926b185234ec62392b7182e14dc56d4d3b8f560d945fd4d078a7e2d5428f8d038f22312265ac6eb298e30ca29fc67317961e6c3d5853f17f5261e41d890728ad1eae4c38c47196a1eac6044cb5930e311c3c58c490f2e10ec5aa4987a4d630a45e58c490a3e3024291898717d12f2e29c8ada8e3f52fc38f451f9796147c3cb8c4709520d8465a934318665cf467ec361196a4d0c61989af016243241e98cee996b18e44d788f911e2204492b91eb15b634145fd81731ef62dc41ba82b3049e52549718d0697971dc43cd87ab82621e5c3c58b5518920d4c3d58bfa86a7193c31782bd04a6477c1a985df1192541253dc00d2642428a525ce2f07192466a94817d07a924369cb93e48c0708cc11b867a8ac74e3c5e5446388c63a4423186f906ca4f5ca9495ff0da62462231c6f9275e0efcc2d81210a62544429784c10ea229ec9c793652c66191c1e98549069e32d4486812b033e5e94a5b84632952105c2b186fd0e3a34ec301811114963a5c67e8be4949704445258c9917da3b7464f46038c06360c6818c488c071dccae789070c065f42486ca7b271e1be49d7936507a614c42a486472c665444c2d852f09821d44095819f2f4a52dca5485630e3a289a2b1c38d063e27042b19015030e0b1ca48890c94f714c45e58a7b196b1be4a88958c97971be49d784c10ea21e541484a7bb0b60484298852f14f632d46c897871206482469e8bca9b2314bc298985b024232d4bc389051046241c45e985b02421be43a8862f09820af4b5c8b010e3a27041688d8117e24bfc5f74d818dd20d749ec4cb58df232d4665957f197619445ff835d1d9a339c4a28643119a0b6462d4cb58df2544459388751632194456f82d50dd20d5c18982ef2dba251253dcb5d243e2c12513cacb160a2c0457f831329c524669f28919122927661b58b02922b13049de490d871a575c7e090f904d644ba442c2bb0005218e37f8cfc90af4f84a1f871b10c50976327836f196a4a9a057c0af04b91f1637a84d709aa1b2402096028d8b1b0ca3942e385c640340378071063913ce2b291030245125620294ba85c70b8c028804f1ff62612171c02100e20b8c01f8ff685c712540278fe705ce0b8c7ee900f0336067c0ca8ff525f23b1c7f54495809e3f9c029901909ca40721f7c2cd00190c56887921485cb0404b27429f82ca24b210dc40f0436164c1f741ad839e48c209dc15908125772093c1592f8d00f6ab49714801b00f48b08159216a076c01e916102aa0034819403d807a4582006c00d272e418a01ec00d20c600f42b3903281431054513403d801a418c0938161007a42d42a8891510ae491c90a8103014100f60069063024e05842a581b922ba101401e908b13b220da01ec54b22ba003483181b9024e29ec01e852f0359049e89d813b294a422c0938314835b06bc9914127824e0b940c89142822b1304a62403d801a418c6c084df035a057c08a91630a9657c4297915d035e3f4401e8445053d0c5609d913b006a003483190b50aa2593c48a8857024e002c0ea95dd0fea0c54442413b801a418c3ea87f3027642d448a81d4827744ec09d8fbd0fba222c42a91650fb22004006906302be) (q (ReplayFast.packedGroup 6 0x16be8c3846b230513ae1b48a331472105e6509424865b075c0298d4b06d204d4011804d00e613ac23a97d90bae105c311842b07aa0ab4744832d199a3f2a196ca1d141a281c505876d0e0e195421486eb0c6212dc48193c3273647ec959834f05a20cb4aa7942313c913ae3b8813508aa13ac2a3851f83b61542275c02300e651b4a178551031a56141ea86170101139e4a5893326d224fa0d8c4c1036112267fc911d08d6447a18bc051009a199c15741b3a4e229f209ac48903661bcc09a84e7062e2d543cb8aa0862f04d4273848903661bcc214890511460c5c29b84eb12a10c5e2738135091206cc3798429120a228c483886f0caa1c1c2a6806f00a6010c026807109d6246c51c89b50dd20c9c18b831319d63b748f88ddf0b5e053c4a895dd0a5a317c20f8a6489d7161401080710f2e269c189938b1fa229ca273c135091206cc3798429120e22f427385a91875139e55086730b0a008403881312d363f4453c4135891206cc37987590ee25fdc24481b3085204d427384eb144614cc49c44eb8a5214bc5248a41262e4a3c50244e7826a12240d986f30852240c479865509ce1b7427585290a6e24fa275ca3323ee0d7c4c944e7826a12240d986f30852240c47984eb0a52139a275c4df03661dc42758547128e4c5c49944eb826a12240d986f30852240c479853709cf5ed45194135891206cc2148903256624143d8890710de19543838a11256e107c28f8a93096e0f74a81954f09d6139c2388407020e053c06d849b10ee21cc3f19291026a29b47e3451f8366122450892b70852240c37988f3133a293450b93770a3e2ecc53c499d891226740d94a118de6284252eca410a6624fa508c99d14c214b44a5499d994210a2379c4291206161400f801d0042008c39087950f3200143798a9b133a28b45088a5d0a5a251a508c721085224143d88907135621bc32a87070086107c7448a49152612dc1ee81892a06139c27584710456101c0a780db24f5267647992b30a5214bc52e8a4926be28449b98ce114e51bce214890713561bcc4ce8a8b145228e2545c51314573a24528499d933a28747448a511452527c51c4a298a6e25424cec5a529ea29f2379c62b0852240c4798907117a1954379867b293232d2379c429120623cca4c8053009a168c2d28a2915163a0c0108071133a1bccb434a298852240c4798a291d1228aa545d499132528aea4c8996945316942d18429120623cca4c890710de0f74706899d24e2263a0d9c489036628a43c78795153a2ab4744862b14aa26f4a4c86ed11f221bc4d588bd15162a1451585a324e228849b38a6b0a52535451e4a2ba93223e445e89ab0c5619340298051009a37142898a2a951719340298051009a3b5cc0585a51457260c51e867b05622a2a514c489036616145148a2b153a2ab467e89bd2d362a12515c78b0a722542514c4890366153451487810a6a14e4298894b00e2161403985ed128e1b9402985a9127a24e41ee939d21be0e6c8d74a298eb212243cd81b380de01b403880730f2e1e443cc8aad154e17bc3258a55036619ae29689588c9701bc036807100e614cc4ac41b394d628f455386e50042137c9b38547144206cc1e986fb2b9506ce1ee8aa70b0a014c03880730bd62a14c1a85a70c6222ac0d988f32b4917be294852f262e29ac3358a54891317bc24487970f221e643258a3d154e2ab429493171e123a8a335d3691441192e3cc879700a6014432597ad0cc217142d1859f0d861b443358a3314722714372981f288e4cd2335c02300e64c5c9d4464b94562a3454885290a5e4c5c3728a59148a4d9c50644898bde12243c787950c9619ac5158537128519ae02980511a061c542cf859d0cd6168c5178a3912de0dd4b0289f9a52a6032325c05300a228f454b866b280112262f7805300a2013403880730c9619a44fc8a3d154e14a429784890cd629ac52a8a210b3611949b489e3155a3a4408889fc93f3014c0288d91145228cc5508b550cd6193c4fc859a9453007c00e8021004628a45168e758a6e251a514c6ff00a601440269787120a228c73a84891472191c4c98ceb0b4616cc2ce8a29138a1b0c0be834f05b139d6bc38907117a00840388f7b147230ec2d185b31cea28a27bdc05300a214bc335859b0b463dec6018a1c9ef75e1c48388bd0c5a0af463e4d918cd24bc2325ca2b15122a3429a8a970dfe5e1c48288a30c964bc4548464b9fba3dea2f7c5ef1b222a5c32d864b151a1e543cc8a91151218ac4d0835f0dda551c38589d48c972a5ca93890311e63ef43258fdd8e4200840388797151216cc5378fd18c861bdcb444fbdaa4e241445186ff1ef733ac4d04f15aa4e32864818bc191e65ed2325d7b5152117be2a6805300a219a43258f151f7a168c2f787970cc217142cf8ca11ef62a1436283bf178226f27bdc6e50cb63f44a254ca1955a277c53e865b061e51622f7c54d0c963c547de85a30cd201bc036805300a2013403880730f3617bc0be8e91064e0d3c1678fdd0b3e3dec37e82a526ae0da41268fe7137a261465a865b061e32827f3cceb11c6238490491eb1392549c4fe4fdd8a9a01b4038864b0cd21e6c78a8fbd00e617bc167806f064e3a443368f7ba9220e2c8998f7b1fa30c4c18789849ef7014c0268f7a9f7b19a4037806d00a6014402680712c76) (ReplayFast.packedGroup 6 0x1194364426794b20f7451241bd80a6013ca3b413584ce2a72040c927127a0d7c9ae4013826a004c04081bd04cf01b403882cf07ed06f60de8e75145d06f654e89d700a601341718373062e251c0de8550810304d4009866900e201cc04085ed0a720c94298894b0536250c2d48266864b14e44a3426780a6014402791cf2256139482f40818a6a0cb4298808104ce19a414d8325151227d44a3838712ee1ebc4eb43258a620a6c133866900a6013c29c892f1286155c38683dd0aa21e1c4a884e30c5629c4493429b8a7224f2142c7870aa102060408539050a0a6c389832b12410a6e29a89390cd214c403880730bda014c4a3893d1286252c1ee85a9235d0a162988535010219a40298285053624f43d48942853714d44e24267810219a41928267056a14e429a8921050b24e414d820b1285099e19286690706105c54489770416007c00e802100460a14133441787060fbc1c28920864b275c192838307de25921ffc3651b510c961ff89d681030c94040837113ad0206040836907ff0ad420b83f7857a0032192c36901020c9415ac5e913725972040c081056a0c9629c8920856b0db429c892e84cf28b42a2894684030ad4006408186d201b4028804d00e20b3c1524013826a014c02680130102080419283f7086a0ffcb08878d04ce10ac2f497d9144628cc4e294f713d510ae215853d0a8a139c49e442b938a25bc1bb89ea84cf01c43c6866900e6198c13394b487ff014c02683ff0cca5f644a485e9082f01b403882c487ff28f41ba896f0bd226e420b43f7864a020400983f707fe28f4500864106ea25bc2f48417a5ee0dbc4f543ff80a6013498b97d9144217a41ba896887ef0fdc98b854512650fde040832d8a7224e2192c013026a46cc02991b107f2013417180db009e41cc0408673236a13940a78498840302040098135055a01340298a392fb217a41008a39009a014cbec85e912fa277c0289121009e41cc037805300e241241058d3b06490a6e0298051009a1222100c97d06e2277a040c32d002604d4029804d05c60c5c10085e913724bdc040878d05361d6c4614081826a0cb4040420180a604d4009804d05c60c5c1428287065a08044be432d802604d4142804d05c6014c18b828707fe2484196866f0bd226e4b2e878d07ee24ac49794ff12950ffe29c804d05c6014c18b81db0a5a5e540b983ff13de27f495b981513c90ffe1b7836b13c50cb6037806d00e201cc4ac89210bd226e497b836f125d0c5e8d9846b2361099e036807110f60c5c1624213849e55ba009c1350426099c00982ad1471004e13381350026020610084d0802704d400982670536198c04086690ce601bc0368053004601c403981d708aa5a941ea90af14a22a441ee91c7009a0b8c029846b1e560ffc8dd429b826a0ab45564267802601bc036807100e60a6c4ac829b04ce084c09a8663010224e419689410dd612ec49543f780a2013415882812d862482196c32d070624ba196c2850cc602040298d4b25ba25d437581d708aa14ac4b4897126ce25ca14dc53904ce084c0098135147a0a6c33383810102278c4fe8e4d15090a6e09a828500a6352cbe64285809a0b8c0298051224a11ac89342678026099c037806d00e201cc4ac801304ce06f42998135154e29542968a6b26d2605451042678a5614c409a8213050a099c5198a250dca24e41c289c52c2627aa133c1350a72252c495804d05c601bc0298071064a099a142c04d05c601bc0298071149a288c19289c704cf0c3c2d74213802604d410982670a6a17bc5534267826a004c109804d00a65f642158475262e175c29a8a2114d62a1474486eb26ce2952109c2ad0a6a2ab2009c135065a004c1568a2906d24c5c02680532fb210ac332821306d2105a109ca61142e4a3c21487770dfa24c2009c135055a004a100c1350559004e1968135009a0b8c1b48051009e13ac9718907120a240c451801307ee0a6c100821308d641e489382f913bd084e0298051009e4b944ef42018dfe23cc952865b0e9604d402682e306d2014c028804f00e201cc10082670b4617ac39386611d360a1423584051ee24494972822913a224443188212850b014c028804f238e41e489384e51c79099e32d874b00a601440278fbb2f5a1e2453785550c6222a4109907923ba449a109c04d05c6014c0288043009e036c235846920ee44949728321029a0a1410942018dca1d2c09a804d05c6014c028807100e616142f587590b12471c234948100a6014401080710c720804b7182670ae116262358589224d1d66a26846b23a90a6e196829b15411bce029805114fa51149c585a32f5a2a42009c32d026a004c268caa109a20fde029804d07ee0b8a268c30f13bd004e09a9519065a004c54686e509a20c3c4ea44d18c7a196c02682e300da014ca2585af0b461aac35186672d75004e009829a87ef48b42d7429b86d24b8c48188f3065a04e69068130802718f41b492e3120a228c48389ab065a04d402682e300da01c43728139002609ec14d82c50b460034140984e8273196ca2585a30535004e09a938106d21c1c31e95190aca0134171804f0536168c549944d0e4e613c235815b20f233ac17c86f3221213448de801310a20fda009c7df100a004c09c46f3ab3651ec77a429b80da014c02880710d563e3c879829b0589)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145633084af1ba113ae3278f6689d30d6c129929689cf0d542b744e384f6083a268c6ed0c6e351a265c40508124712253c3cb0061004e00987c48727004c1c9449980265a5a0c1c013030512260098bf688eb004c34144658026562a219c013117d10ae00992ba8847004c864441780263d5a1f7c0130bb10f7e009851c87b7004c27443d98026132a1e4c0132f2d0f060099496870f004ca0d42c380260b0a160c01305810cd600996808037004c00d4325802648e2020c01300810b8e00983de856b004c71442a5802634b214dc0131985099e00988ee837b004c1e441b38026129a0d8c0131ee505e60098ee882eb004c7b540c78026569a051c01302f1020600980a280e7004c7a8407180263d52037c01311b901b60098f4480a7004c7a140518026108a027c0131e790136009923e8063004c0184043802650ea011c68f205242fa010d5332b49007e3318624803b193c99640198296056483e4013803e007400980190952128c0108a010a9206f449c85230a5a2892010c043003e48f448288a30e12007400980190952122c0298051004224cc2968a07083e540c5068d4b2f5a270c0118a168043010c91e89051146241c437865b0e12137c00984a30916014c028863708324adc236802104ce352cbd689cb14c2008e2d1830f2c790086021852d0101007e00e8013003212a42518043003e288c58692b7148214b449e401f803a004c00c84a90946010c293853314ba24cc95b8938803b006414d8043003a1bfc3848aa108aa294200ec29b0032004c25184a9143a28e420c848b0086196c3b9890710de11b400e8aa1120a228c0108071136a0c4c67586f30b461bec01f95ec803b014c22a8d4b064a294200cc0190536010c1b7801d15360d544d382d50dda298cb1f8a490dfa06c200ec043053600641b783290026122c32782a5003a18ac8f396f91882181400f813112be3a24681899713421c24a8188db13261274294898f0a46266a00fc0432df218ac029804f0dda01bc9668e890982410c546401d80860dbc00e801f23ea242c278928d15421c24515401f936a010c327836f0026122c036805300a2013403988e7139225f412685f92fae19f42d182b12c760aa454886710b4a06cc259401d91923ac44ef40198536010c00c8e89003a007c4da966313bd007e021864f0026122c19a97852542265a00ec043053600647448a9b13ea292400e890311e648344d3401d8e12014400f801d0042008cbad923d12ee251c0638a2c80df18ac021864f0026122c02980510dda0d7c98693c325124b3415b87090b462914b1d89708033010c3b8829b0f3601b403882cf001a00640378327196a05d4614831313b505d602682e300a2013c84c906f223202340ba429b8032592c14d83c10032010c15a83d907b60e1c4df43dbafc22614bc989da87b3275cbf089f487831be4011807306ca57fc48c8e9c870f010c009848b0c9e59dc19ac907117a5d5214dc79505350cb63238352856b010c1b4837306de4f5c4df418b8dfe58fa0bac58d2c3d04d60ca9588803305ac02180190a6e05d40b98533026a062c15a836f11f629941968a38856b27bca3a89ea826b0064299817302ea14dc009854902d6010c9b58135056a0cd451289ef3092266a19ac5fd066a27ac196d139297904d652089ed1446265c521841f0cb60b541a885550c6a4a7a00cc01902690c966838a38831727b447d8a508033004c2a480430ee201bc036807100e60c9400c893f25d225442918933095212744a389390a8e4ddc74489271282252cb068e78826b04d42968324826b05ac0218135127e14dc0b98533144a27bc520836f24160cd209ac0130a9205ac021806f00da01c4039818b003206f449e852f127214543d68909026a5054a12895107fe252a0c5c0130a9214dc0e381730a66010c0c5804306de46da192c16b008605fc497836f11f6254419a91f512165094c068e7c856b0dcc1b789be831727acbcc89ec826b0dcc49540438086152400940438086062c09a82b50cd201c403682cd07ee2a244eb89a712ee1c3c1b8830705a6196427d42b587060ad209ac13506ce0c92152c583054a0d444fd4325826a14e44a88539026a0a94038806f063a24ac028804f20e2446c17c9170854b0d7c2c1418b8a7214ac1968531002612a425181350ea601b400f801d004601c4219818b2cce0c94028804d07060a92196c531002612a42518135065a50cc2958324865b004c2548135003a152c1b38c09034d0c9633489511272250c49f8921126624f43a486570aae093c31d852324dd04d629a8135002601b4039936d096504d629597ed0cd21d4c009806d003a008c0388073094612a433196a50c7e231c21986250bd64b64c2940438086004c037806d00a60134027807100e60b8c09a8d7b23ae41f48e590e90296035c0ea89590fe614dc2968533255e214c51e8a6b14aa148c1ec83db144257a41e088d708b246fa021c013008612a4510813500de01b403880730c9629540de85230cd629aa021c1350026122c54e89bd0dda247402980510086013c1f7835f2932260c47b88a3064a1c846818a970c9a4c3494482bf046a168c2d5927b029e417a192c9bd00de014c0278071154e0c9c18993c72dea3a8a09acaad055a04d214dc05300a2008c03880730eb60ab49b5947f0c12) (ReplayFast.packedGroup 6 0x3246f941b79c3a39cc34788b50faa52920dacdf91ce6088c0af810f1dfe156c2ab81b7036a3cdc6f980d905063f1c3e6880710be083c771823d29463c5c3478f46821f156c2ab8299082203ec38e8f17021e3a640af8f6f010240b411182411e8e3b8c7618f410d1e22cc45a88050ffe084438682f51c3a443479b410f9e820a643ac810d1c3a19a4087843508b2371c06e81e0821f0a6438e8f170eb2043470e876d1d8603ec7a586a1114e119c3c4889b0d1e3d1c3ad948b0e42043a3c4c10d1c3a19a43fc87db271a52946f98e73037e4b6a3b6c22f0e1a51e4b10475b9c3a1d6c78b410f8cd215642ab850b11024b1c42d87f507c24e3479d810f1be51d6614c871d1e2e1d647a0471d848e1c723acc29908221c8c26f87590f0e10243b68f468f0f19a4281476d9c3a1d6e2ad85550eb651f4761475b8aee4c823acc2991112226c34782b51e8d1c8e26f80fb0cd205741e480811e2e3d1c7a087250812508434743c58d1e58c442a4299878a0a6426f8e991e7e3d0420280e51e8219ae90a8e9885330a646f98045021a387401a83c51d323cfc7a0840501ca1c8c78b8669298219a4af187b71e8e08bc1148ec32fa63b8a14cc7591b8e0f1474c87231e2e024c14c866a8eb304341e28f3f014e1d646f9875b25b606823adc10d141d1d6674c810d1c3a4bd4233846b27723cea1e2cf4101ee057c3918f171e7e19a42ad8557080a0f1481680431dc6088c124824100923d1c761868f006e22cc45d889b00d6201472280db041e371c6f9827b012606d406443c5880a057c2ac85570826102c7a38f3b0d1e22cc42d83c507c51c9e08180168e4705849c4471d882203ec6ea470d8ab6155417381fa8de715642aa893a8d1f155c2aa8725046e10242e046838ab215541e1466b87363cda334c6691d3205647a046698cd23c5c0ad8f408cd319a470e81551e8119a60a381991b8e4e244968eff04d63b0a32cc0870c9706646e34647811a17f60c68e728bf31bd427b934a8bdf54d4a4045eb8c9e19446a145e9a75e493494945d9abba05640a5930e8baf1934a8f4183a77213520c0c181030516c60cc84608b5f0d7c675939523ed16360b98e5287331f3c3d54273873209ca00bc0171aad16267668d70828b05149cb94aa843f131c16e89c080e75f7c37c81e306ca54a403994c92e1e3a4426e96d9058e1824aff838504061b4c5e983ff063e5a8c0ed913521de429c0d384d302b200dc99785971ffa40149d6913101ae179410f93148a7b31148788d7e83c70d94b87853d1d2201cc2c494c92a52137431382c70406078c5f38c93056643c20f1d2d5120e1974127858b184e30c4603855503c5162e38594ce8b131be45b78b8513c23a4438582d317861bbc1ae90810eed14f6b8794c90a7a3a4410182c70b122d84b4f8b808b1354a4039970f1d224b9cb6c83690df257fc36984dd0c1218bca64870b0f2a134c2cb82bd275a047c999453d8a7a0da4b6c453dae1e532403986f91d2257fc36984dd0c124b9c31795290df21e540ed81a709a6029c2cb93ad19364a344838811117a0af463e853d06ba545a2c1c26102f60d2229fc5972d624f02156c5d70b610a16142878b0f1e160a008c4d700221352142c535055a0a1458085d50e26583c21a86f510162f3c192855130120fdc5814285850a0ab4389960f0a622bea142c2ad0e26583c37a8af90a56137c38985850a7e2bf41ee84190e1a501c2d191cd0b16148c2458285160d0ab629c85830a564dac29a85890b1a0ab415592e70c4e0d3c57f87030bd217642d745e98dce2f6c5f88bf90ca20c3c2d982bd2a3d17662ec957718a9176625b874d0aaa3b1440f8e048b5f547476c8cd88b1b14c429c8afa8b1314e458245838b0614e42988afb0a561624079c6ed0dca03ca2c4d36715f9160e29c8b068adf195cb71824d1af915163729537279d0b2e0588042820b04142a28b9e857f148c8c84105820a2e4c2968ab2820b0afc5ce964b173204142b842bf8b062e442b78b6306261ba4381835f26ce2e3416597392896551c2d1863124e22e52082c583172215bc3b88b6306261ba4381872112ce2e643cd864f2f0a53b448389050b4616cc2de85bb117a208c4518b9523e24a1427f81f324e205f45c6834f0c5a0bcc17681050f72124c15f867c8b0716342c485832c962e722c4c5890bb2241c2d745d98ade2e6458085a9117a30ea2c4c71d0b1215bc5cc86ff0b062e743a885af120e241495288bd1046228c260985b0df20484be789c1172a0b449bb817d171a0d3c31696df16c647c4189872305dd16be2c495270add160e2b78583173216349bd85a90b662e5426f85a3172e4ddc5c692b70a4e2e4a2c6c531173d160e2c18b950a621624318856f173e1bfc372865b16c60d7ca4893c28b1314bc5c74583a6ee2e342988b9f0b062e3c95b8b932e7218dc2b786ff0dca0d849e1852d27d9160e2c185291725160e2988b9f2eb22c049bb8b8d0c6e15bc372852329224b3a2b8c673057a2b6a2b7cb9b0ade2e743ca96a5058e0fdc5cc456f973615142b88b910ade2e3c5cf923d120623cc5b186ed06be52643ae8b990c6e075c5c64571973615bc5c78ab30a8a2e7c22a8b990a762e4c95b8b8d26ee52445b18b6d06be3c8a2b7c5371565151629c8ab288c7118c2a3453d985e04c228ecc031a3d)) (q (ReplayFast.packedGroup 6 0x16540238e9f002e017c041808d08f23c14883809d1be9017e11a80e30f4d009e0818155006a156c2ac804b09ca005c727808d2aca37d2012c00300ba137c0498459291e56d409092870052009c0128083033a055407a8197082200d42ad8559024a028409b939900be058404a8017009601146fb409582aa00d400581031cc6378474080d70129058601a855b0ab202643938e6e824b104401a80f50ab615643b68099002e04040818e6f2f1e38c204cc049008e01146ee8def2c8a37aa049c09300050176001805d0126049401a855b0ab2067474f81971cee040c04c87d30fbe4e9c72795651bea01140468016824b05440ce8e9e8127065cada8083012606740b080350ab615646fe81251d5105860818e7a826f00d42ad85591cce379c7438103024b01140a88016814347e47338de71cba3a1a02ec00302aa01747af81971cfe040cada80350ab615640418093002e0114700405d80060674001805d1d3e065c73b8103106e0194923405d88b2104409080f529564a1cacf85490142243c297847f08f214d4ada940f292600a4a5c86430af207f439d805c814303d40018459032e561494394ab0822155c2aa964b0f0a1a14331866116ee017408a83cb1a2235e42918d6280bb17ec2f985571aaa354cafa8d508007028472380031c3a04047a0805d1be21f840508e4700062a0470e40e98ab2155c1fe83e08007000c7a0406181f60f22001c05d024a03a479c80a11c8e19a46d0855700c2371c0018e9901ba016c90a81d51e7610243f887f527620ed47a380c9100a4b1c21a95b31dc6019c76182250e42409478b400380c2371c2fe805d0006028472380470ab6156408380870f3e1f846f8406180ba028472381931ce601840cc8e9880bb137c02e40619d8e0194094405b87f6016c08b405f81ea11641da93b90af611ecb0c405d824a03a479c80a1026e391a001c12501d23ce40508e4700be018402e8f410006137c09bc4e51e923cea092cf41024a3a6479f81a11c3a02847238137020e17f209bcf3f024a3a640d08e1d026e37cc0b081b5031a196473941b58142391c023855b0ab237c43f081b50f3d04de79f81251d32068470e81b7026e06d6019864a826f036c0748f390142391c02386690ab615643cf81b50fc2119c23581371e76137c9dc41b78342191c70e41a181d23ce40508e47008e00d408081a109be13940b08f3b1be64ee406d8467036a02140468dc7031e39ca0dac55b0ab2364a0d0c0a11c8e101447287e711161e1a092cf3f01ca049470e80a12b7e391a0b0c0e91e72028472384df09ca564c79d41259e7e039420280e91e720284723921509be139479d9593277237cc233812525221fc472f4125a8aa4d040928e72822f15642ab84e507c503a67a085550ab224ec07484011e8103a67a081171d3221143ee80a11c8e03a41728e1c824b064c6e340e98072214442281171d3203a473981171d32214c3f980a11c8e064c78c8dc681d31f7c0508e47008e19a42ad8559274e041c26f84e50f3a3cec041808d010e37cc6e3848701d251c406681cf1e6e0bec7718297245e3bfc7a380e3046a01aa08bc8450fba02847238117291a387208bc8510072028472380470ab615640cc818d1b8e39cc087c087020e1e72050c6690ab215540508f39021e387408684df1e82100427c83c2821f043c6fc8e730206028479c86691e8252cc379410f821e045c73981bf1be6028479c8f4108023a64334868310a6411208bc0a11e723d042008e99022e387434194a70131045e0508f391e8210042ac85570aaa043426f811710ba3cea08bc10d1d32045c07180e51dfe3cfc2068722822f043426f80a11e723d04200866a821f3a647a093971c3a028479c866908021a0c429884511061f74281809909be4b6c73940a182c24e5c0508f3f021e3bfc2ab8555036a057ca1f93e1022e049444e880103423d1c11a84070cee16fa0d0c02b1c3a36840e48f1704661c34ae98ec2824b05840da93e1022e00aca1f815f034239cc9cb8e1d1b421f640db8f4703923c5cae981251d85072626486e0836f221c0b081b5287e137c0508f3f0cd2101c2818f40836b05840878eff1b423a641d28f171e964e44730831e834305849cb8e1d006a043c77f80a11e7e039c3348df927264b6c74c8f171e82137c11984050f0e2224443880311360ba4989870d0d1e3cec0248ec31e8e3b8c0f2959682c3043c77f81b9036d02867a08411021e3bfc0da8e99014207840d08161039107ae2ac855707f6442a0d0d39700864b1407a81a0836f06dc74c41e1836a3a640878eff036f07340db40c9876a1644a5c95970b2607ac9ac86248143043c77f81b51d3202840648f4704960722064c22308120324771823d03930e9478b40c981c619a40648df3039206de1ce8f36819301242ad85570502083c40288070f461f3400080b88143088c03d8077036a3a64208810f1dfe156c2ac92c5027a050c9cb8e73004a03fc26f8e1d014200d478b80411e663d1c7718409009203244338df3011a1e720dac411021e3bfc334855b0ab2057c7b78df901f2088c73981b5287e4f849cb84df004a03fc70e803501423c5c0208f331e8e3b8c2048049019237cc06c808d244903262ad8e4111323cea050ce1d004a155c2aa81b71e8e09140508ec31dc60b9c3fe827b0502) (q (ReplayFast.packedGroup 6 0x4de20485570aaa1704092c85f2981043e092819b006606540a380df021e396c7198409046a0564aee826b009238dcaab8e3a821f037c0198047029e043c7318be91d01043e0a7804701be00cc2ad8559010e043c08387f10f3e397c09b8eae828f3a3c7368e3f01ba397c08787f0826f102411a87b2824b066c7858e571d52037c0a581951cf6045e0878f648143000c00b8023004e0494050819b00663a3c06f8e33008e04da050c003014203740ad8033022e051c02381bf874a38fa050c0d5014104960df80a1024a0574019841102b6066c7578e8f01be051c0228de304d603bc7438239008506fe1d281d3060a3c2c7878725046e06fa092c1251db6066c1d28e8a824b00cc024819b024a3a3c06f8136824b037409241379d5e3aa40ad8146824b0124019815701aa051c08bc3a51e1d03561d28f0a812b021c024855b0ab2155c11281072de1008e0138d8b012a04940118dc3078a374a011c19b022e008c0ae80fb026e1a84b1c81c9037e1c9478f8e950822045481680d51dbd072611b82311d7d06fe20485570aaa170442f87f5078a06de74a80dd1cbd04de7b1882f1ee1045e011815d01f63d747938411046e40b4777819b1d5204547c280d581ba1a8408b4023833600cc0118f691e42394475084092052011c06e80e8804700cc09b8e9f1c663aa474a8023076a011c3478147116603540878de31cc611f4af082892ce20a5cbd841b581ba02140ea87f10fe64a4495793410156119c21a98088343367c1da847d2bc2157c26f845708a23b1c14996711cdd058678f8e4f008e051a09bc0dd022a075409b87f10fea043c42f8e570d1e390a0a3c40901d104de08a81d50fea217c0ca8e6f0d1e39ea092c0951b16375c7b08f811e5a3db40ad8137033604940ae8e5b1d5e07543f8810f032a3a02087c0470066156c2ac810e824b3e04757812502b6104407d855b0aae40b40218ef30482065474081d50f821fc421a88050b2e083c13d86fb2bda0b1a08bc55b0aae07543f8880509c60b1a04acd8b012a375c7c08f2d0066056c0928117026f03740cd8eae824b08bc1148ed52aae3bca08bc04b03d6017426f810d1cb502566c585590aae0ff404a81251b86374c34788b310b60f8c08b84df021a36b2092c11507fa012c01980dd024a03a409b822b04623b7caab8ebe826f012c1fe80e903d6017426f810d1c85049606e8033022a0ff402580fb0ab6155c2aa8f27046e1ed47c2880311361a84b1c85c11d9e0c4c0fd411582ae05647934095812a036401981150142056c0cd8e94822b02841fe804b03363a54074c2372ac61a3a04ac09501b3066c6da409581aa0254050c19b1d5102561fe85590aae066c74a8de30d1e22cc42d83e3022e137c71981cb2cdd018e1fe804b0ab2155c6e78f1f1eba00cc11b815b0d1e22cc45d885b00d60f8c08b80dd09be393c41a8e9e804f009c710405d808e13940f540279b5600cc208802707a602547118e2500ba02840318e1900de1c74707861d1c1203740238f4909be3a34bf185051c55018e02e92ef1c4a0f1c0198d9b01be11e47a494852466137c7048047029e018cbf18e2a80c7366c2c880632d8d028671283c71b36386c0508e19078a38ac2c896c7093a4ee49f280638aea018a050ce1b056a0f14715405d8142386c11b82331c56386407d805c8143036471582310456028206cc0d91c321a7c78940d9845a089c050ce132aae385a04ac02707a636ac019804b0a96383c06e80a1012a386c0ab80d91c560ff411b806b11761a3c71240d987a6028404a8e1b02ae0374025803301b238941fd805d074a49ec70c87210a09036607d83a51c31025642d8411012a38ac06c84ad0a4a1ce471640d9849637547048e2507f6045a050c4350f7e3854af48e0b2c52376a04ac3fd10b6025470c826b2a96384a04ac71d1c4a045c704405d846608bc70c8e130d3e58e2013cdab004e386402e8e0f01ba38b4712815903aa02542838e1a812b1fd49638855056a38aa013c0330822366c06f80271c56018c04a80d91c460ed4050857b094611cc0f393991c360e9402e8e0e81b308d402583fd01b212cc23380e910b61e8c71681470a9e010c121815281b30ff402585570aaa19cc2df88bb113a01ac443814702f2090c70d88551c49025601380631c5608d406f803301de12946ed80850142388c04a87cd2aae56ac70b40a1876a04549dc409581f2383ca4e81591c49018e1358e1280bb153c716402784d636bc70940178006005c01380f508b2065c0cf8e0b1b36104402e860928be1e146ed890f033a119c70780d728aa4a443f88e5f1c4901760cf8d9b08b203d4049924b00ba386404a95512c5501760cf8e25033e02846ed806300b9028622c948e812b03d422c80930822492ca49940f2aa2425c48786710591024e30c961880c7067c22c80f51b5e38aca619399078a386a02ec0d9008a03d422c8d9b0822384c01b822d2b6a524ca078029033a425c2c88e0f1c46056498a4027833e3882012c3a51e3d005e001805d004a3d7401a855b0ab2155c0aa81971cee040c09187d30faa20143f980271eb6024c7758049002e020c0468df5033a37fc74f827b1cbe018c1074093804e3d6c20681550206048c3ec889d1b46137c01a80f50ab615649178f6108121a3c78f823d1baa3ccc91a8e4f02ce) (ReplayFast.packedGroup 6 0x164013917100ce066484d9041234e46a40ad911700e1009602c81b9004e45c403380230332426c8208103234e00948a194a50fba222c0af854b234a036c42a900f2356104c51d4025a08201540328fd701ce403c8d28d1b09025dc2011d1a700b2008c7e4819900ce426c8208103004e45c40ad80252346012c1fd87b9046608bc02e914321fe467c2799320804b019c84d810300b203c4013917102b6057caef802500ae1ee411182371e5e46aa011c02722e2469c0ad8067213601640af81b90056468c27a80252be220d401680ff208252148d280230882467c02d805d0f7100ae0139171234e056c1fd80330096018c98987d900ce426c02c81b9290e4104b3784df0055018e033909b010e009c8b8805902be08cc11b805d228646ac0318081234900ae8d383fb009600cc6bb9170804f01640af81b91e9e13dc365802b223601ac013919c80d706e4a9c81c10a62292a015c4f70d961b0c08c823d272257e4370802b24a1009e013900f00ce426c04680590372025402b8f4f09ee1b2c0af8119050e01ac05c87cd272e1b848d390412356055420491ec812b036c038c54b234901ae02c81b91e9e057c11591ab0e6e53c2033cdf900b1009e02c81b9004e50fa031c3b3233d009e02c8df903723d3c27b815f0a5e51c40d485f90df60c9caa5802680b3433403380591ada426caf7919d00e2468c03191a702b207543f8929100d6403c0468e591f0656bc13d91432236091ca9e978e80d7121c0e594712d5d016603891a300ce4334031917102ae469c0128095090e072cac9914d28e259bc8cf91a51f9201ac02c826e812b01c48d191a7004a4334033806300ae01acaf38eaa80e3019c08691a707f64334025806700c641040358d6d077a426a035d04100d6469a02ed171045e0172035d0cd006a45c41d2914302b21fbc8b88229045e446c87f81e524923aaa02ec05d21fd019e866806309be469c27a86872345018e07280dd01ae46947e49565201d0096202802500c352148d2405da2e208a411b911b2fa646aa02dc04b00ae564c8d1402780fe01bc0cc8268804b0fec20091a3076a467a011c497290d005e20a84a10085002600b8003004e0024011802500b60574040805d203e3bea02ec05b00ba370c1358a351d7d01760ae901e80b710542ad855900ba011c02d806100c6065415284891cc603bc6da8087020e378c01987a10f9a587c0358e8a80c701846e18e9501f2058c038824504d63afa030c0611df63a540b1808080c3059424480811d1d016e02e841500c6016c6df80611b85016e20a805b136e0a9202dc0dd0296105477d869f1e4e06d46f781a11e42139402d406380c600dc1358047082a156c2ac8dc3032a05941528db101de041c6d3808d0f3e1f2cb0f95c11b79018e20a80631b32370c6dc82a50aee574c0f4802f099e541c39996ca80c7052c0ca80c9146a399a02ece431b5a05940408e3f04d628d471b40258046009402e8063033638ca031c15d0102018c0cd8e8e80c7036451a826b03363a1a02ec05d1b5a057404083a51b7d01760ab855b0aae155406e805d00c602540ae8081074a3b6c11481951cda07543e087f10fe61fd421a88050ffe4b1c6d782111d7607ec086830909be019a04ac2b5037d018e02e97d300c6025404c8e3f01f61a7c8a2839b1c950266be9826b1c6d025606e803302ae057404094a301de02540ca826b1bda011472f95dd0fe20fec9488f071f4a0ed42339622812b057404097d30141018e11780991c6e0574040405d9cae057404080d4804b008c0128063012a01740a680c9032a39aa02ec05d0045032606e811680bb5f4c04a8063056a035404c805d074a367406440a1874a3aea04cc22f04663aea02ec0dd0066053402e83a51e0d0256012806303363a2c03582b51d1d01aebe9826b1d0d018e01284151b7a08fc0318db501f2058c0214063804a36f41d28dbf01f61a7c8a2839b1b950096031810f004a20241d2806b032a066c731406b8066011c2ad8559010e041c3d24063856a0be46df806b00c600cc20a80f90086091475d818d012a39b2035c16300c73a3c06e9351032a39b2011cdcf00460ad4782402584520092011c02300d500962ad85571161008e0128415032a05941528489049639dc04080ef1d3e3c146fa802311aa393a011c045010e00cc2ad8559020e1e7c3e582b31de100260018017004e008c0048f051eba018c035c19b1d3d018e7b08409046a373c2ab855502b2018c78f816500d61704390832704860262035cf61046a037c01988bb00d609ac0248ec92aae3baa031c1590812373c06f8033060a03a40318161009201147ad815d1dd637d420680ef008608e404cc26b1d91002600180170046009c0048dbf013202846e1810f83360e946da40a19b7e066c6eb82351b6a056407195d9026d026600b8dd28013000c00b8023004e028408780091e4e0574785892d04d63b3a004c15d0336002404c8f0f1d5e037c0ac81d5021a1fd426f92c704d6019c76a872124e9026620480991d1e037418a40998812155c2aa8235021a137caec85c12c62019a004c4110336057477d8f2d1d2a102411a81150012010c0778def0aba1fdc0db40099d2a037c11a8115081200cc20885570aaa01dc09285bf0ce606dc3f987f5255e049ca4e800901323c8405584350abd)))) (q (q (ReplayFast.packedGroup 6 0x38488a41eba106414485d90dd239242fa0f3c02928ca079c34091331d7a451c03f84052b3a07a450f91c9217507a60dd8fb883cf068c09680430c92134a0f2c78f063d07863a983b5076e4344b9885730c4907261639057073e4994b5941c58f220b1c82b9087214e40bc72e8ffc83831e3caeb41bfa17a41a481b92fb200d06e638a859c836f08ec2b041b58e725c220d4c3bf0f7506861ab80032fa1005e00b92f282cf2bac0b0853318f5058e1ba865d2e9105860b08c932c96325c5758539193214dc6378161192648f40098903178232520b0caeb02c214e464c416182c2058c629843b065a31820b0c16318a62f9464b81612bed058e5f28163192e48340b0c16111e1058e32789cd139e0ffc64a862f02c20c4c37f86e906ba0af442388c911c21cac394867d075e10142de8e693025058632791eb15d60584643853b0ee61c2463d4161a3d6193c575980d06de314c1ba8b8104b60da4976816118de107cbfd86b90d5e1bf437f87070a323254648816b0baa59d436586df2d0a325caa085a30e824eac26b4161a3d65e1463d854115d5024e3ab92bf01de4bdc049415f81f6548a022c9ad0e2a1d1200cc04505660ae400c88e882bb2bbc2d98aea82b7539c9cf414faaf605369b5936d10d105262a6854b0e8639543558fdb16a9051e3049450826f01dcb4c412582e6069a08ac3b909a903fe5eb8bbf17462edc9b48bd8803f1d4c00f4019a5221252009c7990032004c2a84019803203fc3cc84b1095e1a7c1e486c91c4d004e07f8019048e1e6403781672756004a07cc44527a5006600c80f900321e642a586aa803303fc39085cd000a1bd4b52879903ae11542a884b1095e128caea811500220594152804d070e3ccca0398530d8a0f5401480190cce4c0c15481cf2bb50066086905d0446059449680cd024a067c7ca8019026e05340a39159202e41d47e78149224505367ea915f203641ec894814985023f920a3c15924f904de87390df0152416200ccf95003204dc0a38f9f01523ec20a3cf95026e051c82780a92161051e7ca826b209a02a485041379f5a427c13590ac8033417400c813b1f9a4414135915480330ff400c95dc824b088cada8f95034e045c0bf8e38822f5184a48838b2336431c8ca919902b24cea08ac6f50c7a4d54acc804d295503fe3cc87450e8652ac2f180ff025a05e207fc7990e86178407f8550821f155437782d30a0103fe19285e31b9103e62f085e30649039e18b901281bf039c06f8fd281ef476c8e991cd20fe475c1f28fd881e3014c1a540eb8c6a485a074c709096e4f2c47887610be217dc9d240d9a956135c26a8c4903f903561ee87471b6503263c8930a818f1e4491340a18492267c162409986ce518401140958b3e596c2cc4093819e19948f440858e165d9a040c2bd176101c615b8814802701e4009406b86e6505a034c3291d09019e36c82c2805b01fc01640658c22024a031c3732ded01863a9885680bb0fec265405b8eae087a02cc85905c1015e3a794ee80ab1d34937405180a20b8a025c7572999011e17b958e80772b645818efd168900e68be91b50e4a46e2016c3d1007e58d2013d1912b5a475a012cb091696184c56f4023805a008c01290cc804700b406991a7004641c401c84e5234600ec80781c52bbe009a01dc0950059009e01381a8805b00b401cc02320e2009caca9040805b469c0119071004e41040808149008e137c27291a302461f6401c95a92b2200b48d24039804641c401390410202052409187dd11161f6443c91a709ca468c26f8f4f00d2142c3908039219a012c8b8976f046608a420791432236120c10d8279051e00ea025c0690446059c02591ab046a16f48a180f723e6152c8cf91a52c0e46a2025c167004641c4013904102020524244840f234a2a7c063900f1f9213b48d44039804641c401395bf208100ae1fc8860804f00ac8d2854b004d00ae01c8055213600ac069802701ee0034075900f01e23f2401991a7080a012c233807908d6468c1f5802f00ee015c7e3961f04f6086488d4057804e00ac0788fc90072015484d80d301ee0034075900f0066469c202804b08ce11ac8d193b9233e3e6c9d187ca8097008c838810728aa1f343f1962f2b4208d411391a3235648bc88d402ba34e10140119071029e015484d802702c6011c8d4802b1f9200cc22280e12b8a1f0c3e392c70f6e21f4111849b0086140c28584e50b7a468c20791aa8073008c83891a7029e137c013802b1f92152c8d284050a06220c9578039009501560c680268097063484d4039810e152c8d295c9235100ae0cc8027804e3f248d490cd004a008c838814b234e1544245802b2c52426c76387c109be139422391a3005b3d248cf402b804641c4866814b1e9a000c8078fe5010a07543f887f325224abc05d95e90832197c224824f0c0e499c8c0846c804f15448668025004641c40158ec7004d00ae8d380f5004641c426f84e523463d24206919f0072100401390cd004a008c838814b008e397caee93510fea088c963804d0a160c448b840278326426a012c0e5234a037406b80251f92136480740259e9e038c06e80d722863f24807948f2b06114c22d82928047016401180251f92038403840258046009c01291a2804f01640af81b92bbe57c4807802d01b60182012c025233e) (ReplayFast.packedGroup 6 0x7260c1879700e631540db834f06e60c3c4f989f117f24cc470285b91046209c42588eb0db60ea44cc81c5857604ea0dbc1830f2e01cc62a8ce30c861bdc0be834f17f20b64482981e80e7002c0e2830f1f6a598c1b98eb9069e05f40db830f06e63ed475c966304ce0d3c0be8ad502e601ca0e2c1c506d207240f081671d9a528412d81e483c33a440e4c1c90c9e060c5ed835d1d9a059c0be8d0103c1072612681c883cb5a1456441c9839207864839786839307141ba83690c5e0af432781830f2e22f433d96b90b4616cc0b392851d222c0408295570cda3ebca6541c5857a060c27894dd1216059c426817d069e0e9c1898e9117b5060e005811106de094c0e2864f057a13c4a6e890702ce060c0be41c58f2e002c088836f284a240c9048d3d17cd070e0fd8270838305c4057c0c3015d06fe1899452836f2fd419696d0830f3b342d984eb1595060e317834f084d057609681b282b747943bb411d869e05f41ae8c25026216cc6134101a95a0fc425786aa803f4fec992863f003d03f6005879a81f303e45a08af5017e1b9407e811129a62c2207ec6730a522c9c43a96e481f3193cae380bf0dca03e439e974881f302fc32786e501f25a44ba440f98c9e1b9431581b1069e551a076c36127a102fe05f8b5d0262598c57840d182620344076836506ba008a076c0d1017e2d74ae78b0526d6597c5a340d196b61bb405f8b5d06be610c47891eb2cee2bc205fc52b167a1d342988b31096e02fc5ad97ed02622d1c1ae85550dde07e43638af0817f02fc0688551091614d459180f32dc9034629a8b230a622cc42958b3d0ce603cc9b38b15026202fc0ee835f2932008c47c819b033a26ac26a829b27720f345a393b330162d3a067c339107e553a065d80b114226a2062c373061e544a05cc65b066501765ac886315b1002e3c7878b0f22002c05c805d16aa14e457789d916ae1c1418782d70dca0d54a7b979109c220ac42488e306060bf418c83a707524cd411380e30a62291cbf140bf81721e2c3c780bf0a722d6a02ec0b900161e443c5878f00ba513c0628ca706d64cac15e9223108e59fc1d340c58f161e3c3c880b900ba02fe05f80f3097502fe29c8af080bb02fc29c805d06aa1b94c2188f9117a18ac12982bd252e07cc29a8ae524265bcc571920f02b902fe29c96cd15e502e629c878f00162c143c58791001602fc58386e528c2610c47b88a315c24cd475a85a315fe49c405c40bf8a722c0a05ccb0715962bdca6c82850209020e1df815a80bb0dac5e54035883e0f74449954e804318ac0104019860a0d3c1d0839e801714e4005400f95ce0c3c598400b8382153402e81e50f021e443c785490a7214d4298877f001609ec12d9281055e08ec00794292d6e293cbcd8019033e3e4ca3282dd04be3a7416793b900f207ac9d981d507961fc40189291010602e48058f97200e06ec7f44019916e068a007c05d001609ec29885350a92079400790c11fde42f485f84050032070c82880350196409a01ac19301f23eaa00cc1e50a6214e496d812d02d1003e298853903ca003c00c92db02d10066096800f801609ec298805d03ca1e040e19465001e064c0ca8fbf10263acc801400f83ca1e0402e85310efe002c12d82af250214ac3be85350a921e443c5878f001e4bbc9c3400f8386519411d819702f605dc0df82cf2aae494c0ea87f3255e3e443f8929100f23e7412d827b017e0fac01895011c6a462caee902b248e56fc00780b91fc1002e29885390a9201740f287810f22031400c9253019e070c01a800b293602a40ca90232b7e415c8304035858e03f40cb80a88017070ca3292530086088c06882c72266451c8118405006a491c00595dc81a351949298193032a55547f1869301523efc86c840500663f7caee40cfa85602a4067819502d1033e298853925b5006629c80c50a624b6c0f280c50f221e0402e85491fde42f400c8193204e42fc20285310a6a4144065c1012af213940c190ba803342fc85c85390a623eac065966f28ca006416390a681973eac85f8153204e006484490a720a250ac0e140c58a6214e42a481e50f021e44062805d03ca1e043c881c9033e0712062c1a3058e415cb3791331d7a1a04853946503d101760f2878100ba152429c85350a620314467938501a2033c92f9465005201e4ace91331d7a1a040f481ea813705cc577405d83ca14c402e85352c4e01d40e1807700f21524062826d1f32096c3c0866f013614e40c3852b0efa1e443c5878f226602a405f959d02ee065406580310682540425a85ed01da430c81190312b7e38ba076cb5515de2d3456c8b2116762cbc9ff82d30aae1ba43a6841f2a761ef2065c78103ca1e443c5878f02ee00c4a8085ed0df6032c5aa8b4d15b22d5cb068b448197430c92e9030817f00bc10e8195017e078426a40bf878e1182054c39f2d660e5c1ce912c80bb14c4337825b03ca1e043c8878b2852097c36586df05ba152429c85350a56031402e807900ee03b405f82a70062014c26981e10ed50176a14979b28ca1b7c36986cb06521214065965d0052020c0f381b72cf658e47bf807f044604740f5805d210a42447d390932096425401b80e10151017682e805d03fa45e48ba81bb1f810176835906d1f4241a402e827e83fb3e1c3f687eb0fc61fcc17d81d51f6e)) (q (ReplayFast.packedGroup 6 0x35c2a8404582ca0114776411d8006066c97340d78006592c08e83f701ae000c9c780570de2004409092e7069e592c06281351afe0ffc2b1818719ea356c37e86c5096e06a209ac0d700ae592c09a83ff0ac6338c6a4836f309234cc29b8b44826b035c001938f00ae1bc4008812125ce0d3cb2580c50e9a15543778135030e1c5c36283bf24060ffc44f8ccf18aa12dca9f418783f21bbc3a29345060a168c52982f2826b035c001836f0ad1035e00180d70556189c973834f271e015c37880112c960ffc0cd8551026a2fe4bdb8c4506de094c2aa946b15b214dc60a4135857a003408ec2b51e261d0a06bd38f023a035c606411d823a000c9c780570de20044b2592e707fe066c2b18c030a3a32ec15e81f9089e29ea08ed38f00ae592c68c8c051a26598c0b340d7a71e5a941ff8c03180e2fbc30585a309d5031600192e900ae031409a811d2c96035c5a08b372c5a076437f8187267e309a099c6670d51047e00183650265047608e80571b52066c9c786f10006004208ec11d0006154208ec135018a2d0402b80c5026a047459b964b091658b408f80d703b2534447a8c2681af035c66d411f80064e3c08e964b026a015c08f8d0b03c6336208fc64f091615c415e9755001a2324b4791eb23be1754c0b411dac96122c09a805700065cfc1ff8627023a35a461685891ae504761b2813306d2008c08e811f03d60d7461341eb8c9e59b433c41e9a2fe111c7e241e59f8a4644223917e82fb01fc03b84b2826b000c97386f9026a10b2062c52d018a05f466f80571ad2000c0ed8c2d03f2113cb258d71057a29ea062c0c502fb000c1b2817313290316296817d0c9e015cb2580c503ca309c47a8d6482fb05f41b780572c96079437f928b120648242968d3d184a309c2d984ea83cb015c296836f03b24e3c00185331806078e1b7843b1aca15a461341d982622d54b2f8d6682fb015c001852d17e6335c062863f2d4a544466d86c30dfe0c4cbb294e929c604142d18b010cce1a942cc8295281254b206bcbf319ae3b3466c40c58a5a2fcc66c966318a1015e001936a80670b1c10040038f2a002c3cb8033000644dc06b80570626002c062811100662fb202bc0d700160314088803300ae1ba45f6405781ae002c062803300ae04445f682bd1dfa059a02bc0d700160314088803317da031406b82d502fa0d3c37c800b022200cc31782bd04a607640f992850b46078c6c0812109ae616c25a80570e0632120f1c2bd0c5e20944118827102222f442588eb0cfe0ebc394872d304a10143819214818b078c00180d70066002c15e8bff06261ba47668ce702fa0314090812d033e0a6c0f481e503e64a142d1867f119a208c45196e91b0107a629b957e818b00cc005800301ae2ffc7668ce70c86078c2968cdf0e9a1ba418982bd0c5e1be4a5584d730b6135425a8cd50e06079c58081e90b46031484b41e98c5e2ffc374951f0bf63ca462d41e78b52175a0f1c0030066002c0f18b0883cb0d741798825102222f476585ff2ea9078e06b8033001607860888af480af547c2fd8056836f484cb8c88ca81bb1ae497685188007035c019879700160d9426e86272a523a441338003188a0c4c1ae80dd17a60b1c896954b0a790376b778b58800755c400196ef15be3b345a54003858e000c5ba8c2d186e194c127874d083a15542d9967280070af41ae8ecd000645047818d6917921074329824f1dc20c8422289ae81af00cc3cb800b0f2a2d5406b83651d2254a40988d831a460d7437781f901ba04c4654831f2d460b4c452844722d903761ae82bd04e2203c41194631951035e3cb879516aa00cc0058cf91fda04c4b51974080e70af43278907121622f4426975518760eac1d3840701ca08dcb8340338f2e1e540398b55006606dc1b280d6806706dc3cb879500e62d5406e8032839319f40ab8603074503761b78765069e193c12991df08760d4c680946f101a232450a883b04b900ce1b781b70eca0d3c3cb879500e62d5432781c904a6177c27591df08761de41a9946f0066203450a8d1507560e9c9a985b50b6e055c06e831a839301cc3ca8797204106de3ca879700e62d5405f81b702fa04c4b318167152a315a0dbcb55057a05f4b778173058e532409882032cc643c40b3401d8e1200720c1c1f924065bb4138411f8262322c5aa40d7a6fa04c2062d5572b6d01ce0c1836500e5026ebd8951b042e0f9a039c79702fa060c0398795063e078404d80d7018a17940db831306ba5d948b3916f023e0e040e48b4505a60d7418986ff0e961ab445284b5077e274a0dbcbe7186230e4187944881af1b9c3748c3081370da41b9809b243503163cb80730f2a0c7c0c1800b036e0314189835d22ce0e441ed817303c5031637f8be716de26948a489a3061e5d6c32e9201120e241448580c50412495c451884d0eea4cd41d680d7081259f20dbc6f9036d07862aa800306ba30c20dbc79700e6060c0e496330f2a06da0e4caef01365c3a0dbc76f0c2218240be81b703923a7426981f12bfe05ec02741c98b2e14fc10a859e836f1b4c36283450b2e0e04a128905105a228c99a85a30b36081c9218ad8830701cc0c186ff0e961e5c3ca8c55061e0dcc0db85550aca1b9ca248b0103920c7c5fc93f10d5a0d74bb281f9114a12d408290f7077e19b4c0286c309a5) (q (ReplayFast.packedGroup 6 0x31d211fc003195508e60018b06846f000c5a842338006329a117c00317a908ae0018d968453000c69c422780062d5a112c0031759088e0018bd8843f000c6b0421d800633ea10dc0031b1d08660018d588423000c651420f800634fa102c00317a108060018d4283ff000c69241fd800636520fdc00319e507c60018d3083df000c6ba41ed800635ba0f5c0031b0d07a6001836683cf000c5f541e38006312a0ecc00315b9070e0018c208373000c61541b7800630f20d6c003162d06a60018d0c831b000c63341878006302a0a7c003197104de0018a188237000c5a44117800634d2051c00301460d9c398873500b723b402d82db072501b6036825f07be0d34217843102270b7401840a38016000c08d87990eaa1cd439c93c50146206cac2860f0c46185cc4d857f21a1028e39a93c50a521d5439888ed0e725624089852d1da6149c9dc8165036206340c982df000614b42948721014607b40f7831d136e0d0c9c481b920ba088c9b881371f2a001408b411b83621d543988735029e046cadd873111d9053e14f854d0349005627280148117101c204808a819312a433180c7049203220a6c003029e2c540a68b3d017e2d545ad972b014e53ac375937f168d053e0c38b23029a2cf420c852b029d061e0a6817d8a522cf20a6c003029a2c8c5ad8361017e2d540be94412686148c5a3903b162905f60a68b2311e247ac96a853516b9053620f814d029f000c1b88b5b0c722d74ae391fd0109053600180bf16aa14c4598814d049e2d6c31c82b306c21d2457887110a6a2c8c32f841f00aa4ae42918b4f162a34745a3861b0261015625b865f00aa1ac435e8600829b0dc4578402b8006117200ac02b002a4d6a0a4cc63002631920a3cc291bd104fe00188ff1eed02660018098826b32cc2548ccc8247000c5af411fb036607c5bd411d858e015a08ccc6901af155406b411599ea4cac65240f79852059a070c605065d037e081933d0245035e38880a98dde1ab200cc39f015200641cd83a5227903163a7865104a606da05dd4092381023e1b490eb30320e6c98c91908103000c03f80811b1a0dd413d862f0c9e023cb9788c923d6205c7e1964311a2327463a8709040e4b24641408f80fe02041ba82bd0c5e023c999870b0175023e13d867300fe02041638d8d06ea0af4327808f120e3f0cb2180bb95e631d438485411905023e2da824f0c9e1d2c92b968b2c02036c04780bb0f9a1f44427887d2e2210d420d8439086e0f848ab8597229d02061ba862f010227e4b97408186ea1d2c0408907301902061279257304611a4b00407f81ae0af4317864f02ce598cb3b870b06e6241c48289032666204445e882d11e65d542038493018a0d84b2080810d9e245c65f86b504a21114186830b060601fa06bc167018a02ae31782bd0e160dcc999864f2cee241c45e9755080e242c4268905105a2044b3183612c82020448b8cbf07561ad412a8251061a0c2c07283030f664abc3ff80ab038503160b396630113000c61a4081857a18bc327874b180232fcb3b870b06e60c3448389052786204445e882d0d621ad448b96832eaa0c0c0708913011243b4a57407f8f6640f41384045860e2fea01dce1110d900961ae82bd075d007e38081e68023078458440038022007c07a964b00060094973936d0a6a067c2014011804a0044001831f2c960114bf6803b001a007c29c8bc71f8a4db429a817d040a370201dd64b007501769e3918c803f592c00f803b8562011401280112fda0b1c29c8bc7007600941c1811e803f000c9b6801f00064b9c0ce8550803f000c012801f00ba01140088b55063e01e4b05957480f346448c384451f89017602280250a722c4a022c6f900060094339853526ca1684022819b0aa256041fb404580060094bf68011008a168402e8dbb0ce6135c26a814d029e131c03c807d00fe0fd42098411027e0814167855125ae003482381ff033a037c3d3405d800616849b280250a6a00443398783063e1b44c4385512b0248c202bd0570019011629880248023000cb5280250e264e3c37897ed00221d14a038045203d0096040802501ae0314286805700061d44973964b0df24db42a893b50b2e04740a7985b295605340c881db033a300c53a807f07ea104c23182052b8607fc0a4846701ee01742228b55230e474439291d48103009406b805700064b9cb2586f926da1544c43811d03ba076c0ce8119098a13540a6814f2a0e01fc1fa82052b8607fc0a48b5900bb411c96b931f0f4d009637c800326ca015c012811509ad009600187670c2218242d0951126ca035c062850d025a066c0ca8135004a120423195810359009600185a106ca1d9c30886092a224d9424580d700ae020415882c72b021414b47853708f208ecb1d82af06d2017431380bf24ba07ac012405d96aa017451340818006015c06b93652a221d9c30486110b420d94096819b032a04d40cf80c50a1a061c231853303520da40e683f716aa051c040851c828f31146bf957319e902065aa86ff284a0034482882d1146051c8a48081062647c49e391911e9207a20a3c6ff028e081cb6a9243195e31520d4c0030ece54449b285a1025a066c06b86090c2204d491841878a6e0e349184135aaf655f498d84b31e6614dc24082a92bca003206bc05700061bc49c78011023a) (ReplayFast.packedGroup 6 0x2d0456f86ed2c262bd205ec62b29ae255c9bf80bd169508d611a867310ea031c32882cda5422b7a147cacd256e2b4a11ac235018e48f4483890311e622f4328894529322b3211ac0c70ca22c3424692a115a1031e1478ae5018e2be411a8b2706b22b3a11acae5018e2be41478531163614ac58e82352c25031e5678ae5018e2c8414794d929322adc47880f523d659dc59342358dda2b3a063c28f046a2c2c166800b002a198c063981506d20ac419581d3163e0d8491083aa859b2c9c1d0801316460b3448188f3305a0a3a166c361051d08d60098b2307322c6c2988527164e2c7414786e530ae23f442688f7114624dc49a836115ca0dcc99a94050db60b3411a832287330e642958b2700262c8c14786370dca0d843ae88f123d60e86c0f8ae487330a3c0098b230dca4d9c58e4385ad222ba4aa68b3a86fb04841cf437787a632cc67780b108450d7e47e890b240d0a4674686f5275e130439c8413054a15442558290866b002c33195450b460d8490883bf02690cae1e98134859b0d84a2d42c986e62b2213cc12b006109b625580b1066906460cc8fca82a3483447c88f711e22044411922302a253ea07dc279028a357c07d8cd106fa349c29b8b30828b14e459840fb966203ec6af82790a6e559c6938085190103ee00a8385166103d61c1801481cf16c426a40618b8a0d7a02bc0bf16a9011eac493c50822013200ac01500160cac023809880572b9c3608afa802b14e402b9311008e1b0c005852b10fe14c429a875301ea00540a283f300c246c48db90d720e6052c0c8925f2456448401580fb0a4612a48d980e7123d064600a800b00c2435c02b93110d861d4c2988663028a41cc0a591b70a6a21fc1f991b10a56011c07a800d018e038c0ea87f701f6448422f978b220237ec8dc40fb8056148c5718ab504162c42030c0572622011c865401580ae4c44361800b00c2152c29a943d008e21fc29883f32196404c8d891b320e600548da40f595fa2ca459c8abb163a2ba41f983dd06ee46c202bc0f500ae14ac59d40f580ae002c43f85310a6a089c5608b4d16422cbc2ab80f5115636cc57740f5883e197c788406f9676148c58940578a7206bc005805701ea077ca4d82cd296201bc124826c81eb015c0c8800b0aa203d40d180fb29360f2407d94b1059209b605f90cb007106460058399035e064413640f5801603d42a881af033a09b207ac5350a9603d499483990742067c26a43a1801650c41364399801614c429585390a6a21fc5098551091605ac1cc800b00650e6655c8abf157600d455b426d864e008a02bc5390016015a0d7c14d0016223429c811c829b1e0c0234143846e0a14140827103b2099c37482d30e9a12dcb5a411d80160472080c14d15e1011e29a800b0e261c6c369804704f65ccca14853925b60e94080819703220654aeb8c73201a43144098fc4820306bc1369230808f1c4c08080472afa5aea023c719020248ac36985350a720e6400587130e365afc0a195d7008e45f48069119050e2ac2080c5390e36002c1d2853507421c643899443246250fc00681010566051a080c00d278e040482b43a58e260c7a0a6c14d15850e661cc938506990e8629c83a10e261c6c007c29f15ce2ae4598800f2ab90e86389871b0da65ccca148173032a0c7c60f92db001640fcaca906e84e74f3c1b082b3266d053e626814f0a6e2bda0a7ccad0742053c5f786ed04e632ec32d870b074718e4aa343a186c2053a1afc6610c7a1bec90e909729e65b04bd542738a722bda051c74101461cea012cc2d074623c4911802519be4cac647415184a618e41af82731df100960f7835f074623dc4118c8f05a60c1c6db8d6907420e940f7835f1ae249dc47e884d057a1bb45338a69191e53641839463073e2efca7e802503ee04840a88369168205ccb3a825f076635ac3269869261a16acc0943b38dbe171c33694c701b10e960f7835f1ae249dc47b88a3057a1bb41848d7301fa0c4c3b48571001a35ac336931b1e62323c1d29335073e3b0432285a3024212d406c43a183de18f41d08d732f6a23dc1d2cd7303de0d7c6748c8e874748340f743a1991e07bc1af86ed05a60c1ca318db703e617721cfc2d32e010e6e5bc837518d10e1e0d8838686230c4456d439984b64f5207fc529090a589cac24003800603fa1cbc0030bd50e360018398870f000c4c44367800622ba1b2c0030fc90d5e001952486ab000cbe1435380063dda1a5c0032d4101a60018068868b000ca86434380065a721a0c0031eb10ce600193788667000ca30432f800633920b7c00302dd0cb60019298864f000c756431b8006608218bc0031a2d0c56001967e8623000c9b0430d80064d3a185c00326990c2600192a285f7000c47f42f98006253a17bc00312990bd60018a3685d3000c4d842e7800626ca07ec00301f90b960018aaa85c7000c4bc42e18006361216fc00315510b3e001897a858f000c50d42c580063272161c00318b10ad60018c8c8557000c64142a980062ef2153c00316e50a7e0018b328533000c5da429780063322149c0031a510a3e0018b248513000c60c428580062b12140c00315e509fe0018d2084f3000c6ae427180062d6a137c00319ed09ae0018cd284d3000c5fe426780062cfa12ec00319b909460018c428487000c5c442418006))))) (q (q (q (ReplayFast.packedGroup 6 0x110cb32405980ee01640d682670c8212a4293982f0a520a7c1df80c7014a4dfc08d40a58042048c91e890713564a943739835046e1984aa285a32dcd016603b80a9161e016405e852f1682029403b40c98492104c19240bd817a151c25496e1082615449a396e104920c9205ed1e30a8d016658784a92616168c1b08059077e48441e98b3681531b9405480bd0c8214ac25484252e4e029c1b08023032e0f64a758ac6817b02a42958b18815314a4052cf15018d01de1388b3d014a2c5429584a9084a149c2948b5d00ee585c48188f326864bcc5a340a5967a14ac03b8b5d04e218dc29480c70cb609c42938131283e57f203bc36104e1016607385508043005402c8021035e0e2202cc00b01ea026201dc17f00d900860098020805f0284aa2402180b2002c0108239302a15440d6803b005d0166138800b050214ac298829f03b21c0c13384b70e9a198c0ef81dd0a96126408d80418aaa02a2017c52b04ce053429a80c7083e00541c182850cbe0a04298829f091612a406a82372e624fe4b2385c502f200bcab08cee807714ac1338021047214d4063841f002a0e0c142865f04e20a0418783690a620f5c02c804103b2122c01d846c80b3050c14f40418a56099c0058021047214d4063841f002a0e0c142865f050214c414f82710e0612dc3a683692a32046c0ec85550c661b9c1698d2b021e5454436979c804314d419480c700b206b4138852b001600840204059802a14c400586630ea6075c32084a90192489caa285350f06028409a8133052a0eec732404185020dac08d957303b100861388531053e1c0c00a83690472099c14086fb061e0c9c31d82532656008441d86571022486411b402185ae1d3c9958419107620e441e886f105a1eb417e92df040e30cc11b96e307ba110c23640098a62010437186f50df6015c293802100120c5c1b0875d11f223c445e91eb00b22c647868b4a80b3549c02b40418a62149c0208021844e0d84010404188ce4f9409085270a6200240208361051e1bb4a4c88f711e2208c8f5839f070a4adc57140418a6221d41168b18801306b4004848d0179002629780c70a6206b424680088043089c59d806f0ebe2d62004c0090a5e031a004c4670012008402083370982389c0b286f5275e1c5c26f854900b2102c92684f500ee183430a861f014a5aa448a97451e6501de2608e2702ca1bd438b89c1063a01dc123823d08ca1824acc891529525e940cf82bd00a60c9c89f40a58c1a3de47be95990812485406991f280b3130471387170ace4a4a020c4c11c4e05940e986f5275e137c39c824b00820a442a881b301de3e2470383ed13ba0fec7ba40218e2e1bd43a085a326964ebc1df84670012074c29384c11c4e1524096812b00421d5c48689c1252617a416d83ed07ce10ac13680b1296e05ec05285db034e0cec89940218ca20c9c010928924222b7c147937715a90086328812303b208e416a836f25c6261c48188bd24123a9433c4009818e01643288021001204249a5854d0a9242f40ec8307050104262938267027a153439c86f50e2e1c8420f84df0a92438c75390e109ee4a4c82a83d70a1204a42368109111e21aa09ec6f5275e22b4209824b064a3adc148400980b2031c010862b001204f411a88f9120e4c1c35793cc846b18ac06386f50a4e194443788bd0cfa19e415885a32fd20c141b088df046a0f5c236841f15d108d637a97e9066e1c5c94985490a9a3a4c27b413d8c561bd42938309275e0efc38b865116322d049bb841f16961bac67088f9254a21bc45e968b0ad6537c236846f0cfa09f42d18b5307ae4f04563400980421bd42938009027a08b611686ed15bd04f6288813c801318ac37a93af077e3a3409087170ca2219443788bd089a383433e867904ca0f5c2d197e91da24a4c1b084f70012369209ec907260e1c2c57440218ca219cc02b80bd00420b3409e9526845b4ebc29383bf1682112c94d9856827b4a3c07c40218ce6015c05e862b09821944010822d0df64ddc58c9527120e21bc45e86790b522c449f28527161e107c236812d02560f5c09e9042845b2d2ca93890311e60e62010c5b306c2008205ec67300ae19440919527120e22f405e81ad26ee5b5c08d40bd8ce6015c09195270147241c45e921280b3031c05e8123053e01640d6862d091a0af400e4059817a048c14f80c703b2016491e89071356028c11b8a933016168c938811a814748f448392a5120a1bd4384874b0e2a498c08d94110b46028c13384b71a560a0202cc1d9086a0a7c384874b05f219cc02b86e92a4e241c48292a5135622f4bde8237046a046c31485b31d2e493c02c97d718fa15b420084ff0972124411691e0846b1bec938920f0c8a0f4caa997d50b46172479296792bf61b5c368923b2742540414240bd818e19443398235017a0c8c1d09785120e240c47983a500ae0cac1d9855307310ece31595f51e3a2b521d2d26306c252649a18ad4874318ac56883a10e162b9a1d0c6ed2abd0c8e05e8323165a54249068ad0864702f411a80c7247a240c47983a124e2168c5498322874302f4063923d120623cc6708399a41a2b52191d20d15ad02f605e8b35046a0c8c1958b4a859733bc165829a86574dfc2a343238e920c8c25b8adf241a23dcaad8af48647534c5a040bd96122b7c59a8235017a) (ReplayFast.packedGroup 6 0xe0412f806705a20d3c12d858f065214e401280e7021202445f680ef19310246168802501ce18e4012882925da0b441a7809b186e2a0c53f8d190dda148c955876326924dbc47c88f70d7212fc25e95951022208c18082ed040e07d4981970d0562021e043809104e9026e01286df0da61b2c1a786eb01fe3034c2088f71146115409893350b46615404d93c1310e030c54c410988aa5a8a07fc34f060e03be16888a5077e3a72073cb0d184632146a685231e01035606a80e680cf1b4c36583810cce096cae58cb10c7a4b040c292f700ce5fe415740e78b1a063431d81e70e121d2c0b996750da60b4436583810cce14b429b82b5048212dc20e923d120e24142b786d5058a32c40b040d586e605ccb3a82d12dde0d3c1c0825b01aa004c61440d9843e039c06c829881cf087c0e1858b0555036615581732dde096cb3a8381069e0b440e1830705560dcc06ac8b901a30dcc482890b105a213450183a7040e0ac498140c9b01a50945aa40218042048a054c15903aa4f7c3fb40978cce04d4913954501926052018c01b195208ac67c83570975006e0988ca905a65a8c115835706c21d5ca409439015223dc090882328c64c240f98d8301a22d740b981db0702163c018825f0036587404b81a281a303f45aa803101a102a65eb822b06ae32a4b5198068063163c1c0827b04560d845528aa306520d5c098948102e6076c47b88fd2cea097c654831f2d46208c42686cb05a2518c1cf92311c0642641d78db703ea048408193051b063964aac80c3053a00c402883b1291e5c340438fc48023002c2948b41083a148c25186370df618f405488fd109a23c497688f7114623e440883610dca145c0b5801116a652fc2e285cb056215fc0f980d509d22c2206ac63d0afe07cc3329549158e4efc06a4011801614a45a0841d0a4602a447892ed0a2e05ac25b84a30cca18dc31e88fd109a23dc45188f906c21b943a4940b05a2004406a8213158d035612d834d099a2bd2008c00b002102a61b0800b23ee56949a18b19015240ec5a540bd81aa2d741b0941f01f602f459e80d92c2e240c4799343168e4dfc58a86370eba1bb409840d981f6507c0be80bd86c202f40748523162a19041bb8b470c621bac9a1802b2a8e23e433284212d8a17fc9528811014e3b9a06ac45516ba0d842938b3d02621bb429780c7256e196c58a8377168e18c4ae39546817b12a42518b15256e031a023c02b06c2031c00795a511f223dc47892a5102247aca9388a310460d8459a8adf008e02f45a5863d0df60b6457a40bd95be1c84b5384c10dca0d84b068b530cc2571c39485a301b204841cf8af4808f2b7c39096a709520ddc5a5960d16a61984ae386410dca0d8439485a30d4e0ac40c1402b818e0d84007801300565694381936911ee23c441191eb2ff62c641bb8b4b15be381457a402b801e2d7438492b70cb62c54aa383770dd62d1a007c66300260054298800b017a003c1b480470dca0d84ad288f711fa228c426802b26d203540a7864109525c6c57040d58026002c02380bd0a62003c01593690d822b8c1bb833502c102f6009800b008e14c40a2800f160a12dc1b08af10bea1bac5a38377162a148c9f9941c801f002c0238531029a2234080800b06c20534446801506d21d2437295a511ee575c18f800f04e63cc425b8aaf1d822ac2054c6310c6e2c645a5937706550296390850d008e002c05e81230a52029431386370c622c640548b4a817b1c8437f85270a52031c32d817f036201b41a795d706d24a2c48289031216208c41688a311e621341d483a72f6a0a7c14081d905a650643748abd2ca6360427e805e815312a41e9982e814b0d84372875d11ee002c0548527014a18f437d8af505b22b7a052c0c7014a130c47b88a3104623e44d586e506c2002c59a983516a6198457a830f266a168c05e8ac704b648dc06c8121073e2b7a05ed76115e902a61b086e50eba23c48f59527018d029647891eb00162d2c91e85271655016631c8047001602a45a0404780ee016402380a5018e14a429a8b410c6e02a637283610eba23c48f5981f15d102960548059008e01dc05e80a515fa1b0457440a580ee016402380a9017a1b940528b41002a0534446836915d22aec1878272817b02f4052c65b0c6e029205ec0bd0a562cd205ec52b017a035425886370dca0d843ae88fd109a23dc451895312ae1c0c261817f0a9603fc290806d2d4e567c1b48c170a8a47bc1d4831905722dc206ac6370dca02f41b0875d11ee228c38184c302fe1484b5391ff21e502f62958010815314bc06385310a4e2d0432d8059008e18dc03b80a586c257d2023c05900ee099c2948527053e008409180c70cb648f448380470c1e18f408d85552d7a3e3411c4047814a198414f80210246031c91e890710de240c32d84190eaa1d2c21a8515008e046c2aa863306420934312842f2b720fac05486a30a364fa40c8855081530084091865b0e96155491e8903083218cc1908907254a02a42d1869f2f96098c00640a98d8a57ca023c0210246196ca8c97770b8a122c258846d07ae57ccbd686c3047657b414094f3008e0a54be440a5853e008409180c7247a241c4d5886f1206196c20c87550e9608dc2ab8a932da60f742d381890b46122c238811b2c9a43cc31e86250df60fcc33391cd050a)) (q (ReplayFast.packedGroup 6 0x2dac36e94c716c903d6004870906c229da003c0f506d20024003834f01fe258c4b08073301903feaa6966312b62574039400782e6532400480f506d206c400380eb8486598c153400786c2001c21a80eb2c821bac05540eb92c62584039978525c64b2c1f4400786c2193c0038b7f16f21b7495b80eb16f9001eb20954d0dda240c5b58b6511e6001a07ac1af06d200241118b8b01922dd2075c52f16f503a618f923081c30b6c08940d7815e014a064c6ed2e15031e1b081b8817b0d8418a403384f600ca00bc351002d029e1b096ac80fb0d849864057817a015a038c6bf01c100d632b803480db0db403840658672008202dc36102dd01563108064807f1c3c27d401786e643ea004c009007e005c29b8c70802f005c02a803f001214dc6a0401780da016c00b80ff001234cc3758361021e305447b82d3060e208c984405b80121c2c02d80ff19fe18dc2918c150dda0dcca01406f8e92241448188d911e617cc3ae406d8a6e00fa02ac539007f002406385350012031c01f852f165d00fe07f836116b20024063805b0a1a03a40379375168a4d0c03e88f08013029c004803f001603f408488f125da488c08a805b01fe1d2402a8d5b096e4d7c0368c4501ae329202ac75701fe5a4c7468ca505a204840648c44807f002402a80a700b603ac07a8539021223dc47892ed02324b7c01f41198a72016c07f87490a4601b42998d5b188a55ac652410980b603fca209343025103d656080f516b103ae05381e90045002602d865b0012029c07f92b701d61c243858c7e81d703fc31c954701d61bb408c40098a6603fc0048017168a1bac0428aee80ab048c127865f00b6107c07f811d00aa04bc1b09273112a0422097c123023a015402d865f01fe107c384863906ea5d2435892bc80ab016c29c824f01fe18e43a48d5b096e0d846528711188a015406b81298a4601b208ec27b0246016c233850d025204745ac41298ee2151a091c05b083e03fc3a485330012005c5a2982311f23382064c307287101b668f80171afd016e02d8b55025e048c07f806d1a8a0324a7b8cd8819301b407f805b16aa1b940918361025223c48f5981f035e35c2036c1330a5614b407f805b16aa1b940bf81b100da0d3c1b4810f11e247ac0648b58826714b4295958c80b704bc02d8135165d016e09a81230e2203fc1b08133027a14a402d8b59303e5ea41b9890311e64d0c5a280171626134456c405b8dea1c4c02d413d827a14ac099413d826a433c09141358a5a04ce07f8361167614e40918d7106e635c40978d4501fe309c376812911e247ac980412f8a4e2cec29385430266309c29385431ae204bc09180ff0dda018c04282b1250634ba099c527024635c45dc858b184d04be298852719b2149c6b8812301fe0d64613412382463222094c0ff26861d746b28637002e342a091c52d15dd046660380171861043ea4080fe82132c3400b8d48814f0d8407f407da3d6607c577403f8a66356a00bd0b3007e10849079271048a04b400b403fa41e49c4122803f01fe043c5aa86e526ee168c0f9811900fa10542e4829b0326067c0538199299215440848639290223e44788811135647ac13b8253199e002c0944119a41e49c412283d30bda1b149079271048a057482d410f81fe0d84087920f24e24b0c9bf926326ee168c07f8119183a309c61c8c15083e155c289865715b222ac0b996751e222dba08cc0ff0c7203fc37683cf24c64ddc93885a3023222ac4818123041a04a46ad84291a9d04a607f81291a82387c69b41298a2648f46c44123a4e20a940b280b1053504663769530821f498c9bb92710b4603fc084810f16022fe46678cc50a261bb42f7410fa6fe498c9bb92710b4603fc3a4863904a6043c60e8c27187230542ab86570a26107c922410f8c72048490781f30dda0b54178410986b6470a07fc0ff0a66089a07fc211044e03fc29c81fc81ff086408481ed01fe089c38881db02e6043c13d8537070259d4107825105a21b4c32d90d5083e0c1c1b98907120a21bc416924305fe081c09781d1016a11c41eb83dd03d60c6c2cf410f840a162c12841098a5a089a07fc0ff03fa5f840fd40ff8a72089a077c5c727925aac9dc95571981039e0a6888c81b303ec5d09383177502f605e827081ab078c1a2826881a30484a1c40678a66019a048c2e103f2078a033c52d0702005418480912dde16340b9967504be019c06c80d505c208fc0f181ef013712dc06b40918a6e024429696ef0b1a05ccb3a838104be019c16886cb069e096c07380d10dd6026c608808517c5026e375834f01364d0c63688f911ee23c40fc92a5104647acb3582ed247a168c182951d2fd231e2068c16701a23092073c34f01ce059c07780d1b03e0c1c06840ef980a4adc60940e7869e19cc073980f303d039e0738bdf256e2f72073c34f268623dc41188f9254a1baca0893090b460c4c07392b70291039e182834f18ba1cbc9c197e918d5026e1b9830700c64d0c15888f7260620b45044091adde16340b996750702097c033852d012223c404d80f5069e00949a18c3725a6346204dd6ef0b1a05ccb3a838104be019c31c852d05a214e401280e708aa0d3cad2801a81234bb4b77858d02e659d41c0825f00ce14b404880f50e92009425b935f181a046468c40918a5a5bbc2c681732cea) (q (ReplayFast.packedGroup 6 0xb2403bc02106c23c8cc0686ed124a248c03940658c9e008431583612bea02fa02cc02100562b2ca4c88f123d62b84b3b800b80162c2202bc0590041011616a86ed06c20dbc0c5402b865200ac005c00b013100ae010802b286a2b7c0109435057a011457a402b8042004c02b97b511e2488c8f58361303a004c0f080568023008431c8b4f00222c14a168b5d0a6201dc07d8535005500460328056801f004400740658016039c080400f804218e4007805680230044010920d11ee208c1b0806516863814576406581ea1bec16c8aec8023004404c800b0042483447b88a30e0233ac2d1960d11e2488c8f580651a7a2a3c570406580422c245a5806502a100460848021241a23dc451870119d6168cb068639014a0164023853502362d2c59a814326ea004458c411b8042483447891eb0caa2a3c94e8ae68213008431c852f01270294023805880cb07cc0d6404188ea013c09584a709a50086049811b050201940ec80210e161d2c020406583b21acc0848065050200841b9870b060e004c138814d09be029409c8267120a12fc41688a327ee5064bf28728829b0a7c25b80a504cd042614081090041024e140802101260426b3181d88127019414081d900420dcc38582f905ee0b4c183890106ba0a1404982072aae4c9c0ac882b105a20c41388821109623ac37482ed074e0ea44cc965303ee0712049c25b060e03d40108373021209c40bb884b120a0e9c96582b1046e0024049814c82ef03d46744139b03e0082084c10904b603d40108139046e1954ad182b10012024c0c440bd8b06555405e82dd037902f632297a52aaa0d1c0bb81bc8097012c05e95d681ef0d3c1c340bdad460c54079852d2a3a02f40dd9367256e307c2a0872e817b5a8c18a80f30a6602f4a878a77036203dc31895470cb614dc39741bb98522f741898c64836718dcc1f4009af820022024c049001106be33981ae814b02940044047808e0022007c00f0011016602c800880cf019c004407780ee0022008c011001106c61bb8008805f00bc004402b8056002204bc097001101860308008835b587400441998ce60c42019c6730065004e00980088127024c0044191ac9a0022050c0a1001106261568008830b075c004417f88aa00220bed543001105ee1f7800882f342ac004416f858200220b2c6733011058633988b682bb267c00441599bb200220a9d81500110536a5f800882935fd4004414782f200220a2d6150011050e93c8008827b5544004413ba4b2002209cd339001104d62e2800881fb19cc07e41338ba20022097c5cf001104a63cc8008824f1a7400441238d36002208fc6990011047634a800882331a4400441158d1a0022089c6890011043e34280088213199c00440ff8c82002207ac63d001103ae33985e681d312a400440d98946002204ec4b100110216257800880f71aac004404b8a72575a017c02f244d012624f92b527b65b12003c0eb0007000c0a380e306c20da400c88f711fa228c42683a707520aec15c800712b625740988b610dca4cd409d9404800f000c1b480e306c2051c00c88fd109a0e9c15c82bb075223dc451882d0a721bb4003815903aa1fcc3fa87d50096012403d8b8712c2049c4fb407b905a208c3859419291a0e7a025c01b12fe26045c581272ca5001e07186ed00060da41b08007028e006447e884d074e0ac447891eb11ee228c41185390096006ca028b8a80971bb4965804b170e1bfc2a2404b810a0b4c4cc8bab26122f345e284a3297d0126024924312c5000e0718019028e000a00cd7b50271000e03d8537000e0064b5f93190562038c1b0863902e623e447e8811109a0ebc0ac809d02e60d3436986cb000e0d2429b80192d7e14b40ed85390eae14cc02594cd0006074432084a92b0610ca04ec2b1049a027413a8813201a3fa480586a10376404203dc537000e0064b5f931902e6076c3ab8147231a1a2c34b936303a2159c85f90952012054c72c40198032076c07440198a6614dc00380e302e6097c296853900320d5c5df8bb726ce2e8c06c864109525e942d1805321520d3200cc0072a1e038c1b0853902e6152400c86d3069a42a42d1871f021100662a480070a5a14e40b9801906920d3402580030c825e94029404b8d960d3c003814702e6097c29680e32a1e03d42d1804b16da18e4a40954711e2196c8f5811e80970b44365834f000e076c0b980e3196257b45d481f3277e1dcc03d89051206012c41188f303a2560c0d1812105d65ed409840f5aa1e042465880f5175203fcab3410996da18e4a40954711f2196c9528b6728222e9a06cc01b16ea2edc0018703298e53a45e440198a92001c85485a301b2006207ad50f17520e8a06cc1470a5a14e40b980e301ea000ca8780d880330c7c0ed801881b305cc20b852d01c61d5c1a7833f13821b8c06c945d290103d6130825f298e496c0298b6d077e0d1c1a792111792059c0428ba681c7038c075c013000d038e071852d0551038e07185390445038e11782cf05c614cc14c82a70486034637483130e060d741b9981f27d64fdc0ad890509fa0ae407187b10bb1001e2998007035e03ac07a8c4701fa1bd40b98b75082e2e2c26b82d3060e0342075c1af044603d4075800881eb002407a8b692cc62df207ac00702e6097c29680090c9e03d407fc6ed16da) (ReplayFast.packedGroup 6 0x429b8bae800301c406182b70ca60d84315825709ce0db403688191092232c301828d05160eac33e867b01b6055c20381d52bba1fc400087c8818714e429b8cca80e30d84315879300e20dec299853713d2279c65e80732f0901c615e87930a6e01c203ec64f0c565cbc03e88c90d5e5382038c0bf0a66193c1b0862b23ce25ac4b68ba50e12225c4c3835f00e222f44268010817f001c08240a5814a1acc35792ad0a310296c218a7701ba23c204fc5671ce1024e20f8fa2806b013410e852d06a614dc0f78041047e087c38884b703c61074100848d006a086c067954f04462244336892901de0b82043c04d001608741c680870a6e0802043c069008214b40f7841d0c5a0312022c419083a07c2020c045008201340ff4045809a0104043800b008a31a2043c04d0082002c0438c68808b01140a7804d008230343768307019209cc0338ba2810f01140a78173009a01041b88ba3181a59d416983070d961b7cbdc9438808b011402683610082021c60686ed2bee23dc4118093161a3a341be8c68812701040268c0d0dda002c2968d0f2c2631a2043c013008b01340208d23022231a2020c00b008a240c47980410026021c0798092808b01140208067000e19741ba8fc32eb6542c3848b0d02fe3192049d3cf010d0106005808700825894315864f06c2551c384853316190106020800a811f0dd4003406382e6097cb1b967504b6425c7c586090c1e038477b80c32ebe0582020c04501260da40478173082e1bec043836104be027c0318e270082030c2b38de4813f024c2b280870ee202ac1cd4063810e18ac03188f10a6647aca879306811f1bec0b9825f011d024e04383611e46021c1b086af0dda4a344c6898b00e5023e0c088c5069101160a7804506f2021c198881c808b053c5ee808714c601145868c6502fe526468288f0810f063404380771619021e043800b0a5a06a4163813704fe03440c340878026061cb31818c80ef14cc00540658ace0742030c333009a01dc29b80f70612001c1b0806500d64b54483925706ba031c14493fd083e06dcc118061011101de1998007006703f4019406b86c20d740f1406586c20d740f3406381e61d7202cc52d0015015e0958474808f1afc4ff857d008d014637486e70111013629c800a808704cc0978042808f053c16a8a3e806f07a40d5402d83b6002a010c09f08ee48a200fc00b0007019c001401b857a003404c857100420da400d801f005705cc005401f81d64e2404c825b0e7e0d3200dc02106d20af400680eb271202640d785710c5e0d3c194804b1e6a3cc4005858f02e659d484c825f05a21b4c9ee90fd006e007c1b9801b0e0a00ac0f182e503ea1ba41c98025005a011c3de8ee51022055404380de808f040c25b84bd2b2a5c34837808d03964032016c6e91e623cd41a7839f207e207c0cd8ec50a1e023a015c705006e012c07582bd0c5e0064079876911f223dc47e88111046228c46c884d1d6a1ca408583af0b4608c42dd8e69010e05b406f87eb073e26ec61f8c37005a1ecc336859901a640b200fc2bd001a03ac9c4804b013215c41a78021001605ccb3a93dd21fa0b4484c858f1e6206bc0198329003e0dfc5f6823f0056210ca1c81410fc6561c837401f8016012c023823303ce3b6400f807e808f193c04c857102e659d4168804b057a00340759389213218bc00c80f3008e57d409840478c9e582415e88fd109a0ebca1c80e5077900ae0b9967505a21b2c1b4825f0b1e012c0d782bd069e0ca41bf8bed003608fc42081f900321da4a1c87eb02ce23e464f81030cda15040b6805118ee095463486511da100862b882bd001a002c075938901320e048be817300961cfcb3a401facc60af400680eb271202642b8862f0c9e002c0b996750d961b4c9ee873f009608cc37486ff2a3e007c2d182c5277615fc2c0866d0c1e0f2c205859901c240b40568ef6802b54bc97540118c9e519c1d583a703924cca007c0fd0131002e010805901e601341b0801911ee208c00581310022434c57882d328c636dc0f98b47026a06b2005c0150056013402c800f008e008402c86390016013404940478042016400c88f71146571c67585a3104603cc02683612826011c02b8af528c638140f981ad1695015e02c804d0016008400c80a500ae23c48f5875701e65d949b3981f15622b8c12d8144808f008402c801911ee228cae391f119d610244168b3515ce0dcc1698063170601ac442402b802a008402c801911e247ac56f981f15910056005802100b203cc023801506d20e0c0158aae808f013402c800f002a0c4c0108059003223dc00580f306d20e0c1398e11156100ae0258272801700ac005802b00b22c14026802100ca2bec29380570c7214bc0234065804200ac02c8b0519421dc439e930080b3004c026c02106c21d2402c81af009a2b7c376949911ee23c441192ed15ea518c1cf81f302420194746946d1c4e2cd401284b52ab62d2c907935f163101960108059035e013456f86ed06c2526447b882315ea518c0f9830711462d7407e80f9063e59645a5920f057e2c62026c065009a3002032c06500420d8456486ed14ed0196026864f00421abcaa0404d80ca00841b085a300ee0dcc1ba80bf0dda29dc37e87090e0e2b9c26086f50e822ac457689b73136135c2ea804c817f)))) (q (q (ReplayFast.packedGroup 6 0x442038c04d05c101be0268bec80db01346aa4063809a308a02dc04d0715015e026838e80a701342a3404f809a2dd2022c04d047d00fe026822a806b01341114033809a0872014c04d03c500760268c1a803701345ff4017809a353200ac04d186d0046b778060801f01341c840078036002a002c0130003002c29b80010a5a14e41cb8029000a00441b792eb1206482400b8007000a0ca400a801d008201f4007401d800214dc008800500520dbc29c839701464baa00ac0010a6e0044002852d00520dbc29c839725d6240c9048015002f181420f89c903710056000830d002214dc29c8397000a0dbc01992ea80230014014852d0a7214cc29b800103c6009410f841f096e001c10d801114ae0b82008c539000214dc014852d004a107c00e8223000a0ca4043807d0029001601485390a6614b429b80010022078c012821d043e107c0b9801d000e02fc10d838104be032c17094c70009004601a8011002d00d601485330a5a14dc000825d04d6107c91e8007120e2c0445e8a9314b64bfc2d1832f24e20102008c0010a6e14e41cb96ef069e0af4008967706e6568c17382e900e50046014852d0a6e000415a841f00220012014c5390a6e0004014820080675f4448340298512598c12040178a5a14dc00080bf003a011400b401581fa0004014852d008a00540204029800a03f400ac099002307040299782800b001c00a80fd0dea001426093af27ca493404f4005800e005407e8721000a1bd40ed852d008214e400083f3005200cc2d180110402087c10d8087068612341ee838100c646b486d839d22a5004637a800707e6000429c803301160e5c1858773120e22f4baa8539000e00041cb830b0ee6242c42689050f62241c45e80330b46124c246867705ea08a414981f10b5a1694b9285d9022e111400883812f065bbc03192ef033e3ea2008c28905ea0a5c02d836f05aa0042019c39700660c2c95487728067080410f821b091a59a2014c549002b076c2a88015082200ca00ace9d007d001e2998007002a070401a81c103b6154401486cb007f5e0c04c40298cda4f8c01495d104b2540436696c70d8900d633680fd0dea1c548cb8095042e00a602b83c0802b076c29980070cda000429c8397007e03f437a87150baa03bc036952b036a167ca8085a3009e541c01484c508ea04b4086842b0182152401a81d106d20e0400a8086806b01040ed800102d605cc0ca8193038e00d45188fe305f63d4c2228dcc809f174c37a81db09aa33bc269810d0856013c0608171015a07442a482a080db1bd49dc88c109aa134cb2d93ab29b500fe003851f0066103420a84110d8a4f02019c16507ed001e0008539072e00741118225054e038c1a0803325c6241441680bf06a20a6429d82a90172001c1214033b09202fa00ec5330a720074000803f0066078c14481c314da06da01fc367058a08fc15582410aae2a4c3a5837506aa540c483867524a900ce18382d306e2194cb31803f0435007629c803300da000400e82890b16080200ec001003a078c0e1923d120e22f4bf5804124c6020200ec06d000200742c5821e803b0c1c2968371056e194c000871100de0104316848d2fd6007446688c911a60b9416f8025105a1ec4151884d30ba024c23783ad041202dc2ec406f8612498c2c5802501360b82036c27b00020aac1208539047e48f448388bd2fd6005e0208199010201f407e400786de0d444c3886f0e16005ca0c8c5f1d8d000603680010a7214b4003802506c2610c47891eb2cee23e445e8811254a194415e96092a82484c24585a3008249c403f818317c5001e037817306c201b4c2188f123d6000400392b725c601041b4801b04be5e0c2c780af0d960f02003c06f02e60d84036984311f222f4000865103b6550490985a3008214cc938800701ae5e0a003c00100da1944b048491091e0d84c2188f91022245caa082bd083e23dc3d885390c561d24003905324aa5524c118e8f0d6e08c454185d91a9901be1b0806d308623e440892a5000219442338539013207a407e81db00de01c420f808f057a0684b04848b2afe060c03e8ce6811f000420f836100da610c47891eb11f222f4328862b256e5fec68292e300821bf438380a506d21e4cbd39197160205aca7c8279065901c61b0806d308623c48f585390a5a0094a1a968c80df026407e853900da0004296806f004a50d45f9406f86c2610c47891eb00de010403e807109b62ffcb3b923d0a662f82036c0010a721bac376806d01e601bc038804100fb0f3c907927107a60914165407180fe30da037c651091a148c076406d8dda1bac00085390a5a00945f19677120e22f490980aa800314b429c8001004a0d8429b806d308623c48f5967718d901b63768c108037023c3c940018a6e006c29c8c77003614e4000806d11ee306c37688f12446208c1b0932b073e332c09092ef2f0501b6a4c8c1a8037006c29b864f06c218ac03696770e160dcc48293c3105a1ad43768303132201ca036d435189d006e00096ef003600042a4978305a205cc1c0825f0a6e163c32783610a66303cbc286dd096e1c24020806f015e06f437586ed182500061b08001000e01b41ba927f0a460adc1ba807d06c218ac67680a71e46055c3579261080e4cca036c001000e14e429b8c1b29b231da000c53900e2) (q (ReplayFast.packedGroup 6 0x168c0098153002e001c1b08090802f000400780050262012c014808700de06c467786390e0a020c00a4013801e168c0ee80050262012c009855100be0d8407980912f6a5b24037401380021d5c0ee8005063e0364091810f02322a1ca07887124620cf40524011a196015c01c400f8002004c0078011003e008c00b800b0a6e05cc092958300ca069200bc017086a004400780230b060084025831f03be15340598078802f0004008800f0046555400f8021002e01040ba817d0056076c2a6818f0322026a015c023001e007c025831f0056459c030800a80570004008800f004655540108041017a080c015801f0652012c18f801700d618e41b1916f21ee42dc203926903f2039424d85c302ce21dc42f85bf0b0a0884889820b0b0e02fcafa807c8057008c00f800f0042012c18f917522d20d8c03540238002007c00780110042012c18f802b0062010407f97a5004602c40cb819f033a002c29b8003019a00f401d9007206e3974849403d9fde0a0c14390a72e8e429201dc07120720394038924702064252018c01f001e004401d802b00d61bb431c803d069e0084025831f002e148c0d99383230a463c478840725da4d2435f84bf26de13bc8c4402b8022003c010804b063e005c8bc9175005610d42228fc1291e065c0cf819d2006423c81a8e5d217100ae000917522f6101c0208023032e067c0ce908f206a42e4072849b10ee1f5ca5291768047000407f802b0865007e00080330023003c010804b063e0ccc0f4916722da45a4045806903b614b485b808f0a4601c48b5400f86d20084025831f002e004402d800f00c2076c0b981cd039e007c21a832928ca008c85e909320d2401c92981d5020e023498e402380025194ad8918b093621cc43e87e90ff625547f79083072a414200fc0010006012c00f805f0dda09ca00fc04102e6076c010804b063e4264011807920de40348c390c5033e041c06d9247207d004600f8333069e0044005401f803e073c005401f80020c7c025803104f600fc00f81e8807f4234800800b03b6073402290b68063071c0054021805a0084018800b02e60262018c00b00be0d84000805900be1bb4010816b01d205cc02380410c6e0274025875d11ee208c1778121006d008600080e90082012c00b802d0042069c0d1834f024200c402f86ed0c6e1d7447b882305de0bcc16981f3035a07e40b34031800200b401081a30062002c074804100960c7c299810d1f66079484c90c520de46347638f49278d00860058533007e0084005802d012600c4025831f0046067c8069099218a397481f4021800200c40168021013a03a4025831f00b609ec0f48333006e423485b9001021a011672c814b20c900fe01f800101d21d5c0bc403f8002047408980e900960c7c0f483331e36503a018c00b039e0086016800101d2027418f85490042159c0d18055006e567c3ab80308043000418f800b03a2152407480d9291e069c0f4875700ce00849148261006304f491840098002096c004401780ee0004018804d0b46005c01482930cb606fc02e4017800200c42d1803f00fe03ec00b813500da27dc0228cea802f00c401f807f01f60c4c1b086ed0b46028c3ae88f71046228c4fb8ceb002e1aec9088cf105dd028e2f886312896005a03fc00103be02740948550807f0004018803f00bb004c07d403f806201fc02e803e80ff168c4fb806d9782238a02ec3610062168c02e801724220efc677405d8002168c09a806d0e0216bc051403f800205ec02180172c1a01b2018c04d09be01640298001009a00c404c807f000a147c3ab809d0232043cb0c81db02e6068c01f8001013a137c095812d008652b426f804b0282017203fc03109be013402c800101d201fc2a84031815e000409485a30082016402f86ed00621c249b380a9015900c6000805f008204a42d180310e0616ba054d367015102be00081290b46002c02f86ed015e000c05b870902c502de05b805e815f000402f81290b4602bc000805f025201342d18a63241a23dc47888a323d627dc91e8cc6816f00040c280af80621c0c9068a5f11ed02b653185af19b502ae0168550815300040128709014f058c00f40a5825a068a01ac0010069024e1a7801081231b94936944b11c617c4a9840198002006447e884d009601bc9f780730006006a040c00100be04a400c88f1244647ac37f975b0016000ca93804d17e259245ef405f800200a4094800701260254040981f1206482402f932b04dd017e0258093005202540408333303e241445189992ca6102438593eb00be056a040c02904660b0cbbc942480bf1ba441688231706017c1cf4007800204a402580290016019c0018007281a242c426806127cd01c600080e50151013629b800a808b1c04036403fa04a068a01ac0070067019c0054029800a000401980f5008a00fc040830f0df600a402682d910965c8400f4033809a000403880290dde01141698091060e518c684881f006a488c995800b00ce00ca051c1b10081027e000814880ff076c029406b800e01fa034c2fb00d200ca026c04d00d5026e0268cb6812b013406a4091809a0242018c04d0061009602680248127013409f408f809a02ea045c04d0e79021e0268356810301341a9403d809a00f203fc04d069501a6026806880fb01345634073809a) (ReplayFast.packedGroup 4 0x1dec15381b7016a0854004400b8016003c0028011003204c2008c00f026203cc00b800f0262003c04080988007000400780050262000c00881270026020400d807300dd004e000800f00b2017c1b081b101fe18e4bda88f90102204401280150aaa004c027824f009220cc00e4013800200ca008c00f0002000c07f80e92f4a001c00293190262025c0a9802f0142076c30c94a9002206740c780f0800700040078007000a4c6409880590082000c0b7801302ba02ac04c80d9150e045408f815f0eae009cb0c81ad06ca395431d85550dce10f400f8029054e1bfc95e401f801e04c402c8523002e0092009c001001e001c001816f0082001409882b100be0d848fb88fd01022134027956d00dd000e0008041010a02ac02f8001001e0d84002813123ee23c491191eb0c6e004cc0e9775303e002c0018bda802700140798077001e0164012936700c5001e000800f03ba01d4002831f0096001c04a812d06c207a401b916b216e10d4074807122d1001e00781dd000a04c4025831f00ea004c003801f0052017c37f803519de04b42a890c5232605a40d5903f105e0d3c8c18e4902b5007e0078005026203cc00b800f003e04c2003c00f00260014098809f000e03cc00b801f8032002a00bc0010dfe029a009c001001e077400281310096))) (q (ReplayFast.packedGroup 2 0x4d2400880d90276439407a843f00a25b9c0444011801e00040028059001600a409886ff00be000c016800700820024a78923106d21ddc48389ab0b46137c14480530a2606dc021809d0a3d0026000800f00b2002c0dc8029083a000c002805f001a04c437f800700f6122c06c814701320a2401a82b32da6) (q (ReplayFast.packedGroup 1 0x16007800b000a01dc0e140058002003c02c800b037200a425b805f000a00b402081310dfe000c00380090b4653c491883690eee241c48192a52566) (ReplayFast.packedGroup 0 0x1001e000c005805f001a001404b82b3054d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34698 : (runProg 6 (evenMask 217) (s34698,get4 s34698 0) p34698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [39] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h32 h64 h78 h86 h90 h91 h96 h106 h108 h111 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34698 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z6982,(R u1 Z4 1)⟩,⟨(R Z914 u90 90),Z4472,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1833 4),(R Z5352 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R Z6085 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3725,(R Z7292 u64 64),(R u68 Z174 68)⟩,⟨Z1135,Z4690,Z1135,Z1135⟩,⟨(R u111 Z2012 111),(R Z5478 u91 91),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2885 u64 64),Z6285,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R Z7538 u64 64),(R u1 Z389 1)⟩,⟨Z1365,(R Z4974 u15 15),Z1365,Z1365⟩,⟨(R (R Z2263 u42 42) u48 48),Z5674,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z3001 57),Z6454,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z637,Z4251,Z7716,Z637⟩,⟨Z1593,(R Z5216 u91 91),Z1593,Z1593⟩,⟨Z2610,Z5860,Z2610,Z2610⟩,⟨(R u111 Z3247 111),(R Z6681 u108 108),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,Z7038,(R u65 Z26 65)⟩,⟨(R Z969 u91 91),Z4512,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1900 117),(R Z5388 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),Z6137,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3776,(R Z7406 u108 108),(R u65 Z218 65)⟩,⟨Z1172,Z4724,Z1172,Z1172⟩,⟨Z2060,(R Z5503 u91 91),Z2060,Z2060⟩,⟨Z2905,Z6321,Z2905,Z2905⟩⟩,⟨⟨Z440,(R Z4056 u15 15),(R Z7604 u64 64),Z440⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5008 u15 15),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R Z2346 u110 110),Z5705,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3052,Z6505,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z699 78),(R Z4296 u90 90),Z7752,(R u78 Z699 78)⟩,⟨(R u32 Z1618 32),Z5255,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2665,Z5914,Z2665,Z2665⟩,⟨Z3321,Z6753,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3608,(R Z7136 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4592,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z5412 u90 90),Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z6186,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z315,Z3803,(R Z7440 u110 110),Z315⟩,⟨Z1215,(R Z4933 u15 15),Z1215,Z1215⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5536,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),Z6358,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4100 u15 15),(R Z7648 u110 110),(R Z543 u91 91)⟩,⟨Z1479,(R Z5035 u15 15),Z1479,Z1479⟩,⟨(R u111 Z2445 111),Z5749,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R Z3102 u108 108),(R Z6549 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z743,(R Z4321 u91 91),(R (R Z7814 u64 64) u110 110),Z743⟩,⟨(R Z1734 u42 42),Z5298,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2690,Z5982,Z2690,Z2690⟩,⟨Z3373,Z6830,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3647,Z7227,(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),Z4640,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1972 u110 110),(R Z5448 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2833 117),(R Z6232 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3858,(R Z7474 u108 108),(R u4 Z347 4)⟩,⟨Z1290,(R (R Z4952 u15 15) u91 91),Z1290,Z1290⟩,⟨Z2191,Z5572,Z2191,Z2191⟩,⟨(R u121 Z2945 121),Z6406,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4193 u91 91),(R (R Z7681 u64 64) u108 108),(R u68 Z580 68)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R (R Z5193 u90 90) u91 91),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5816,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3182 u64 64),Z6621,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4366 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5318 u90 90) u91 91),Z1788,Z1788⟩,⟨Z2709,Z6037,Z2709,Z2709⟩,⟨Z3424,Z6906,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z6987 u108 108),(R u1 Z8 1)⟩,⟨Z922,Z4489,Z922,Z922⟩,⟨(R u4 Z1838 4),(R Z5360 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z6101,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3730,Z7334,(R u1 Z181 1)⟩,⟨Z1151,Z4696,Z1151,Z1151⟩,⟨Z2026,(R Z5484 u91 91),Z2026,Z2026⟩,⟨Z2893,Z6294,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z402 1),Z3885,(R Z7556 u64 64),(R u1 Z402 1)⟩,⟨Z1398,(R Z4978 u15 15),Z1398,Z1398⟩,⟨(R Z2267 u48 48),Z5679,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3011 57),Z6466,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z645,(R Z4260 u90 90),(R (R Z7723 u108 108) u110 110),Z645⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5220 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2623,Z5865,Z2623,Z2623⟩,⟨Z3292,(R (R Z6688 u64 64) u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z7077 u108 108),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z4532,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R Z5394 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),(R Z6154 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u22 Z244 22),Z3784,Z7424,(R u22 Z244 22)⟩,⟨Z1178,Z4729,Z1178,Z1178⟩,⟨(R u112 Z2070 112),(R Z5507 u91 91),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2909,(R Z6329 u108 108),Z2909,Z2909⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4061 u15 15) u91 91),(R Z7625 u108 108),(R u106 Z470 106)⟩,⟨Z1447,(R Z5021 u15 15),Z1447,Z1447⟩,⟨(R u112 (R u111 Z2429 111) 112),Z5723,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨(R Z3074 u64 64),(R Z6514 u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4301 u90 90),(R (R Z7765 u64 64) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5263,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2671,Z5954,Z2671,Z2671⟩,⟨Z3333,Z6781,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3615,(R Z7172 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4608,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1944,(R Z5416 u90 90),Z1944,Z1944⟩,⟨(R Z2805 u86 86),Z6194,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z328,Z3826,Z7447,Z328⟩,⟨(R Z1231 u86 86),(R (R (R Z4937 u15 15) u90 90) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2125 121),Z5540,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z6369,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4109 u15 15),(R Z7656 u110 110),(R u4 Z548 4)⟩,⟨Z1497,(R Z5045 u15 15),Z1497,Z1497⟩,⟨(R u112 (R u111 Z2488 111) 112),Z5803,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6562,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z748,(R Z4337 u91 91),(R Z7825 u108 108),Z748⟩,⟨Z1744,Z5302,Z1744,Z1744⟩,⟨Z2695,Z5990,Z2695,Z2695⟩,⟨Z3382,(R Z6847 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3680,Z7242,(R u4 Z157 4)⟩,⟨(R u22 Z1087 22),Z4647,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1981,(R Z5453 u91 91),Z1981,Z1981⟩,⟨(R u117 Z2843 117),Z6238,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3862,(R (R Z7482 u64 64) u108 108),(R u68 Z361 68)⟩,⟨Z1305,(R (R Z4958 u15 15) u91 91),Z1305,Z1305⟩,⟨(R Z2212 u47 47),Z5577,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2950 57),Z6416,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4208,Z7691,(R Z595 u108 108)⟩,⟨Z1553,(R Z5199 u90 90),Z1553,Z1553⟩,⟨Z2576,Z5827,Z2576,Z2576⟩,⟨Z3206,(R Z6633 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z845 65),Z4379,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,(R (R Z5324 u90 90) u91 91),Z1808,Z1808⟩,⟨Z2715,Z6046,Z2715,Z2715⟩,⟨Z3441,Z6921,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,Z7003,(R u1 Z14 1)⟩,⟨Z941,Z4500,Z941,Z941⟩,⟨(R u68 Z1857 68),(R Z5365 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),Z6110,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3737,Z7346,(R u1 Z192 1)⟩,⟨Z1157,Z4704,Z1157,Z1157⟩,⟨Z2040,(R Z5494 u91 91),Z2040,Z2040⟩,⟨Z2897,Z6302,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z421 65),(R Z3914 u91 91),(R Z7577 u64 64),(R u65 Z421 65)⟩,⟨Z1403,(R Z4997 u15 15),Z1403,Z1403⟩,⟨(R Z2316 u47 47),Z5693,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 Z3015 57),Z6486,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4269 u90 90),(R (R Z7729 u64 64) u110 110),(R u78 Z681 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5226,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2645,Z5869,Z2645,Z2645⟩,⟨(R u112 Z3298 112),Z6714,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,Z7109,(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z4541,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z5404 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),Z6169,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3792,(R Z7429 u108 108),(R u78 Z269 78)⟩,⟨Z1182,(R (R Z4922 u15 15) u91 91),Z1182,Z1182⟩,⟨(R u112 Z2076 112),Z5526,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2916 57),Z6342,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z503,(R Z4073 u15 15),Z7636,Z503⟩,⟨Z1469,(R Z5026 u15 15),Z1469,Z1469⟩,⟨(R u112 (R u111 Z2433 111) 112),Z5730,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3085,(R Z6529 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z734,(R Z4305 u90 90),(R Z7781 u64 64),Z734⟩,⟨Z1659,Z5281,Z1659,Z1659⟩,⟨Z2675,Z5965,Z2675,Z2675⟩,⟨Z3341,(R Z6788 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3632,Z7191,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 (R u22 Z1030 22) 53),Z4616,(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨Z1951,(R Z5423 u91 91),Z1951,Z1951⟩,⟨(R u53 Z2809 53),Z6205,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z333,Z3830,Z7455,Z333⟩,⟨Z1235,(R (R Z4943 u15 15) u90 90),Z1235,Z1235⟩,⟨(R u106 Z2182 106),Z5556,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2937 121),(R Z6382 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4116 u15 15),(R Z7666 u64 64),(R u4 Z557 4)⟩,⟨(R u32 Z1501 32),(R Z5049 u15 15),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),Z5808,(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6574,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z752,(R Z4348 u91 91),(R (R Z7836 u64 64) u108 108),Z752⟩,⟨(R u106 Z1752 106),Z5308,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2699,Z6002,Z2699,Z2699⟩,⟨Z3390,(R Z6868 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3686,(R Z7256 u64 64),(R u68 Z162 68)⟩,⟨(R u22 Z1097 22),Z4677,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z2003 u47 47),(R Z5460 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2848 117),Z6250,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3873,Z7502,(R u68 Z371 68)⟩,⟨Z1313,(R (R Z4963 u15 15) u91 91),Z1313,Z1313⟩,⟨Z2230,Z5581,Z2230,Z2230⟩,⟨(R u121 Z2973 121),(R Z6430 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4220,(R Z7696 u64 64),(R u78 Z627 78)⟩,⟨(R u32 Z1558 32),(R Z5205 u90 90),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2585,Z5834,Z2585,Z2585⟩,⟨Z3211,(R Z6649 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z859,Z4405,Z859,Z859⟩,⟨Z1816,(R Z5329 u90 90),Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z6058,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3469,Z6937,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R Z7021 u64 64),(R u65 Z20 65)⟩,⟨(R Z964 u91 91),Z4505,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5371 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z6121,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3746,(R Z7352 u64 64),(R u65 Z208 65)⟩,⟨Z1163,Z4713,Z1163,Z1163⟩,⟨(R Z2055 u48 48),(R Z5498 u91 91),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2901,Z6309,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z428 65),Z3958,(R Z7587 u64 64),(R u65 Z428 65)⟩,⟨(R u32 Z1413 32),(R Z5001 u15 15),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2321 u47 47),Z5697,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z3036 121),Z6494,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4281 u90 90),(R Z7736 u108 108),(R u78 Z689 78)⟩,⟨(R u32 Z1611 32),Z5231,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,Z5874,Z2660,Z2660⟩,⟨(R u112 Z3307 112),Z6725,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,(R Z7123 u108 108),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4548,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1926,(R Z5408 u90 90),Z1926,Z1926⟩,⟨(R u53 (R u22 Z2762 22) 53),Z6178,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3797,Z7435,(R Z302 u15 15)⟩,⟨(R u32 (R u22 Z1193 22) 32),(R Z4928 u15 15),(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u57 Z2097 57),Z5530,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2921 57),Z6350,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,(R Z4080 u15 15),Z7641,Z517⟩,⟨Z1473,(R Z5031 u15 15),Z1473,Z1473⟩,⟨(R u112 (R u111 Z2437 111) 112),Z5745,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3096,Z6537,Z3096,Z3096⟩⟩,⟨⟨(R u111 Z738 111),(R Z4310 u90 90),(R Z7796 u64 64),(R u111 Z738 111)⟩,⟨(R u65 Z1694 65),Z5288,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,Z5973,Z2681,Z2681⟩,⟨Z3355,Z6818,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3641,Z7200,(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),Z4632,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R Z5429 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R Z6214 u108 108),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,(R Z7467 u64 64),(R u4 Z340 4)⟩,⟨(R u57 Z1251 57),(R (R Z4948 u15 15) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5562,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u121 Z2941 121),(R Z6398 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4120 u15 15),Z7671,(R u4 Z564 4)⟩,⟨Z1507,(R Z5053 u15 15),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5812,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3158,(R Z6600 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z786 78),(R Z4359 u91 91),(R (R Z7848 u64 64) u108 108),(R u78 Z786 78)⟩,⟨Z1770,Z5312,Z1770,Z1770⟩,⟨Z2704,Z6022,Z2704,Z2704⟩,⟨Z3417,(R (R Z6880 u64 64) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3692,(R Z7282 u64 64),(R u68 Z170 68)⟩,⟨(R u22 Z1102 22),Z4684,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u111 Z2008 111),(R Z5473 u91 91),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R Z2880 u64 64),Z6270,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3877,Z7513,(R u68 Z378 68)⟩,⟨Z1349,(R Z4968 u15 15),Z1349,Z1349⟩,⟨Z2235,Z5585,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6448 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4245,(R Z7701 u110 110),(R u78 Z632 78)⟩,⟨Z1566,(R Z5210 u91 91),Z1566,Z1566⟩,⟨Z2603,Z5855,Z2603,Z2603⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6656 u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u22 Z882 22),Z4412,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u4 Z1825 4),(R Z5336 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6074,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3473,Z6962,Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z6983,(R u1 Z5 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4477,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u4 Z1834 4),(R Z5354 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z6094,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z175,Z3726,Z7296,Z175⟩,⟨Z1137,Z4691,Z1137,Z1137⟩,⟨(R u111 Z2014 111),(R Z5479 u91 91),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2890,Z6286,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z392 1),Z3882,(R Z7545 u64 64),(R u1 Z392 1)⟩,⟨Z1367,(R Z4975 u15 15),Z1367,Z1367⟩,⟨(R (R Z2264 u42 42) u48 48),Z5676,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3002 57),Z6455,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z639,Z4252,(R Z7717 u64 64),Z639⟩,⟨Z1594,(R Z5217 u91 91),Z1594,Z1594⟩,⟨Z2611,Z5861,Z2611,Z2611⟩,⟨(R u111 Z3256 111),(R Z6682 u108 108),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,Z7042,(R u65 Z27 65)⟩,⟨Z970,Z4520,Z970,Z970⟩,⟨(R u117 Z1903 117),(R Z5389 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),Z6141,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3778,(R Z7410 u64 64),(R u65 Z219 65)⟩,⟨Z1175,Z4725,Z1175,Z1175⟩,⟨(R u112 Z2064 112),(R Z5504 u91 91),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2906,Z6322,Z2906,Z2906⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4057 u15 15) u90 90),Z7616,(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5009 u15 15),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2356,Z5706,Z2356,Z2356⟩,⟨Z3066,Z6506,Z3066,Z3066⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4297 u90 90),(R Z7753 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1620 32),Z5257,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2666,Z5922,Z2666,Z2666⟩,⟨Z3323,(R Z6763 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3609,(R Z7151 u64 64),Z88⟩,⟨(R u68 Z1010 68),Z4600,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1938,(R Z5413 u90 90),Z1938,Z1938⟩,⟨(R u117 Z2784 117),Z6189,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z321,Z3806,Z7442,Z321⟩,⟨Z1218,(R Z4934 u15 15),Z1218,Z1218⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5537,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2930 121),Z6361,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4104 u15 15),(R Z7651 u64 64),(R Z544 u91 91)⟩,⟨Z1485,(R Z5042 u15 15),Z1485,Z1485⟩,⟨(R u111 Z2446 111),Z5752,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R Z3103 u108 108),(R Z6550 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u111 Z744 111),(R Z4324 u91 91),(R Z7818 u108 108),(R u111 Z744 111)⟩,⟨(R Z1736 u42 42),Z5299,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2692,Z5985,Z2692,Z2692⟩,⟨Z3375,(R Z6835 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,(R Z7237 u64 64),(R u4 Z153 4)⟩,⟨(R u22 Z1077 22),Z4641,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z1974 u110 110),(R Z5450 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2834 117),Z6233,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3859,Z7477,(R u4 Z351 4)⟩,⟨Z1299,(R (R Z4954 u15 15) u91 91),Z1299,Z1299⟩,⟨Z2193,Z5573,Z2193,Z2193⟩,⟨Z2946,Z6409,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z583 68),(R Z4195 u91 91),(R (R Z7684 u64 64) u110 110),(R u68 Z583 68)⟩,⟨(R u22 Z1518 22),(R Z5194 u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5823,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3183,(R Z6625 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z823 1),(R Z4368 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,(R (R Z5319 u90 90) u91 91),Z1789,Z1789⟩,⟨Z2710,Z6041,Z2710,Z2710⟩,⟨Z3425,Z6911,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R Z6988 u110 110),(R u1 Z9 1)⟩,⟨Z935,Z4492,Z935,Z935⟩,⟨(R u68 Z1848 68),(R Z5361 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z6105,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3732,(R Z7342 u64 64),(R u1 Z182 1)⟩,⟨Z1153,Z4697,Z1153,Z1153⟩,⟨Z2030,(R Z5485 u91 91),Z2030,Z2030⟩,⟨Z2894,Z6297,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z405 1),Z3886,(R Z7566 u64 64),(R u1 Z405 1)⟩,⟨(R u32 Z1399 32),(R Z4991 u15 15),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5683,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z3012 57),(R Z6473 u108 108),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z651,(R Z4265 u90 90),(R Z7725 u108 108),Z651⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5221 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2634,Z5866,Z2634,Z2634⟩,⟨(R u112 Z3293 112),(R (R Z6700 u64 64) u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7084,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z4536,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1911 117),(R Z5395 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2755 53),Z6161,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3786,Z7425,(R Z250 u14 14)⟩,⟨Z1179,Z4731,Z1179,Z1179⟩,⟨(R u112 Z2071 112),(R Z5508 u91 91),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2910,(R Z6330 u108 108),Z2910,Z2910⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4064 u15 15) u91 91),(R (R Z7626 u64 64) u108 108),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1450,(R Z5023 u15 15),Z1450,Z1450⟩,⟨(R u112 (R u111 Z2430 111) 112),Z5726,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨(R Z3075 u64 64),(R Z6518 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4302 u90 90),(R Z7768 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5265,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2672,Z5957,Z2672,Z2672⟩,⟨Z3335,Z6782,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3616,Z7177,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z4609,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,(R Z5417 u90 90),Z1945,Z1945⟩,⟨Z2806,Z6197,Z2806,Z2806⟩⟩,⟨⟨Z329,Z3827,(R Z7448 u108 108),Z329⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z4938 u15 15) u90 90),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u121 Z2126 121),Z5541,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),Z6374,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4112 u15 15),Z7658,(R u4 Z551 4)⟩,⟨Z1498,(R Z5046 u15 15),Z1498,Z1498⟩,⟨(R u112 (R u111 Z2489 111) 112),Z5804,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6565 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 Z749 111),(R Z4340 u91 91),(R (R Z7826 u64 64) u108 108),(R u111 Z749 111)⟩,⟨(R u106 Z1746 106),Z5303,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2696,Z5993,Z2696,Z2696⟩,⟨Z3384,(R Z6862 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3682,(R Z7243 u108 108),(R u4 Z158 4)⟩,⟨(R u22 Z1088 22),Z4648,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1984,(R Z5455 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6241,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3864,(R (R Z7485 u64 64) u110 110),(R u68 Z365 68)⟩,⟨Z1309,(R (R Z4960 u15 15) u91 91),Z1309,Z1309⟩,⟨(R Z2215 u47 47),Z5578,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2951 57),Z6417,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4209,(R Z7692 u108 108),Z599⟩,⟨(R u32 Z1554 32),(R Z5200 u90 90),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2581,Z5831,Z2581,Z2581⟩,⟨(R Z3207 u110 110),(R Z6634 u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z849 65),Z4380,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R (R Z5325 u90 90) u91 91),Z1813,Z1813⟩,⟨Z2716,Z6049,Z2716,Z2716⟩,⟨Z3443,(R Z6931 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3533,(R Z7008 u64 64),(R u1 Z15 1)⟩,⟨Z942,Z4501,Z942,Z942⟩,⟨(R u68 Z1860 68),(R Z5367 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z6113,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3738,Z7347,(R u65 Z202 65)⟩,⟨Z1158,Z4705,Z1158,Z1158⟩,⟨Z2046,(R Z5495 u91 91),Z2046,Z2046⟩,⟨Z2898,Z6304,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z422 65),Z3926,Z7578,(R u65 Z422 65)⟩,⟨(R u32 Z1407 32),(R Z4998 u15 15),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2318 u47 47),Z5694,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 Z3026 121),(R Z6490 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4272 u90 90),(R Z7732 u64 64),(R u78 Z683 78)⟩,⟨(R u32 Z1607 32),Z5227,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2649,Z5870,Z2649,Z2649⟩,⟨Z3301,Z6716,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3585,(R Z7117 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4544,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1919,(R Z5405 u90 90),Z1919,Z1919⟩,⟨(R u53 Z2759 53),Z6173,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3793,(R Z7430 u110 110),(R Z277 u86 86)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z4923 u15 15),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2079,Z5527,Z2079,Z2079⟩,⟨(R u57 Z2917 57),Z6344,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z509,(R Z4076 u15 15),Z7637,Z509⟩,⟨Z1470,(R Z5027 u15 15),Z1470,Z1470⟩,⟨(R u112 (R u111 Z2434 111) 112),Z5739,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3087,(R Z6530 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u111 Z735 111),(R Z4307 u90 90),(R Z7786 u64 64),(R u111 Z735 111)⟩,⟨(R u1 Z1663 1),Z5282,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z5966,Z2677,Z2677⟩,⟨Z3351,(R Z6792 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,Z7193,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z4617,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1954,(R Z5425 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2810 53),Z6206,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,Z3832,(R Z7456 u108 108),Z334⟩,⟨(R u57 Z1239 57),(R (R Z4944 u15 15) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5557,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u121 Z2938 121),(R Z6386 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4117 u15 15),Z7667,(R u4 Z560 4)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z5050 u15 15),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨Z2507,Z5809,Z2507,Z2507⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6588 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,(R Z4349 u91 91),(R (R Z7839 u64 64) u110 110),Z758⟩,⟨(R u106 Z1755 106),Z5309,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2700,(R Z6009 u108 108),Z2700,Z2700⟩,⟨Z3412,(R Z6873 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3689,(R Z7264 u64 64),(R u68 Z163 68)⟩,⟨(R u22 Z1098 22),Z4680,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2004,(R Z5461 u91 91),Z2004,Z2004⟩,⟨Z2859,Z6253,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z372 68),Z3874,Z7510,(R u68 Z372 68)⟩,⟨Z1314,(R (R Z4964 u15 15) u91 91),Z1314,Z1314⟩,⟨(R u111 Z2232 111),Z5582,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2974 121),Z6441,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4224,Z7698,(R u78 Z628 78)⟩,⟨(R u32 Z1560 32),(R Z5206 u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2598,Z5836,Z2598,Z2598⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6650 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z864,Z4407,Z864,Z864⟩,⟨Z1817,(R Z5332 u90 90),Z1817,Z1817⟩,⟨(R u53 Z2722 53),Z6061,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3470,Z6940,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z7029 u108 108),(R u65 Z21 65)⟩,⟨Z966,Z4507,Z966,Z966⟩,⟨(R u53 Z1877 53),(R Z5372 u90 90),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2747 117),Z6125,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3756,(R Z7361 u64 64),(R u65 Z212 65)⟩,⟨Z1164,Z4716,Z1164,Z1164⟩,⟨(R Z2056 u48 48),(R Z5500 u91 91),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2902,Z6310,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z430 65),Z3966,(R Z7596 u64 64),(R u65 Z430 65)⟩,⟨Z1418,(R Z5003 u15 15),Z1418,Z1418⟩,⟨(R u111 Z2332 111),Z5698,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u121 Z3037 121),Z6496,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4284 u90 90),Z7739,(R u78 Z690 78)⟩,⟨(R u32 Z1612 32),Z5232,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2661,Z5882,Z2661,Z2661⟩,⟨(R Z3312 u96 96),(R Z6730 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,(R Z7124 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4549,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,(R Z5409 u90 90),Z1928,Z1928⟩,⟨(R u53 (R u22 Z2763 22) 53),Z6181,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3799,Z7437,(R Z303 u15 15)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R Z4929 u15 15),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R u57 Z2099 57),Z5531,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2922 57),Z6353,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4085 u15 15),(R Z7642 u64 64),(R Z518 u15 15)⟩,⟨Z1474,(R Z5032 u15 15),Z1474,Z1474⟩,⟨(R u111 Z2440 111),Z5746,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨(R Z3099 u108 108),Z6541,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4311 u90 90),(R Z7802 u64 64),(R u111 Z740 111)⟩,⟨(R u65 Z1698 65),Z5289,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,Z5974,Z2683,Z2683⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3642,(R Z7201 u64 64),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),Z4633,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z5430 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2820 53),Z6225,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3839,Z7468,(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R Z4949 u15 15) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5563,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2942 121),Z6401,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4189 u90 90),(R Z7672 u64 64),(R u4 Z566 4)⟩,⟨(R u22 Z1509 22),(R Z5054 u15 15),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5813,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3179 u64 64),Z6601,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4360 u91 91),(R (R Z7851 u64 64) u110 110),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1776,(R (R Z5313 u90 90) u91 91),Z1776,Z1776⟩,⟨Z2705,Z6029,Z2705,Z2705⟩,⟨Z3418,(R Z6883 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3694,(R Z7285 u108 108),(R u68 Z171 68)⟩,⟨Z1129,Z4685,Z1129,Z1129⟩,⟨Z2009,(R Z5475 u91 91),Z2009,Z2009⟩,⟨(R Z2881 u64 64),(R Z6273 u108 108),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z3878,Z7520,(R u68 Z379 68)⟩,⟨Z1358,(R Z4970 u15 15),Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z5586,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6449,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4247,Z7703,(R u78 Z633 78)⟩,⟨Z1568,(R Z5211 u91 91),Z1568,Z1568⟩,⟨Z2605,Z5856,Z2605,Z2605⟩,⟨(R Z3237 u47 47),Z6666,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z888,Z4416,Z888,Z888⟩,⟨(R u4 Z1827 4),(R Z5337 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z6078,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3475,(R Z6970 u64 64),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z6985,(R u1 Z6 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z4480,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u4 Z1836 4),(R Z5357 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z6098 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3727,Z7309,(R u1 Z176 1)⟩,⟨Z1141,Z4692,Z1141,Z1141⟩,⟨(R u111 Z2018 111),(R Z5480 u91 91),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2891,(R Z6292 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z395 1),Z3883,(R Z7547 u108 108),(R u1 Z395 1)⟩,⟨Z1394,(R Z4976 u15 15),Z1394,Z1394⟩,⟨(R (R Z2265 u42 42) u48 48),Z5677,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z3003 57),Z6461,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z641,(R (R Z4256 u90 90) u91 91),(R Z7719 u110 110),Z641⟩,⟨Z1595,(R Z5218 u91 91),Z1595,Z1595⟩,⟨Z2613,Z5862,Z2613,Z2613⟩,⟨Z3259,(R (R Z6685 u64 64) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3568,(R Z7048 u108 108),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4524,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R Z5391 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),(R Z6149 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,Z3780,Z7412,Z225⟩,⟨Z1176,Z4727,Z1176,Z1176⟩,⟨(R u112 Z2065 112),(R Z5505 u91 91),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2907,Z6326,Z2907,Z2907⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4059 u15 15) u90 90),(R Z7617 u64 64),(R Z464 u42 42)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5010 u15 15),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z5707,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3072,Z6510,Z3072,Z3072⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4299 u90 90),(R Z7758 u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1623 32),Z5259,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2667,Z5930,Z2667,Z2667⟩,⟨Z3325,Z6767,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,Z7156,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4604,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z5414 u90 90),Z1939,Z1939⟩,⟨(R u117 Z2785 117),Z6190,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z323,Z3808,(R Z7443 u64 64),Z323⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4935 u15 15),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5538,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2931 121),Z6362,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4105 u15 15),Z7654,(R Z545 u91 91)⟩,⟨Z1495,(R Z5043 u15 15),Z1495,Z1495⟩,⟨(R u111 Z2447 111),Z5792,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨(R Z3104 u108 108),(R Z6554 u110 110),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u111 Z746 111),(R Z4328 u91 91),Z7821,(R u111 Z746 111)⟩,⟨(R Z1738 u42 42),Z5300,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2693,Z5986,Z2693,Z2693⟩,⟨Z3376,(R Z6838 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,Z7238,(R u4 Z154 4)⟩,⟨(R u22 Z1079 22),Z4644,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z1976 u110 110),(R Z5451 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2835 117),Z6234,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3860,(R Z7478 u64 64),(R u4 Z352 4)⟩,⟨Z1300,(R (R Z4955 u15 15) u91 91),Z1300,Z1300⟩,⟨Z2198,Z5575,Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6410,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4196 u91 91),(R Z7687 u64 64),(R u68 Z586 68)⟩,⟨(R u78 Z1536 78),(R Z5196 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2560,Z5824,Z2560,Z2560⟩,⟨Z3199,(R Z6628 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z840 65),Z4376,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z5321 u90 90) u91 91),Z1790,Z1790⟩,⟨Z2713,Z6042,Z2713,Z2713⟩,⟨Z3427,(R Z6913 u110 110),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R Z6991 u64 64),(R u1 Z11 1)⟩,⟨Z938,Z4496,Z938,Z938⟩,⟨(R u68 Z1851 68),(R Z5362 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),Z6106,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3733,Z7343,(R u1 Z186 1)⟩,⟨Z1154,Z4700,Z1154,Z1154⟩,⟨Z2033,(R Z5486 u91 91),Z2033,Z2033⟩,⟨Z2895,Z6298,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z415 65),(R Z3898 u15 15),Z7567,(R u65 Z415 65)⟩,⟨(R u32 Z1400 32),(R Z4993 u15 15),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2295,Z5685,Z2295,Z2295⟩,⟨(R u57 Z3013 57),(R Z6474 u108 108),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4267 u90 90),(R (R Z7726 u64 64) u108 108),(R u78 Z679 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5223,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2635,Z5867,Z2635,Z2635⟩,⟨Z3295,(R Z6710 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7093,(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z4538,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),(R Z5396 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),(R Z6165 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3787,Z7427,(R u78 Z256 78)⟩,⟨Z1180,Z4732,Z1180,Z1180⟩,⟨Z2072,Z5521,Z2072,Z2072⟩,⟨Z2911,(R Z6334 u110 110),Z2911,Z2911⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4065 u15 15),Z7633,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1452,(R Z5024 u15 15),Z1452,Z1452⟩,⟨(R u112 (R u111 Z2431 111) 112),Z5727,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨(R Z3077 u64 64),Z6525,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z732,(R Z4303 u90 90),Z7776,Z732⟩,⟨(R (R u32 Z1631 32) u64 64),Z5266,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2673,Z5961,Z2673,Z2673⟩,⟨Z3337,Z6786,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3619,Z7188,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4612,Z1023,Z1023⟩,⟨Z1947,(R Z5419 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2807 53),Z6198,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z330,Z3828,(R Z7452 u64 64),Z330⟩,⟨(R Z1233 u96 96),(R (R Z4940 u15 15) u90 90),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2128 121),Z5554,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),Z6378,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4113 u15 15),(R Z7659 u64 64),(R u4 Z554 4)⟩,⟨Z1499,(R Z5047 u15 15),Z1499,Z1499⟩,⟨(R u112 (R u111 Z2490 111) 112),Z5806,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6567 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4345 u91 91),(R (R Z7829 u64 64) u110 110),(R u111 Z750 111)⟩,⟨(R u106 Z1749 106),Z5304,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2697,Z5996,Z2697,Z2697⟩,⟨Z3385,(R Z6864 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3683,(R Z7244 u110 110),(R u68 Z160 68)⟩,⟨(R u22 Z1090 22),Z4673,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z1998 u47 47),(R Z5456 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2845 117),Z6245,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3866,(R Z7500 u64 64),(R u68 Z366 68)⟩,⟨Z1310,(R (R Z4961 u15 15) u91 91),Z1310,Z1310⟩,⟨(R u111 Z2226 111),Z5579,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2953 57),Z6422,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4211,(R Z7693 u110 110),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1555 32),(R Z5202 u90 90),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,Z5832,Z2582,Z2582⟩,⟨(R Z3208 u110 110),Z6645,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z851 65),Z4388,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5326 u90 90) u91 91),Z1814,Z1814⟩,⟨Z2717,Z6053,Z2717,Z2717⟩,⟨Z3445,Z6934,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,(R Z7015 u64 64),(R u1 Z16 1)⟩,⟨Z950,Z4503,Z950,Z950⟩,⟨(R u68 Z1863 68),(R Z5369 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),Z6114,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3739,(R Z7348 u108 108),(R u65 Z206 65)⟩,⟨Z1160,Z4706,Z1160,Z1160⟩,⟨(R Z2052 u48 48),(R Z5496 u91 91),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2899,Z6305,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z424 65),Z3938,Z7582,(R u65 Z424 65)⟩,⟨Z1409,(R Z4999 u15 15),Z1409,Z1409⟩,⟨(R Z2319 u47 47),Z5695,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 Z3027 121),(R Z6492 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4277 u90 90),Z7734,(R u78 Z684 78)⟩,⟨(R u32 Z1608 32),Z5229,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2658,Z5871,Z2658,Z2658⟩,⟨(R u112 Z3302 112),Z6719,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,Z7119,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z4545,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,(R Z5406 u90 90),Z1924,Z1924⟩,⟨(R u53 (R u22 Z2760 22) 53),Z6174,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨Z281,Z3794,(R Z7433 u64 64),Z281⟩,⟨(R u22 Z1186 22),(R Z4925 u15 15),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2083,Z5528,Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R Z6346 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4077 u15 15),(R Z7638 u108 108),(R Z514 u15 15)⟩,⟨Z1471,(R Z5028 u15 15),Z1471,Z1471⟩,⟨(R u112 (R u111 Z2435 111) 112),Z5741,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3091,(R Z6531 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z736,(R Z4308 u90 90),(R (R Z7790 u64 64) u108 108),Z736⟩,⟨(R u65 Z1689 65),Z5283,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z5969,Z2678,Z2678⟩,⟨Z3352,(R Z6805 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3635,Z7196,(R u4 Z144 4)⟩,⟨(R u53 (R u22 Z1033 22) 53),Z4620,(R u53 (R u22 Z1033 22) 53),(R u53 (R u22 Z1033 22) 53)⟩,⟨Z1957,(R Z5427 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z6210,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3833,(R Z7457 u110 110),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R (R Z4946 u15 15) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5558,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u121 Z2939 121),Z6393,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4118 u15 15),(R Z7668 u108 108),(R u4 Z561 4)⟩,⟨(R u32 Z1504 32),(R Z5051 u15 15),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5810,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6597 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4352 u91 91),(R Z7842 u64 64),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1761,Z5310,Z1761,Z1761⟩,⟨Z2701,(R Z6010 u108 108),Z2701,Z2701⟩,⟨Z3413,(R Z6876 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3690,Z7276,(R u68 Z168 68)⟩,⟨(R u22 Z1100 22),Z4681,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u111 Z2005 111),(R Z5462 u91 91),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2871,Z6254,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z373 68),Z3875,(R Z7511 u64 64),(R u68 Z373 68)⟩,⟨Z1346,(R (R Z4965 u15 15) u91 91),Z1346,Z1346⟩,⟨(R u111 Z2233 111),Z5583,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6442,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4232,Z7699,(R u78 Z629 78)⟩,⟨(R u32 Z1562 32),(R Z5207 u90 90),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2601,Z5837,Z2601,Z2601⟩,⟨(R Z3233 u64 64),(R Z6652 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u22 Z869 22),Z4408,(R u22 Z869 22),(R u22 Z869 22)⟩,⟨Z1818,(R Z5334 u90 90),Z1818,Z1818⟩,⟨(R u53 Z2723 53),Z6069,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3471,(R Z6945 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,(R (R Z7030 u64 64) u108 108),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),Z4508,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1879 53),(R Z5386 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z6129,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3763,Z7381,(R u65 Z213 65)⟩,⟨Z1165,Z4720,Z1165,Z1165⟩,⟨(R u112 Z2058 112),(R Z5501 u91 91),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2903,Z6314,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z431 65),Z3970,Z7598,(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z5004 u15 15),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u111 Z2334 111),Z5701,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 Z3039 121),Z6498,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4292 u90 90),(R Z7740 u64 64),(R u78 Z692 78)⟩,⟨(R u32 Z1614 32),Z5233,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2662,Z5906,Z2662,Z2662⟩,⟨Z3317,Z6737,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,Z7126,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4552,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1933,(R Z5410 u90 90),Z1933,Z1933⟩,⟨(R u117 Z2780 117),Z6182,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3800,Z7438,(R Z306 u15 15)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R Z4931 u15 15),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u57 Z2100 57),Z5533,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z6354,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4088 u15 15),Z7643,(R Z540 u91 91)⟩,⟨Z1476,(R Z5033 u15 15),Z1476,Z1476⟩,⟨(R u111 Z2441 111),Z5747,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3100,Z6542,Z3100,Z3100⟩⟩,⟨⟨(R u111 Z741 111),(R Z4312 u90 90),(R Z7807 u64 64),(R u111 Z741 111)⟩,⟨(R u65 Z1700 65),Z5290,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,Z5977,Z2684,Z2684⟩,⟨Z3359,(R Z6828 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3644,Z7220,(R u4 Z148 4)⟩,⟨(R u117 Z1065 117),Z4636,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,(R Z5443 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2821 53),Z6226,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3841,(R Z7469 u108 108),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z4950 u15 15) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5564,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u121 Z2943 121),Z6402,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4191 u90 90),(R Z7677 u64 64),(R u68 Z574 68)⟩,⟨(R u32 (R u22 Z1511 22) 32),(R Z5055 u15 15),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5814,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3180 u64 64),(R Z6609 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4361 u91 91),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1782,(R (R Z5315 u90 90) u91 91),Z1782,Z1782⟩,⟨Z2706,Z6033,Z2706,Z2706⟩,⟨Z3420,(R Z6900 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3696,(R (R Z7286 u64 64) u108 108),(R u68 Z172 68)⟩,⟨Z1132,Z4688,Z1132,Z1132⟩,⟨Z2010,(R Z5476 u91 91),Z2010,Z2010⟩,⟨(R Z2883 u64 64),(R Z6274 u108 108),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z384,Z3879,(R Z7521 u64 64),Z384⟩,⟨Z1363,(R Z4971 u15 15),Z1363,Z1363⟩,⟨Z2250,Z5654,Z2250,Z2250⟩,⟨Z2999,Z6450,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z634 78),Z4248,(R Z7704 u64 64),(R u78 Z634 78)⟩,⟨Z1571,(R Z5213 u91 91),Z1571,Z1571⟩,⟨Z2607,Z5857,Z2607,Z2607⟩,⟨(R u111 Z3243 111),Z6668,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4420,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u4 Z1828 4),(R Z5338 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z6081 u108 108),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3488,Z6971,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,Z6986,(R u1 Z7 1)⟩,⟨Z917,Z4484,Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z5359 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R Z6100 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3729,Z7332,(R u1 Z180 1)⟩,⟨Z1146,Z4693,Z1146,Z1146⟩,⟨(R u111 Z2021 111),(R Z5482 u91 91),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2892,Z6293,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R Z7551 u64 64),(R u1 Z398 1)⟩,⟨(R u32 Z1395 32),(R Z4977 u15 15),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2266 u42 42),Z5678,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3010 57),Z6465,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z644,(R Z4257 u90 90),(R Z7722 u64 64),Z644⟩,⟨Z1599,(R Z5219 u91 91),Z1599,Z1599⟩,⟨Z2620,Z5864,Z2620,Z2620⟩,⟨Z3291,(R (R Z6686 u64 64) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,Z7071,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z4529,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z5393 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z6150 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z228,Z3783,Z7423,Z228⟩,⟨Z1177,Z4728,Z1177,Z1177⟩,⟨(R u112 Z2067 112),(R Z5506 u91 91),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2908,Z6328,Z2908,Z2908⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4060 u15 15) u90 90),(R Z7622 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5011 u15 15),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z5722,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨(R Z3073 u64 64),(R Z6513 u108 108),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4300 u90 90),(R (R Z7762 u64 64) u108 108),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5262,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2668,Z5953,Z2668,Z2668⟩,⟨Z3331,Z6768,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3614,(R Z7162 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z4605,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,(R Z5415 u90 90),Z1942,Z1942⟩,⟨(R u117 Z2787 117),Z6193,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z327,Z3823,Z7444,Z327⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z4936 u15 15),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5539,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2932 121),Z6364,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,(R Z4108 u15 15),(R Z7655 u108 108),Z546⟩,⟨Z1496,(R Z5044 u15 15),Z1496,Z1496⟩,⟨(R u111 Z2453 111),Z5802,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3105,Z6561,Z3105,Z3105⟩⟩,⟨⟨(R u111 Z747 111),(R Z4336 u91 91),(R Z7822 u64 64),(R u111 Z747 111)⟩,⟨(R u106 Z1743 106),Z5301,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2694,Z5989,Z2694,Z2694⟩,⟨Z3380,Z6839,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3677,Z7241,(R u4 Z156 4)⟩,⟨(R u22 Z1081 22),Z4645,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1977,(R Z5452 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2836 117),Z6237,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3861,(R Z7481 u108 108),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z4957 u15 15) u91 91),Z1302,Z1302⟩,⟨(R Z2210 u47 47),Z5576,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2948 57),Z6414,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4199,Z7688,(R u68 Z589 68)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5197 u90 90),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2575,Z5825,Z2575,Z2575⟩,⟨(R Z3205 u110 110),Z6630,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z843 65),Z4377,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R (R Z5323 u90 90) u91 91),Z1805,Z1805⟩,⟨Z2714,Z6045,Z2714,Z2714⟩,⟨Z3430,(R Z6916 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R Z7000 u64 64),(R u1 Z12 1)⟩,⟨Z940,Z4497,Z940,Z940⟩,⟨(R u68 Z1854 68),(R Z5364 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),Z6109,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3735,Z7344,(R u1 Z188 1)⟩,⟨Z1156,Z4701,Z1156,Z1156⟩,⟨Z2036,(R Z5487 u91 91),Z2036,Z2036⟩,⟨Z2896,Z6301,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z418 65),(R Z3910 u90 90),Z7576,(R u65 Z418 65)⟩,⟨(R u32 Z1401 32),(R Z4994 u15 15),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2302,Z5686,Z2302,Z2302⟩,⟨(R u57 Z3014 57),Z6485,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4268 u90 90),(R Z7728 u110 110),(R u78 Z680 78)⟩,⟨(R Z1603 u96 96),Z5224,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2639,Z5868,Z2639,Z2639⟩,⟨(R u112 Z3296 112),(R Z6712 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,Z7107,(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z4540,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R Z5403 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z6168 u64 64),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3789,Z7428,(R u78 Z263 78)⟩,⟨Z1181,(R (R Z4921 u15 15) u90 90),Z1181,Z1181⟩,⟨(R u112 Z2073 112),Z5523,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2914 57),Z6341,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R Z4068 u15 15),Z7634,Z493⟩,⟨Z1464,(R Z5025 u15 15),Z1464,Z1464⟩,⟨(R u112 (R u111 Z2432 111) 112),Z5728,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨(R Z3078 u64 64),Z6526,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z733,(R Z4304 u90 90),Z7780,Z733⟩,⟨(R (R u32 Z1632 32) u64 64),Z5267,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2674,Z5962,Z2674,Z2674⟩,⟨Z3339,Z6787,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,Z7190,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z4613,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1949,(R Z5420 u91 91),Z1949,Z1949⟩,⟨(R u53 Z2808 53),Z6201,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z332,Z3829,Z7454,Z332⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z4941 u15 15) u90 90),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u106 Z2171 106),Z5555,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2936 121),(R Z6381 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4115 u15 15),(R Z7663 u110 110),(R u4 Z555 4)⟩,⟨Z1500,(R Z5048 u15 15),Z1500,Z1500⟩,⟨(R u112 Z2500 112),Z5807,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6568 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 Z751 111),(R Z4347 u91 91),(R Z7832 u64 64),(R u111 Z751 111)⟩,⟨Z1750,Z5307,Z1750,Z1750⟩,⟨Z2698,Z5997,Z2698,Z2698⟩,⟨Z3386,Z6867,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3684,(R Z7247 u64 64),(R u68 Z161 68)⟩,⟨(R u22 Z1093 22),Z4676,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2001 u47 47),(R Z5458 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2847 117),Z6249,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3868,Z7501,(R u68 Z367 68)⟩,⟨Z1311,(R (R Z4962 u15 15) u91 91),Z1311,Z1311⟩,⟨(R u111 Z2228 111),Z5580,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2955 57),(R Z6429 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4212,Z7695,(R u78 Z626 78)⟩,⟨(R u32 Z1557 32),(R Z5204 u90 90),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2583,Z5833,Z2583,Z2583⟩,⟨(R Z3209 u110 110),Z6646,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z854 65),Z4392,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R Z5328 u90 90),Z1815,Z1815⟩,⟨Z2718,Z6057,Z2718,Z2718⟩,⟨Z3446,Z6935,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z7020,(R u1 Z18 1)⟩,⟨Z956,Z4504,Z956,Z956⟩,⟨Z1871,(R Z5370 u90 90),Z1871,Z1871⟩,⟨(R u117 Z2744 117),Z6117,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3741,(R Z7349 u110 110),(R u65 Z207 65)⟩,⟨Z1161,Z4708,Z1161,Z1161⟩,⟨Z2053,(R Z5497 u91 91),Z2053,Z2053⟩,⟨Z2900,Z6306,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z427 65),Z3942,Z7586,(R u65 Z427 65)⟩,⟨(R u32 Z1412 32),(R Z5000 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2320,Z5696,Z2320,Z2320⟩,⟨(R u121 Z3028 121),Z6493,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4280 u90 90),Z7735,(R u78 Z686 78)⟩,⟨(R u32 Z1609 32),Z5230,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2659,Z5872,Z2659,Z2659⟩,⟨(R u112 Z3304 112),Z6720,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,Z7122,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4547,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1925,(R Z5407 u90 90),Z1925,Z1925⟩,⟨(R u53 Z2761 53),Z6177,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z291,Z3795,Z7434,Z291⟩,⟨(R u32 Z1191 32),(R Z4926 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),Z5529,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),(R Z6348 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4079 u15 15),(R Z7639 u110 110),(R Z515 u15 15)⟩,⟨Z1472,(R Z5030 u15 15),Z1472,Z1472⟩,⟨(R u112 (R u111 Z2436 111) 112),Z5743,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3093,Z6533,Z3093,Z3093⟩⟩,⟨⟨Z737,(R Z4309 u90 90),(R (R Z7793 u64 64) u110 110),Z737⟩,⟨(R u65 Z1692 65),Z5284,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,Z5970,Z2679,Z2679⟩,⟨Z3353,Z6807,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3637,(R Z7197 u108 108),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),Z4625,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,(R Z5428 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2818 53),(R Z6213 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3835,(R Z7460 u64 64),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R (R Z4947 u15 15) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5560,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u121 Z2940 121),Z6394,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4119 u15 15),(R Z7669 u110 110),(R u4 Z563 4)⟩,⟨(R u22 Z1505 22),(R Z5052 u15 15),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5811,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6598 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4356 u91 91),(R (R (R Z7845 u64 64) u108 108) u110 110),(R u78 Z785 78)⟩,⟨Z1765,Z5311,Z1765,Z1765⟩,⟨Z2703,Z6021,Z2703,Z2703⟩,⟨Z3415,(R (R Z6877 u64 64) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3691,(R Z7277 u64 64),(R u68 Z169 68)⟩,⟨(R u22 Z1101 22),Z4683,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2007,(R Z5463 u91 91),Z2007,Z2007⟩,⟨Z2878,Z6261,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),Z3876,Z7512,(R u68 Z377 68)⟩,⟨Z1347,(R Z4967 u15 15),Z1347,Z1347⟩,⟨(R u111 Z2234 111),Z5584,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2977 121),(R Z6446 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4240,(R Z7700 u108 108),(R u78 Z631 78)⟩,⟨Z1564,(R Z5208 u91 91),Z1564,Z1564⟩,⟨Z2602,Z5854,Z2602,Z2602⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6654 u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u22 Z875 22),Z4409,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u4 Z1822 4),(R Z5335 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z6073,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3472,(R Z6958 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7036 u64 64),(R u65 Z25 65)⟩,⟨(R Z968 u91 91),Z4509,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1885 53),(R Z5387 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),Z6130,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3775,Z7404,(R u65 Z214 65)⟩,⟨Z1167,Z4721,Z1167,Z1167⟩,⟨Z2059,(R Z5502 u91 91),Z2059,Z2059⟩,⟨Z2904,Z6317,Z2904,Z2904⟩⟩,⟨⟨Z436,(R Z4055 u15 15),Z7599,Z436⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z5006 u15 15),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u111 Z2336 111),Z5704,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R Z3050 u91 91),Z6501,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4293 u90 90),(R Z7747 u64 64),(R u78 Z695 78)⟩,⟨(R u32 Z1617 32),Z5234,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2663,Z5910,Z2663,Z2663⟩,⟨Z3319,Z6749,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,(R Z7127 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4589,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,(R Z5411 u90 90),Z1935,Z1935⟩,⟨(R u117 Z2781 117),Z6185,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z310,Z3801,(R Z7439 u108 108),Z310⟩,⟨(R u32 Z1202 32),(R Z4932 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2102 57),Z5534,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z6357,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z541,(R Z4092 u15 15),Z7646,Z541⟩,⟨Z1478,(R Z5034 u15 15),Z1478,Z1478⟩,⟨(R u111 Z2442 111),Z5748,(R u111 Z2442 111),(R u111 Z2442 111)⟩,⟨(R Z3101 u108 108),Z6545,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z742,(R Z4316 u91 91),(R (R Z7811 u64 64) u108 108),Z742⟩,⟨Z1712,Z5291,Z1712,Z1712⟩,⟨Z2689,Z5981,Z2689,Z2689⟩,⟨Z3372,Z6829,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3645,(R Z7226 u64 64),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),Z4637,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u110 110),(R Z5445 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2822 53),(R Z6230 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3854,Z7472,(R u4 Z346 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4951 u15 15) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2189,Z5565,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z6405,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4192 u90 90),(R Z7680 u108 108),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),(R Z5056 u15 15),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5815,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3181 u64 64),(R Z6613 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4364 u91 91),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1787,(R (R Z5316 u90 90) u91 91),Z1787,Z1787⟩,⟨Z2707,Z6034,Z2707,Z2707⟩,⟨Z3422,Z6904,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3719,(R (R Z7289 u64 64) u110 110),(R u68 Z173 68)⟩,⟨Z1134,Z4689,Z1134,Z1134⟩,⟨(R u111 Z2011 111),(R Z5477 u91 91),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2884 u64 64),(R Z6277 u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z387,Z3880,(R Z7530 u64 64),Z387⟩,⟨Z1364,(R Z4973 u15 15),Z1364,Z1364⟩,⟨Z2252,Z5659,Z2252,Z2252⟩,⟨(R u57 Z3000 57),Z6453,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4249,(R Z7711 u64 64),(R u78 Z635 78)⟩,⟨(R Z1579 u15 15),(R Z5214 u91 91),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2608,Z5859,Z2608,Z2608⟩,⟨(R u111 Z3245 111),(R Z6672 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R Z913 u86 86),Z4469,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5339 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z6082 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3489,(R Z6981 u64 64),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34698 ok34698)
