import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s40618 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 846777896021721124) (lf 90117)) (node (lf 99517413531813) (lf 1135007170716205110) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 9297978767246163886132) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479638) (lf 1022439171270885398) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1646737) (lf 3342661) (lf 140750643232836) (lf 1646737)) (node (lf 11068532859376786292772) (lf 126452763508820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893214411) (lf 8265123229802647207990) (lf 13893214411) (lf 13893214411)) (node (lf 1044962122311188646) (lf 1022424879364341808) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112869908) (lf 102266661453876) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 101553310987325458780586000) (lf 1144027563506171982) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140753327947984) (lf 124809469722718) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 14698111123) (lf 16912449543) (lf 14698111123) (lf 14698111123)) (node (lf 466969) (lf 138553095848026) (lf 466969) (lf 466969)) (node (lf 794709) (lf 16845865059) (lf 794709) (lf 794709)) (node (lf 208915598884972) (lf 1153025968144105492) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1204359) (lf 3195173) (lf 882808892198256678) (lf 1204359)) (node (lf 15503532199) (lf 1135009369605242938) (lf 15503532199) (lf 15503532199)) (node (lf 918844288368394372) (lf 8412643138097551884340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345474257) (lf 1044959918455324698) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624254603) (lf 3375445) (lf 1153043563148984382) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 1144031962157006934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386380) (lf 7896134307331279798330) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909421) (lf 124809335210040) (lf 909421) (lf 909421))) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (node (lf 6936804533563976614036) (lf 123157516910646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 981902372551442516) (lf 15101206729) (lf 15101206729)) (node (lf 2056439) (lf 1153022669072302092) (lf 2056439) (lf 2056439))) (node (node (lf 14832607387) (lf 963864887183458348) (lf 14832607387) (lf 14832607387)) (node (lf 94905178124557991190806554) (lf 8412526040109193527340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350219) (lf 124809334849548) (lf 122610379350219) (lf 122610379350219)) (node (lf 115457101795695841518534718) (lf 1153025968278323222) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1220741) (lf 3260721) (lf 990896383437815856) (lf 1220741)) (node (lf 7046832169) (lf 1135019265209892940) (lf 7046832169) (lf 7046832169)) (node (lf 118211393151171) (lf 8486484157588052852788) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859779) (lf 1044959918857977888) (lf 1859779) (lf 1859779))) (node (node (lf 13758734477) (lf 3539291) (lf 140752388325470) (lf 13758734477)) (node (lf 104465014505614) (lf 1144037459715145824) (lf 104465014505614) (lf 104465014505614)) (node (lf 8707854107422429315212) (lf 9298140900131284402234) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 14765490275) (lf 1859755) (lf 1859755))) (node (node (lf 118207768879251) (lf 12214902838) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 13690896460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704933445) (lf 1144039658134208596) (lf 5704933445) (lf 5704933445)) (node (lf 1040503) (lf 6789122473134578204686) (lf 1040503) (lf 1040503))) (node (node (lf 990895282853150860) (lf 98964972666932) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139100906021037) (lf 8043699245025388494892) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832853197) (lf 140752723230734) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 6789194540624220913696) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204817) (lf 3506491) (lf 1153025970560024632) (lf 204817)) (node (lf 3959775267) (lf 1135020364117164037) (lf 3959775267) (lf 3959775267)) (node (lf 663625) (lf 918834385179476022) (lf 663625) (lf 663625)) (node (lf 9003056068993060733092) (lf 1022413883576811558) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957261) (lf 3457383) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 1144052852273938439) (lf 3959840803) (lf 3959840803)) (node (lf 122609573945487) (lf 8265105227498765598796) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 1022425980218163268) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 1106004) (lf 3825475609) (lf 3825475609)) (node (lf 7010591510958326464662) (lf 14362001492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 8486511200076538052698) (lf 122609976533143) (lf 122609976533143)) (node (lf 974953) (lf 140752253468686) (lf 974953) (lf 974953))) (node (node (lf 12013838499) (lf 918834388467810358) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044470) (lf 9371909854331165917228) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364451407) (lf 1022439171136667668) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 7674701306558673305632) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3195163) (lf 1153022670682914852) (lf 548871)) (node (lf 8412526037914533249156) (lf 1144014369970962486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 8043618184630142189620) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1022407285701640218) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767374980) (lf 3293511) (lf 999913479102775376) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 139646433132549) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 9371954895824997842998) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498697) (lf 1044959919931719728) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5570224147) (lf 3473785) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740181) (lf 117659824472116) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644407632368042000) (lf 9371909873022863589454) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140753059315888) (lf 17181728988) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 120409073868947) (lf 17046683655) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717040857256) (lf 138553498501216) (lf 101717040857256) (lf 101717040857256)) (node (lf 794697) (lf 1022401787203895308) (lf 794697) (lf 794697)) (node (lf 141304224522429) (lf 1153043560330412052) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335435) (lf 3162407) (lf 1153030367398641702) (lf 1335435)) (node (lf 127005875298467) (lf 1144016568994218042) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026932878649892996) (lf 963869282075836468) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1153045214564942032) (lf 1022408385615937568) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476885643) (lf 3539285) (lf 1153030369411907652) (lf 11476885643)) (node (lf 11879669927) (lf 1035947770123173978) (lf 11879669927) (lf 11879669927)) (node (lf 114912724082829) (lf 963872580610719802) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 140749837197368) (lf 909411) (lf 909411))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 139650191573046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 1135024762163740756) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1153025967607234572) (lf 2056419) (lf 2056419))) (node (node (lf 12684894349) (lf 1035922481221517356) (lf 12684894349) (lf 12684894349)) (node (lf 103916399648923) (lf 7600878308063751618604) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066955) (lf 140754333827084) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061709118619870) (lf 1153035863883120662) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 122887) (lf 3391797) (lf 1153035865627951152) (lf 122887)) (node (lf 12416524455) (lf 1144026464464650316) (lf 12416524455) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 9298167918430513791028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 1022413883442593828) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9961593089371192508422) (lf 3318163) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369121227708629008) (lf 1135032459483644004) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 44535523106831) (lf 9371954898024021098554) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 127555966140515) (lf 1941613) (lf 1941613))) (node (node (lf 963853893275631750) (lf 12483338298) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015777091735) (lf 125358016593996) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 8265123247394833252438) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 1153018271159943182) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297089471455625232) (lf 981883683739484212) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091061) (lf 9298086849239174463532) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 1022407285298987028) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 1153018272367902752) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598057) (lf 3408193) (lf 990906279579484216) (lf 598057)) (node (lf 11611234467) (lf 1144027563506122759) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 7896134305132256542774) (lf 14027399367) (lf 14027399367)) (node (lf 61029942616103) (lf 1022424878693253158) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9731956877) (lf 3342697) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 102266124582956) (lf 12550840499) (lf 12550840499)) (node (lf 122609439662223) (lf 8486484170782192386124) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906480301) (lf 1044959921273897028) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805780631) (lf 14362402902) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651826838) (lf 15435874388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 9371972930014716657754) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1024123) (lf 6789077440436839301140) (lf 1024123) (lf 1024123))) (node (node (lf 55528894275619) (lf 100064484294710) (lf 55528894275619) (lf 55528894275619)) (node (lf 3825606689) (lf 9371927868729675431980) (lf 3825606689) (lf 3825606689)) (node (lf 123710025195735) (lf 1022401787874983958) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 7305793446681575456800) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 1153025969217847332) (lf 286739)) (node (lf 56628540137507) (lf 927843786880041018) (lf 56628540137507) (lf 56628540137507)) (node (lf 46734412161093) (lf 918833285667848244) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 1022418280818081818) (lf 6510223393) (lf 6510223393))) (node (node (lf 2885787659) (lf 3457357) (lf 1044957171957956702) (lf 2885787659)) (node (lf 97318390243469) (lf 981902375571374166) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 7600977394952135344186) (lf 14698504331) (lf 14698504331)) (node (lf 7047258153) (lf 124807187726392) (lf 7047258153) (lf 7047258153))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448521) (lf 9371927887421373104206) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 140754334498910) (lf 811059) (lf 811059))) (node (node (lf 10805797005) (lf 837764097616855084) (lf 10805797005) (lf 10805797005)) (node (lf 101716906541208) (lf 139653278580836) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909905947) (lf 1022413881831981068) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513899808129212) (lf 846773497035620374) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597603) (lf 3309863) (lf 990893084902883376) (lf 1597603)) (node (lf 2751782949) (lf 963882479503720524) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 1035926877187506228) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153045214564843680) (lf 103364831240224) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 42334217707533) (lf 3277145) (lf 1153035867104346182) (lf 42334217707533)) (node (lf 11879637135) (lf 1026943867054456839) (lf 11879637135) (lf 11879637135)) (node (lf 121510062301325) (lf 1144016568389894202) (lf 121510062301325) (lf 121510062301325)) (node (lf 811083) (lf 104466221916222) (lf 811083) (lf 811083))) (node (node (lf 810731505810817156) (lf 125353386082309) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170178103) (lf 117660227125306) (lf 65425170178103) (lf 65425170178103)) (node (lf 6107586627) (lf 1035947767908483156) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 1153043559793541132) (lf 1859763) (lf 1859763))) (node (node (lf 14832279693) (lf 1144008872278605868) (lf 14832279693) (lf 14832279693)) (node (lf 9224227824150620029082) (lf 7527109346167288709164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1022418280012775438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1148555360443547838) (lf 1153018271965249562) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1171591) (lf 3359031) (lf 882808893406216248) (lf 1171591)) (node (lf 15637749925) (lf 113258758045774) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 9371981916323250487348) (lf 1646665) (lf 1646665)) (node (lf 13134568224772871192612) (lf 1022421580024102948) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 927820697673220230) (lf 3375461) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686313) (lf 1144039658738401380) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465414) (lf 9371873843126332932172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 17181409403) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 13691297868) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 13825114190) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054855) (lf 8412724221582542372950) (lf 6376054855) (lf 6376054855)) (node (lf 7986798647) (lf 140750105985038) (lf 7986798647) (lf 7986798647))) (node (node (lf 1335331) (lf 1035926879268028468) (lf 1335331) (lf 1335331)) (node (lf 4228341815) (lf 1008900880974118956) (lf 4228341815) (lf 4228341815)) (node (lf 53332690034775) (lf 1022418280415428628) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 8191183119025716002848) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384583) (lf 3359043) (lf 140752253812792) (lf 1384583)) (node (lf 1532075) (lf 119855827861588) (lf 1532075) (lf 1532075)) (node (lf 15638077641) (lf 9371873831031705026614) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798918) (lf 138003474595878) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456909) (lf 3457387) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 117659287601196) (lf 12282388643) (lf 12282388643)) (node (lf 999913480378695822) (lf 9371954907919625748556) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 15906709713) (lf 1022439174492110918) (lf 15906709713) (lf 15906709713))) (node (node (lf 12416458905) (lf 15033475168) (lf 12416458905) (lf 12416458905)) (node (lf 3825655861) (lf 123159664394326) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 9298185957018279116896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 846777894947979284) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 981884783251111990) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969377509408) (lf 9371972904725949218860) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 140202833862871) (lf 1022413882503069718) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178773) (lf 990906277968871456) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3359011) (lf 1153049058962374692) (lf 1204357)) (node (lf 10847144912192706764806) (lf 981886982408585274) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 97926681079912863791333380) (lf 9298077846437966217268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 1022425977399590938) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5033385995) (lf 3211601) (lf 1153030369009254462) (lf 5033385995)) (node (lf 103915460010125) (lf 1035945570965700694) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 8412634134196832010298) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 1022425979412856888) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 113261912113206) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 8486529207877977800782) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056437) (lf 7231862344203410636812) (lf 2056437) (lf 2056437))) (node (node (lf 12684845205) (lf 94563637493765) (lf 12684845205) (lf 12684845205)) (node (lf 11585104751532957909034) (lf 7527082324569524437036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844702937114) (lf 124807187365900) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529118) (lf 7674674279463350894614) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 172037) (lf 3440941) (lf 999902483181191216) (lf 172037)) (node (lf 3288670245) (lf 1026932871938015239) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 8412679166894570913844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811075) (lf 1022425977802244128) (lf 811075) (lf 811075))) (node (node (lf 9887797121270329483268) (lf 3391835) (lf 999920077514719312) (lf 9887797121270329483268)) (node (lf 104465417191590) (lf 1135030260460388448) (lf 104465417191590) (lf 104465417191590)) (node (lf 8707854109071898132676) (lf 9298122885732774887482) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941731) (lf 108864268427334) (lf 1941731) (lf 1941731))) (node (node (lf 84023517546404981246148614) (lf 12080021509) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 126456320278586) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 1135030259721961556) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 6789077437138304417806) (lf 16980549813) (lf 16980549813))) (node (node (lf 990879889287708812) (lf 837768495663366196) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 103916399665325) (lf 8264979109117012951084) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890977997) (lf 1022425976594284558) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050849) (lf 1153025968546758682) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 204807) (lf 3359035) (lf 140750106329144) (lf 204807)) (node (lf 1400875) (lf 1008919575289135182) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 837769591886659638) (lf 7047028807) (lf 7047028807)) (node (lf 128108474179749) (lf 124809335046180) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473615) (lf 3506533) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 1144040757645852677) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945547) (lf 1035940071327039564) (lf 122609573945547) (lf 122609573945547)) (node (lf 2072813) (lf 1022439173955239998) (lf 2072813) (lf 2072813))) (node (node (lf 204823) (lf 13825531982) (lf 204823) (lf 204823)) (node (lf 105015642742935) (lf 125358150811726) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 8486529212276024311894) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783927) (lf 1153030365788028942) (lf 17114783927) (lf 17114783927))) (node (node (lf 3422904355) (lf 1135006071204577332) (lf 3422904355) (lf 3422904355)) (node (lf 12819325111) (lf 1144008871808499756) (lf 12819325111) (lf 12819325111)) (node (lf 69825498701911) (lf 1022424877485293588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 120958896832544) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384581) (lf 3195205) (lf 140750240579646) (lf 1384581)) (node (lf 1417261) (lf 125351037140997) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 8265105215404137693238) (lf 6107537483) (lf 6107537483)) (node (lf 128108608413863) (lf 140754334040102) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 126455380754476) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 963883575726997582) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248886993) (lf 124809335406672) (lf 17248886993) (lf 17248886993))) (node (node (lf 50031738707979) (lf 15436128358) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825639465) (lf 139652339056726) (lf 3825639465) (lf 3825639465)) (node (lf 794711) (lf 9298194966416557129828) (lf 794711) (lf 794711)) (node (lf 2072701) (lf 882808890990297108) (lf 2072701) (lf 2072701))) (node (node (lf 125905424130211) (lf 1026920779659116598) (lf 125905424130211) (lf 125905424130211)) (node (lf 97322144410151951708749891) (lf 819754093865517108) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612367) (lf 1022424877619511318) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326229) (lf 1153043561135718432) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 7231952429390097743908) (lf 155653)) (node (lf 125906229502117) (lf 1144014369366392837) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 9371765743541136310324) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479630) (lf 1044959918186889238) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1384601) (lf 3162439) (lf 120959568150598) (lf 1384601)) (node (lf 11068532859376786292748) (lf 126452897726548) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13758980291) (lf 8412724203990356328502) (lf 13758980291) (lf 13758980291)) (node (lf 1108012517094375590) (lf 1022425978875985968) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3422724115) (lf 3408249) (lf 3422724115) (lf 3422724115)) (node (lf 1387137825643986964) (lf 112162266251316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396576851988690042896) (lf 8043744299713359953998) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140753327947952) (lf 138003609256030) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 12550627467) (lf 16912539772) (lf 12550627467) (lf 12550627467)) (node (lf 101717107974313) (lf 139652607492186) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510256153) (lf 1022395190134030348) (lf 6510256153) (lf 6510256153)) (node (lf 208915598884972) (lf 1153030366190682132) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1335431) (lf 3227941) (lf 140750106181670) (lf 1335431)) (node (lf 127005875314855) (lf 1144016568389681157) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 8486430114392524308532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 140752723329050) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403045515) (lf 3424597) (lf 1153049060707205182) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 1008926172224684122) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 8265069188806141919290) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893027) (lf 120958628094008) (lf 893027) (lf 893027))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 125356540198966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206673) (lf 1008923970718318676) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 120958896668684) (lf 2023651) (lf 2023651))) (node (node (lf 10805747853) (lf 963864887317676076) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559979) (lf 8486313016404165951532) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350171) (lf 1022439170599796748) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358953183) (lf 1153029266813255702) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1351813) (lf 3309873) (lf 1153025970023153712) (lf 1351813)) (node (lf 7046897705) (lf 1135019264605519879) (lf 7046897705) (lf 7046897705)) (node (lf 127007486173379) (lf 9371927873127721943092) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859747) (lf 140752723378208) (lf 1859747) (lf 1859747))) (node (node (lf 7527046280383705464964) (lf 3162463) (lf 140753059414120) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1035953267547095140) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 8412724206189379584058) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056395) (lf 15235514556) (lf 2056395) (lf 2056395))) (node (node (lf 118209782161559) (lf 12214255623) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091763) (lf 117661435084876) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704933397) (lf 1135033558256894036) (lf 5704933397) (lf 5704933397)) (node (lf 974951) (lf 1153009475066789902) (lf 974951) (lf 974951))) (node (node (lf 1318945) (lf 98961684070407) (lf 1318945) (lf 1318945)) (node (lf 16980091067) (lf 8265060173910305767468) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 140754333843470) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 7674638256163890004000) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335889) (lf 3522875) (lf 990899682509619256) (lf 335889)) (node (lf 3959775243) (lf 1135020364721520718) (lf 3959775243) (lf 3959775243)) (node (lf 7047094345) (lf 8265060179407863906358) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 1022418281623388198) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288604689) (lf 3178857) (lf 3288604689) (lf 3288604689)) (node (lf 3959840787) (lf 1144052852877934716) (lf 3959840787) (lf 3959840787)) (node (lf 122609439695047) (lf 8486466156383682871372) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676909) (lf 1022431477776384068) (lf 15906676909) (lf 15906676909))) (node (node (lf 270361) (lf 14362001413) (lf 270361) (lf 270361)) (node (lf 9076653869361651925158) (lf 14630469716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 9298167939321234718810) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986815033) (lf 1153043559927758862) (lf 7986815033) (lf 7986815033))) (node (node (lf 12013854883) (lf 918834388602028086) (lf 12013854883) (lf 12013854883)) (node (lf 4228325425) (lf 8265123224305089069100) (lf 4228325425) (lf 4228325425)) (node (lf 69825364418639) (lf 1044959918052671508) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 990896382364074016) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 120958896865316) (lf 155659)) (node (lf 8412526040113556504708) (lf 918836587491065914) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128323) (lf 8264979113515059462196) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510338129) (lf 1022408385213284378) (lf 6510338129) (lf 6510338129))) (node (node (lf 1138699) (lf 3342663) (lf 140751448539216) (lf 1138699)) (node (lf 97318390292621) (lf 139646903238740) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 9371972910223507357750) (lf 14698537163) (lf 14698537163)) (node (lf 7047274569) (lf 140752723509296) (lf 7047274569) (lf 7047274569))) (node (node (lf 3422773267) (lf 3539321) (lf 3422773267) (lf 3422773267)) (node (lf 103915996995749) (lf 119858847760436) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085573325) (lf 8265123242996786741326) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 17181925596) (lf 974947) (lf 974947))) (node (node (lf 120409073868939) (lf 17046757502) (lf 120409073868939) (lf 120409073868939)) (node (lf 101717040857240) (lf 139653010145376) (lf 101717040857240) (lf 101717040857240)) (node (lf 794649) (lf 1022405085738827788) (lf 794649) (lf 794649)) (node (lf 9445872513900345131228) (lf 6789122477532624715798) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597579) (lf 3211559) (lf 8191291208715307974694) (lf 1597579)) (node (lf 15503646887) (lf 927853682484691020) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 981883680853753908) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 1022413883174158368) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13624369291) (lf 3178841) (lf 1153035866970128452) (lf 13624369291)) (node (lf 12819243179) (lf 1135026961187028997) (lf 12819243179) (lf 12819243179)) (node (lf 112713566560397) (lf 981886979388637242) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007727) (lf 140752723574840) (lf 1007727) (lf 1007727))) (node (node (lf 10182981059645284720644) (lf 3539327) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424645268) (lf 112162668904506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107603027) (lf 1144031961552699476) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 1153029266142167052) (lf 2056403) (lf 2056403))) (node (node (lf 14832377997) (lf 1035922481355735084) (lf 14832377997) (lf 14832377997)) (node (lf 103916399583387) (lf 819749695819005996) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 1022405085873045518) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061709118619838) (lf 999920073622405142) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 188423) (lf 3424565) (lf 140752253747248) (lf 188423)) (node (lf 15637749927) (lf 1144026463994478599) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 9371954894725486215220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134568226422340206660) (lf 1022418281489170468) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1216014781417381894) (lf 3408225) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1450157) (lf 1144039658134208517) (lf 1450157) (lf 1450157)) (node (lf 61029271347279) (lf 9371972912422530613306) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389501029) (lf 127558584074344) (lf 8389501029) (lf 8389501029))) (node (node (lf 7896026202252887867526) (lf 12482723847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 126457528238156) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 8412697199984778100822) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 1153022669206519822) (lf 8523800663) (lf 8523800663))) (node (node (lf 15100813465) (lf 1008905279020367877) (lf 15100813465) (lf 15100813465)) (node (lf 16980091053) (lf 9371873825534146887724) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1022408384810631188) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 7305739403486046912544) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3440961) (lf 8191291218610912624696) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 1144027564110495822) (lf 12550774955) (lf 12550774955)) (node (lf 15638012103) (lf 8265069186607118663734) (lf 15638012103) (lf 15638012103)) (node (lf 65427989127239) (lf 1022425978204897318) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10805715087) (lf 3359083) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 112161729380396) (lf 12148170915) (lf 12148170915)) (node (lf 999913480378728646) (lf 9371927886321861476428) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8523735143) (lf 140752723673156) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 14630821978) (lf 12416393367) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 16912449620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 9371981937213971415130) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 29140078370853) (lf 100064618512438) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926021652528) (lf 9298167914032467279916) (lf 175926021652528) (lf 175926021652528)) (node (lf 123710025195727) (lf 1022405086409916438) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 8560172043696106668064) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 1153030367264423972) (lf 548899)) (node (lf 10846928731713944436742) (lf 102263507550266) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 55531042054213) (lf 8043699249423435006004) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457250336) (lf 103364428587034) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1812062219) (lf 3490125) (lf 140752388063326) (lf 1812062219)) (node (lf 130304007577765) (lf 1008923973335646294) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 918836584202731578) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282128667113555558440) (lf 103366442049592) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206735) (lf 8412724217184495861838) (lf 15101206735) (lf 15101206735)) (node (lf 679987) (lf 140753059471464) (lf 679987) (lf 679987))) (node (node (lf 12684894363) (lf 918828890909671468) (lf 12684894363) (lf 12684894363)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 828739303894351884) (lf 52232909840411) (lf 52232909840411)) (node (lf 9335178535360133824700) (lf 1153018271696814102) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 8560118009296671146032) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 981896874993221637) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 1144013269855010868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214430625952) (lf 124807187529760) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9887652990688889487364) (lf 3293529) (lf 999920076843630662) (lf 9887652990688889487364)) (node (lf 12819243151) (lf 1135030259721961477) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323533) (lf 8043744288718243676218) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 124807321976894) (lf 811051) (lf 811051))) (node (node (lf 1237015) (lf 11543085061) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 119859250413626) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586579) (lf 1144034160575987796) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 990873291411587086) (lf 1728691) (lf 1728691))) (node (node (lf 14832607381) (lf 1144008871808172039) (lf 14832607381) (lf 14832607381)) (node (lf 9224227824150619963546) (lf 7600896322462261133356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 103363623280654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249067261) (lf 990893083426488346) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1237127) (lf 3408183) (lf 120958897029176) (lf 1237127)) (node (lf 12416589993) (lf 963883579015348302) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 9372080995515052818484) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132901) (lf 1022424878559035428) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1187857) (lf 3391845) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1135033558861054054) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 963882476215369804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 17181925564) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910037) (lf 13690830855) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841255) (lf 117661569302606) (lf 105015642841255) (lf 105015642841255)) (node (lf 7986733143) (lf 8486511197877514797142) (lf 7986733143) (lf 7986733143)) (node (lf 7986667575) (lf 1153025967741452302) (lf 7986667575) (lf 7986667575))) (node (node (lf 2617548835) (lf 1035926879402246196) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 1026915279752036396) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034767) (lf 103364025933844) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 8560118000500578123808) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646727) (lf 3391811) (lf 1153043562746331192) (lf 1646727)) (node (lf 1400971) (lf 123151745449989) (lf 1400971) (lf 1400971)) (node (lf 1044949476249747652) (lf 981884780365381686) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108203214782563847118798886) (lf 1022439172344627238) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 119858310889516) (lf 12282388627) (lf 12282388627)) (node (lf 999912930287337614) (lf 9371972922318135263308) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248919761) (lf 1044959921408114758) (lf 17248919761) (lf 17248919761))) (node (node (lf 828750302635278484) (lf 15033491552) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825655849) (lf 125358687682646) (lf 3825655849) (lf 3825655849)) (node (lf 6510272597) (lf 9371972933313251541088) (lf 6510272597) (lf 6510272597)) (node (lf 2089211) (lf 7231952420594004721684) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 981884783385329718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175925618933792) (lf 9371981911925203976236) (lf 175925618933792) (lf 175925618933792)) (node (lf 140202833862863) (lf 1022418280549646358) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 1153035864554209312) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3424547) (lf 6789194543922755797030) (lf 1335429)) (node (lf 10847144912192639614982) (lf 1008908577555300357) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 9371864822732938641460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490641) (lf 1022431474957811738) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9597722763) (lf 3244369) (lf 8191291221909447508030) (lf 9597722763)) (node (lf 130303739076749) (lf 1035945571099918422) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 9298077849736501100602) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 936849884207251512) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 12214501430) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 9298194954321929224270) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 1153018271025725452) (lf 2007267) (lf 2007267))) (node (node (lf 14832328853) (lf 94566926155820) (lf 14832328853) (lf 14832328853)) (node (lf 11585104751532957909018) (lf 810742496564248620) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696388194831515674) (lf 1022424876948422668) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 990893083158052886) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 303109) (lf 3457325) (lf 1044938479454978096) (lf 303109)) (node (lf 3825541157) (lf 1035940073407561804) (lf 3825541157) (lf 3825541157)) (node (lf 113812943986883) (lf 9371909858729212428340) (lf 113812943986883) (lf 113812943986883)) (node (lf 811043) (lf 1022431475360464928) (lf 811043) (lf 811043))) (node (node (lf 11610988683) (lf 3440987) (lf 140752254009424) (lf 11610988683)) (node (lf 96768433111182) (lf 1144037459110920197) (lf 96768433111182) (lf 96768433111182)) (node (lf 8117504253868195217548) (lf 9371909862027747311674) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 124807858847814) (lf 1941707) (lf 1941707))) (node (node (lf 10256777044238889312262) (lf 12080685108) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 93696104730989123407855638) (lf 138550948364346) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569923) (lf 1144037459110920276) (lf 14698569923) (lf 14698569923)) (node (lf 16443547829) (lf 846759202847375374) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282853200020) (lf 918833288956182580) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12685107381) (lf 9371783753541599313964) (lf 12685107381) (lf 12685107381)) (node (lf 139103322218715) (lf 1022431474152505358) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304291885280) (lf 1153029267081691162) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 335879) (lf 3391803) (lf 7674701319752812838968) (lf 335879)) (node (lf 3020251171) (lf 1026933973664432206) (lf 3020251171) (lf 3020251171)) (node (lf 5436416069) (lf 8264979114614571089974) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 1022439172210409508) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5435957263) (lf 3539301) (lf 5435957263) (lf 5435957263)) (node (lf 3557187603) (lf 1144040757645852679) (lf 3557187603) (lf 3557187603)) (node (lf 114912858300559) (lf 1135019264605585484) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941709) (lf 1044959920871243838) (lf 1941709) (lf 1941709))) (node (node (lf 2214797333) (lf 688133) (lf 2214797333) (lf 2214797333)) (node (lf 135802505322663) (lf 126457662455886) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 9298185951520720978006) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 990906276760911886) (lf 16577781975) (lf 16577781975))) (node (node (lf 87650737709102135901454371) (lf 1144013270325116980) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140200551866551) (lf 8043744281021662281772) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701903) (lf 1022425976996937748) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 999902482107449376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646725) (lf 3227973) (lf 936856487249707076) (lf 1646725)) (node (lf 24741897609229) (lf 125353251864660) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107553867) (lf 8412679167994082541622) (lf 6107553867) (lf 6107553867)) (node (lf 135805189808295) (lf 1022418282294476848) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 138550008840236) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 981897974504915022) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248886961) (lf 1022439175163199568) (lf 17248886961) (lf 17248886961))) (node (node (lf 1270046982567772170) (lf 15435874311) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825639449) (lf 123159932829786) (lf 3825639449) (lf 3825639449)) (node (lf 712777) (lf 9371981942711529554020) (lf 712777) (lf 712777)) (node (lf 208915598884972) (lf 120958896734228) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 99517413499043) (lf 1035927978779656246) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 7896026217641687826484) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579599) (lf 1022425977131155478) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162391) (lf 1153012775078117412) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 990893084097576996) (lf 90119)) (node (lf 6641602578041397330052) (lf 1144014369836744758) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161633475) (lf 7527109350565335220276) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621446862) (lf 140752723296278) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 1646745) (lf 3227975) (lf 140750777450566) (lf 1646745)) (node (lf 11068532857727317475340) (lf 138547391594580) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698520779) (lf 8486511180285328752694) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 1022431476434206768) (lf 1908841) (lf 1908841))) (node (node (lf 5570207763) (lf 3424633) (lf 5570207763) (lf 5570207763)) (node (lf 1387139475112755220) (lf 113261777895476) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12396644407632502292496) (lf 8265105228598277226574) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 129757943038128) (lf 127558584336488) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 14698111115) (lf 17046683653) (lf 14698111115) (lf 14698111115)) (node (lf 101717107974297) (lf 125359358771296) (lf 101717107974297) (lf 101717107974297)) (node (lf 696393) (lf 1022398488668962828) (lf 696393) (lf 696393)) (node (lf 25502392428) (lf 990906277163565076) (lf 25502392428) (lf 25502392428)))) (node (node (node (lf 1597575) (lf 3260709) (lf 1153025969352065062) (lf 1597575)) (node (lf 12282290339) (lf 1144016568860000314) (lf 12282290339) (lf 12282290339)) (node (lf 1026930679425286276) (lf 9298086853637220974644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474209) (lf 140754333941786) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 11476787339) (lf 3473749) (lf 7674737355146901635140) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 1008926172358901850) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 8412643141396086767674) (lf 114912724082885) (lf 114912724082885)) (node (lf 893003) (lf 138003474743352) (lf 893003) (lf 893003))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 126456051843126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8265082710607389065360) (lf 1026938369496236116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023635) (lf 999902480765272076) (lf 2023635) (lf 2023635))) (node (node (lf 12684894357) (lf 981879285692973100) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559963) (lf 9371756731943835041836) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439179) (lf 1044959917515800588) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304358756543) (lf 990900779739562006) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1613957) (lf 3162419) (lf 1153029268558086192) (lf 1613957)) (node (lf 11342766245) (lf 1135019265344110668) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 8412724202890844700724) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 140754333990944) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3244383) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 1035953267681312868) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 8486511182484352008250) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 122058407960670) (lf 1663147) (lf 1663147))) (node (node (lf 118209782145171) (lf 12214919222) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 119860458373196) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 1144040757645852756) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 1153011674090078222) (lf 974935) (lf 974935))) (node (node (lf 6509830169) (lf 98965106884660) (lf 6509830169) (lf 6509830169)) (node (lf 12685058221) (lf 9371864818334892130348) (lf 12685058221) (lf 12685058221)) (node (lf 139103322218701) (lf 1022401787740766228) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260675) (lf 990888685782564896) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598033) (lf 3350935) (lf 1153029269094957112) (lf 598033)) (node (lf 10994520700901422022666) (lf 1135020364855738446) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 860233) (lf 9298077847537477845046) (lf 860233) (lf 860233)) (node (lf 1892455) (lf 103365233893414) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 3260777) (lf 5436088337) (lf 5436088337)) (node (lf 92484965266054652776169490) (lf 98967589650476) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 9298122895628379537484) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 124809335308356) (lf 16980484301) (lf 16980484301))) (node (node (lf 466969) (lf 14362386518) (lf 466969) (lf 466969)) (node (lf 9076653869361651925142) (lf 15033172052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 9371954915616207143002) (lf 135804116066455) (lf 135804116066455)) (node (lf 860217) (lf 1153049057485979662) (lf 860217) (lf 860217))) (node (node (lf 8338730055520019054755) (lf 927841587722567734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228325409) (lf 8412697176895033917484) (lf 4228325409) (lf 4228325409)) (node (lf 12913153249393756520526) (lf 140752723279892) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326221) (lf 8191210140623480274976) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 999902482375884836) (lf 286731)) (node (lf 8412526040113757855876) (lf 918836587625283642) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505150531) (lf 8412553066105004310580) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510338081) (lf 1022413882771505178) (lf 6510338081) (lf 6510338081))) (node (node (lf 1006739467) (lf 3375437) (lf 122060556173406) (lf 1006739467)) (node (lf 95119232770189) (lf 139646433132551) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 9371981917422762115126) (lf 13893197963) (lf 13893197963)) (node (lf 7047274537) (lf 140754334122032) (lf 7047274537) (lf 7047274537))) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 103915996995733) (lf 123157382692916) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448525) (lf 8412697195586731589710) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 1044959923018727518) (lf 974931) (lf 974931))) (node (node (lf 981886983751221386) (lf 810742499852582956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 833265998702641304) (lf 126459138850916) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691792315561036808216) (lf 1022407284762116108) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 9445872513900345131196) (lf 846764700942467094) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335443) (lf 3227943) (lf 1153035864956862502) (lf 1335443)) (node (lf 8486322021408760414342) (lf 112155823800327) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630151028807) (lf 1008905279020630068) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153045214564941984) (lf 828750299010629664) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 140752253911108) (lf 7453250302387237781643)) (node (lf 11879669903) (lf 1135026961925505114) (lf 11879669903) (lf 11879669903)) (node (lf 121510062301381) (lf 1008908577555513402) (lf 121510062301381) (lf 121510062301381)) (node (lf 909387) (lf 140749837393976) (lf 909387) (lf 909387))) (node (node (lf 12147925139) (lf 100064618266629) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 113262180548666) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1008926169741606996) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 1153030365653811212) (lf 2056371) (lf 2056371))) (node (node (lf 14832607393) (lf 1135001673023848492) (lf 14832607393) (lf 14832607393)) (node (lf 105015911211163) (lf 8264961094718503436332) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1022407284896333838) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099733975230) (lf 140752253534230) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 319495) (lf 3473717) (lf 1153043562209460272) (lf 319495)) (node (lf 11879653541) (lf 1144026464598868044) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 8486529193584326639668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134568226422340206628) (lf 103365099675684) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 13892722831) (lf 3490145) (lf 13892722831) (lf 13892722831)) (node (lf 1450153) (lf 1144039658604183652) (lf 1450153) (lf 1450153)) (node (lf 52232238784527) (lf 9372080998813587701818) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 17181409379) (lf 7315693645) (lf 7315693645))) (node (node (lf 963870386017198214) (lf 12483354682) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107859607) (lf 138552156323916) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054867) (lf 9298140915524447191126) (lf 6376054867) (lf 6376054867)) (node (lf 8523800631) (lf 882808890587643918) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813457) (lf 1008905279020367879) (lf 15100813457) (lf 15100813457)) (node (lf 1135011022429913260) (lf 963864884029325356) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1135030266232520908) (lf 1022413882368851988) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3547567) (lf 7674674284960909033504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3522881) (lf 1153035866164822072) (lf 1187975)) (node (lf 11611234443) (lf 117656804573268) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 8412643139197063512118) (lf 14027399365) (lf 14027399365)) (node (lf 65427989127207) (lf 1022431475763118118) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456911) (lf 3391851) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 113261241024556) (lf 12148170899) (lf 12148170899)) (node (lf 936862535504150670) (lf 8412724216084984234060) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927759) (lf 1022431477910601798) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780629) (lf 14630838362) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 17046683732) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 9372081016405773746266) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007707) (lf 7231862348601457147924) (lf 1007707) (lf 1007707))) (node (node (lf 55528894308389) (lf 963870384741597238) (lf 55528894308389) (lf 55528894308389)) (node (lf 175926021652512) (lf 9371954890327439704108) (lf 175926021652512) (lf 175926021652512)) (node (lf 140202833862875) (lf 1022407285433204758) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260687) (lf 1153029267484344352) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 1153035864822644772) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 102263641767994) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042086981) (lf 8265060178308352278580) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 124807187480602) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 2885804043) (lf 3457359) (lf 140753059151976) (lf 2885804043)) (node (lf 103915728511117) (lf 1026938369496236039) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 8043699252721969889338) (lf 1679437) (lf 1679437)) (node (lf 15638257893) (lf 1022421581366280248) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 134702859493557) (lf 102266795671606) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085573265) (lf 9298167932724164952142) (lf 123709085573265) (lf 123709085573265)) (node (lf 13651140118577370775602) (lf 140754334580840) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14832378011) (lf 927836090164428844) (lf 14832378011) (lf 14832378011)) (node (lf 34638576115739) (lf 139653412798566) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844703002698) (lf 1022418279878557708) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089087) (lf 846777895082197014) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1153022671488221232) (lf 1089541)) (node (lf 3825541159) (lf 981896874993221639) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 8043744285419708792884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827491) (lf 1022421579755667488) (lf 827491) (lf 827491))) (node (node (lf 9887797105876965343236) (lf 3342681) (lf 140752253927494) (lf 9887797105876965343236)) (node (lf 11476983951) (lf 1135030260326170720) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629957) (lf 8265105217603160948794) (lf 130306960629957) (lf 130306960629957)) (node (lf 614443) (lf 107764756799556) (lf 614443) (lf 614443))) (node (node (lf 10256632912558071889926) (lf 11543085063) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602707) (lf 1026943867054456916) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 1153002877996924942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607373) (lf 1144008872412823596) (lf 14832607373) (lf 14832607373)) (node (lf 9224218816401005428890) (lf 837764094328520748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 124807187382286) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304359002337) (lf 1153022670011826202) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1368199) (lf 3424567) (lf 999902483718062136) (lf 1368199)) (node (lf 15637815465) (lf 981897977524863054) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 7527109351664846848054) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644037) (lf 1022425978070679588) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1140973581) (lf 3424613) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 1135033558256893959) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 1008918473160163404) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 1022424880303865918) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 13691314252) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 119860592590926) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054807) (lf 9298167937122211463254) (lf 6376054807) (lf 6376054807)) (node (lf 17114783975) (lf 1153029266276384782) (lf 17114783975) (lf 17114783975))) (node (node (lf 2885984291) (lf 1135006070465789957) (lf 2885984291) (lf 2885984291)) (node (lf 8523341879) (lf 1035922479140995116) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 124807187431444) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 1153022670414479392) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187973) (lf 3490115) (lf 120959031279678) (lf 1187973)) (node (lf 12550758563) (lf 123154228576340) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1144014369366638646) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 1044959919260631078) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879587985) (lf 3482023) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 123156845821996) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 9371981929517390020684) (lf 1712209) (lf 1712209)) (node (lf 17248919729) (lf 140752723689542) (lf 17248919729) (lf 17248919729))) (node (node (lf 1269787) (lf 15301910628) (lf 1269787) (lf 1269787)) (node (lf 466999) (lf 126458199326806) (lf 466999) (lf 466999)) (node (lf 712789) (lf 9371981940512506298464) (lf 712789) (lf 712789)) (node (lf 2056411) (lf 990893083023835156) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414891845003001860) (lf 1008906381149601846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 9372080991117006307372) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 103364160151574) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227925) (lf 999920074293493792) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3457315) (lf 8560081975002093977638) (lf 1597573)) (node (lf 11342766243) (lf 1008908577555300359) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115943860034904068) (lf 927840484922605620) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025113761) (lf 124809334964250) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403029131) (lf 3260753) (lf 1153035866567475262) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 1135024762902249558) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 9371864826031473524794) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 1022431476971077688) (lf 15638241449) (lf 15638241449))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 117659958689846) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206733) (lf 9371981930616901648462) (lf 15101206733) (lf 15101206733)) (node (lf 2007251) (lf 7231952416195958210572) (lf 2007251) (lf 2007251))) (node (node (lf 12684845197) (lf 94563637493767) (lf 12684845197) (lf 12684845197)) (node (lf 11585104751532957843482) (lf 8043591158634331406380) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825607806998102042) (lf 1022425976460066828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 1153022669743390742) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 565253) (lf 3522861) (lf 140750106263600) (lf 565253)) (node (lf 7046766629) (lf 1035940073541779532) (lf 7046766629) (lf 7046766629)) (node (lf 118211393167559) (lf 8265123228703135580212) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876195) (lf 124809335013408) (lf 1876195) (lf 1876195))) (node (node (lf 13758472331) (lf 3473755) (lf 1153043564356943952) (lf 13758472331)) (node (lf 104465417191566) (lf 1144037459580928096) (lf 104465417191566) (lf 104465417191566)) (node (lf 8707800064226900869260) (lf 8265123232001670463546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 114361826566224) (lf 1941675) (lf 1941675))) (node (node (lf 10256777044238822162438) (lf 12080021511) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104703966975552176150) (lf 139650460008506) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14698569875) (lf 1035953265466703956) (lf 14698569875) (lf 14698569875)) (node (lf 138554908639412) (lf 1153003977508569102) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 990895282853200012) (lf 927840488210939956) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 139100906021045) (lf 918828887621337132) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305051) (lf 124809334865934) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 140752253567002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598023) (lf 3440955) (lf 990896383974686776) (lf 598023)) (node (lf 3959791659) (lf 1035941172919189582) (lf 3959791659) (lf 3959791659)) (node (lf 598085) (lf 9371783759039157452854) (lf 598085) (lf 598085)) (node (lf 9003074085041039229092) (lf 1044959919126413348) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731789) (lf 3408231) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 1144040758250029158) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945543) (lf 1144026463994544204) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941677) (lf 140752723623998) (lf 1941677) (lf 1941677))) (node (node (lf 3825410069) (lf 1089620) (lf 3825410069) (lf 3825410069)) (node (lf 135802505322647) (lf 138552290541646) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 9372081014206750490710) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781943) (lf 1153035863346249742) (lf 16577781943) (lf 16577781943))) (node (node (lf 11208532131) (lf 1144013270459334708) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 8265105209906579554348) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938767) (lf 1022431474555158548) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 1044938478381236256) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253521) (lf 3260741) (lf 120959433932868) (lf 1253521)) (node (lf 26941055082509) (lf 125351037140999) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521091) (lf 9298122883533751631926) (lf 6107521091) (lf 6107521091)) (node (lf 1108013067185963206) (lf 103365904982064) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 139649520484396) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 1008919572671791182) (lf 53331750395921) (lf 53331750395921)) (node (lf 15638077617) (lf 1044959922079203408) (lf 15638077617) (lf 15638077617))) (node (node (lf 1270064574753816586) (lf 16912449541) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 466997) (lf 125358956118106) (lf 466997) (lf 466997)) (node (lf 712729) (lf 9372081021903331885156) (lf 712729) (lf 712729)) (node (lf 208915598884972) (lf 999902481302142996) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 125905692565667) (lf 1035927978913873974) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 8043600170231632674868) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161194702) (lf 1022431474689376278) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211543) (lf 6789194542823244169252) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 8560118002699601379364) (lf 155655)) (node (lf 8412490009117514285188) (lf 1144014369366392839) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8338874188302428700867) (lf 837768492375031860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530088654) (lf 1022405086678351898) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1646761) (lf 3260743) (lf 120960239239248) (lf 1646761)) (node (lf 11068532859376786243596) (lf 138547525812308) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13758980235) (lf 9298167919530025418806) (lf 13758980235) (lf 13758980235)) (node (lf 7047274597) (lf 124809335144496) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 12080283700) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632502259728) (lf 9298122896727891165262) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753327751344) (lf 17181671523) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 14698373275) (lf 17046741118) (lf 14698373275) (lf 14698373275)) (node (lf 833265998702641304) (lf 126458870415456) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 696345) (lf 1022399588180606988) (lf 696345) (lf 696345)) (node (lf 141304224719069) (lf 140752253517844) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1204363) (lf 3309861) (lf 8191237165519779430438) (lf 1204363)) (node (lf 15503515811) (lf 1144016568389681159) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878448541828) (lf 9371873829932193398836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345375905) (lf 1022407286104293408) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624270987) (lf 3490133) (lf 8560181070686570725444) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 1035947769988956250) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301387) (lf 9371873833230728282170) (lf 121510062301387) (lf 121510062301387)) (node (lf 892971) (lf 1044959920468590648) (lf 892971) (lf 892971))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 138550679928886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1035945568885194836) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 140750105968652) (lf 2023603) (lf 2023603))) (node (node (lf 14832378005) (lf 1026915281966759980) (lf 14832378005) (lf 14832378005)) (node (lf 103916399648939) (lf 7527091331768779194412) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733373595) (lf 140752723214348) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310257855) (lf 1153030366324899862) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1105927) (lf 3375413) (lf 1153030368069730352) (lf 1105927)) (node (lf 11879653543) (lf 1144026463994478597) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 8486511179185817124916) (lf 127008023109831) (lf 127008023109831)) (node (lf 59930430971941) (lf 1022408385884373028) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1215980696489771014) (lf 3277151) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3288702993) (lf 1135032458745249797) (lf 3288702993) (lf 3288702993)) (node (lf 52232238784583) (lf 9298167921729048674362) (lf 52232238784583) (lf 52232238784583)) (node (lf 1126029664382959786) (lf 124809469460574) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 819738705199775878) (lf 12482723845) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091751) (lf 123158993305676) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704818709) (lf 1144052852273938516) (lf 5704818709) (lf 5704818709)) (node (lf 974903) (lf 1153012773601722382) (lf 974903) (lf 974903))) (node (node (lf 6509830161) (lf 963869285229969460) (lf 6509830161) (lf 6509830161)) (node (lf 139100905971885) (lf 7896134299634698403884) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305037) (lf 1022405086275698708) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 8560081971703559094304) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335897) (lf 3375425) (lf 1153030368606601272) (lf 335897)) (node (lf 1417387) (lf 1144027563976278094) (lf 1417387) (lf 1417387)) (node (lf 13490512069) (lf 9371864823832450269238) (lf 13490512069) (lf 13490512069)) (node (lf 65428391796839) (lf 124807187578918) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 5436219409) (lf 3309929) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 122609439694991) (lf 8412697194487219961932) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484269) (lf 1022439174357893188) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268893333) (lf 14362001415) (lf 10268893333) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 15301640276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 8486529214475047567450) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 206716105719864) (lf 5903633724897170210836) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1351717) (lf 927841587856785462) (lf 1351717) (lf 1351717)) (node (lf 4228259873) (lf 8486484153190006341676) (lf 4228259873) (lf 4228259873)) (node (lf 12913288357932668993614) (lf 140754333892628) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162383) (lf 1153025968949411872) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3178785) (lf 140750106165284) (lf 548875)) (node (lf 1368103) (lf 927843783054671879) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 9371783757939645825076) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 828747000475746330) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1812045835) (lf 3440973) (lf 17181671612) (lf 1812045835)) (node (lf 103915728511141) (lf 139647037456468) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 9372080996614564446262) (lf 14698504387) (lf 14698504387)) (node (lf 7047258185) (lf 103366441852984) (lf 7047258185) (lf 7047258185))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573321) (lf 9298140911126400680014) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 140752723886174) (lf 974899) (lf 974899))) (node (node (lf 10805797013) (lf 819749699107340332) (lf 10805797013) (lf 10805797013)) (node (lf 101717040758936) (lf 138553766936676) (lf 101717040758936) (lf 101717040758936)) (node (lf 1794139) (lf 1022408384273760268) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 1153012774138593302) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597587) (lf 3260711) (lf 7674674293757002055728) (lf 1597587)) (node (lf 1384489) (lf 112159246417996) (lf 1384489) (lf 1384489)) (node (lf 56630151012419) (lf 1026919677798547508) (lf 56630151012419) (lf 56630151012419)) (node (lf 9445746397716005126304) (lf 1022418281220735008) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1155085) (lf 3227993) (lf 990906280519008326) (lf 1155085)) (node (lf 12819243175) (lf 1144034161180262490) (lf 12819243175) (lf 12819243175)) (node (lf 114912724033677) (lf 1026922976333430842) (lf 114912724033677) (lf 114912724033677)) (node (lf 909355) (lf 140754334187576) (lf 909355) (lf 909355))) (node (node (lf 12147957909) (lf 8926167047) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930791) (lf 12482936890) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839151123) (lf 1026940568519524436) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 140752253452300) (lf 1859795) (lf 1859795))) (node (node (lf 12684796045) (lf 1144008871808172037) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029098) (lf 9371765739143089799212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 1022413881966198798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153061709118423230) (lf 1153049058022850582) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 581639) (lf 3522869) (lf 855787295641944120) (lf 581639)) (node (lf 12416524453) (lf 113255335444487) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 9371972909123995729972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134550210374361710628) (lf 124807187562532) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 13892706443) (lf 3514795) (lf 13892706443) (lf 13892706443)) (node (lf 1450129) (lf 1144039658134208519) (lf 1450129) (lf 1450129)) (node (lf 52232104501263) (lf 9298086866831360507980) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 17181728956) (lf 7315693613) (lf 7315693613))) (node (node (lf 963870385950048390) (lf 13690830853) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669479) (lf 139651667968076) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151127) (lf 9371927891819419615318) (lf 5839151127) (lf 5839151127)) (node (lf 7986798679) (lf 120958896685070) (lf 7986798679) (lf 7986798679))) (node (node (lf 123156108083344) (lf 1026919680013271092) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 981879282807242796) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 828743701940862996) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 990893083829141536) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253511) (lf 3547567) (lf 999920075904106552) (lf 1253511)) (node (lf 1400995) (lf 119852807913477) (lf 1400995) (lf 1400995)) (node (lf 15638012101) (lf 8486430115492035936310) (lf 15638012101) (lf 15638012101)) (node (lf 57731273252903) (lf 124809335062566) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940559) (lf 3441003) (lf 14026940559) (lf 14026940559)) (node (lf 12550856883) (lf 11543412780) (lf 12550856883) (lf 12550856883)) (node (lf 999913480378728590) (lf 9298167931624653324364) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523735119) (lf 124809335324742) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393365) (lf 15033171973) (lf 12416393365) (lf 12416393365)) (node (lf 3825655861) (lf 119861129461846) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553853078) (lf 8486529217773582450784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007675) (lf 1153018271562596372) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 963870384875814966) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926021586976) (lf 8486529189186280128556) (lf 175926021586976) (lf 175926021586976)) (node (lf 123710025162959) (lf 1022408384944848918) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 8560181050895361425440) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3326241) (lf 999920074561929252) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 981886982274367546) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 8412634130898297126964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490653) (lf 1022424877887946778) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 2885902347) (lf 3178833) (lf 1153029269497610302) (lf 2885902347)) (node (lf 130304007577741) (lf 1026938371845161046) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 8265060181606887161914) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257865) (lf 1022424879901212728) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 112162400469046) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448465) (lf 9371954909019137376334) (lf 14027448465) (lf 14027448465)) (node (lf 2023669) (lf 1152999579327774732) (lf 2023669) (lf 2023669))) (node (node (lf 10403094669) (lf 927836090298646572) (lf 10403094669) (lf 10403094669)) (node (lf 32439015923739) (lf 139654889193596) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002650) (lf 103363489062924) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 69826438225983) (lf 7305739397988488773654) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 106501) (lf 3375405) (lf 882808892869345328) (lf 106501)) (node (lf 7046766631) (lf 1026932874152804428) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 8265105214304626065460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 1022424878290599968) (lf 843875) (lf 843875))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 1153043563685855302) (lf 81000834017446539126980612)) (node (lf 12819193999) (lf 1135030259721961479) (lf 12819193999) (lf 12819193999)) (node (lf 121509793800333) (lf 8412679170193105797178) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 124807724630084) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777027746147745798) (lf 11543830572) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 65425170161703) (lf 125356808634426) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134467) (lf 1035951066443415636) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 5903633721598635327502) (lf 16980549861) (lf 16980549861))) (node (node (lf 846764701211852940) (lf 819754097153851444) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227823600260169882) (lf 8043618180232095678508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1022424877082640398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249067233) (lf 140750106083354) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1630343) (lf 3522871) (lf 1044938479991849016) (lf 1630343)) (node (lf 15637881001) (lf 1008919575154917454) (lf 15637881001) (lf 15637881001)) (node (lf 598087) (lf 7600896327959819272246) (lf 598087) (lf 598087)) (node (lf 134705812644005) (lf 1022431475628900388) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2214731791) (lf 3457381) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 1135033558995271782) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300615) (lf 1026932871938080844) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941733) (lf 1022431477373730878) (lf 1941733) (lf 1941733))) (node (node (lf 3825410071) (lf 13825515598) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 123159127523406) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839052823) (lf 9371954913417183887446) (lf 5839052823) (lf 5839052823)) (node (lf 17114783959) (lf 990900779202691086) (lf 17114783959) (lf 17114783959))) (node (node (lf 3422855203) (lf 1135006071070359604) (lf 3422855203) (lf 3422855203)) (node (lf 69823216705591) (lf 1135001672419541036) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001999) (lf 1022421578950361108) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 936852087324147744) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253509) (lf 3178821) (lf 1044939579771912254) (lf 1253509)) (node (lf 12550758539) (lf 123151745449991) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 8043744286519220420662) (lf 5302231115) (lf 5302231115)) (node (lf 135805324288167) (lf 140752723427366) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 125355869110316) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412365) (lf 9372081008709192351820) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906513073) (lf 140754334302278) (lf 15906513073) (lf 15906513073))) (node (node (lf 50031738707987) (lf 15301927012) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825655849) (lf 138552827412566) (lf 3825655849) (lf 3825655849)) (node (lf 6510272585) (lf 9372081019704308629600) (lf 6510272585) (lf 6510272585)) (node (lf 2056379) (lf 1153022669609173012) (lf 2056379) (lf 2056379))) (node (node (lf 99517145063587) (lf 1026920779524898870) (lf 99517145063587) (lf 99517145063587)) (node (lf 4765294659) (lf 7600878312461798129716) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 124807187447830) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277077) (lf 140752253616160) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 8560118003799113007142) (lf 1138823)) (node (lf 12282306727) (lf 1026922978548154426) (lf 12282306727) (lf 12282306727)) (node (lf 125907840311491) (lf 8265069185507607035956) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490593) (lf 1022439171539320858) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11476770955) (lf 3342673) (lf 140752253861950) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 1144031961552699399) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386436) (lf 927843783457488954) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1049465172316979368) (lf 120958627897400) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 119858981978166) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432081) (lf 9372081009808703979598) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 990893082486964236) (lf 2007219) (lf 2007219))) (node (node (lf 14832328845) (lf 94567060373548) (lf 14832328845) (lf 14832328845)) (node (lf 11585104749883086422042) (lf 8264952087519248678956) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350227) (lf 1022431474018287628) (lf 122610379350227) (lf 122610379350227)) (node (lf 14093884496544365527102) (lf 140750106050582) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1155205) (lf 3211569) (lf 7674701315354766327856) (lf 1155205)) (node (lf 3825606697) (lf 1135019264605519877) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 8412697181293080428596) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892579) (lf 1022439171941974048) (lf 1892579) (lf 1892579))) (node (node (lf 11611021453) (lf 3490139) (lf 1153049061915164752) (lf 11611021453)) (node (lf 104465417158798) (lf 1144037459110920199) (lf 104465417158798) (lf 104465417158798)) (node (lf 8707854109071898132620) (lf 8412697184591615311930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 124808529936464) (lf 1859787) (lf 1859787))) (node (node (lf 100615582834835) (lf 12214255621) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 113263388508236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 981902380672499858) (lf 1135032458745249876) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 1153006176531857422) (lf 2023543) (lf 2023543))) (node (node (lf 990895282450497676) (lf 927840488345157684) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107373) (lf 7896125292435443646508) (lf 12685107373) (lf 12685107373)) (node (lf 139103053766861) (lf 1044959917650018318) (lf 139103053766861) (lf 139103053766861)) (node (lf 3187075) (lf 1153043560733065242) (lf 3187075) (lf 3187075)))) (node (node (node (lf 139269) (lf 3473723) (lf 8191210153817619808312) (lf 139269)) (node (lf 3020251147) (lf 1035941173053407310) (lf 3020251147) (lf 3020251147)) (node (lf 7047028805) (lf 7600977392753112088630) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 140752723410980) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288473613) (lf 3424615) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 1144052852743716988) (lf 3691405347) (lf 3691405347)) (node (lf 114912858267791) (lf 8043744298613848326220) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 140754334236734) (lf 16980484325) (lf 16980484325))) (node (node (lf 204821) (lf 688135) (lf 204821) (lf 204821)) (node (lf 135801968320663) (lf 139651802185806) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 8412724223781565628506) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 999920073085534222) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476967587) (lf 837769595174993974) (lf 11476967587) (lf 11476967587)) (node (lf 17114325175) (lf 9298122878036193493036) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451415) (lf 124809334915092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 140750106132512) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384593) (lf 3293509) (lf 999906882033008708) (lf 1384593)) (node (lf 11068262641749675245580) (lf 125353386082388) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107521035) (lf 9371909859828724056118) (lf 6107521035) (lf 6107521035)) (node (lf 1108013067185963174) (lf 124807187660848) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112869924) (lf 100067638165556) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12396644407632502292552) (lf 1026933971449708622) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17248690353) (lf 140752723771472) (lf 17248690353) (lf 17248690353))) (node (node (lf 12550627475) (lf 16912523388) (lf 12550627475) (lf 12550627475)) (node (lf 466985) (lf 126458467762266) (lf 466985) (lf 466985)) (node (lf 6510256201) (lf 9372081023002843512934) (lf 6510256201) (lf 6510256201)) (node (lf 25502392442) (lf 140750106034196) (lf 25502392442) (lf 25502392442))) (node (node (lf 125906229436579) (lf 1135007170581987382) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 8264961099116549947444) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973774) (lf 124809334931478) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227927) (lf 8560081973902582349860) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p40618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c47d522583de393a911c2b31db548861188e74a3ff47fc035521f855a0acc1db521d80d647fc05c521b8a261c0290cc27107b20b0290bd0fb10cd485647a88d68f7f01243df40cb8092032a909c6eb0ce11f5647f87d500d5205e44f81c910ca205a908c50723c3478403551e580d647940f8520f8d9618d419381e70c9a1df4906c8d5120e245a905c16b0111482645587fb921a1fea77bc1711ded23e648a88f90e29481e2a387d78fae01aa902c1c923d747ac3ff5203915a1fce48787f2a40301ac05991ff9e2a1f4a8fec0ff026d47ee8fd85d10ba6175468451fba3f6345c2ee8d56a3f7177c2f08d049a17342c2f18d48a24f353c2eb8d109a0717642ed8d028fbf449c3ef51f9889a13ca8fbc523011147d602880550575300616c82dd180147ce19d892510ab241c42a51f1920e23ee47d87149093245442451ef901e1f9e48687e6a3db0724457c8af23d723fc40951d9a3d647646a651eb8bbe178c6874f15921e1f7a77bc0f5011139e678a8e790cde3bda8f4c0f70111479e3ef890f0ff9479641087d28faf1f5c09388f30fed44be035912f1161478e035850923c31f5447f889aa3bf0144160482391fe208a8eecacd15a202228edc1b50541434e86983eaa3b3178468351d784ba0e728eac2cb05791dee3bd90d4a3a70dac1b1811302d605228e8d1b90b6a1b1c29e853b04da473e1348032a39b0bdc17a915ea2d31dcc8b4486390c621bc46051cb8ee61d543d551c98ede0f5c46651c781ea073a8ccd1990f554716437886291c323d4470513b8ede0f5c89d491f923e21643cdc76b0f361c3c1cc51c3a1f624428e0c76f07a244ea8dfc52d0ba21652465c915119546f63a486eb0f3146ee07680d0a3731afc39785b4a36f10c433851b584a60e428d9c50d09d946c624084b8a35f11bc04451ad8ac20d9a8d5c6850e0146a63bb90cd076a433c17a82f722c5469e0e4817b101e201e4868806a34b20548d1d12f00d543363bb86c504ea09dc86651a1871241ca8cfc77707ba1eba8cec6790d3d1f3e3e78836a3371b6c38051998e4e0eba478c8f10d6d465e36e919589161b1a8c9c5bb0f1e1c742d751918eae1ea28b0c7770e660bd417b91610b6d46363bb918d0b61463e3bb85bd030e16cc2d886c5231b1ccc1db47c98f92244a8a6c76d0da245328c5c2710d8d46268af86c6a30f1ddc13883dd0f621c9c1db518584e20efc8c1c6e901820a8a45bc921116d1e7e3b5879ea303111c864517f8dde1e7a8bec913122a21a2466c74d0f391f2e3e588cc8ef71a943bd517b8226053a8bcc5cb097d45de36891728adf1d7c1b545698ade1c942b45175891a122401951738ed61dec8b8d13f22df1dac3a486eb0f3519d631b8674a2db18fc223875b0d051e163688784a2d71ecc3d5516987ba1eaa8b3c3df0f5523ae3e788eb0d6d22fe3e588bea2cb1b442f0876b0ef624443e788b7123e439a45cc9151171458e2489160831302ac0c49161891e00ca8afc487090600ca8aec79921ef43dc45c515b8156101408d8032a2b3237c49251578c82190c01951558e96178c3cc51539232224647a8890a2a3171437287908f7f1efc3f380c8a29f1ba488a514d923e452e3e7914992221dea8a3c76b0f35451631e87370dbe19728a1c2710579450606082a0a27f44cc48f48df920e237a89ec0c1054944ee16e83988f331dac3cc5137a26e22da89cc91f226f24844465135916e44ce4908910a263043c098512f91e61f5a896c2f30e6a045c1b2512b87f6112a195c043048a0774104432186421c7c19551298fe6449e4878810a24b14d42d8512385d20eba890c1470ebe052288fc2e706c943263ae90c8a23b187c30e87069f8f44747e082431f8d447611f82411fa5446e020816f0111446633c846b2211445e0ee8207040a1cec1924fef83ba081a7f5c247048a0a7a7f4cfe91fde114c7f54fe988b2117c7f444e389c6100422450c789c6431a88ac77704d61b1a889c4810d8d444600780010a8e105a884c0552211443e02a8249011116b62d686c6a21b099c374910b890a1b1a884c22d00621132883c05708d60222882c1a303520ca2410c90f1041006e02a801aa2030914880510382e2073a880c05503ba08b200dc22d00360222441c90d1105146631686290396073428c8088a1ff1dc436f87370f1943f623880888f0743f43c189110f9e216447b83990d661c5287ec6a30d4e1c541cc88fb120e217287dc92110b143e63b582dd0e9a0e84870879aa1ef1f2449150f589ee11dc25050cba19616da86dc6350d9e436a879c36f07d943c617483288cb718f432d50ef8ffe23fc3f550ed8ebe1cd2875c1e705860a02874c775090a16d2873c76b0dde11ec3cc870d0b2923b63ba88ec90db1dc437284850f261c742da47cd8f9a21b2872c7750a6a17d424585aea1c71dd429a85f5091616da86ec76b21c5216e3b590dd0f9e244486c885b0f92248c871c79f0d421df2870c92321bf245442d50dd8ed6216448f839b0e1e1e7286dc1ef0ca143661ce86a70ef9435e3b588b711721f3c3e4891112461dec350879891db122c29a85b687171adc491891511d90e261c58083071143563b6852b0b29434e43390d19242247a3c0c6d30f01433e2da8733076943362da90cb8a7614f401950c98c7e08ac34150c78802113a862c7590f61) (ReplayFast.packedGroup 6 0x1e4290ec52d242711e42ca520f8b7216ba8fec5f30f5147e62de85aea3af093410651d388f616528e8c113028d46fe23c8598a36f15a42b38539028d46662f485350b5d464e20a864aa2d70fec22651678f7a1f1289ec47921a944ce027928aa22f013c9435111806e487287cc769241d439e3ba91d08a33171c28c50d98ed21e0a867c01f23f1432e92691d28ef71da43bd4ef78eea432a490c043222d24563b490d88e9f1d3c8db490f8eea464a486c7732331241e3bb90ce920b178487348ff87ae43e247ec4a724d523de31b926891eb1dcc89948f38ee6459a478c777243d23be02591fc91d318dc90948e784a63bda472c76f23ad23563b691be91a71ba489e48cf8ee645aa466c76b1199232622e9110873b1dbc1ce464b8c6a192a092c039024919c631b867083e700ec0f941f5807607d20f8c03b03e1106601e8418882f00f420b441b807a106a05bc037016d02ce01b80b2816b00dc05a40b9806e02e209cc04b027104de0258136827b012c09e413b809604ea09ac04b026904a601c8128818f012406340c98092032210ac04d0429085e026821684270134109421b809a086a095c0390255107601e841c8433013410c41278072049a21ac04f086910de02784368867013c2194439809e10e23cec76b0f3919ce31b867287f324541fc48c3922a234a40ec9211039206649088188fb324843ec48519242214200ac8f3002921f6479887c905f23cc417482591e620923f1c8f30fc5227647988e4908323cc42047ed91e61fb2443c8f31139221647988868f8723fc3e1487b91fe21ea416c8ff10591ffe47f87fe8feb23fc3fa486f91fe221242bc86f10ad213e437884e907b21bc41e481b919e206a453c8cf114d224e4678892916b23d447841db91ea076a3edc9070fb5228e48389049097241c425489f920e228a440c90711a92196432888091172194474487990ca22d243ac865113d21ce432888a90e3232447348439192210a418c8c91061209e46488268f83243c3e04845921e21e2404c90f10110b9648682e48f7b24343de4835921a230a414c90d10511c5647e8714903b23dc38a46b791de1ada1fcc87307f1206e43a83f8903321c41fc42e5908a0b92132c83504c9076e40e81da8fb7206c0ed47d99032076a035c7db00d51f4e3ec806a8fa31f4c03547c58fa201aa00ac7c500291f1e3e380148f871f0c00a47c18f820052946c4150d9a128c05782a503ce19428bfc76b22fd0e663b7839887431dbc1d0439b8ede0e6a1cfc76f073d1e863b587a08b331db42cc459d8eda16722cac76d0b29165e3b685968b371db42cd464d8c6a1932327c6350c9d194631a8650a4c7015c931526580ae4992930c05124c146ee02891baa4a31434928514b8db6452a922c6db2489475613391d4a3231dcc8c8512180a64482898c041226144ae02b912aa2f7014c8bd51518ee245428aac6ef22a944963ba9124a2471ddc89150c780ae431a271c05709c53fbe1228feea233092c88c422d80aa08b2226c0570899113e02b844e8897015c225444980ae11223d6c7730f591eae3b987aa8f5f1dcc3d747a98ee61ea23d8c7730f6143163b990c4840f010c10345b38eea16ca2d8c7750b610ede3bb83b68b6f1dd42db45af8eea16ba2dac7750b6921b62df886c8f1f1dc43c741e58c860792203c641080d1a0e31f86828293014c0a4414b80a6052a0a7c053029d0536029814c81a3014406840c3807e030a098c0410261051e02981468cbb18f432e46618c7a1982340c63f0d0119fe31f867e8cfb18fc33e420580860812106c0430419082602182088417010c1054423808a108a210c0450841109e0228426884b01142124429808a10a21d7c777075d0ec63bb83b087671ddc1d943b58eee0ed23c0c7690f01197e31e865e8cc718f433147938ee21e4a3c8c7710f211e363b8878c8f171dc43c5526780a2499a660c769198149563b49254a49f010c927522d8dba48b28dcc77523711ef63de8014a517039c9435289898a141a943c45524214a1605386c6a50701ac09287f30fa54a06226864108061cd293fc735023a49d293ec6c104ee09d493dc73524f314dc29c8032a4ef3f7c308908aa4eb1b0435f80ad22ad49ce7ef905907d240f2938c4d90a4a17b4249526f880a124c013853ea4db07040dd809d018549ae26c86150a4949a63758672a4cf03bc26d9260a4cb135c931c4010895498605380d0a4bf0aac1548362a4bb09c41ec82bc99831db43b78cc0a4b72d742f18b76a4b31b3c0f78280a4af2e242ea8b80a4ab1db43b58d6ca4a7015c2b44d0f9a1e494a8fcc02b091a47e2687c5db0baa343a929cd150bc2358a928c48109dd493e038802304114936029805506d5452e2868706923f1da48a54913a1a22342465c8cb122521663b4891e8f9f1f3c42c51498d961da48a4524b8d961df63b4877ca493213441dc8f51075491e8078f7f05fa4162922c03f008a1474261524388f64352920c041008648fe6ea8e4f05fa3a4291ec80702f548ee1ea91728eff1da43bf52398a261c1a899c3db0f55247e3be9133123d225647a8894a46f177c3cc514ba296216291ac91d0f9a0faa919c2d905fd48c617f88d791ae23d4426522f84ba4702916c03f00860b2c13382a0a45723544838838a453211c17f522785ae0dbc19c48fb920e)) (q (ReplayFast.packedGroup 6 0xb5c98d52e9a5d210841fd8566a8f7485445e5479a8ea128aa3bc64b093e51d644988d8a8e717b43d4547184a20832a37c46f085151b616b881ca52b1ee494a546b886245542f18927112a1342a34c56b10aa04cc19d5467a4d2474aa32c37507a248bc90bd21707d5518e3b9875928c30b9c39a545f84ba0e628d8c50b236151762f48566a8b7080c371829ea8b319343b392df9186240a484d2df1211515e07b81cea8ab0bb40968324a8a70a9c15181fb04da00caa28d0d10f31513e0c3944d8a6a4bf2992c6e326494d063bb9340a89700b40138141275d512608b81150e69511e240941e8fdf21cc3f7543ba8761f12261c0ff025112ee26186bb0975511607288170a01510e17a82750769507622983f7024e507420b544190260722a1fc16b04920d341c6543d8cde085421c88731065444e21284210dc2444aa1dc7fb026950e601b80e10f8950de35e86c5097d50d646480b4a8670c5c09854318e76198aa17c873100950b62a383f7082d210e3e9884305914f469e8881ea857105ca14c8650fc9509e04393a8a84b00441095423a83a049a984c5c1261150862c085791799507e3749350a83b21943fc541b90ce0fb23dfc0930f7d506622c87d4a82f1d74115867ea82b1aec362829ea8271b9ca08c7390f250da611d803b0096055c8d1436186d21c9c1b0540f82be03fc2ab8138a7a320a410a40e981d24f42a06c1190e69502e07f812683c3078410454098cae0822a03c125001602ca1a2c351068a1cd2a02c3570e69500e32c8424a80312b421053ff8202049a9fec4dd0ac211229fdc7fd0fe6049a9fcc00b01694fde07f93f5824e1fc43fd88eea7e707d410b93f19052207a9f5c08d27d54fbe78a87e8a7d703249f587e8a7db041c0be81370ffe202a9f5cf1501694fa604780b302fa201c3ee53e7813603a406853e58e621c8c1b3479b8ede1c2c45a885f124e1e6a385c70b0e224f8e8a393e1a1c20e629efc24d04114f7619493db849e081a9ecc2d706de0bfa9ebc0f522054f560aa93bd020e1fac3ff8136a35f01148d753d388c218440729210a7a3026c06153cf89024f362e392e4a797177c97a53c98e821d9c4848901242a434432593c78d42451a9e2c2dd21b14f0e906864aa7831c3c1cc53bf82de0c4c1c853bd812603227b6c7ff0269141601c803d00763db227fc4ff00ca14129ddc4611df94ee60b78328a76f0d240a653b58d0e35ca9d9c349276305ac1c753afa4f215aa9d6c74922de456447453ab8b8e12e29d4c085071d45ae233916aa74f228c49253a583a607c26f4c0c9012637a29d1c291040d4e86022803f09794e7e3bb82ef21d94e261779388a73b05a40a6539b84521a0a9ccc125272f1fcc3fe539590960c0299fc3dd267d4e4e1389342a72308f48d1538f87ba09c48b48727076d4e363669348a7171f8c3fb538987b24e1e13883b6a70b11e425153838e821e729c0c175076924361ee890ca6ff49f41d7537d85de0f649b9537b822605229bcc70d0d5a16529bbc36f26eb0b5c19d537384e24cb29b8c26b077e0eba9b7c9291236437247ac75911e94db6373878ca6d71d0499d53698eb6111c33e536783de19329b2c2d723e14d8e295874125c14d8639c878ca6bf1d64479535d8e8647c29adc6a70ef94d6613382a2a6af099c15e53558c7a4d4e39d8734a6a3099c363534f83de0bfa9a6c52b0b2d4d2e1ee87b0a6931054328534784060ca29a2c3bb05d24bea9a1c3bb22450ec61dd83b0a6830ba493e9122a67f09c48b4890d0e4e06841db533da2ea1b1a953c73b254d4cee3be913f0f394ce693e83b4a66f18fc99ac75b0e694cce285848125d54cc639d865aa65f1ac42ca532d876e06841d7532b813600ca994c6d124d14c9e0b38146a64b080c32e53238eb619fa990c6370ea247c21d8c2e907614c7e36282a2a63b0b741cd531b909e1c52486c27112194c660b8838ea62f155c859531585d20c9295cc3bf25714c4e0b48146a6231fcc3e8530f84061b8c331530d8f0a44d489e530b8d4a1df28d4c18723514c2624292e4a60f24943ce5305830e4bf2981c6e707961e4a980c8a310b94bfe13583aea5fb12142e085b4a5f709c41da51e1a3c2140a97cc37d06014bde45f89290f394bd63a090d6a5e7172c3c952f184d6448a977c1fb053d4bb629592e0a41f121490752eb888e13aa974c3ff08414b9e3aa87a8a5cb1ba406084bea1af435c2ca86a50d5a4b8e3be913f0f314b863bd90d70b2a248c3568798a5bf485432552dd885619f296dd13f0ef94b660f08204a5af0fec22452d58efa4b4e8e1839aa52b171494a52d18b921e2a967c11322414b3645c8594a597172431452c9885613aa963c41710ca01aa962c6df0e6e1e2a961c3c307c14a5e36f9296a5831f2448152bf82264af60b58146a5771a1c3b352b984d60ed295bc3bb07694ad63e9883104254ace15e82bf04de08b2958c2370fa94abe13883aea55b49a42cc52ab85b20e6a954c68723271b348c952a784060c8a952c923117244f2951c5c70c654a86121823511ed4a7e20a90ac8ef722e43e4877aa53b1f043f4529b82724a663fd87c4a52f1cdc32d52958dca1e2a949c0a323754a4605180d0a51f1aec3c5528b8a16120427548d588f22352943d1350efd47e624591f8a4d71b4490e9269a26a1df290fc5cb0dca) (q (ReplayFast.packedGroup 6 0x18f4373871b07961e4c2e58641084e1b04a9b872f0e6218fc151829f033e02ec0d8953d240e537c12883250d3e01cc0429157071e04741a482b8a40f481ca9d553d8d8254dc39787310c7a18fc321871b00aa3fac116832b22ae0c941a6811caa77546c31f86431d9639fc7488e151baa3adc12080e3049e530c0ad810108be0be409287f7234601340258e671bee0d341165207aa361cc431e86430e360db40b083250412493c195822f22ae03f47658e7f1baa3adc73380e308be013490355398fee049aa9bc043007e0a92a9ac0dd2a67023c05953df8c7a190c9ef553181ce03646dd552f86662fe2a96c6111d7d4ee61c493b9071d54ae11e82371c8d54a601e803b1ca5549e231845f1dc547960e991e4aa4b4e9c8b75523aa3e1f42a90c0dd01ca367aa03c7f3280d547e3f9812aaa3b12dc213551b807200f46ec4cf98e461cbc2b386bf09d6371c71d8e3929b633e471f5519862e530aa8bc6111df939867308e89046639d2730c241046e3982a8ad5131c7e182c71d55138c22183477d55118c223772a87c801026d543603f807d0721542e0428087072133e6263855119f1542631386230f15375e6eb85471da9541e66c868719ad482609b92090b19541606a91a2aa07037404780b30fbf1f7c0e4550188aa1f42a7fc37517fd53f631e863f29f7095c34f80850721530e31e8643298553e687d8846a9ef3a7474b849b1b2937167088e0905fa3712a7ac6491c6d53ce0aa8136a9e321f440054ef809e012c6fd54ed82d653aa693c63d0c7e349c3438d24a9d71c8c397863f0c8215b42b584dd089553a678994e78eca3aaaa72c37d182d538e71e94e18c223be2a64c7230e625322a6fc63d0c86094410454dd8a8e3baaa6dc5471c6d536627093e6a9af18f43208424a9ab3bfc3088e42a9a712b42368422a9a30b4412b8702a64b010499254cf9cba378c17e8ea6a99b3a9c1f48e88a99738f475083e91d0d53260a28366a98f03cc29254c590521f12a61c24f0411342e3ca91fb1a1550fe7178e2705fa371aa02ce431d560fa47454e019de2155c70053b185961c0a899c4c922654c96088809d22ad46763d987a8a25f0f2c7a9c7370f252ac60c2818100652a5639d932494fb177c2ea8cb4925f32cc2ec8cbc91db11ac7a940598096016479e467ba25e163232ac8851161045619594bd00bb1b8c32d4059809a3d1c0278f59022a01641a68f4b00ba19ec23586548cf71cec0268f47009e46747ac405da2623cd40268f4700b20d347a58115009e3d6433d85471eaa119c02e467b809a3d1c4e182fd1e8a0cac32b86558eca3d9202ec115009e3d6402e8dc280b304540278f59156201647aa8dc30e76017632a867b1ec901669d88f351562013c7ac8a7d0ac23d8c2a58115009a3d1c2a3892f00b2270c02e8a950c8a0cac7a282fd287e3d2a02ec0530c1a182c7a18f5d02d203dc044910f048a3d2c17e8f4480b3151c7b1854b0012001c02c805d05f21ce409487f70ff221f443c84170b1a1254304860d0c163d847a18f5d0b9a03dc292819511d94ec6558804f1eb204540268f4722620c6c39d8f4b233b1d947b28f53849646726e1c3fb08492ac60278f5914fa15847b1854b022a01347a3843f08d611a423391011eca3d747aa8f450c16192454a85471e6a3d8489881a70e7618c45584a958012016402e858d083621f44584a7d809a3d1c0278f5922323d9453e8085010e1d941c78f4a94fb013c7ac804d1e8e44647b2814f022a00bc0878f350cf61cec2128f550a8e29f43b286491e960c647a2467b809a3d1ca1f87651e95198624584ee822b19847a18169009a3d1c0278f591b86370454a81150cf651240a34115809a3d1c0278f591b863704989802f005a04541168565010e113254ac6611e8605a40268f47009e3d646e18dc106b20d7c1ab834d225a15940a44661809a3d1c0278f591b8637049d885650cc22a541ac834d1ea60f947a54a95809e3d646e093b11b8601347a3867b0aca2a54a618f4a8acb157c2b28734a76301347a3940506ae530c9d88f4aa9870fa41f28f49055e3d4aa02c24704923d241f48f4aa2d72044884c7f302492a560b5943f02960bb408b87348cc301347a3804f1eb2370c6e0916b1eaa442488091191e8a19847b2864914fa15d454a5109a2120d641af834d225a0522884c08501061134884840306be5012a60c249045952fe8909405028d44c60b39130a97b077410254bb85ea09d41d754b98cc6094432d54b78dc2107c3314f259e4a403413e9038a2c31bdc3634ef78e66458213bc6c504ea09dc77b54b58a5a1672a59c3db218951de20a9476a963095c0b88390a5c314ac2f092e0a95f120428692eaa8a3514448054ad890a16ba106c24f041952ae36c83bd26c1435e3a5852d21ad52a60f7931aa94f1b6c28e87008e9f18dc3a754a5a3721b1aa51c16902915286399859f0b5643341db549f8bee1ec27e1cfc31fc20f8c7e6549d82d605328b0c5b709224582a4dc5350acd5266223875b0acd48de3a59236a92f1f243be5495a1a246f2a49d1c51256451aa48c5e92249523e3db87a8a8b31b3c1be81ef28b152361ea9146a91717a49075489a28e1abc1cc5487909647c42a18300a90b0df4919548385de0ebaa40c49f09ea1c02a3fc6950e0151f61be82d911f2240c3b3531ba7b2) (ReplayFast.packedGroup 6 0x24be53e892ea89701dca25546b8dde51aa385c6a90e1524861228920acc70b74b31565b8db2596ab22c4572c8947a602991e8850f0574143558b81b6562aac6c0db2b19561e22f9586a6a718f49a9557d82b255f2a68c6dd29a1599e0ad8126accb03549f5542d88ae50b295dc7432575206631c88188fb718ec3ed41db8c76076a3ecc63b0fb1206e31c881a87f318e41fc55bd84a256f2b1bc2512c6d585e1e49616a8130944a0455b9849656e2ac2c7572b094e9611893a4a25f1b7c89755438d72550aa19c16f28651d3e376874ea8ff1b5ca3f53fd88d24ff29cdc75d27354e8e12693a2a76f05ac9db52a18e924a8247bc74911ed23be0a988ee91d31d244744059809201626e1c4671b85524e3aa87b0a61f1cec98752d788ce4b5a932c46924c944ae233912a9fdf010c7f7513b87ae524c89d566384ba0f5c1cc438b8c6e0e2c8b75661a81a02ac0c6565f87b6520ab14c2ed2c5159761ba8766a83f507c25582a0a4071ecc87f51cf82be480a873c0c10c7a121487384c10d8e06040c2841f239d4d661659358acb70f2c3d98790acb343ec1cc54b78e76080c46994b704da09a401982ed025a0ca2b2bc5c31ea5595624285c10b654d861e39360aca756bc33e486390c60e7ab28c59921ee1e829f1c6a10d4e4f8ab27c75d0d055936211802b0185592e1268204ac9323e44298338ac8f118407387c4ab7b11bcade542981c2126c20e9429017119562a8860b2c8a19542c656458aa2131c2195643809605643ea5641840a4cc410341f383a607cab1fc433001e0322942c273250958f602a80330452051ab1dc0ef09c24a42b1cc7050d7613bab1bc659041158d6121963382ca1f52b18c6dd0e0958be01e887b0faa002420b562d9e2a57a27cac3e91f2957be07995eea1fb095487e40a9815602a4363562b895e56bab14c2eb0065589e1fd9400ac4b1384b11c0ef0a495886240961f8db61b1ab0ec6d108f2127a8f4c16923d1586e3ab87aaac330df492592c12575585e2e59410ac2b060c0bf9156a4a31b6c240957f24a1584e23b849eac23190431f872f0e46159cb07c469089558365bc8b5f0bba2e0ab05c7e70ff603240058134ac1309c41d956078be217cc5a94f538dbe3d4ab02c1fd03c9580e90a8650ac030bbc95755ff81d64a42afec5350bee16baafdc26d015957e60be88070fe14fee07f93faa817054ca055121a24255c439a55998ac20522acad595098e5662afbc16b0692051aafac4212b5e0ff42755113a5ae0fec88955f39e2a56a2af8c6d70cb957be25780c2abdb1f54af5c7eb018d50f606884c52879503608d940cabd3023406a80b4abcf0a3436355e583a6084aaf1c4c52779578621a84c527cd562e049958aab9b023c01b80e502aa012c3e287d12b9a1fec4038f15026a04dc0be817b2a6a02d4296922f10c6484aaefc34d071d1f7e3ef80b4abbb20440e455db8c3e073aaecc46909be1122aebc4e927cd575617c8388aba721cc03555d1805e11b42578420ab9f125405a55cd81ca183c02595cba34620540e442a781de0a9aae4c4db27cd571e3f080b5092a1082ae2c08f01c247fcad542a789be034214ec29d0d7a0a9aae1c1392b8350bc21b55bf8eba1a7aa78c54707ee503ca78841aab7b196434f55bb8cfa08b2adcc679045945ae8b581c8ab6f11bc21255b588d6113202ec20500ba0822ad9c08d018d4d4e1739352ab6300bc1fa81490a9610caad7c3fb08ce1082ad6c4af0a4956ae070849b016956a604780b48697056c1a555a78eae17ec3d85599913622644378f152b32569622a8432ab4705549028136aa7f095c04453fb82a64feca9f55a1811a0354064435da89205221aac35506ba1cd21a5c0ff22510d0e1a583430e69567e1289106ab3b262c4c38088ab37095c1c85599801e02d2a0cc04f2831565e00c802101110c6600b801f01110c1e18c83070e69565622a84c70a01501e78a9406ab270ff42115591809e0fdc963431b84ae1a7a184c13106120c6c39a5117847600ec0b080e5222d563e0ad93fe813f027c05086c6ab1b1334064540388de500aa5ec2452979562e26480c88faf00e43eb55898072057c23087d6ab0f0fdc337843489b7136c36355858bf64d2aac1c5fb2321434e3a683d506de434c8a35413878e504aac0c3ff084d55fe15686c6aafb155c09b557b81e612a405080c2850f040417e812484ff09fc3538286915f0724457858caaf3195c19555779062085aabac03b02b2012c2329390aae7055408392050269480e09392030b1955c62ae8117029155be2739260aadb08c40e981f4aad7095c127865caad313a494853f782a64fdaab3c5250db61302894c1c92252049aab2c46709d24b5a87ec0f921f9558e01e845d234550062369400aac3024c063555f8e721cdc104555d87ca3acaaadc5571c0555661f38e7eaaaf3fac15783650459555673f83e91d21554e3088d9eaaa3028c8ab53d581ae4f52aa7c6111c35550e3609542aa97014c02a93e4aa935524aa5554d99120f44664554b967a0f44594554987a60f5458a554796020f4c589554581ae36eaaa1c2a527be0a8aa9dc15f1b8d481e90386e70e360f2c3c9953b035638caaa0c1532a7f03fc09a553b8dce1b041e582cb0545481e1659206aa570acc6db5527aa4e3ba422d8efca44354ac9108e5ca40f)))) (q (q (ReplayFast.packedGroup 6 0x1a14a0b57af82ea2392bd6c05500ae1a0abd5c6c505415ea648890fb122e21541ba874705ba5db48e085750676098c2c393eca78b1d1c9e257a7af3e5e9648b877eaf471d5c2f8934aaf3f1d1cbcf56fb877e5beabd0c6d1094311e4250579f85ae521abcec1872d0d5dce0ba9388a0835dcc820579b877e59cabccc3bb2ce5463e2f683dd231d5e5e3ab949aaf2b0f6c978579384525a8abc8c3db26e15e3e2ba8b6eaf1716f4bc5421586760cfc16f804d298a0852bc5c18729215bee2de81872df5231646388c52f16468abc6c2d72ebd47be8f781c8af17590c026833eaf13203c0e447df811e03743ef4fe387c60fa47f15787a73204d2bc2c10102495d96bb287c4a2d704040ad916aaf0700e401e8548906b179c41a8896af03173c8c3577f8b9e44f23e3c8310f8d5df617896a8aef7122c2f585b2aef309cc1378032aeef15249c2811f015e06dabbac0c125ca50dc25d82a10906500abb9c3e51f895dc605784baaedf1b3c3255301a45e4c04b2e576d87a24c72bb5c01510015da6a3a9384aecf0e14097814302e55d9641a85e6aeab0dd43a382dd07a248bc42e886121f6215445f8867067615d4baa96f4aec70df41e8972707d55d5e3dc9756aec31b540f78415290a235c328575f9d3e521abaec6dd2c62186c290969d084207f432f575b92420c82bacc5350e6955ae37688eaa61f0f1439d930f152a080c9a392a72ad611bc14e80bf22355d5e3db8b96aeab568c1f656bf8062107cb5f575385e600caba8c25d05024924a42574fa82e2e52b44c48b0bd65a741379688873b166c35a839cae9b0c042a39612ae971c3c3a1839b18a20f3cb6d574984560d8aba3c1750b655d163ae822b06cd5d0e3729616ae8350c4193973f8812047c2a4573d87d23f72b9dc0e52b455ce641d8282ae6f099c8c1486390c65bd290bd2172ce15c46b8884beae6b03a40dc5729ae5221742cd86b123e15cceb9496f4ae631a14b2e572f841e0db41b1572d8c6e1d0cb62568b85d65a2ab95c12306015ca63b788bb118247c48e286b307415c9e3a382d906fa1dbc4358869290e437c35991c0ae4b0f1437485c70182234ca9b81bd037e080c0fd8627025a4f3425d848322be01cc21257238be61ec2b45c2692d155bf624096fca83f099cb7786e904ce18f49878203283d5bbe31e86e3261e5bbcb8d5661acc25034363827303195b1eb63818cae430f7c862571f841e19fab8cd4312e321972b8ed30f152a4d4c1ff9718ae374c3c54a971988de1082b8bd0df11c95c56017818ca68f1cec9a35069844e4c8a78fd06909363c7ab89c6bb0e09442e36d910aae2311d42cd570f894609f41f5570d8c42147493653658e8e4d92b85c0f101855c260cb82a4ae0f1b5445a5705822657da1fec3fd09255c0e06081c0a5e30ee497857018aea2ddab7fc07f00fa0e3ab7ec50b09dd09de13b8ef707695bee2d885b30e661b141da56f98e4a16da9c3c3dd270d5bc620a96f12deb14acb7a56f7a42a224494656f588f2166ab79c08d01664fbcad0485190a22402b78d47b0ca15bbe1fe86c6addb0ff421356eb84a60e3ab74c1ef17215b9e0ff8032ac030f64b0056c9ad7e5b2421056e587fa1082b71c5bd29215b861be8c1aadbf0df458956dd8d0a079c32e56db84560ae2b44d6890b5d5b667518e9f10395b5e11381e528e219fab6acf750a8e418ab69c37d06ea300ab68c52b0b355b3e202853ea31b463436285b2ad9b1ccc1d485b4ad970ae48dd82c0a3bf01548ef56c9ad7e021c23782050cb95b1e015853ead8b1db429588f8ad870e3c19356c184ee3bdc1db56bf8cc652e410256bd844a00ca966d2370a5a177c9668922ad771b7438352ef84d24bbab5cc2e703f65aa2b3ac22b2cea0dac1b1802f2d6f05ac0a456b584561d74a0b83630d0a0db43b34c5998b20f4c1e88c7498b332c41ea8c58ad6709c489156b1821e0522b57c5f123215ab616586dd0e060a7c34281e72d495aae3a690d121f6451c35791c0ad5309bc11281e4ad4f492c48890fb21a21b2c96a839d0e1e1abc8a356a58d9619328b1c73305da458c2db56a38b7a5a72b50c74110d2219cb4fc7c921a24f1e9e3877cad0b5a7413482eb03f607941ef82af043a5054b4285af0e3a4ee2b4ed697156216c42d9853d2d371244019569984520792b4bc53b091e16bab4ac48501821ba4260565d8e8e5972b49c485229d5a460218079008201dc1c78320ad1f4ee4191568d84e20ba4113968b83f60792b44c72f0d8d5a1e17492b8ad0b5a1439985aead0b16cc2d7871d0a760c8c0fd8ab0ad0717ac27756818dba59fe135829eacfb1b6446787170f1959ee0f7967129f25212b3cc77d122243ec1e9874d23821abc96d5659a5b624443579658acef099c36e86c6aceb4324a0b846b08914f3e28593ceace716f48d4548b8a6a522a956c4792559243e3c886bb121d20f641e891ca5b74b6c8a351f78a4247dab38c2d928bd59be1b887470ecd59b631f933ca6731ddc99c537f8eee4dfa1c5c76b071559863619660ab2b0384aca511388ce444aac8c4532b210c260b78308aa7b1ae4a9e512982b644a2b35c5d328cd4f4e0b193d2a4fb1ddc93e528180ae4a0289dc74d227552de1e294b6a853116ca14563588ca58d2ad1c1072b4553c622b94f0acd31d0497155cd820e573253ec1550391) (q (ReplayFast.packedGroup 6 0x121425f49dd98ba1edc2de89dd0db61214a458c7f0eea061c13894a493bb5d5c3db8c5d13ba16f43bc96d91232245c4488cbb09ea189c30d86f90a26148c7918c3b144a28a460783cd2d460df4b86802d20a605bc0984f2385f24f34b6f8c9d234a329c369961299775b6448b85bd0ef2420c61d83cd1e4631fe2ba8cba987716f43b48187271252441c496d30aea30ec63f8e9f2f3d420e2de93cd0aea32ec2f494911e463d3e0c9862a9e47421c64e85e921ca423465384c7099a420c7a795af01d241f424d8f22a79b061c9a249dd98ba16f43db97570dba48b413382cb2df61c149e68685286e1b443be8919122e485442588a3232615d4b9289dd06fa1d9c38782ff03ce0a7c15083bf033a524465d572584ce47d43ba83c5283e59cc66556fb8b7a186cb4b85130a3a1be437f84f50f6e5beca1b8a251452329c36884772eba1df46658919082a224424f5711ae722462b6fcbbb136226d4bdd9672adb31e043c28bc493bb303c4ed89dd2f3550de64e8a49149a5e6a9e6c6db05965dd43824c5d8f6e31745c14fb38f8e084a62ed75718ba5c443db8fb30a563dd43bf8917279a212c3b48b2915fa2c4ca4282d903de5fd29e6c5c70efe24743e68911116e14749e793cd08ea121c86a85cf0c56070c0e696df01a20fb41e791d49f675d5c62e852b0efe5c4436d851d0f6e171c7d99245286e5b6457e825d2e495d0631b86ed08f622d2b92c6d305ce1dfc48b88a3113e246441d92150db65c945c897f30e761d0cbb286850ece0db4ba081e70cb25dc4142572593160b9cb9285752d4a192c5bc81e708125aa425c915f025a5d3e0a2853902395c9634286872e9d50de2e380c1286e5c92bf6c3d12f515fa63b29192ae231edc5c197112fd25d5c62e87b7169e1dfc2958917123248543b48b1305b25fdab88d7ed2fd21edc5a7975718ba1dfc488852b116e246490a89170f6e1da4b7a9711072a5fdebf397f5a6ba5fce5c897f1972a5efe34a9416a6bb18dc9ae57658dae1c14875d0eb0cb95c4617397f118ba5d5c3bf891121f65f4445b913d08f21b4448b889f0a565e0c48c883b11221edc3b4860915fa2624b88825d0e760e6445a97bf0e1e5f741b6838106fe5d040f3828105860b1c38286950aea5d945ca57f1aeae1edc36b97118da21dfc48e87cd1232224490a8afd2e222e42bdfc6d709ea1be4bdf961cafdb1b74bf482e72eae1edc3bf852b122e227c48c8891242a0f14b9f97ed169d5fbe3438cf4afdb099c36e8479251a2e42b9fc20328625cfc9a357eb8dba1dfc48b8919242a464cbf3870f0eca5f72bf4d7570f6e5b6462e57e78ed218d48c9876123e15d962c286ed2ec95f7648e87cd122e228c1f597dd0ecd5c469a49193082a4e1413e876507d55b662958b291eeb0f449e24c5d98ba1edc5c14c5d98ba1edc59e4c5d98ba5d5c36d851d1eea1dfc9c48fb3922222dc2e3852b02ea166c9a684750b9e12fc0c8862a9eeb171c92287770a565d5c36d851d0f6e1824bf383892da63a843bf9053122222dcb888fb31eea0f3c13883b70d8e0b548e696d90e8e28227bac77f123a1f3448b83892da614ac3b483ed07d63dd4594571182ea0674b8857e787765accbab877f122222dc2e383bb1d860ba429586db25f61ddc0ba83ad0b3611d436357e184d60b2c8c14c5d8f6e2d3c3db8c5d17055f1e0b591b498bb5d5c3db8c5d167a4c3e368877d122222dcbb996f49b9f2a5437d930e98bb1edc5a787b72f8e31745c187b7167a1edc6e78b28a34f1614bf04dcf879e5d5c3bf8911116e5bd40ba89170a561edcb6983890ed218243a385872fce1894138937307660b540da81b323e2373c7168d930202023c06e91a6afcf245c74f936516255f1e62e83cf0f6e2e0cbe3939319395f1ebab877f122222dc1e787b72dea05d41d88b3ca66302c48b551a58812105466586d72661383e13e938498bb1edc62e96d32eae1da4304877f122e244448e8855116e1f341f683eb01c6383c6758c6718361d1c2ba979f05ae1ac419d95a32da1383e3db96d307122ca4bab877f123a1f341f683eb01c6245c42a87b70ed218248d28c430e8e15d4bcf82d706763a7c74795a30342383a8d2d7570efe24743e683ed07d6244445b89171146215444f86090a565bd4bc1833f81c61d1c2ba87672b4611941208587067e072402691a49eeb038c74f857526ca568c8b58f9b22623dd262ed7570f6e1824be38a271446327462e86d106ea1df4bf1c917123a228c3e697e2afcb0904ae557c7aeae1edc304877f122e247445187cd2f8e319c5238a4b06ea5f8eb2e83ed07d6119407182412fc3161cae557df86ea59741f597dd8d0a0b0c38257c7aeae1edc3bf8911116e0eec17497c725f51e0e3b483d105ba1d4c3c157dba2c65f6635f8734afaf142c31557d5877658028b1c2eb22c54a9e1e292a6afa758a439a57d18d661c441cc57cfad52079c0ff934917e15f36bb692ab18055f2ebe586170c3e3f62be5cfdb0c4a4232be4c55323e140c68209030ad9b09c41db83b305ea0bdcb668491091e5b2c02a8032af8f05d4b7a8b82a56f0ba495b57c588c61f52be1c71d0b695f0620a9612af7f102432d57bda692313abddc3bf07762e923dfc7bf112d5dde20a9776af73470c3c057b788ee22d2420c2c910822002bdac36f06015ece0f38280af63) (ReplayFast.packedGroup 6 0x5afe1e987410ed62dec2958b0d05b21c56359871523e247149b1c925291149ee8b7972d12451c2e4728b9e8d671acc38551ada6362e2a55ac5cb18962af456086e50ee21c7c39882f105e61e4c8af83cb0d8e2fb4139967b00665afc6b94aa5ace22fb2551c6870ce513feba18353a63646b41a9931b15461b6c3af84fe8e572e2c5bd9363171113fe177877707b24e248c5924d2c290d4e55a84ff09024c6cc08931b0902180c55284870d7e1b143618b35302e2a8c36d87bb0ebe428484983cd01820b2c38382a10e06499c15d83532af2089493d44ffa6362cd4c0b8aa30db62ad43dd875f09fe2a9430198131572606457a80c10596099c38382a10e06146c28f82510112050c39558198f02244487d96711619605e1e98b8ab0273c3c7889677079a424a27fc6db092a1314286914b05960f347678ed3211655fc27f8f51112e036c3f380cab0232e2c5bd85e116ad603e65e8cc91dbe178465157d5a102151c7bf575d8da64b6a76fccbd198e4d8c6644ab5956a5f5459a4d0f88de535a55ccd0f1aed2a965608ab9154a3b7c52c53a18ad615a429b844aa4a318dc23d956a956b4c6c55a91ad89022e2c5bd8b891dbe2d5a76ed25122952ad698d87bb2f762e2c5bd8b8915ea1d0497083d30da62d5c76e9173301d2a8e36d8045007e0e54551472b8ad615a4395872f0a7214dc02b975c95472af455a8aa314ae3b7e3a092e09dbb1b6c17386030a1a452c9d08701059a0b3c76f8385220e13b415982ad1db93b7e3af925f1dba0acc15791ad09d93b7676e8edf0d8d603e28692eb170d21b61e1818710d9602e3b9918a8763061c1d858098bf21ea2c02cc4926ca321ac00cb0d26ca2c82bfecc0b26ca316abfcd487122d57f6bfc9800a6376044bfe931b300e57f436d87730b8260143c883c32f9d60162e08ab51572331c0c390cd2372442a98dd5fd2ffa1b6cc059811300a60243b6852b301e2e242e58791258a596c1e18cc3177232d462d8c0b0c6a07bc3a2931ab0235ff4afe86db30222e242e592c50f16596c38b88cf079e604ac0acc371aa259ec5ee5813961a2e14b3d8af4b02357f436d980fac2e2e22c06c6850cfd602e36d961b17120f3cb0b85cb161a1e44962965b07862e1457a967b166960266b18cbd0b960f0c3c84d5f987a2f8cb3d8d5eb00f17dc8c8580591ea2cd2c01d287248560065518aa50f02492c5f194b71abd0eae1d586c6afff1d5c59a958526962d5c2e79242afa35f4447c57fd8f6657f45c457758d2a1c12afed5fd2ee95fce2ba8bdcaeeb5fcc3bf97870eae5dd49a58b34aff70efc17257f9af523202bf9d7f32fed35266a497f518f15fde5bd8b212feb14ac7ba57f3ae425dd43bf57ebace215d461b57dd8f022cd4bba94b2af9f15d465a57758b9e244445b977516f55ef62948782af770f1417255fd8b821214afe97878aea2dc2bbcc53b0a7a5d76bbc86c6aacf01ec022803f00ea559c9d04103aeba040c50e8b7b15ea1e0448890fb2f0e2cd412e91c116415e1e3c08911116e5c842e79775a48615d4bb8cb570bf62dc2baec7b317115cdebf492baae3b1e043be86d11785597ea3282c72ea9287617483f187765c32081c3c505ca040a1cac50d090212f2172c2cb2e6d040e5bd85870aea16143d985cd078a1b7417c877307e20cb43ac965f2e3a040c5c48b47170a1dfc48888b71232485448b852b2dea1054bf3839520fa5fac0ebc46d0851040e2958cc7192e2874661974b0da2105448c8917242a224444f97e723264d24b0e93850a92075c08182e50d2250e21f8c5cd078a5d747608b210a561db43a3837507e25ca41e88f7505ba2acc8f8881d0e2a21ac48088572ed70fb419f83ea87e31d1c295876d04f2331c64b83f10efe1b4448c89171222224444f91f1116e0b54b7a973f2a064e1420a8cc287e30dd46638c97196a1b443ab877d1232245c488891d242a224445188b70f9a597489e86850b9e2a543d88cc3079e10549a483f1270a079c16180af05395d761e294feaeaf1df492586d119d95d2e663924b19855ce607f81532f0d4a6694c8136ae531dbc3a383d105ba5ca4bb6573387865802b2fc26b2cbd5c96a368900ae1b0f74957546d8e8e51b2b7dc2e7025e0e1419253518dce481c9a856e7aed604dab70c7370dbe198ab6fc52b2e655af602280430cc55a26b739718a9ff0f74b5954a58eae159aa1bc37d29fd4a9e2e99242a10f0a740d8832098bb16048d349dd98ba1edc4ee948b23493f763b28fdc93bb277462e85bd29221edc8d2508383fa5aa2791c2e7254d2776bab89dd18ba1edc0ba8181030a3c8c1ba90872db22464488921521f62d3c59494370d8a123c2459082a86f1edc62e85bd233246962ba8b78a10f0df42de83930eea1b749168267059647d48ab96892cee123c0198cbb0efe0f8448c82252d720bc490a81e52dc2079c0fe86d12f793c8e0c2818102ea16f42c78f232db2246448897ed242a43ec2ba8b4f16f217a487291992d2e1b145949083a1060f3cb65898713165af2841c6d111ca4aac1cd89b1136a2e9416a97cf00653c8e0c2818102ea16f41c987750dba48b413382cb23ea5a248ab9677091e2ac43bf891121f632ec1e783e125560894b5c974b0576499cbee4cbb84ce4d5cb6593e719750626b658225031132ee0ee82a098ff147436d8c3b8b72))) (q (ReplayFast.packedGroup 6 0x5daa081c1030f6624bc65e876d0a56357c605837d26be0e2475485752ffa32d445d97fe925f24bc08187b31575357e49783c902052aee3b786d907924d7c1c494371abe14ac6b092c50f161c5c8ce88cf0b9e0f3c6c98abb227a3a7ca404d9386a63054676967b07962f0a6b0cd5f0a560d4c1e4935f286e0e240d081ad036606d41e58d611f6a3f547bb8f2101ba056ca81975516413586a1b83890ede30546318bc305b21d1c1e89729245e3b7c42e885326ca0cec6c98e2d02aa1f7a6afc6d907924d7ca1b876f190230f41e882dd0796357c5f18737245e217442594850602079c32e86951ac2150c990492f82064c1c4974abb8d9a105423c86d9233a173c89e88bd242a224455d9192a60f1ce46609306a90322ec641936518894c6ea37842908da1c02983d43707121ecc82c4cc18f664d7a600c353168d2aee3429480956722fc89e492f82060cfe3d986d90f19040e1d18b8b02062aec1a985cd286e0e2474f8cc1067e316c60597a7198d0cfea1b83532fee2acc6438c4919de358c600874707a25c9cbb1852b1dbe5b7c1f6885312060cfa081c103198e32f4be7877f122222dcbff410386a617340818f07125e3304bfb8c871ac61d1c16e852b23e20f1442e922f17d50e8e1a985cd07463abe3dd908e87470d4c2e683a31d5e2aee1a997210b9e2dec5a3913d117e246c3c28b88956f094c98c492f82064d7a436cb47082a2e121d2cf870a8e42b21d1c3530b9a040c847435387460e944369307125e0f5455d83a306a62adca1b838926360f846425307a63633243b7931b06a632241e88747156e312c16b83a3074a16fca1b83892ebe2174be6922f02ea2fb48dc91aca5fb0f8482e4eafa86e0e248294c85a0c21e2482e43a5874a0e8c1e18abb86a62adc1d194370712172c82943a587460d4c55b943707120e943a0892f07aa2aecb9682d7197a5f3c93d8cc50eb6321475495fc990b0b5c5ee83d50e821dac3c495fd2ebe1aa4492914697bb0f5474795fc9577302c61e82dd156b14ac38a492f956e0d4c5ff972d18b50e961d18353156e50dc1c4931b157e2aec6258cc91912359416c876f0e8e0f442958edf10a621a448185cb06765d8c1f6965d2ebe038c12081550b0a2174917884287472ad41d1892f06a62adc1c4943726361eec2ba9059303e0f5483083a525fa14d45ee4ab5874624bc98d8575289e355a1d1c353156a0e8c55cc3d516410e8e1a98ab7286e0e2498d87bb20b224bc1df8ab50e823abc7548eab1d5a41841d18c8515722e7cbd38bea957324bc1a98ab7286e0e2498d87bb20b241841d18eaf1d56588455a874106a62adc1c4943726361eec7548ead295e312455c979f260d52be3a08353156e0e24a1b931b0f763aa475687812eba245c377979f183d32166408c8725c258846354ab586a62adc1c4943726361eec7548ead189632246bb8d650e8e0b5c29591f12f4924be1a9931b0aea24bc55a892f0b1e4c6c1a98cc9191235dc1e897d0925f4c6c3dd8ab706a624bc6428c5b295e3322642cab72fc65cb46428c492fea30f2bf1c353263632246bb97f51ac92ade55b83bb156e5f8cc11c2e9030e4beabf1d7432fc560862f09242afc7607c55b83bb2fc64c6c3dd83d520f20ba4767877725f60eb4b1086033022424ac0fc353164160762df8792afc74c6c1a98c8915762afc55b83bb2e8635dcbf1981b879e5acabf1c3752fc61dfac09c6ef228d603e8f8980d91724cbab3cc50d0e0957f629583750e821dacb6296491206083cc06965c8e2b1dac38a4c8586a632146404ab78aea5d0cc0d835326362adc55ad5fd156a32d2afec74107a62ad463c8d5505ba35269f19678956b170424287410a6a4bf455a85ae956f5d0c1a98ab7196a35246aa4ab7abfa4c6cba187bb30360d4c55b8c5b295f331cc07837507aa5a841f582c322952ade2959743190a5fd45598ab705ba0dd41e987410ed61accb55964910ce0fac1f68233302532161e9874106a6321c97092ed18d6173c3bf891121a245bca578c84abfb606c65e83d32e860d4cafe8d62b0374c6c664931b06a632241e897431aee5fd4be8d7a90efd3b7e3b790df2fa124be76f8aa30e8224bcb968c49187a5de62ef92ec9dbf15d46ab492f925e3b7ab81d1b92ef216d2b5fc75d0cfd5a5659a972d16190d4e1a99786a30b061c9c44bdd8e8230dc6aa837d2d420fac161918517ba452cbae86ef1a092a8e61b972d19691c2e6aa878117b913fe3a186ed15450d4e98d875f06a614d424285c109fe1d0497e85af156a0d4c29a84850b8216bc2e7931b0ebe13fc3a092fd030e439c3ce892321be1c2c172c3cb05c91c2eba1931b030e439c0ba8b352e5a1c2a55ac5cf030e439c0ba85c1090a2ad4b4a92e508da535c8d6c7752219439ec0b8b34956b1e7449190df0f922ad43c088e5198d2ad65f5885b177113fe97e81871992605c3ba92fd02ea061c66484ff18960df416c92ab10ba212c180811f21f6219c8e2891d0db62af40c281811582455c2e083ed0386439c6bb8ab517da0f2cb814ab5989659ec6b98737156a1cd2873cabd158217043ba878124962fb48738d7289ff5d0c9a98d771ae6492c48890fb11ca5eec5f6435389fe5ccc1a944ff89fe46b4b5f8b34b03343dc8e9581381c6469ab96c3d30e821dac1be82d90d66521c9b1c85d26c5) (q (ReplayFast.packedGroup 6 0x316c1ba83d5161a0be41c489f587c2413a4b7cc47177225bc38881030b861d047a9902119861ce44fa8c0a988f1c44b968b0d961a25bc74f8102966b010c0208328939b170c872479b8dde11dc3cd496f8e221d040818353166a325c5dc8cc70daa1e1448890d12f9e14d44b78c5b07aa48ec466975d198a173ca4c86ef194525be3888b3506a6325c6638bb9139a1e1448c92150daa45cc66294172f7e1a144b74b358e221e543dd83d320f20f8457a871106a60f4c5a386d5166a15d46aa870b22e624646a992151803505cbdf86852326354259ac3530e820f4c3ca87bb168e1b54b9681030eea152c29a875f15462cd420a90812b5e51bc2148427210a4254040845108da00ac1fa804f0d221a1c061908b086e3c9c2c3888328712cd66b8975d22e61bbc6b791811a252a8e9a997bf189245cc623471182061c447518d571546300459a4aa386a63c1c64b8c5b06ea1ecc55195d520b13c1e1a98f0702061ecc9018aa3300e0be42ba98149e0f2f0c6318eafa602519434282c30db21ecc3814ea38e22040c6608d5799922fb46ab8c4b1d3f1ce42e190209aaf0d4c67881032ec2595c6b94aa38f663aba388c10315461c441e78cb517ba553265ad7cf18030f445904aa58bf21ec2388caa31802040c2c78711199235dc6448a1bafda1e12388c1030eea2a9450d8cc718b61da43c2874706ea245c48e85750b0e161442a88a30f9a32d4b2e83ed07d61d5c29a85f70482038c2b5813306760854389871105aa1a1cbfe935519852a963b78aa5071250dc7478d5717d6312464396712f3e21726abc1030b1e1e14bf6891117fe2eb45f1d0fb2ce12a9655281030b1e15d463c97a90e152a9608187570a6a17dc5528beb190e09743a3837505ba4704a34885c954b040c3ba858f0da21e14bf68919122e244448e8bad242a224487d87cd04ba23941cc817505aa16dc23a86bf0e6a1cec6418415154a5c3c9a44bdd8eae527a55dc5f721892a9644097e895472a8c552981719912a9608197210bee5e1a551cc0102062a8c3c2891121f62aec5ee8be307be2a946644be3820641e43dd97210bee5f3cbf597f297bb312c6058b9f2e4217dcbf54abb9802040c5518785122243ec48b88a31232485455d857517c6464c3b3870f17ba0f7c664945f17d92f7683c8bdd20ee1eeca4986950bee35425f1c7750d0a505c5ee83df1aae35d429a875f26a64ed25eec77520f241d43dd87592e4217dc2cf8d5326a62e1e95d8d5095770b9c600810315461e1448c883b242a1b441b68b8707be33245f687bb04ba423cbf48d730e760c940d3927305862aea5c3c2e720f21eec3ac972106c6447c2fb975b16af059cb584aa39aee5c842fb83a38aea3552081c3a302060f0c5ab8be316f614ac551876b18022e1c0ba96f5117650dc1c48e8f30012e1e5518b7b16ae2f8ca1b8389020609c41da83b305aa1c9c1e7927b16422f745c34be38746040c1e1960102052d5e5bd83a315461d043ca810306a60ba41de873920422f8c5ab817503360c948788b21168e093c1ea8c812dea0e3c2e785df302222fc0b58b71125215a48b78447170d358e375838a99034a943ce4be382060e8c1de960096af4d1408143a397122a8c1a985cd0f2a1eec1d18b5718022dec987810296af0e24a1b907087472d5c1d14aa382062a8c1e18c0117c635943b68aa302060d4c2e687bb1aee3c1c3c28917122222dcb7a81750776312c1be979f271232225f1caa302060f0c5518103077e30045518b5706a617340818be3071250dc74f8ea3190214ac6b196f5227a05d4bc04d63917622fcc02891b0f0932066b18c3d19021e1481bd79f122d2f8e600810317c640dc5f58785122222dcbbf94b2a06f040c1c997dd17112f8e08183931ac65f745f14aa397160e8c5518102a0431b643c94d618a561db448b891123e222dc16a93812de92d5e1dd810295471ecc48649f5a8b21a143439417198927363ca90e69397457489e410382062cd24b7d19319851cae371973e8207040cb4a896f07921caa4b7c1030e563004b968d6112de43fc36c878d0e722e7c5ab8c4492df3584081872b18022dec23c972d07a61d044b789f5139a272c5ff943705ba49ecb6f8c4702f205dc81086a92bfa15d43ad8aa2a0430b7429583d30e821dac8a392cd124a21548f88587067618e431d96e693eb2dec600852b07a61d0436c871505aa0b744fa8bad1b9e2d5c641496f82063584395896f2d29357e34a936892df0cb45bd8c010a560f4c3a0871505c2357c3a08b7b0a560f4c38a82e10db20b9c1968c01228e249c4929215113e228c4b7973715ea5cfc5c24d6182061cac600972d06a63584757d0ff0db24c6c3c690810e72364e20a8c449ac330045bd965f1642040c6008b7b08f20f4c36a825d0f361d04295871505c2597c6afc6eb12dd32f634a96530cb525be1a98b870456505cbdf86850df21beca378b85082a40849e4907b206e013410d82330702039c2c2896f29892d5e36684150db21dc4165935104ce11d4a0a82a303ce02bca3c934895775ecc191472b82060f4c3ca83530b9a1eec84f83e102060d4c2e68abb0e565a541e28af48e570f4c6008b7b08f2097436a879b0dde1bac3ca872b170e2d5c2ef90c9088e2dc255dc7951d5d040e0818b8a925f0b741e883750e8e3b7c42988691206) (ReplayFast.packedGroup 6 0x1cd417987109547355c5a387bb17861d7c081853502820c2c3ba86dd05961c1c38184f50d0a2a8c1be972d05b235dc3c286d1170a246448b85f51122212cba68d169547312462587850da224645519215232631125a3cd570f763b3c18581030eea0d4c1338b470dc646545d64bc382820d4c678972d18292eb6371826705961c1c38182a30d36531a5c2c2d906fa14d45c386c50d761e143688917123a4b5442587cd02ea52141f5912503ce0b0c8ed414182060504385830a957b0f3c5ee41418616040cbce8abd02821eec18583c5175a316c66483d517092eb60a08abd175a2ee61e9954c975b2af418583c502821eec5c2c3e120f12bd61a98b85192d050655e81412f9e2e1465a830b0dba2af41e281030eea0d4c13382cb2dde0a8c3cd8bad15ea10540d88f790aea150c6614b8586a6318c1e88b848283040c1858abd0eae17dc0a087b0975b040c2c78d712fa2320a0a0c6dd0bee1d5c29a83c504ce0b2c91682a323ea0a7c05f9685040207ec0cf81b11576438c8b192610e220aec08e81412202565c34b843f0cf92e16081858f06a6318c67797d1192d2af618581030e160c2c081979d1579216e1e9885a957b5e1c18583c5157a040c3ba85350ebe4d4c5a3c35306162d1c3af81030a6a1eec8739079170a105484095af28de15b41a48a56968f1eec6768cef2496246490a82672d592bd683e8575082a354255ec10306160f1455cc6dd2e420f7c13382cb23aa17e49f382a294af42543b290588f3751bc214846d0e091c46362848f092254dc019470b8b86504a35bc7370cb90e8e36c87b30f150c2e38883a307920f0c18586b7071250dc1f090e719091ade35b871107460f241e196948d6f1c441d183c90206170c1e1830b0eea0d4c6648bed158233c455e8c4b0ede097436a837d05b25d846b986df2f7e35d431b8743290e21741cf81752e0611d424586b70dda345a1d1c30b0e22040c3dd83a30e160f341c49437030e15d47548ead0f36321c6248d771aaa0f543a3979f21c62494c098d148f370c2c1d1870b07121eeca1b8ead1d52040c38883cd030e3ed42ba879b15721d04a1b81032d420fb41f580e32b462bd452b90e32f0d295e3c0975d122e1bbc42a8c1f26ea31aa3cdd43706a63224b6c903718951c2e1d1830b0f761c441dd870b03420f84873909e8e170c2c1d1871107760f843dd90e71f720be484f81ad036606d47f38f810e163ca21d1c71102060e8c3cd486d8dde5d721d1cb8906161c441dd90e707460d4cb8e891912224854868886d22de2d1c2ba8c011aa521b61858b8a87471c4408183a30f3746141e643a38ebe040c29a830b0e221dd41dd82e726a60e8c5c386bf0916123c2488735063a21b40c0879a90db1c44081877505ce1d7c29a83a3170e1afc39a831d063e1244247848b26a60eec185886d0f370d4c8738b892eae295c4888bed21a21e6a52bd0e70f0224448688b8b0f371d048a386ef14ae2964b5480328747040c29a87750ebe4d4c38883bb0616173c2fa90e706a62eb41d18bb919de1e6c6634bb986a61e0436989191222247490a889121a21f349c183eb19e235cc68b84150ca211dc6b74bad97862fac5f68b218da24daa1d1c35307461e04ba58cef0f3735dc68a83db84ba1b543cd43a386a62464488921521a24e0c67897e91ae50c2e081830b030e461c081830b030e1c441e183bb07462c842d083da8e1703748b543db87b650dc9c3873130161b5c2ba8d5518f21c2c61b8d510ed2245c31a979e964350dc1c48103164217e41ee96cc9643011402096d487b7040c3ab85f726950e8e185810307b65e1a185c30b02061c44bc383cd0eae17dc8ce430b87461c441e4830b0206163c1a98bb917862fac50d8bac86171c441d1830b2f9e1c441e48b20998735547ba8c7896432dc42948b2107a24f145c444ffad7a5a22185c3c902061dd41a985350eae17dc5c386bb0d7e123c18581030bee14d45c3848b08ea1aec8c88bdd079e1d5c1a997970ad656bc68281b509fe325c661974b18b61b5420a8919123a0dd490a88910f9a0fac3288d6f84fa128a27fc4ff1ade217448b922f0f02321a27fc25d0e260e648e2891d09fd35be44083531ade0b0c74986d51d4610548c986512fd21a1413e8f1d0e0a5bfca1385249d4735c47ba8c829d2733bc7ba8c629adf22041a9946518c6321c64187852fd248d2682c05709161b148928181028e021403b807d24c65a749309069044e1bec15d430b8e765c64185873499c311b427543a387461c4466083cc87470e8cb904b878b5e06842db43a38e220f246ab83a289ff1e045c443a3820617e417387590eea0f7cb3a924d19c20e8c36b93530e765af42d585a90b3e5c0a1d1c3a30f0a246448b88e1114613fc1b68575170e354a27fc363041e15d46828d5309fe3542670c3530aea33826abc1031a2717dcb90486d828a0472388c1030e2221b4623c5c3188e1c7c8104abb8a6a17dc2db486d95761c44081886d0f764f341c4943720b121b64368abb1a260e24a1b8e8f1d2615d463c870b206e30da689ca1d0e2121b63888103030e510c55d83530a6a17dc2db86bb0d8a123c1da92b70e3e0e24a1b96c92dda21b48284c478b86311c38e9020988f061c2e183b5161b1b142da4abbac021c424b7c18721c50f6e1ed8aba8e23311c388879512de))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc999837527c64aec89d8d36a7c744ec69a52fd87264bf227ec6cd0ca2558c0e384fca7a3084434953c79a924f1a211c3fb08454f261eb874705ba153c38a53c79246437c492922f0f2a0e4c1eb885505ba1d1c1ba8339041e0cb41f0935515f54f162bc8d28a7631b749d853b58bb62d729cfd6ff22054e563778cf0a21b1dd431f910c89fb13f4309520992065a7c4804cef8baa4cea674c15924110d06026804b068123fe36897b6842308443e0478f8e721e3a47dd36919d10e861eb82dd0ede0e8447f8cef10ba1aa447d53818bb645fa9a8c77126a14a962de85eb0a2618a23d0d2a50f414a3e94785e130314dd61d086af0d6a59429b0c6e726c1243e2dd890ea6cb0dd419d535584ce0b2c15c53498d5a16724eac3e105711ace4ea86b3264335245b55311a62204a2983c5d524254bce0e993d103e9469e61a9323188144ee3a383d705ba1c549b188a310aa0dd4b55965d06760ce44338579046e04241f583ed29e6038c4204a6181c619ea4eac3d705ba1d1c9b1885513aa0dc419c820f114659bc530857910960bfc0f386850d661b6435b913b07962f4ca1092bb26462f5289dc25d03de44ec69286eb264634f2618cc31264630a24eac3c913a92b1e2ec85d51a4234c467d8aabae624da24eacac72cc6471449591c921f6219c55582790db20f5c16e874726c6228c35989d518565f7c28985d518592b1e1e486b307962e6a555c74707ae0b7438a85270d660f24b3191c5125647242e7827913aa122c5c34a618e8e0f5c16e871526c6228c42a884b0d660dc4b378301067603fc232854f239d275660e930717351ace1eb874705ba352499083752d561c549b186b311a2219c480852b10aa0fb41f5965d06760ce40aa823301c616142c085410d0a012c4ea8a611556469a4eac2dd0e8e0f5c9b188550676012c19c823327c6352413c8843007627543288a95158d29861eb96ab0b02040c16e874706ea4d8c42a833b0096219c1f683eb01c60ce411987150a52149c9908d490b7a568c979976d238a24ac8a386ef14c2469a99ac1750b614c861e493212667160408153218f724c82997c4470ae14c862e4832d261f0e241ba9070a5e7122c87292f319dd4c1e12e86ef22754a3e37785e10f4135263a38d488b6716c42d9871d251d4bce12e8bde9a930b741eb8d48a59b099c15d52638d761c0a91dc75b087e159a915c28905261b1a901c5ef266547d6596936916710b7e31d82df1039476e05e8487097d461e3ad856a8297059c0a5515d8f921dfa27fc73b09fd421e2958cec9aab18fc6aa507ba27e492a783c0211e0d41de2fc848b2df2602283ac6dd0e0541a648f8398a06f080c8434ced99da1a8c35492da9ef3212c17f4f758db6011401f83952acd3c763a383712f193c1e03781309d5b094c88d4ea38dca4bca749c8b90a56166c35896c49ae311042034d6fa72a245a6abc75b2e3d355629a9334996b12142df8cb50e3a16ba359c37107ae0b743a0876f26c61accbcf4d53aba65692677c3d705ba16bc2da85cf02ea33bc3ce48cf8e2e233a6a8c917122247c445b932e98971b5c6254d1788e2149268ac5350bea5262682d1c9198a249435491f099e311dcb834cefa1c20e82676c76911f247c44918917278d331e3778798998b1db43cc8925301e248a661d22b24b132d6372981c99470b6412e81ef073e53e41814c978f6623d2643c535273d32161e49410990747c445d859498f305140194c6b8d0a1c0a631d0fb11a1316e39c83c90f19312e34a8702989343940ca90e2988f1704a56465b8dae196a61bc2d90e29307e36e82a098175a5cb4d85ae9803434487d9488830b061424885b697ff0894b654beb8d0e23da5dcc6dd05452eb631b956a97131a1c9b346758dd619d25b8c5df16e12e1645c87c926165b42551c2d914374f8cb2c877c876749a49214353a26a4d32185c0eb01a1050638d863d1fde0c8a081c3530616040c0a083c1188d05060a08a1b286e0ecc3dd838906a60c2c1df905894370c2c1a9810305de27d60c392b887670c2c1a9826b0206061c1df83dd07650d4ebc3830b06a6481c37389f51436316c5518cc907aa1d1c081877504ce465465186ef228e24941a989f5154633243b581411816286c62d82d70e8e0e241be81030b865d7a1a9c9f5154633243b581411816286c62d82d70e8e0e241be8353192e331c3dd87851d525fe2551c1030eae17dc8ce81030bee1d5c0a089f51816286c62d82d70e8e0df41a98c970a6a331c3d88785079e51a448b4a1b8ebe05044fa8c0b06fa0d4c64b81030a6a0c2c6898a1b0f0a331c5a389f502060c2c1a98c971a260504605837d14361e141e58cc6943733243a089171222228c86887670d0a505c66290e722dd27d61858b851546286c5dc8141286e0e241e589f4970b286c5518bb9028250dc1c487bb15eb0f848304abd81b2558250dc1030bee1d5c8ce8aa315ea0d4c081830b02820e24a1b87570bee2eb450d8abd170a2e225d6c2cb0dba099c3ba8e9105460a7c8ca93e7057644040ee832b197a502433e963108d2531a50dc1410206163c1a98c151892286c5ff4aa39aae439c3af81030a6a2a8c18583cb17592f0e1789752975b040c1858141168f481c373877504ce4654165935123ea0a7c1518b4706564f9c15d4b47a40e1b9c3ba873703fa) (q (ReplayFast.packedGroup 6 0x306e1ba8ea90ed25e9c1df8375174a16040819071034206d40d981ad0b8e3ed47908f771faa4cc460d5335a66a4d6c196838906ea41629adc9dd0f7535866b08784a66b4ccc196838906ea27742e49070a65f120428684b88cab115c32a5321802a20340bd4f799ef2245a8cdc50d23354c7629685dd23a54c06b52920d24954bf622e84612c394bce3429144a5bf33a4001867aa5a7177493550eb8dae312c34a90ea97d31b6c5f4525181fe1f5a918d7b9245d472613382cb078a516a8e0c4791169469e108919580be2db289dd0df0f924d6c8e0510ba7a60fb286bc23125e52e263678b8882831cc40a050378eda4942810c77723153dd6b0397709dbf1dd48ca4d6d8eea442a6aec5132d05355e2ea90d69aab01bca254d518dae5dd26a6d2451ee934be3ba8d548ceb1d2433a43958db60e5268dc2f12d3130e63679366956b1eccb3e47b58f6a30e2483c5c30786061c1da871f156a241a683d107011201442784d05809a50ea66cc2372879334e367936703de48c2635c6cf0d0e4d9c626d2df2575310e0ad87d6987b1b345634c398b7630e43c5871728e530e62f686bb28e61c942d74c318596507a352c71723391a8e2958d510efa1a8c35291f111764352615c51d097e12ec24195b7294d2fa628e870697ab14342754bcf8d461df25d1c3c917452f263da8bbd8b924b125d1c5c90f1d2e8636f96bc958f10545634af59232224456347cf8f9e0e62563c4f72c252ad635d879294f31edcb574a638bde5f5a02fc05f2665235606882ba80bf017c1e8857511aa08444ee96af14c65ea43bf8d4d0bda2b1a531c8d50f6616040818a630bda16ec53c4a638b02040c02f83d10aea23543d986d90b92316c962878b2cb61c5c8ce85f1186a2f6cb3d8d4a91ab4ccc1e8805f2fa2298c46a821113ba2ad4563c5bd14f1298e46a805f07a20844be88d6c91ab08444ee83d106ea0e4c19686d911aa16ec3c5873907122bd246ac6d90422277446a82c314c631ac9804a6380be08444ee8375065a298a46ac05f04222774a32976311a929e61e8874705ba29e486f8edf263a149c99a4ab5842217a42ba8d5c94f30dd443483ed038618b2531c8d517d20be41c483cb20b1017e2c0852b07a20dd43a382dd00bd24be969877e91ab2fa49b08c4280bf3b7cb94885310d224bc19d83ed0aea017cad146b3871241c2108c6b311aa2144999821094c31d6c997421191aa1acc10888518db21ee41d0c5c90f21084653083a107ae1d1c10891470dde45bc8e482dd06ea298c69b8d2d0bbe348c3ad844726d21a0c342820f10a25972531c7470baa17646988d210eb6111c341820f158e214642883388743235410891c90b9e1acc1d087b9121d0e869998a61091623542e182112392173c1eb8747228e1abc1d04a6184220f5c3a391470dde2d4246acd4911aa4c841eb874705ba2ad45c048d59a9223542de933326412356990972d06ea08448e485cf07ae1d1c8a386ef0d5e45bc35982dd07421aec2458d1b184a23545308bc9245e4c0442e87150d0a215429483391aae341a530ca6314ca0b2c97796a291ab4ed408143a1ae8e0e8227ec2cb2c610846492885507ae0b743a383750672083c49190df245e13f49e388a30d6608442c0972d2cba040c34285c91ea6235438b873917421a1c33f8ba291ab4f1c35982110b022354081421194c24f1c359821111ab17248104211a78e1acc5308ea3124a21541eb82dd0e8e0dd419c820f0676248c86f922f09fa0d0445c88a32042170c5e7899917a22ef498385d508f2166446a85330a6205e45e6965d0d0a056409b93230ffa08445ea4a61924a21541eb82dd0e8e0dd419c833b1246437c91784fd278e0d0449587cd1146212c39c965d1736119411b815918791c2e36c87b90f211ade69685791a4113f69e386b72826172499987470d66249445186b7278e504c3738c5b0b922984385885507ae0b743b783752cba0ce4342820f185613f469a8635257647c469b852d2646348a27ec92511464f1c35b870b282617243738c5b0e8e1acc53089272c2e0dd4b2e868510aa0f5c16e8339041e30ac11b833b02b2119417c8279068224a43e5892321be48543b785d50af234149ba85310a6605e409b88030ffa20044138871274a29e495d84fd19b24c8c6694a79846e29e49e84c2b9a5e34b495d85791a624c8c6904a61952a1a1437d876706da40da35bc9251146215449183d70e8e0b7453083752cba0ce4342820f0d6e30acb96927b2d8a15d431a8c3926463132615c6b7124a228cb2e885507ae0b743a38375067208dc107833b02b2119434293c7068224ac3e6892321be212c61585c9187a30bc61692bb0af230c261ed2ab07d60fb438a8301021a038c3eb4c2b924a21541eb82dd0e8e0dd419c820f278e1b9c13c88a30d661e443c987170f724f8a35bc9251146597434282dd06ea4f1c373884b0d663d4c35b85c903ce0bfc537d333160d298649288a310aa0f5c3a382dd06ea597419c8685041e4bf46158a612e5a15d461f92bb234d298649288a32cba21541eb82dd0e8e0dd419c8237067605642328279068224ac3e68a6f27920fac1f6913b14c130ae97e8925114659743428375278e1b9c42586b305ba3d4c35b85c903ce0bfc615858118794bf61eb8375065a0e249e387950b864bf29f1d65d0d0a) (ReplayFast.packedGroup 6 0x1d0439c879d237a2e4c39c83d5197e2c9a672c3cf2725331e38d87192d192c360ba934485c719c417187391675290e33882e30e722cec3388739170233bcb498103147f1c743274671970a19c43a086cb05c64cec1e783d527262c5246fd07b237919c61718cef2d26040c38e8671147e290c5c286cb0e82237c1e7933a9487193c59c4441888213aa51fc741170a1b2c99d86712d261d0497683cf16fe237e8de96cd124919c633896930e824bb41718cbf166519c65c286cb05c633bcb4981030e8232fc99d87410e3e1c741e796b523f2240459690d1198d193e2de8187161a4ada171c741170a5a6c1088739164e19c43a096930e7233bc08196a905c643242ba8881170a505c342873b1b8608ac33288a307a6084417c871f27061d9c491836d06fe22e4ba28b770ac2237c327976f204e08649f893a491bf15045c096bd0b2919c63a096930e3a1ce467781032d520b8c864857511022e14a0b8685232608ac45183d304221c7c9c1876712460db41bf83810b0a437cba2867119ca4434afe97af17bd19c6a4581430ac229045218a3f00ae199434c91f7220e034c3e987d51062226c10c850920550b8eb6c96930e3a1ce467781032d52228c3a08b850d0e237c5f592bb046a1bac338842b0aea585c1e9879d124622e410887172dba2ddc2b385ef12fa2e045ae852b24f611ec217859d05c60b840bc8fb2adbb10ac39c8b7728bb1c7438b945cadb31ce45c956cd9146237c5c2871f0e2e2facb9792baad7b44f423d8b4d24062d72b58c5ef1a195aa61e98925270535762458d5cad3f1ce45a656938e822e14a4696932d37492c48890d12d355a4e597873916d61d045c286cb24964cec48890d1237a0f54b5654c5a98a0862677d69f0e822e1439c871b2d520f54466858112462dac59787c90d961e143c08cef16822bbcb498b62ad535aa45c2907b2d3e46f42c08b2f2d5b2c6c65f8b68ad531ce4b54569f970a1ce4b4f89230f92492cb54c58116d55a7e3a0969b87a61e72b4cc3d511995a561e993c0ad1b09c4b1056898902147436d84eb0b8e370c8d854818d6a5202b42c3d522de2ce2530ca61088e4bac9cd814522e9435686a88bf26dd5a0e23a96d0a7831e7c3ce86af278159f6341869eaceb1edca3952a38a3a4a8ab31c0812caf02140e756538a5610542a4539981fe054c9cc5651882a5da49c656078e3a1c5c2b355a58e3a47e2ab5c74b2ef155360ba85bd0b610d4e1a9877ca95b464c906877ca29f14ac3659466996f14acb354c7b8a565dda339c9171146246447087430e3e1c5c339972f0ecd2e1639d8b67266655343a094ad170a1cec38f871b0e2e5eb463d8271196e1e1465f83bb2d220ed4b39818302fe453cab587812ca155ae3c08be4a29f09e4b4696510066339c241914e997f0f64b0083152ca532de39d94ad170a553465b8cbf2cb2343638e9498997f1ceca56954d0e8232fc9708b58997f553463d891121a209c43a08cbf0dde451c1e79342997f1cec9e68d0c996f2444868891711461d0438f85cf25da15d43cc879d0dde0f3cb5a8cb707aa31b265bc5ef0bd6352a63dcb852a9a1d0439d871f2ad6173c65f89171222228c2ba90d10f321e7437783cf2d6a31ec2f78cb6997f55343a094ad2ad6173c976873b0f0a581c64c8cbf29165692b03d4ad2a9a1d04b03556b970a55343a094ad0e7655acb2b8b372c0f0f4c3be86a12c0e451ab2bc7410e3e245c48888a321a25ad42ba83cf228e1bbcb2b565f82ea4ca2aa6cb852a9a1604081965f13ba4b9ab2fc581020655342f8873b2cb315d45b9556b8e7655aa65bcca500be31b263dccb700be31eab2bc71d0e2e55ac5b98b59088e29841ac8682a6534ca4b7a56538e3e1c5cba45651a5c22d645a493cf15ed585e027804d0ce9584e38f871d0776061c1da86c50b6d559e0e381250fe21fdc40391a3000a05f291ed23d0fe1527e2e380c10dd230aa5c2d5670b02040c5c2949f13ba4d7aa4fd5672a9935a69aa86dd0596087c381870708e21a7a6b0c6db20412e165c295670e7635849c9949e9ac3559c2c081030e2e27743d54b85aace160408194ad0e762e146b0949f13ba5abc6b4805f2b4b15d465b4d698aea31ea6b0c73b07be2e425c2c3d907ba322c6bd86370e8e277413893cd256e0eec6b48175170a240cb2e8685294e35846795567aace0f3cad2560792461f243bf94acabfb16e487455d586ea574eb5083ecaacf559cad2d4ad0e764574491916f1719565e3698af6aacf4e4cab3556b966e017c59151f98bd647e2ab3c73b07a62cdaaa6c73b172154fe1e994f9a28e44fe89f877ea95f1bbc2f08798a95b1ce439d8b8ea93f322c02f8ccaa91b1ce45b5548184f6128aa3cd13d28f64e32a37c5c121c951a62de90e4a8bf122c2fc85aea8b745349b7879d117e1c34983544b822650f6051818ca877147425d543788e254faa0fc37d0ecd504e2ef926aa8231d043cc53e384de3b7a47cc2d711f14f463a6948ca79343dc46652f78b320f3c97b53c78e0a1c2436c87baa3cb08c48f251eb839247acaa053759ede151c8224909a5761a1c48453679096228c9ec96dd2cdd4cd660d8c32a6630f9c830531182be04049884fb58fee04a2754d193082a5da260dcc1b266a469c1e18b3c98374d6c99a832d07120dd48d38b970ed23aa460d97a7181d))) (q (ReplayFast.packedGroup 6 0x1c74699864f196d10fe1718739266634cc3dd897b19be0c541718d3b0f0a244487d87170d0a19f421f85791a5510fe3429369087e343436e8bd9282e4f3463a922f19613436380870301f2149266fc2e316da1a1466f94a72665337e171873926b532fe4ee8b6c996f32c48d3941718e92fae2de919892f70b8c39c8b9690472e1420a84950d960b8c39d873926b6492c48c88912f822b1c081897b0b7a208a4bdc73b170a1b2c925891911225f0427a8495082a2b1c08182e30e724d6c4118beb12f618c25f5cb8505c61b2c2e783b3170525ee5c2857505c61ce49ad84f702061054365873b0e3a1c5c30c81ad11ba159c6e1908091bb1314b0683b31a9d208e26290ad1b86109c21490b50056020426480d11ec10ec65c18cb716bd0c5618a82e3169d0c565a083152d3e0ec45c286cb2e42173c1d98575167e17ec5a14315862a1796595805f162d0ec699982e30e2e17941d887978aea337a2f2c9dd28e50c5639c8b4d05c60c545a743b18be227743d4431587ba2d041d88b850d96524c2e7857516862d14ad383b3167d0b8e18a82e30b9e1ce42f287972c262cea3cbc5e5062a1e5c17185cf0e822e1439c871d04220f4c59388dd10462d749da86ef0206451c9078927169a4854489482387a6208c46ec5e5062a1e5c1718b850e721c745c988dd17d5208e17185cf0e3a1ce42f2949910462dda2f2c3150f2e0b8c2e78741170a1c7436585e504220f4caa691732d4e492c3778175123216dc90a848509162cfc5ad8b1912275ec48c945e58f2e0c5417185cf0e3a179490793328bcb2e1417185cf0f2e0c54489924b12324854365858f1a1a10549549193271a1a143478691007617942ba897b05c6173c38e8cbf282e526458c4cbf963a32fc5984d0d862a0b8c2e796131655244e17185cf062a1c743cb85db0206483c37787410ed62e1417c924b1232245c48890d1228e07541e783d516562c5cb668cbf169517962c085e491ff08a499148238aea1e5a132c91322dd075644892150d9618d420a847711fe464c9c684a303aa5204348809103e2208c1324c798d0e23a25f5c5cf18f245bc4939215255215d42c08beb168531e62ba8b7497d7483c081497bac262ce246ec2e30b9e2e1434392f0862b2e143cb8beb062a492c48890d105c6175408185e10b9e4eac8b788dd16b625ec886910b1695237618a8b850f2e2fac9258919242a0b8c2ea81030bbe178446e85cf18f22d4ca0b910d0d0a464c5a14c798e2e2e143cb8beb062a5eb43a0924b122e228c48c921505c6175408185e111ba173c38f8d0d12ae4324a0b84450d0a464cb528767167e079c1b686db0a3a171c8ed977d18f25d129d5c741062a2e1492589171146237438f83cf2d6a2e143cb8beb062a492c48b88dd079e5b341e982e30baa040c2f085cf16b62ce488688c3a712597c5a5431585c62fac2ef85e111ba173c5c287390e3e1c5c5ae898316ee46045c9868725e20f3c1e98b3b2c020c5488f8363041e087c46152f18e3a1c5cb464beb8e722e045f58af327560f3c1e992f116654eae5c293ab16fe56963659172a7572e145f58af30d9623743a0871b0e32099c1659677219208acb6d82bb079e139496d86ef16a92fae5c286cb0f2e0b8c2e787410f022fac1e793aa97d71d0448b88a311ba1c7cb6696b516fd23763cb8741170a237458f83d504222cccad28af307720b2cb4081e717d6451c4939215271a5f845a24beb8f2e0b8c2e786eb17d556965c2873917021b2c3cb82e30b9e1d049d5d75d22e62fae3778b7f16aa3434bc748dd8f2e0b8c2ea81030bbe17842e78b850e722fac5938b19163a492c6868919164a485488688dc97d70b8c2ef85e10b9e2e1439c8beb16ba2ddc6868b930d0e54925f5c3d5170a08443cb82e30bc2492c9d589110d5a22dcb68817517d64d145964beb970a1e5c9258911116e4eac35696d102ea1b2c8b982e30baa040c2ef85e10b9e2fac4b3910d22162d0a5f5d6b1268a2ce246ed2a9162d230e5c2879717d6237446192a90f920b8c2ea81030bbe17842e787390e3a1c5c9258b5d12fe2d345bb96fd0286159c066843d0111442e295924b122e227cbc1891d0f9a246444892150d961054a56961d2fd21a44885554d87a64b6aa92c3d52a4a5972462d20d0f0917963c2891121a2245c42a891911221d041ea8375228e15d42c386ad0dde127c25185e501c22312436c3d510d91e5e3cb954d16c91e5e5c2948d0d960b8c2ec85db0b9e1e5c5a88b6122e634345b4554da91a57f4ad2954d16822d8cb49d16516a15536aa6895d12c25e64597554da91a1e5c5c282e30b9e1c74aa696a6ab4b52343cb95a505c6173c5c2871d0e2e585c6868b690d0e5a369d6842b0acd585e5b185df16c11e5e1e98796abfb1ce45b582e30b9e1d045c286cb2bfa0f4c96d86ef221a2d42afec71b0f2e57f437786db165e2d4424090208f2f0b8c5c283cf0f2e0f545978b1b2d5a1a1c339924aabfb2e149d5c6cb0e824b6a886c73b2d1143de14280df050141ee348823b2d490a0e815861301c60374141502b81ce0384141502788124eaa677d2a721ee52ba663c8ed06cd244e48992a898df08ac9aa4a438e825a6a338c21118dd0b8e33896930e72290c1718cef124622e489e924316ba331c5a64cef99de0b8a7d9c92311722c349a64cef8ce2) (q (ReplayFast.packedGroup 6 0xb641f483e50f9e4962b09c2d904ba07bc92c924905fd57f672c86491dc9567e35f863d0d7219042369567897e109aaa8c1132aa152363438f1298a311c46844c4f989e1a1c62854898d7a1c0a9a0c27b166a4d022f8c5f10f5934ee0818d3aa9033fdc30890ba94eb040c53a546788de57d2a08cd6f0ef943b61898386a1672f0c8764f5fa1723d7c26490b29ebb3d7426790b0a16f1a1432d4f63a17a42dc2648f62a7971d5c29a929ca787122c27953b5a37a2ce28d9c05700a212048d953ab8dde50429acc7552f594d2635d84d90e014c9e021959ea5e31d341ea9226a53b014c02b85708977142c25d5283a53a03228fec75f05e21cd28f2c18723c716f4bbd4fe18c163f828a0c3e720f1449e0879326a21b1b9c3c9507d82d64dea7bdd07d0a8e3dea885c3d32ce141ee16b836f2c910e2e375825d0daa0e2a47bd16f22b223da834c84b26c5409e234844c9f0b0b648344f338d0a1d3a6b5c27b0eea1afc24897d29a9f1dd4bec85b6957709ec3ba85350bee1d5cbed8aba8a5314a43a587149a3f1c942d587a8868314ec29e86bb06811e3e1e4878e9a3b14ac8f84d11817a1302686c3cb0639342631f863d0d3d33d63c2920d271933c612e83d310b1337e16c948899731b6462d4cb7917e24a446091c52d2932ce12b838c99430944103427585ea09d41db44838906358263ec27b06520c94127931898ef434445b852d0bbe4d2491b4bd58a5a4f2a04ec09d00652e163ba975895b71c4c3868ad987a6286a54fc27b008601041934a61a3f6449a4c5c27b00f2010c02080772d8525ee58c805f16591ce654f8b3089ff2ccc2e88b308683124424284fe84f709ec2ba83408ce7017c59342e389022f5213dc27b06820b8c53c933285c719cc58e87170e7209ec1a0867305c6262c8b487a90b9e2e1402f8581020647f4b3a8ca1229e25ea171c34105c627745304a9f80be2c72530d333068128fe599805f163d262e63e916900be32e24bdcc7722d2017c65948f3809a4792339c3410ce6040c17189dd26be09ea376c7b70f5519ce2c0834191e62d945c2948d12f609ec925891711462cbc2bc8b610682597458d898b16d25c842fd8b510dda0f7c339498b92f652345c2924b122e228c597827b0af22d841a0965d163625744b0871d282e262c5a895830bf61be4530498b92f652344c58b852496245c4518b2f04f60d04b2e8b1b0d961c7c2e994670e1a0f7cb5a43418d0a1a1c5b48341282e2c6a4c5ca3f131609ec5b18b1b1a2629a62bc8b60947f52344c58a3f06830b743a383d1246244ec1ba885310d20fac1f683390b12162c1a080e30466256c4214a678d0e1d3a51fc97b165d262e5b288f3a91a2e14365827b12f61c5c597877d1222245c42a87690c6a23cc53c874707a20b745b093650a9e2072479cb1b0f6e23ca374c6e9228125ee50e827a90470db495d473b8202559a13dc2e304f62db21d8c46b08950c7636e935884f725ec18e827b05c62e149258919242a464c5a7431d863a0ec4204831f26650ec613d8b85118a25ea18ec2e317060c7436286db04f60b8c5c2873907621cec411851d12f62314204843e918b1b2c9e1924a904714ac0818b970d9659ac5af473b87620c7428686c50db60b8c39d8739087e370c27682ad26b6452a21fc43f09710ec646288230a1a0c7436286db04f62e144bd86cb26660ec492548c58e72495418e82e3170a231446ed14f172d231623d82590c6a174c0818b970a3a1b2c9258919116a132c4ee908a90470c7436286db04f60b8c5c287391a3e1b2c999924b0a3a0ec648c9215204e192a18ec2e30e361c64b108b5f170a25ec36582e304f61c6c38c9621063a0ec4999851d0db61c7c5c1898b130e492c23d83b3123224442e7960d242a22dcb52864b2da2079c2048175076a2cf402f8b290b8e18acbbe84b90976068c51f43b18e3635b218fc6db0a3a193a18ec73905c62e5c1d885c7170a09ec36d86cb2496246490a864b08120ec428e864f0c121c6c38c9621248a12e45c286cb04f6492c48c92150c96102425d93e7122e228c18f849510461d1c18e48238d96192c20996a500761d9c2c3854720f63e14799804901b6478a18ec475170a492c2ba8911116e1b2c18f831d05c61c7c38b870d0e862e54bd688c511ba2e0c4118b28947f5d3c8af48c588ea31c46848d111047346c2cd915f02ea5d3a327c4850b7212e21d8c71b1ada2e1408186cb0e361c64b1082e3076110fe0da84bc862b23148c942df85be4c8213dcb8512f610fc66f82e310460c5417c8b6d0d961da4348868f0d0a18d429584150f0a15d49948919122e244490a8891113e22dc9c697e72c3a4e14b299783227a042c070808f02be193c0928a9f0fee4da43f18a690166132c13d8cf090471a44343868f05f233d456d8ad91a8a193e20a852b0d961e149948919122e4854448889f2fce58749c29653021603840af9282887f2e1434382e3087e35149998b850d0e0b8c21f8d6b0e3a193c8fc8d1c8c9f25ec5c2868705c6337c21f8cf51046351221fc43f0c9e28fc34282e314ce4da42ba8d4e94cf10fc3278a3f12f6337c18a82e31046344251fca3f0bd632da51fca3f0e2e1a14bd6867f12f6337c18a82e30e3a208c8fc8a67194e017cbc98c70996f25ec66f831505c617a42ba88231a11193e21f868505c6) (ReplayFast.packedGroup 6 0x542438354cd8d721c0c3839405264b095c6284cf384aa34225f8c63d0c7e47745f84c4f826a313c67996ef22f21ee437f932529c634ea992d6ef036a5c9c69d51798d721c6c3c681b50f1533ce09a9207189e441435c871b19e61bfc3c6878b18b606840d99179236a05ac03780772ead45e634296bc99e704d431e864119e6109c35f86b922f133ce35f863d0d7218fc25e93252fde33ca992c1350d0a1ae438093250f125d72992cda11df2126c77251058c7a190cb464c4f8d0a04d435c8703159a441431f8135240e477431e86b90c86321462751058f1234ae31f863d0c82172c6954c4f989e082cbaa4d2bafde5cfc21384151d6d2b3631e8b90936326c472787891cb126c6903863d17e226c46cc87891b4126c613e96f91cfd23560d694d4826b2b3469588d5026a3c4a46acacd1362235431e864304ae53f462894cd264a4e8c37d91051a66351a882c7310e3606c488294dca64b095c62886b90e0e34aeb6687ba959b26c446a8135159a0db4695825718a24efca6486b9189a1c1a695c7230e5e1cc435c863f0c821c6cb97808700e2094c99287050e061eec9ad85130c36112c6a785671a563c32b97d3bf1d95533631e863f04ae5d6a926c295033a5332566cacd026a23541b68c4d1e252b3646a825713620db45668c51189a06a40da94dc989b18f431f935b2e912b3646a89b1026a095c1b687310c7a1ae431f86430e3653f4628832903ce4e8c383935b1a822b346a249b18c8618f446a89b1189a0e0c926820706220c72926c8d5136231341c181350c7a18fc926972f277e3b2c34f8c5108de5d62baecd991d6e126c75f57598d7e1ae425e8e4f1b323adc75f849b178a09f4a648e7eae5f26c446a8c4d070604d431e863f2e5e5d643dd8f132eb711bc34f57598c7a1904a6b84270b8e567ab97c8d506da18f431f972f0f764d6cb6697499a823514ba4924aae5f26c462688d5070604d4b978c511e255cbe35f86b9097a3bfc6d38eeb1a665cbababc7230e5e1cc4394871b24fe0ac4b0ac2b306d55376a6a86331a7549364d88c4d0d821ae41e282a49a6753746f24c4d91aa04d419686c10d72530ca7e950b189a0a941508253236a4efc0b58de31c064fec2a38d32989b0f347654acd989a5a924d8c7230e620f649c4924d159a585491689b0959b1c8c39883d9249a4e2446a86c10c7a4df49a196152986276c566975583de3962ba4d2c125755cbe24d8cdcadb3362c715827d1c4d5a7e4da89b12c2958661038311054529267068e1107d2381a46ac8d5149250149ad8b6caa971d0cb0c54cda7120f32a56d6a70366532a6a6ce091c1a09f46c44a49826a2924b4f4adf86fa53da524c2cb299a552c398871b14920f3454f8327033204b40d7972e9493552c09a86bf0c7a4e249be96151a9a2b7c5668a490d9652b454548d5a99a235416596d92e8e064c9c457478e621c6c1e69729834a0c9ab6cc8d5026a5a7e76594c98df63b3a46ac6bf0e5e1ae446a87072e525324311861d247216bcb0896d8a9931c8c360873106ce05a40e780eb0575235635c94cd0d825d2414f954b0e461afc39887bb2e8e189c30f975506ce5d5c684807900fe2354a64969f22ae0ec406784ee91ab1afc360863f0c8256d4a5184eb004e2352babc6250c4e1afc35c808108d611bcb4f84b929462d5c0138113018606fabaac7bb0c3e1afc39786250b5e189cba397490c7a23b4b4f84eb2c1a3b1aba4d4cd0d821cc435c871b2e9206a40d2819305420c9cba9c3b707995d2e03f8083039d5d2636087310d721c6c0d481a505420c9c1ec83ccae5318f435c863f0e0e1c0c238824b0d3d5aa611d823f1c91533609a96a927be537c35c94ccad5318f432197290e621c6cba48325026a1b0431e86b90c863b2cb548ca0ae9304d431e86b90c865a6c1e28ca1299b1c0c3dd94cd1c825d1e35c87030c4e1c12a76ce470c9239a2567c6b9159d539eb0a83b6826b04d4a73863d0d0a5d2ca7454e7826a5d24a734d7b8d0a1ae4ba48702826b1a1435c863f026a1c0cba38d7aa3bb1a1c5f94d7d879e0fb26bdc6850d7204d4567c7030c7a5d2a09ad74d026a1a1435c87011d9e5a6c72f86491dd62b2e23694d6826b1a1435c974d0e02094c1618d7d065a18f431f8acb159e35ec345868d23ba3bd43378e77069a0ac470293b11b822fc43c0891d0f9a0db476793bf1bca03fc0a981351002468c06b83f2a3bb18f407c82530e461cc4394863f0e3611a48ee94ed25015d3631e97492e974d6c6a057498c7e5d1e9ad973f8d0e351291ad23524955cdeb0a83b49afb18f431f8d7d0d0e35fa9f2c7230e620d9415793e4ae5f5ac493a54f5a9ea389ab94c24d0596081ab93d52d1c655c7e36086b905960a82b8ecd7d03de2fd2688c6bf0d723442b61c6430c825b0ab8cceed1dc2126c6ce52d18d721c6c968570f85b22072b83cdcd0a8e3a02b7cc7891d0d5bbe35c871b035206ac3c956e7835612e2b6fce5f1d1609f46d356dd9cbe3aac17e8de4adb3583478756cd93ba351a1d8c63f0c820ec2b61cab1237134cea6b8ee89a5734ac68085dd1a655af6398871b064e18f431f8f131cbe3aac6f282fd189d5ac6391873105660ac41b156ad821e49d2b54c2a303465a9eaaa8e32ad3f1c8c397861f0acd5a6e31e8643051e5a361268206ac930d6415e47cf84ba)))) (q (q (ReplayFast.packedGroup 6 0x4d436093a9057123561c386b90e362b3c46a94051d9e26d40d6878a936b0e1c09a89b5159e235476794050c7a322c398871b191e53043428eab2496246490a96a503ce5ca4b6948d5959e3b3c56789b5026a1ae438d8a03191e1e2c4ea86fd140e23546444a07959e4b42501cacf026a26d431f8c8d0c7a322ca468acf0dfa1a1409a863d136a322c365969b048e0b0c5018a07070e3aac72f8e7724963bfc11d81d31232247490a87cd0c960fbc22d816101ca4ad2567c9d50df62b3a5f8cdd107d23732567c6c10d7204d431e89b519162fc464789d50d0a2b3c9258919242a5a940f38e0505420e1c0d481b52995381609a863d136a322c5f88c8f13aa1a14567924b12324854b5281e7070e1cc438d8baf0df630e46018327034a52b25f8c9d5240e26d409a8baf159e1a1431f8c8d0c7a322c3a194591d292b3e4ea8135136a18f464583870e62190c38d8bf1191e481c5d78ca106462b3a5f8c685026a18f4645930103ce1bec5f849d5826a18fc4da8c8d0c7a322c3438135136a18f46458e05191e481c5d78ecb13aa39740f78e958792300a4ead2070c7a190cb4d820b077a2752702c135136a18f46458ecb2496246490a96a503ce5cbc09a863d19160e1c398871b299e43e46014bf1826a18f464583870d821cc435c871b053e0c8c5d78acfa44a300a4dac9b5026a2b3c12392412d360e1c398871b1d5639dcb698333064e449c70249b5959e490416192c3136a3a541f588690f920e1cb4d8e4b0c7a1bec1658ea717e20eec99a87812e393a5692089b506de534a123c63f0c86091c11649b59db6277456782c3258618f44da8c331a8e3a546a049b5a4822b3cb4d83870e621c6c1938a9f1db6277496186fb059626d40968199035e49d4b5e92229db74b0c3dd49b595c628a491889b49d2b0dbc91a4acf826a2b3c76d8e9507c1534e1dd93349d2b490474a83bb16252b3e9618685159d2756360863f2202275274ace9525860be46bdc387026a5b4c7538acf9af62b3aa60c6b90e053a5674a82f929be49041c3863d077e0dbc72596e915f94eee02086430c82028c08880329db71b0415c93a91db53a561b78387026a0f8474a52c3a4820f241c393bb1d2a490409a92c2a77704d4b6953a98c7e190c125822ca4833acc1c38e91275253049dd92412a114eee09a838727763a449d489db2a114eee3988e910c7e1c6c191832522024eeaa60c13507c14f76398863d0c861c6c54f8323064a4e8cb5653a980a601549d453bba24e4ea29dcc36f03de392a9d4cdf70666399a876c63d0c825d0c2134d779aee3bb26bacd751c710e1e1c38135284e535a77ac465277535fe31e864129a535de77e866f1cd935d6714866f1c8135ce24a8426989b3bd478949b1810a535a1c3c9b1070e0c44a614387936204d46ba93dd0c7a0e1c6a089dd0b0235ca39dce532ada39a21c3c9b1026a1cec6bb93dd277204d434494ed13621cec6bb83872e6e19bcba48c4c9aef05bc8764c4d8c7e35fc1b68c4c8e774ee409a868929da26c49d486b90c7e094c381873b2e6e19bc6468d4513ba35dc3dd83bd234e2ce26bbc135071135d618983888e771ae49d482530e0a021c9dc81350d1253b44d8863f0c820e1c2268313226253aa344c63f0c8653021c3d3dd0c7e0e1c6a289dd0b0235d21c3d3dd06da5d241c38c4d2d990e1e9ee872f026a4ea44d893b92e921a2411b836d0d7e1ae4ba697550b1e2e1cafe81a1035a53d4bab8085010e11a41c3870505f20eec161873b199232246bb83d124691cee0b1951b2a9e1ceca8857578c7e190422685f508955d562e695fcae9b1afc35c863f0c8210fc234850d08955d264d881350d721e246428388a7bb34cc9ee57379dc2192472a53ddad7a4ee24d8d3b9275204d435c89b12e6d34ae6cd85471b0926c6ba481350e6218f4321871b07121eec90393dd27725d243dd813507121ae438d879302de0c5c0d896eb1a5626c2ba4d3b92e921ee4ba65749a7724ea409a86b92e6f1c0cb75816f1a665af631e863f2e7e350277ace770cde3bd29dcd3b927523b2c9d482491cea01341298e89049e39741178ee908ba00f431e96bd2e5e378c2a38d4117b207bc163827d262236940ce8e20ae5f06cc78256bda7523c4c77486c10d72094c12782a127525af40d78de2ad7b481c1b696bca7734ea409a93b902de43b476553b9a7524ee47898ee906da378cb5ec547189a351a9dcd3a91e2604d4398863d0c861c6c90382072d7a4ee2a6dd4db1b8d5be67898eeb0c92397ab46d4f51c81542636087312e6d4ea631f813504ae18f49d4869e98cf319c66e805f1939318e61c8c632ce1313e2308508826b04d435c871b2a12313c3c6878b29bb06b4a664c4f989e5424b7c863d0df204d4a6e8d3b240e190c650972f0f125a340d39726ad1b1cc438d832929fa48fcb46572f826a481c31e864319421904adb95292a12537469d86b90e361e4c64294fd2996064c0d28e591d0e3be47728ea11c3a377c11c80e708b6160417e8a8d26215be609a8ecb2d7b1e247825509989e04d490391052a121ee437d8d3b2d7a16045ec56bd9cba5af469d863d2df216046a056f983de5a32b5ec3c91d955a362c08c32aa13313ca84863d1a761ae409a92070c7e316c2c08d411a8a2f64619874328b154269688134a9bb1ee435c871b299a) (q (ReplayFast.packedGroup 6 0x37c0594d7b9be6385c0408e971af6057408f80390c7a190c17e8e531d6e322ca6f820b06560a647408ee904f239a46cd80df009a54cc3f084650fa937ce6f98e051c6d37ce0408e9707ca0fa476a8e81055e00347344d7b848608fc8bc4081956e0202644c4c508652ade8db8eb68e770a841e643b18c4e3baa040c3b10102385c08087f318050ec60408f151c2e1cec6cd8ab707623a0255bc0df1be654ca1d8c3b11c6e0be40b891b48763385c39d8d9b0762020478a95351be63224740473b9c2e040439d83b101021fcc6468e3702b6049417c94c31ca635ec55b8239047a45e674086fd1dd135ee1d8932508ca3ba239dc04d0e761a247344c0382be049255bc3b11c2e040404087f31c6e056c09282f91d6e2adc74086ff071245e49264ab79c6e056c70b803901c61f543f59225007238dc0ad80e30faa204c1d894d91dce18340e443b180720ec4734804d1b5e300c74082331af638dc0ad8ab70faa1fac42182791be63adc6cd86bf0d7210fc0ce80e91c2e4896ab08db69af7300c74080811b5e3c546bd8df32a66385c702c1951dc937ce31e864304f209f49ed8e529807300c6f98e36980738146db92251b36023404083b11cd236bc0268ab71dc63c5401c815b1806394caf482310faa204c3f580c909ee0722912ce051b6e0ec47348daf009a2adc01c863d0c864e8c72982311d6e067470b8093035238dc0ad95ec981f04046074edb8d7e1ae414a81b5097203a2702c3b11cd236bc76d8ab71be638dc0ad8e04a36f06847724e059ca608c41598ed51c0a0cb419a8df921f305acb754edb80a2094c0408f150c7a190c02194c3040e4e8c17c82791b36501ca9981531c2e55446fc4df39d6e06b47724daf9dc603840728dae87632adc77183b101ce036c74082b11b6d2ade22891b687630ec4344834d1bf2054c39d832d0072468c4009540876318f43218ab710021fb46f98e81056236dcad980cb1b36131426493a31dc2394c1d8823d1dd137ce31e82391ca63b6c1954c75865a5502040c7fd01022ade6f9868881031ff401c8e69009a43e40408df902a631d491287d124822adc7715241810237e407f92b50ffa11a49204ab781ce03947408ab71c6d4ad60408df90ffa03fc39187310e5218fc38d94eb25024906abe8ee0a44b37e431f864108a246dc9928ee908b23b84226854b11dd46de31e863f2481020604092251d011fa63f48e9581aa56ca040c16b21f239a402680390d8218fc32082c304660aec0a68147004e4ad474a8081019a03ac077844b1c6e3b8c770815b2a013a5687c816b0d820b0c15d814d028e009c95a8e690466013401c863d0c7e46dc71b815b0fa2114474a51b782d643e436082c30576051c01380d1029a4ad47348233009a00e439181cf0bde46dc0af84df0fa2118477152b58e46034c07380d11dc6138426f91b6a4830c6ca93522582d65bac87cd0f91cd1488e07087d0a1f30cb44158c750426074c72994c31db70c4475b4c75846608dc7408c751dd13a56232831b1dd137ce1a6832d2a8237e2401c04d046e1f4239dc04d009639a41a68df8801b0594401873b1be608d4026863d0c86381488293a304f2366c01b87d10f8a3c544148213001a02ca702c04d1ca654a40e992b48e771cec1968333224e37e26f9ceeb0df61bfca93473b86da322c1ba873a99171cc438d969b064a4f7a39dcdd902ba546c11a820f009a394c0e982fd042620ac41488210e76200c63a87c50d1e3ba263ac6fb1dd5200e11a8c751ca6074c401882906ea084a401c81f18ea394c1be8803274a37e413c82c71d02322c71b83e501ae54ac76a4c8b86da322c6db80db1dc61bf43b28ee8991705a48e38c8b1b36038477186fd0c4e53a2645cc8b01d2142c9f34c7598ea3a0407180df1b5f38dc6bdcd9b191b06a475b4c75ad363ada401c37506fa08d472981d3274a084c13c82c710623a044018c751c6e322477180e11b36322c06d8db699171afc35c96e701d1322637f8eea98eb037475b95411b3606bc6ec4c0f82b60492601d10504f202ca567c3e91d012b3611a83330425281e3609649275126d606b80e31b5d2356aae8e90870f092c62841419be2043c6e64135940e050409a83872752091c6bd438791aa0f3c36082c1159a281c4da83870e6227544c38b13076e0dbcaa88df3066a398a566c6c123bd281e46a83cf026a1b0431f8a0722020ae41659104940f0e1c398871b064e26d446a83cf026a1b045038055048e0af49dd83b713a9281e1c387310e360c9c4da88d5079e1b0415c82c100a24eec47889d587a22cf20a0d20713aa05041e48b130c86481c31e820b13aa281c360873111aa0f3c1db89b5070e2b349dc969e940f26d41c3863d19964ee45dd4141936a23541e783870d821cc431e8643075e332c5dd814104164ee460741418d821cc438d81410646441415c49d591aa0f444dac9b513aa1eec09a8a0393ba31d24dac13513aa23541e786c1136a091c1608a090c7a322c1c387310e360b2c5d791051d56397c76783e503de390c6019747064e4eec1db49d5936a0e1c4ea86fb1d561ae438d878b0f1a23541f281ad1c8527564ea89b5240e441409a8baf0c7a322c72e81ef1d2a3b2a4eac1350c7e323431e8687191526d609a863f191a18f464588d5070e26d43438ea707c63a224dac8d5079e) (ReplayFast.packedGroup 6 0xacc46a4e35800e1efc35f863d0d72190421384bf035e36be46a82b30e0934167108efd1c065cecaad8ef293631edc30347bf800e36bc68287bf1c6a03ac35f863d1362535c6e1846d2b3e4f9caed84ea9c6b34146d78625000e3a043dfcd051b5e1efc0038dbd0c4a39a2713c10719d134163df80070c7a19046d595b715963ba471d863d0c8234140708eeb1b1534167738e27056238a471a81f11c8238ec231823d0076014402286430c82409c6c5809b006603f40878deb02b23412813ce29009a381c7208e3b08c6389c11e803b0c7a190404790270fa23c54912d5cf084d409e0b281591c5e37ac89883131c6538d67208e3b08c6371c8138d8b01c23ba40af8ee71c4e0ac4714804d1c8208f401d80450c7a19043e88f151c6a381c6b995a89c6b0ac471480510c8619040519551006637ac07e8d059a0a0cd619a82b31c6946de3978731023a45e60ce8e32a04f190431e8eeb884e12dc71e4ee79c823b9c7178243159638ec231863d0c8619040b28ee9274644146c58279084e370c07084951c72013c8884ee98d721c12773ce41159638ec31e86430c82093ca619519040e0be41888dc702be3b9ca8e803904f2118c36086b91b160a8c070940710060ac47144ee78d7e4b9470b4ed584ae446a6d7c0071a1e36bc6fc4e8181d6595ca6b4df98d721c026d7cacb000d308e35c8cf30e0d1efe003863d0c7e19043df84c52256308ca6b84272b6e11b46d78df91d02187ca534e81800e39a6b3194d69c6f3bf42648ef29c3313142ed9810984718fc262912b1c72132476a47bf800e18f461187bf1b8638e23dfc0071596001c31e86412b6e35dc7008ef31c6e385c24a81911c32118c06d87bf0a0538de7008ef31c2e35dc23180db1cd135de31e8dc31dd9308e0038e811daa2b2c61181a3034e38da611cd0f15963bf422c842b018a1b046ee8d7718463ba41608247065a0d346fe940f0ffa3c547734ee9818a1b0415e4c239dae1afc21580c509da3a7461183e31d09308e74e8ddd1dfa1cc431e863f0e36322c72b832705fa308c3438c209aef377435f80c509da1cc431f871b1dd20abc6bb8eeb1d3a322c72b832705fa308a775c0f50c7a19042138ef90b8e440a774c0391dfa01240628e852a6209040af87d50fc23b9e31e8641084e3be424a84b72bd2367a772c15324a13b8e0b481ce9dc3115cb194ed5959638ea75bc34d0d113a060038e811c7a036c31e8641084e125425b93eb1b153a0674080069d2f155c6ff4e8189ea115406d863d0c82394c2138e699c6e06540d681a70c7a190424a85c729ae56dc04280871d0239a4b328d849d031b048e391829cd300e4024863d0c86081c70a8d991d96393c04980b502be08f48ff4e53835606a47614e378d7e18f435c86412acd385e31e8641084d380631e8dc293df0ccc4f74dfb8c3e3bfa685cf011dde156c6ff4d039a06342a6fccefb09923bc26f9ce010aa215546fd4dd982d24dea006c053022600326dbc6271e1136be26684cf1dd9366e9f780b2800f3b940038dd903663ada6bdc0dd2b453236391872f159f014c02b856c957b01c40398d08956f014499543b1821e455a0f8c0512775027631f8641204d0206999858c800f001c0408e97023e08fc11d8e811916394a003c3b101023a5c0ae80071bf203fc0f88d9b156e04946d7809c956f020474b863d0c860be417e8e531d6e0a6410541f1800e37e407f804b07623b8c0408e9702ba047c01c863d0c86038404e812505f20bf47298c8b29be082c740952703e1027607f804b1dc6020474b815d007218fc32087f10fee1fec8d184512a4e1154770844d0a9604e41968333275239a2003c0811d2e2af43fb80071ca60a1c55b8e16801b190c320803f0139001e1d88ee3001a11840408e9702ba001c6db8abd0fee047c398871b159e0be41928125020246dc70b4acf8102047c6458e8100923a5c0ae80390c7a190c10581f184f2210a003c3b11dc6003455e87f708c2014c0408e9702ba00e431e8643159e3a040038e530086554470b8101024a0be419594df04163adc7348ee904f20a644018d9b1e2a3812003cabd0fee2b3c74083b11dc60034230805301023a5c0ae803905fa0a1c0928e17000e0044aa887d1007e20846cd827d03e12b3e02980811d2e057408f8c8b1ca60bf414381251c2e03f4aa880772d62051a006c0811d2e039c06d8e811b6e00345674abd876236bc55e4acf856239a255ec3b11dc611840408e9702ba00e435c91a3009e01340248ee11cd236dc55e846b05621c1255ec03907623b8c23080811d2e05748d180491b6e013c77088870c7e190422584c509d23b9c30585068763020474b815d023e1cc438d8df31c2e04041d882f9064e049464587f11d021f9c5678abd1b6d2b3e040811f0e621c6c1d8832719163a041928e970c7a190c07783e91c6e3bac31381cf078a020c10343b181023a5c1d88e37159e0ec471b80811d2e35ec6468db69af70f941598ed4991b0ec471b8df31c2e04040408e9702ba35ec09287f10fce035cab043b181023a5c07b8c8d001a39a412393e502d20ec40e74c8da2f2394c6f98e170202020474b815d1af604943fb87e31d0232346cd827d1c0945e66f98e170202020474b815d1af604943fb87e3023e18f43218c8b04163a0413c8e051b360a6475b4e05811e))) (q (ReplayFast.packedGroup 6 0x1cc44da89091d0a014404d803f22ae05040998e87033e06c408e414197de05047438e8b0c422d920a0c051007e026c8ab8141023e001c204970697df37c4a6c800d0e621c6c391872f1a9e182474384b101d2481c2e64bd7845e0904121823d191239ea5e9c63d0c8608bc11c82091cb126c606e958f0f7f4e2cad44427820244a2065c4552345019e22c91a2800f001c6878007019618f4320951d084e2f5c11b89b117a6001c0658d7f0f7e2fbc736861100cd2fbe4d8842717ae08f45e9822f048232240318eb717dd3226360863d0d72190c724961929852fbe344832d05622fbc6e48d8d1bda36b4ad990ef2a812fbe31e8643040e5a6c18e406780ce018c117863d0c86372c6c792212986081c17c8279280e57725ebc9b11bc61efc0658bd3084e001c6bf951717ae530c1888eca97af019c03187bf24421a24196834d23d6380a4d8c42717a6001c0658d7f0f7e18f4a8c8dc32442066c344834d1362545c68249b1aa324884344834d00c608bc11e89b117ae37b470486112b452b2e3f288750a11109e3df8d3f038e1efc69f8bd3000e032c6bf8ef51a3237146bb81630c7a190456580390fa201ac78a87f310e6109c00380cb1afe34643df86111dda544c3048163008a1c8c3978495096e367c5f780b52bd2168c005800f1b76599c02895510ae615b464485fe95971efc69f861117a6001c0658d7f1dea34646e2816306da18f4320951d084e350c5658d9f092a35ceaf987d09a7f001c31e86411ae6001c0658d7f0f7e18f43208daf0196001c6bf8ef517a634646e287bf02c60db47008d3f159638443e8806b1e2a21d4ad48d7f0a12350a708cdc50f7e058c1b68acb00d621d47084d3f9a7e001a700c0cb000e35fc77a8bd31a3237143df816300721f544098e009c23001c6bf85091b3d38060e487be959700e401d8037159636126e2cad51d6e53ba6d7d51d2a4135de003863d1b861efc00380cb1afe3bf4072951702c63bd4779804f1aee369401b95ca9aef001c0658d3f8c7a1904a8e4bd3800e032c31e86411a7e2f4c6bb951d1b4935e608087d69aef001c0658d3f17a618f43208427096e356e3b28d949a7f1c8c36087310c7a1ae431f8643045e356c1208243047a08dc73d8e4b1cc60824103969b191601541588d3f2aad356e117863d0c7e190c753823f046a08ec7448e751cba015411682b104125a6c64593e51a7f066c9ee4bd39a7e001c0658d7f1dea2f4c77e8ea70f7e037401b80070c7a19042138dc3092a3bcc0278ee1113614225e9c007019635fc3b28e9d1a7e1efc06e803702c63bd47008e992832226c5e94d439bba066c70d4d3f8f7e001c0658d7f2a2e18443b28e9c9a3338040034bef8f7e001c0658d7f01ba553c6bb808f006e18f432094190fc248925f2c257235d2f5e31f86432a32488472a822d0aae0d346f64acb9b1a54646ca49b1848608f474e95191cad0ec602983b08197001c31e86412b6e001c56580ca9213038c06e8d9081971efc00394e11dea44246e289091dd6032c4d88dad1c22058c01d823d00d621d46dd8bd38c7a190421384950a1126c63df81630f7e070c5e986330c56001c8848dc512123bac6d78ef529c2011439186bf0e5e385c5eb922100aa1a24b6194d7069a119c276856d13612f5e00391091b8a2f5c02487bf29c2572a5ebc03b1c6a3b9c0cb8e0881971efc4848eeb000e53846df81630392203c3f394d70196119c71b4bd38f7e53846d84ad5809e01347354a639d2e3bba484c7bf1b5e001c6fc805129ae021402296c306da44246e294e103861c8c35f863d0d72190c3208427097e4b948ed8db1006618ac2e7890917ae2b545f78135237a24944518bd30aea4aec6ad8a6327cd2f4e37587430b9e5b0c5e988df0c7a2f9436992e297df1e94b9193e697a71d0c2e792ed13b92b560e1862b0d7e4b9431e863f15aa359c5f78d790da62f4a5ebd0ed07212f4e29585cf0c7a18fc1d992f51a3217cc09a4ad5838618ac2e786bf0d7212fc31f871b0e0a4a543db82b105660e4409a9221272604b459c8e3527ce13141e98a431dae2b549e949099b621904003863d084e1ae431f871b121234f438292950f6e350c1598391026a4e4c5218b3892131904003863d084e0db44848bd317ae18f438d92950f6e34fc09a86eb2cd12f5e31e871b0da64a5469f490992121b3c36587b917ad36c60818b649b5f001c8848dc51b5e36c2884c08729ad371635f863d0c86190410392e5084d36c63df8eeb02c63bd4a7080071b8a36fc6d88dad048600ecae58e11809e38046dc4dc58f7e058c6e287bf1dd63bd4a7080070d7e18f435c86411c2e38440cb95669dcf00ec01b8d8c9c2f49043df4e11809238847088e09048600ecae54dc58f7e3bac77a94e1000e1afc31e86b90c86385c0b184bf25ca535c0398087040e36f402492411b8a387471a86b9000e385c8ed804522ae03f435f84bf0f7e3bac0ce8ee7221237526e2d23f033a3712920d1ef2ac13bae07295449dcf1f4491088d5055e555271ac039007637226d7c7bf000e535c0428e352b3e36bc78281c329c218f431f8eeb1dce409e69b86871a693b9e35c8ee69dd753840e186b902063b9e31593e70bde0534b5887049d03040c6164daf80a2001c02286b91c2e476c8ab873129ae567c397811d033a1efc35c8dae9cd3) (q (ReplayFast.packedGroup 6 0x497437a86fb0dfe197c39e94e3224124ee03b8079151624ecb00937d2e660eec9ad89db07220df4838493b9516281449d8c1a92a3023406a8d9b2b6524ee502898b234e0ba451245718b8e491225dccc318710ea62b880890b9e5c8425d959d127625741d4857512c90ea64e6897f230225e4375874921c643941d4953f12910ea6b0083d907524dca49dc95712ba178c4b285350bb625c42e7895112fe16ec2d786bf12d624ecb99972d129125462ed89710bc62594bc585db12e2178c4b2948b12a22524b71817517d61afc4b5893b07a60b6436892d492d71d7c13d82e71709208e20a90da8977208c2e797210ae202244c3896b17de00fc022959d12fe17542f0897112ae34144a482712712520c0ba81a112ba4ca425d89509a0b46044bc86eb0e9254fc4bf48238b9e5c842b8808912d62fbcace85e112ae15c4044973312d6173c8c0875f0ee25c84ace895d12f2252429586370e92208c49d82d92d8a248c1e9916e97431cdc5d0482387a634144114d1987922cd261bc3cb1a15261e2b88089130e25aa59ac27b05ce2cd24c3cc3707b20f3c2b880890b9e5c844c385e112922fbc4ab875f230225e43a486eb12ba14aca7c897f0ee2208a685c2670dce54da411c74922de1c5449282d505b2228c49d9353153e208c4ba49878b9e5c844c34c378ae202242e79721130e15c4044896b0a4e0f641e785cf2e4217844a48bef12ae46044bc87491a0a30dc49d4d058e921ccc38e8043153e0db48b7892511461d9c95d86852be225d22b8c5cf2e4215c4ace4c8980aa014c399872506d525ce02a80510d8a0b022b8c9730ae225a42f189588ae3015c02985cf0ebe15c429a89590bc225b24b9c05700a2173c27884f3091625b42ea851312e52fbeace896b0bbe2592211c46708452ade01b80492a092226179811c866b17848a740618d9a51da008c133002201846f581ab1bfd091e00384091a6502c63a092090ecd027626e890880c300440998061034606c471e40618022091c03081ab1b7a0044123833500c206a439786bf035616d4b7780db1df200440578c89013a377c75d80ff0aae02c2030c13300c2001c6e38dab0a8e03fc06d81271c761fc4644809d0ff655f471c4335826606448bc4247802204cc3978731048e04740c891b6848f00fc3218641156d02c603080070c7a151ca0e8d251a523484366877d22a65e82008c13300c2001c20486c10d722fbc06f8d0b191202740088e831c5637c42ab8e87034e06b46e69707054603fca0e80b1179900466828bef01aa04cc0698d1900220cb412391031bd636ac19a8e28802334646828bef01aa04cc06980110562440c6d540119a32342c37e8c89013a3414099806100ca018c06980071a7e440c7148d751c720fdc2ab84372b86222400895769a7f3464682813301a6440c6f54d199a161bf437f94e899131c8c3978c890ad9342e6828bef01be0354070813301a6001c398871b1c7637f46dd8e85056239b48818e9d27ca0ccc0e7816d1bba322c19385471cae0bf45fc4d0597de038409987230e5e34142b6856b0bde24246fd8e3a9a0b2fbc0998d0b1a0a34fc68c8deb0c4637fa69fc00708121afc35c84c10c4618847214d198c12037c06a813300c20194003863d0c7e343c6d58e2b1c721bf415883f70aae35d421b8ce31ab2220c20a88ab0b19343e31386231e113416685860917de03540708133000e102435f86b9097a38ec6fe8dbb1df2186477d84eb00ca034c68292911c35342e3048bef01aa0384032800708121afc35c863f0c820274ada844f097a37f46dd8efd09d23bec2aa8d051c3607c46ee85471a4d34162aa80070c7a041c6748b73082a2d0a644c46929d52fbe0998d8b17de32246ce863f0c8234146d18d0b013a343c2274d0b800e10246958d851a16361a687c4e91b3e036c6c14d0b8a9603fc03093f49a0b32246ce8d870e461cbc2e7856b000e102431f86412b6a369469585551a4d32266c38c891a0a156c6c28007081234ac9fb4d05991204cc6c58da31a16360c6878d9f01ce36441588d8f1a32341430c8da09a3336146c3800708121cc438d8171191636549f28d2b1b1a0c9c17e952e9a0b04cc6828d8a9a1f368c0998d8b1a16360c64480611a1e12546c38d8501fe001c2048d2b2839343e30e8d870856001c20487230e5e58942388d2b0ada36942ab8d269a17368c0998d8b01a6036c06c8d9f1b2218740e786fd1b4a05c46ad4d0581a6073a644c1331b162fbe0d38da0828357044774133826603746cc813301ba050406b8d830562363ca9086fd1b4a0f5c6ce866f000e5a6c6c686490c7a18fc5c6413381ca04cc0a080071dd6102476d8ebe936b155409b41338282035c09986ff1b810f5e26f890882670f5c0cf8051001a00fc04d915701fa26d40998dfe936b050404d91ba87af026c0a083d72375242631f86412c1d0f5e0a086fd07ae1bfc78943d78c86050431e93a30dfa131427084df12121cc438d87230e5e353c1588063000e1024360863f05661ec41db8135136a53b432497372b0e39443378889167220c41eb8218936b137c27087230e5e18f45be85df0ace2dca484c1410562001c31e863f1ce6396c7788f0d0c9219bc5c6443387ee10ca099c13300c2019400384c509c2137c6858eef026e0fdc40088850865050607180e50e5e) (ReplayFast.packedGroup 6 0x27a41088a13131627043c081ef06e20b5c7bc401d807e00d40218917114600741a9403f806a005c00c801b0e8201dc03a803f008a01e403d80410752010c46f92ed1232244490a90d127560c7c3429417154e29741ca8a3b082a15d400390db153225ac4e8431f8032006c03c807700ea01ec02083a90e82010c48890d10f3a0f3c48b88a31232485401a88df0c6a005c13c87790ed65dbc3b3836d0a8247c416a96b5153e276a020c0350036005c00c80410642277c12e8781123224448688335063e278219ad2150c6a1dac2ba831525524e544f6868513f64da44f2431f807e01141ca89e5066a25c44f8831f14e90c860208035002e006400d8741007e0114138898b136e1e040f7891919ea48544f08b8913f618fc6b6839513e24b844f2404186ea00d400d80192496245c451876b0e82005c31a81d50c8a1de43b392bb0aea1a1402091f105aa0c8454f873d13a2271c697936913924b844de432180ee01e41c7404180ee010402280790a8615041c78f7283ab1e041b882d72ff1010e00d8781002d00d600b801900361d0403b807500f201ec3c089171222228c8688035075246f49c193ab079e0f4c0ea86850ece0df419086d700850c8650f8ac3132a296a021c043008a5efca1889d083ab010c022941715861b5c32f40358032006c00b8781123a1f3448b88a310aa1b4c3a0803503aa0dd41ea965d12f245cc1f6846502c609041638693042a222c025806a83ab010c02289f70dae197ca18868512821d9a00bd22d00321d0403b80750086011403c807b03aa005c4d3865f28621a1434a898d13520df4a928767131e24041d49494802f075491683c70032006c3a0807700ea005c03c807b06420ea452192ed11be26a41158991134a18fc90c82711dbe0342190c01b0d9618d491683c700321d043b5898f00be0dd44c8898b131a0b5cbfc877c83ab48b41e3801900361dac36b86db0642264c3c28575062a246448b89a10d0a1a1c42a89a9282e4da4991898f130e083c02f86ef25e207521e3d22d13350c8691689a680370c842268571078e171403c8077072200643a0837d117a006c4c9844d133615c400c803f008a16fc4d28395130e33bc48687b9020522f62b88ba1089a0f1c2e288bd186e264245ec01904225cb44e78a7a8b8b48b44c643c78ae211341908949078e266c4bf89928ae3113491689ac889b00642e28a850642290403b8075008200fc03c807b0ae22884226972d07a60ea44eb938305ce248c4958a9f21be1f341b688e507da4ccc0ba81c30b8e06e22b8c5c50ae2275c1dd89488ae300642e2832114822a143ca80770082011403c82f906fa0e4447a85710f751716190897500f201dc2e282f9072207bc02188bd06fa400245ec04306fa28122dfc6e5007e01142df45c580ee01d4020803f0b8a25244dd85cb038249140e745c580321d0403b807500f201ec2e289bb077a282c10883d313c20ea4173879d153e24941b688a30ece4aec45e45c58b8a5d0c1e189b88b8b006410885c5139f285c4f4497f84f64a5499945c5a6661714922497597420c8451b89752e86273a4bacba1003229ec03b8041008a01e417c972d06fa0e4450f83c320a2151c7b845bf890a16fc26048bd8d0a505c51d432192fe2e844ba8a25082a01e403b88bd071e011491683211516263a190ca2500f201dc45e838f0082010c54083c906412a0620a807900ee0e3c0228a81136e2a2e1ba90650f724cca540c043008a07bc4a09002944b22f45d0801900ee010c03c8a7b13d20844509898b13820e341b8922d133607bc8008a05a0121e2480248bd917a28121a9c0190e820d4a50bc0190e8201e403b807500f60ea400e83d30f3a249445183538ece4aec3428352940b2e8453d8019186e5ccc68c899b142627041e9967a917b2e8400c8a051a325ccc50b8a2500f201dc03a807b075244f445d889f117a485429580190e821dac31a84150d9a51e4954864b2ca647c434282fb1501285e4e4972d142d2a06a0b89d0940b28149994a25943e5cb44e74a058b86010402287b9074927fe025929a93170ba44c549db95a626a44e889cd83de4c024cad38905de4604115875d2195261e916899492f30f541ba83ea92e3176c9d549658dae198a4aec63523e1255e36892ac92932cd4b48494186ea0df44db493b85b24b52483c271120d006603b807500f201ec00c959c921b010402288f59eee151c8324019803223d44ae894926be017c4a048f592ae2572226c9ff00be28821a9d417150100761b6837d13820b9c54f40198032257200dc3c11a15006603c8077127600641c783dd008201149c9890d0786006c47a801d271e0684b6a401d93ba4cca00dc93b121a006c4ab938e80370f0c1df83dd27260064138877700ee01d400b807900f605d40c381a1003a472c3d791690036173c39196cb05820ae4273957f0d920d4a00ec17500f201dc1c783dd04e201d400b801d00f62594295877f122222dc9a6859b0b9e11d49a594930eae006c22696cb05721bfc27549658ed227c44e489a51e3a245c3c0490d927624344abc7b726650d4e03c8077071a010402296d511ea0d4c4f88371139123d64ff837113ad00664ae875911ea0bbcb0093892e420f743bb807700ea006400b8043008a01e49be97330776064c1c8836502925e8cac2810301a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92c0444ce1a102075c8454c3d884633842144b358c122cd228acc3d082a37c2287c5150a1e02225bdc05100ae13ca5b8cb7116f53bde30890bc9deb41fc2a38f7c91af4d3c46b90da9de3192457b4c338562408a2b8cc3317b215c465845d19de22e0c2e88b789de317642ea8b6e9ddb1af48ef4d65807a00ec01b8f189a071d3419c4a61a3f6298259acb350baa2d52530cd0314c23592602cc5505ae3012775c2b724ce1b1a773c741283d3b9628986309dc30b641cc4d6b891e35aa465c61311961df276ec7b9295512ee107916c88870b6425d44078886101a76dc479082a4e34a3c88d90c16224c24f49958b922fb2294c2d90a510b0613883d904564e244ca96cb01460b0276bc013042d3aa67f78e9922013a761288257064d257616c895c9d331a5432d4e9787a6451c87092aa9d170c441024e8984d25812741c253049e0a72739c6d90f661c02736c03701be468a735c0eb2ad1397607095a89cb70ed4a21873105ee36b272bc5c32605320e35686a919053956ad5849b285536ee0c38dba831309c49c483d912e60622559ce1b0baa2aca3cfc5d51c361e743cf88bf26f1394617383229c9300e40ad80e30f8926d608389b49c7303548f78e949c6f09341914e3588d2137cb114e1b8baa24a49c1439b8e260e6a70cc4232b02159a708c5cf2e42384270bc09f0185088e11186992d7d38462ea85d1172a38448c08b789c23174c2ea8b5e9c1301343e38a9e97c70ee4b43826b05d24d1c37182032e1119de33b91008f9f07bc3e7961324660f9c5f188469c0b1db48e04e01a032404c3378ffa9bbb1b2c6ee924a9bfb1b7416592389bf70f548b7474f8e9e45648aa4df1a8ea436a6f6c52b2f05378e181924905093776906803b007a19421d8c0df046647fc7024017802e0ec26e7c0172aa1373600b95089b93005cb614abb802e2aea6b5c0171ad5370600b90b29b77005cb604daf802e46a2683c0171a0d36b600b933c84ef005c13b4bc3802e2f0a605c0171815367e00b97029b37005cbcd4d95802e5a8a6c7c0172d39361e00b91629b07005cb394d7f802e47da6bbc01723d135d600b94b69ae7005cb1e4d71802e58a2558c017156135b600b90fc9ab7005ca504d59802e514a6a9c0171ded350e00b966c9a83005c99c4d3f802e4eba697c01726fd34a600b92789a4b005c93e4d21802e49b268ec01724fd346600b92749a17005c8ad48e7802e239a684c0172199341600b917499df005c8af4cd9802e455a669c017221d330e00b91068a33005c28c4033802e00ca044c017011132f600b86dd28a532ee793827d201d31be055849298c75c94b3748f1802e1cb417b82f504d64cf2053c2710eee5b2c16082b90146029c37a88f10e6255fa47cc63511f130e630493328d471da435140cb809e032a61bc76d1a3926e60b889b8985f0ba49a04c2b82da471a479c03b11e52fbe36697c094c318245304ba18baa516a5c4c74726c926460278990966b1e5470c49d587aa275256cc64323f92b4e3668ea895871b34b284aa78d9a5bc2007c153001d10ce2298432815b1234056499587b2265254fc2312bc917c63ab85f0890719042414a998a6e35c2545c5f927850bce179974e950b09ecb7d4a8184f64c5253dc27b28a929d613d9462864709ec191432984f60ca2192c27b06491cf613d873c94d317dc9e54a5d84f6502252dc0291975290622c8cd894771b6c6154a378dae373a512c26f2dad1ade99986b68e231aec3884a218dae32f250fcfe32081285e1ea96aa942700f4ac84045ab1a183c8f7400f81fe0492002c49b2c5e1f8405a8005001e01121ffc3ff2b6d282e4fb8a058cf24a024fdd571297d27de13d957893e30d3495e40cb81ca032a4f6c49b117927a60a980ff0ab6262ca8749e59fbe0f9482c49e18f92437c16c877d0d4e0e624efc3df26ad276e3a58ad893af0dac1b181172d6d062e00b86c129cd062600b818b091606224e8d33312c1273e3ad97ac93931aec27649c78e2e1c742b649c1a27a51ec8c949bda336452c12a850d090213ac76e846b1a1126ee27386c6864f09ec19349b9aa1a073a4dbd1ed010126b69998a6916c926a613d9130934f03ac881456382d655c41a28147029a158ca2449a5802e44b48c449a1a4ce034429280a52c3d266e2628e193022174c5c14993802e50da4c8c45906a5263e01b8d72884f035c213498d81ae49024c5c7ed110a58fa4c3c6490a8e30ba4bfc3f708a6106a4bac03701c21f4a4a4c45b007a03940b087d092830df4095490da4ca45822c1c04f0b0615cc6a948f58ebe180c2b348df8bc62dba45ec0dd2b51171622d8463214d16fe1ef8c6e8ae3350416c84bb072635040f78685290a211c87d967118b2505cb9f44bb84ba12ec66983e318c5150600b872d239a462a226c2d706e24d3a1e3c3c71fce0f8c7ea43c787d24cc21d4c45d082d0d4e01d939085db09ec1768328866b06540c981690226051c6ec80a301d6580406890e503190c860ac8136815b09cc06780ac863f21848e288bf123a4c2c2cd407b8dce0a7415181df041101e67e68f4109923f2a03bc01700a6482a03ad2692da1011601e849b08b64b1a021c1a12095010661e9137254d00fe13d90f0806b105400d401d8baa32dc983401b8f02483486d401980963b9200bc0190036005c01a803f003a) (q (ReplayFast.packedGroup 6 0x41e27a1cf431fb51b0e35d870089df1b0c2775039a69213b27a1d05507d240e26add0a501aa3d0a0efc1df14b91bde37b82aa897b001c20484bc8b6b356c2da45ab8b024f1208dc11b0b55498657483d115cd49461278204a49b1cc48828328995315e465452498b0215e46144e839d060a747f9c31707213bde77b8ff2a48b1a7434d8088a48311b4b72522da4ce1bdcabf409b81360894019522581ee440a3c8c6d90f2148661738324a41b0a9c01595d8a4171af43824ff39ff2182c7f95141820257e4bc2501ba0360a44014964aa063450481e46f58dea40c26c3cd870649313e4438c4e9edb03fc67446638dc6198a001c15924150006b0580010f8a1fac0018f6ca41705947c551ff820e55f288dc5110a2e446a8fec27b28c1388639c8b6099371b4c7104c659936084463251fb8e8251443b3495d8ede25728fbcb2f166e105459550b98dd633c63698cf09feb1f243c04397872e47c27eccfd90c1a42327f8cff10c1a42e27f8cff50c163fc28f7c51f0a360222134c269006542e630890b8a3d73fdc30690c0a32f1dd48cb4817902e141a4c6c98d1ea1465659e91951651452e35d8706a25b2cec1088b269fff001c2048e5f1cee5b74b7c956c9f9f14348f5914a97330bf413e8b98943f287c7ff8fcea20f1ae461187009f5f001c20480c10981268607789a09f1f1bcc3634efb9f4e3ebc3378f8e83c307848968113220d087615f8227043a4aca779c00708be114c7794e3f800e368c71f8de11c3e3bec24d89b0a3db0dd41be8bf6a3d755fc27651e98e9a0f5416b9086a3b7014402b84f0874f0bdc1d38daca39b11e41c542cf859a0b3c04451cb85a20b4c04448cb8da213dc46551c1ae2613aa65bcadb07a617543cf8cb7124616543e4930aa3771b6cb3c49058efe244445b90d11209453e9868b3f229e2d22710c6cb15ed380e00384092a4e390477e8da51c4257347014295852a5cd23d6c7570f590aae15586c6a36f10fc2e64cd5820633528d4c3f708a610da8c5c7e71d29462668284eaa2f33fbc1e2832aa2eb23bc4c58800a2c712dcad7515f901e20443fd8f1527f204da874c10729e52cd629a90e89337266cc088b3516bd23c639888f0800b0384002404581ca01124ebc73313ad42b63b69740936b058c4da48df8bc2237a261c15309853a2e0a990ac83e708c40f94abb849e3a2a0c5c731031529a65348aba9b9f01446e74a9989122a624d2c361134931ee3668c7aa2b7056496f515980724c424c7c0dd131d367e3ba8d9ea08714d42fb85b09ffb1af415d43c7878e410a08ac1151ff91efe07087bea2af1b140f28d04a19f2eec8d38baea15f52f496c83629fcf1234afd4f5b9eb642ba7b1c0e9219e030a7aecfe71eba3d8a331c1fd0cc5454e06d80e71e91443e22c8e6ca1fb0684939505da0ba40a27adc4cf1eb53dce7b986c6a1e335c419450a581ae037478b505d86663e9a2d5c5ab2d8d40ce38d87310e5e3472704c1d31c1140c6273957ea00f168c2e645b7a4c216da800d10103c60c9a25cc6b90d7e12e2260c6b90d7e130208ec7310e5e04727b5cd710649052e087814a8b8b17147b595ca9fff40c450f83e720b93ff67ff90071ffa08f48194ddb800e376c6e8816114253fa67f48e2f2002371a14bc32b06cd0a2e14582970d8d415e8789056a0b7543453a96fe9ecf1aec98f499193223d9a817cd0509d90a6e14d95e69f871aecbd54f6b88be11648524f699f863da41f483e720b50a560dc8295037535e60ad8d7883c300a4887405d80ba078487e4f67a05e3d9c0ab8f6a9fff401c7ff512d80565c52890d68d2db22bda887c02d0319047608e8cd8a2130df458545c581ca072440988150faa032c2e250e196ba2d6c582954b16b126460ad8990a17b117c32490e12179401e1208239047e04548034fff822a3ffa883c0a9006543f63218734822b08bc08a90189fff08ec1218ffea1e35cf481d50ef809a4442876c82103e93cde0258f369dc703ac77150e1a1c21f8277bc60d1ded438643d841c9e6f012479b503f8072548a817c15d02b6054c7c54f69a05e0f9481f499182c205547b4431988da0c62095c12b13221fda86dc1cb039a0222821d0351f920f94821431981e60c62866c05708ce0222865c75b220142f613e80b8a16709f477850ad81fe04e218cc3192bdd019e0278066a14f1fcc4a4414f8ac2053a832c6db265d41460ad958f1af21fdc004887d082d410601e92c6a03f116cae24e5588b60fdc72a501d8f4a1eea25ec6b90d7e12f23f7c4c92b161fbc219430f84f60c3c39a501b85225c2a80cd01920360904119901ea037406480d82372065406611a8243047e4072804c08d1ca9401612197c48cfb11a433e50038aae55f4a17843893d3133c4f4500182ba1f5a7fdd0bb1e5e126c8564fe79ec613342638f589f073cd42648f82800b116c0024cbb997640f27f1c5f30f5d3f2e13d863f0eba51827bec17101ee264a2a0c7310a81216612e885887730ee4b004f798f664d82146c28d1ee7077c1024e2788c24ccc7134f718d7e13b2000c04b2c16032400087c49e3b015c2358ed49e3303cc23695ac915f058c4574cef83ba015423786591fde48ac6779592971703fca7949dba892528a2d9c2d913b508b62dd85b283c7078c1164b718ba22dc45c5436180a601541b04df180aa) (ReplayFast.packedGroup 6 0x1cc4394871b27660acc68e4c23a6ca0e222e2d69b26f648849bc8007007a1024391872f0e621ca431f871b078a5f1ca8580110ad637bc70192810b8a33e255dc6b915761c04b4d8c2308d6387a55dd69b26f2369a4f6c1a111aa16f435c8bdf0c2e27b438293a926fe4e2c9a38abb13871cc4193943f13852aee52493a926fe001c2048bf11b3a5c1c7428d91093641424f6cbdf1b6a1ae43218abb0e0a182431e863f063611ac3db9427026a001c2048cf90e461cbc2b389ed068e375c6f983e72e0d27b66e28007081233e49d4937926fe00f40e489ed2b9537ceb0b8e3e9b6b1b0435c83c50542537c3824bdf8d721c1a479c05d17bd23562e3937f0c1206d40d8819f1be636d4398863d0c864e8c194827901760474be3923f11aa0abc4794df38b8e06d40d8819f0c1237cc6dac0e91b6938369d783249be71b0435c80bb053e0474a9e96a70d82093c9d982b89b6b001c7198dd51c2a36d42a384269b7f02148834da7a6f6001c2048d331b4d01167208efd1e1a01146df48f39db238cc09988f29b4f001c77f8da71c1a00126ccc007007a399c7214a979be62a5a5ccc731064a550c25e8007081239fc6ea8e4f1b325d745cc8e909d5712f42e64e7b800e393c3248eca9cd339a412182371cc539a675382351ce9364e0038ecb1b32385422f898e91ab23547194c2d817a067c08e4c15800e18f46168d9318292ac632186410b9a2ac40db4e679c1a572a72fc007081204046bc8fe89c47056c0b08dd09c3f36e46f2c0071c863bfc72f8de51c463aac11d90a7050d2f7e36086b90542001c204863d17bd37ae7218de51af2388a6f0d543025a39a468c4db99b720ac456a4da5846a08cc73d49c39b8e381c9a989c322b1368e9a980049b3b4ea49bf8007081229241f48dd129ee151c8284d8da6fe37ac0088e591e0a37fc7778353100255f21d8cd8d1cfd0c46003803d1c2a3b646cc8e4f1cfe399c22e827d009a0ec202ec00708121c8c39787290c7a1c6c127831100b93636003863d1b32393c8598eca96f7067c73f81331b1a1afc32186410b9a401c5588b7b00e601b42924d8d892a001c6ea8d991c9e3b2c2a390bc9a9b556475949b1826600046da412b800e378470f89b11b4502e6003803d1b8a4dfc3e88f15025602e44c78d4c8257001c2048d8d1a5636146ce812b1b4938ae0998e2b01be362a4d8c54713612986b088a60a787401c0cf84bca693001c20486bf0d724d229ddc561029937a6aa98d8a80030124003803d0f8a1f9c0008de8a773460c2e653af800e102435c8643049e59029d4c1331c76039c715473b8d821ae4a61873a952f001c31e8a3114da105454b431386263c1a9d2d131272f37ac00384091c665d746cc87df1c29383672f82311ced27b64088e471e2a364474289ed1c193b660b18e3291e7393c4798e669baf001c2048ed91bae585a9a3d3472d5208e47254deb82c637aa9cad37f2723001c01e95ca9b73013c0248db8a71718f432194df078a32829bfc45d000d4dee391872900aa0ac475b9032a6f3058ca9d5365a6fa0f329a9c0070812536a9a4c789236d38be0b281631c5d4d1eb548e7aa68345945a14deb82b237aa6f7c04d009637ba723c2390466391a813c103204d4cc69988b18a67b4f1c07d8cc309d94ce63378a9a97bf5be4b6f8af6977f1ae45df8702978f092c1b34bbfa64a1c1a465c579177e2f7c4658bc6a3c313248f0533589ce1384abf870689874e5c2615331965a08445af532f8dde2d6a1adc3e106b64b322d6c7750b594cae3018b350c094c7e1be837515fd4c562bc8b1ca6231d1c3a08b2889b31b1c26c8706919f233c1d1530b8052007c013826d1b594b8e23491eca5bf5f0c3c551ed8962531a632cc6519ed456e3af8366856f0adc4dd5091846e019a83fd0ff00f5231e305906c8bcf179c96f88c6a01b1af43834ef588ae117485444ab89560ff26a0c56b1eae1ccc6a04bfd97f22ff477a4fdb8e6615b2792c0390fa93bc6848900d20fe3c947784fd79fae3f6a7adc5690ad61d6c22543ab8eee0eaa69fc56900ae34fa7abc7170e3a15aa5fcc37d17f13cee025915a97fb3cec5fe4a73820629cc53b92e2994f329c7ad4f3ba3da1784b694ca7898e13347ab400382c6000a638cc71194d2e7e02580491e752e765d28b9f0baa2e728f9c3d50e9a47cc9e852e5921212f2971c4610cf53f5e306860b1fad2fe61ba8bf897f70dd45fd4f73a8e209443708f728a9b1534be452df8fda568296cc1ef0d9e0a124e5c6ef0bc2272a95ed2bd30414b1e3a0837d05b20f4c600941a87830f049634bad84ba1dbc5d64fdba11218447ed51e188aa4782968c37d23f5272e3a089ca86cb0dac1b2950b19a54b1e9a894bb1a094b0e36e97de97fb0df41ba8bfc897f147436d84bea57b22fc95ac92927554ab61ea8c56a53711ec23c8c90974f08445d34c5f8422317a5d4c211175144d60ba9716987b1b643dc878a8a9f0f442a74915adda30f218fcadb07a60c7c48a913507353e9613d8e989a031bbca9f4c719a02017c6384783a27e4eaa2a7c2dd0f0644ec2a78853171110062008c6e873b15542a88fa487370e6c1ce5295924a248cc068c36a4ff12442478973006549f67cf8555212549e63ae86970cfa58c293ad24b2b2e1df2253c4a71f1d49b616596baa4d3132488b49e593ca))) (q (ReplayFast.packedGroup 6 0xd246a640b987ae190c08a863d04160be446a91791cc202e40da8e2b03421afc000872f170e17142fe87890b9a12548dd8e2f25ca3bcc56a812b1c0e371c9a99158825704ac28d860d0205146e81f8dda87af17f42e287890f76045405c80010e461cc41938c22822b02e40da81a10d7e00043978b870d7223542e285fd0f12001c20486c10c7a1c6c13c83c505420cac08a8e2b000e10242e68495237638bc9728ef315aa4444695868881731ae446a85c5000217f43c487050e461eec3d880b91d6e0d24360872f293a0aec1eb94a481731c8c000872f0d7223542e285fd0f121c140d081b50e5240cc1eb80ef0d82017415087bb11e60eec35f8b870b9a125428d80b891e70f34a59838891ab235447a86430c7a1b0435c82a3194223ca47ac8d500021714391872f0d821cc431e86430e36067c6a788f51942261e90393b891eb2354479d6a70e6227b246ac5fd0df200042e286bf0e5e2e1c9a445fd9d9e17f40da88f3280917f62e2800117be1afc3978731264a314474e8251170e06d41c3c6c10d720a8439187a91e1e5b74b6f8b9c800300041c386ff0bfa0e1c00086fd29d103ee35c871b01f517f600083870dfe3b3c1c38001036606d40d0937b2d361bf404e8007081218f431f86ff2df234cc6268d3c870f0e1c0d681ab034e00042e293d7191612f407a81cf1b7e1bec21f4387870e1714b938db0887f001c20487310c7a0c8c73d975d29ca3a421c3c0010b8a001c20486bf0d7206d421f83870f120f246df91b529aa001c2048c1515be33521c3c0010b8a0e1c0d9969b034217f439883271bf20b2c60845fd8df653540818a771bc90e1e0d081b5000206cc2e2838705f217f2344cd8b1b1236140998d788bfb001c20486bf0d7206840da81b326f246dc2c78db11bd2235451c954f1c0d0e1e9bd87230e621ca41c497c72c2a40ca07dc6ff0f1900060008387036206cc0d380fb2d4e481c4c340fb800206cc1c386b90e361e340d381b10b86171437c833f2d4e190c32094fd01f604b430180cf006503ee07d86bf0e5e05bc12b838f1e3a4cf447a85fc870f00040d386892d4e1714000868903620e1c36086b90546261ea8c83b0870f1b0435c81b10546066c31e86431942261c188c3870621261e35c8707203a3534719473b84ae4efa344c1b300010046398863d0c86383410540018b8a1a2439d800103560042465c0070c7a374475389871c95004636086b905461cc431e864300220c9410583b10c861b0435c82a30c7a1cc4192820b0df22e62008c6b91576489438240018d125a9c46586890b8a29245528731240e4ebc19485cb07125434a8585252c4a1314000819f076100069bf93790d820af41968349068e00447308001136236aa552c68911963ba4524d2071575232e34496a711961a242e286c10d7229240cf93c305464ebc5bd8e329493232c344873b0b8a06dc39186c10d7240743dd87050962173455289c3a7ce0af2465c73b0d12171439886f926fe4ea49e188cb064a537c91f9347138654b474048cb8e761714344863d0c7e0c6c36087bb1576509c8c18ab90b991cee35c87030d7217143838c5100fe020c0e794cc8d131714a6e88cb1dd202749bf81b5035a38ac9bc81a10f12001c01e86c10e6218f480e83b71b26173424a851b0a3e02e468c917920322b5403587d110ca3c543448d8b286a371a344d37f000e29245f885471cbd02e67159379000e1024360863d0d72017439d82a122420be405c822f1cc202241c286889b271eec80e8bdd1359346636087310d720a8468c48cba9ba1e242e286c10e621ae437c93490b4606d40d6938b0542232c68cc32718231b04398901d2ea5232e9bc938b0df2001c20486bf0d7210fc2c785cf0e4653f480e87bb05f22f745528db11bd2235460886c10d720a84b6c88ca9823553c51cc08f22812356a888dc68b8b28e42e288d501f21bf431085211d5a53a251cc5c50c423b3c46a969b0b8a188437e81b50d72486c484852101f2188c30481a129d236e49bf937904a64dec03b80111b3123562e286210c4653322e2c5c50c4a06b476745c5982217140cd81b311aa171c9bf8609000e532451c8e2f1b2609e4aa1812d1a320ac47348d9d1c76362c71480e1093643ba6cec60911aa17140d9819b1822171ca648a391bc2364e398910506464e9251cd51902de46d40968d19056248847198007081218f4bae8ed91cf628e46c94c118b8a06cc46a819b0c124e946088ee89b235464b534c118d821ae415186090e461cbc398863d0c7e190c65087070646185c18d846b0ace2d5c9cb45c58b8e23542e28d1d000e10243988d91064a322c91f975d1baa151c6084d9191aa171468e8d911bf2185c18e80070e461cbc39887290c7e1c6c92691052f8e542c1c48e7b0ad64a041968dd51d7653c46fb4d91863a2aea68ec6c10d720a8c398863d0c863474192820b1731347636086b905461c1455dc7310c7a190c65089ed865253f22e2c9ed2d3606849bc88d50b921824003873115761bec2e2832705960f340c582af1cd2367468e8d909b3b013473a87651cc5347609993792729308e9a583cc8b8b27b42e488d503422aec37d86172d364de49bf8609000e4dec91085c518460be468e8d919c76368c6c54d1d826634740268dcb22d6382a68ec133272133e612987230e5e) (q (ReplayFast.packedGroup 6 0x1c6ef854700ba126c05ccdb71df10276a1a95ab1bbe023c0c78e1c808b343c00640178c922b12006c0b9000e10240008115092a011431f863d01f6409ca718f09001a190c71e813302c61834780809d1dde013c08e85471bbe3ebc6888cd9002e03f4096820b1b190476000800714261bfc1208e86822b011407d800d022a04749039333000e0004022863f0c7a409ca718e3d0c1a3c0404e8eef07ee013c0b181331e12117c01e84090dfe3a1c120806b10ca106cafe93af299504760229333000e0004022863f0c7a03ec81394e31c7a1834780809d1dde0fdc027816302663c2422f803d0dfe3a1c120806b10e6219420d811d0a961a1c21b411d81f60004022863f0c7a409c71e860d0b56349c9358dc90d6d0456022933300b903ee00680011e09003600080070812003407d84b8801b000400680fb8df23c22006c0450002538c66a937f0c7e18f400386411c7a3be40998163092e03ec00695b508d623b42a58cf3063639bc6d28a7281f718fc0818d3719aa000435c871b240e1e4c1d18bd10786439c09a838b1959003600080451c7a058c09989b7008a040c0008d39000e18f469a840d1c7a058c777865509363684531800d237249ac6964045808a02e66468abd00ae015402980010c7e3c147378eef14c64ce2022c0010e3630f4022405d8c7a18fca83404580221edc09a8001000e00f420486bf0e5e38f4099845d02c6011430d86f90a261bfc2d78f011e0a2424b088e8723b23bbca6583e704821dfc0278ec30fa6244402e887121a257f48b78692808b000471e8163000e117430484090d7212e477c862b008a02e4042846b0e0a03ec08a8dff021e566208ac1330002001c31f8641022a113c2a595a31c3a065c6d0849b22be072208ac133098a205a07dc0011c7a04cc0038ddf0a8e03ec1a58dff0226566205cc7230e621ca431f86410e364a042f7844a808b00043158e3d000e00443db860908121ae402280b902ce04543828473059d045600086fb1d0e0fa4750873b1d8502e60008dc902661c8c3978dff14c615b4ad18e1d03e23dc43034045800e000477783f71df2102425c845d0022182435c8ddf0a8e02e4382804501f6373c0068dbd2012368207dc0011bbe38f470e8295084e36f205cc001000e377c2a38eef009e3be471e816308ba00f437d8e87008a02e46e7800d1a3a36f4503938b1c8e44ca05cc0011bbe38f409981bb1c3a4e2c6bc82391cb1011600080070a8e11746ff8a631ed9004678480018002004464689ac8023000402b80530e461cbc2e38011253a2a5a008c00100e6185c30a910680031c8c39787310d721c6c2e28001002201140d9819b034e37346a780fb0f1a172c71986ff240e3b1c391919d0172183c75f40b9826a18fc05c40fb8e621c6c39780010e4600440cd8d4f036601142e280fb0dfe1bf439187a929d2094c88d8a611d8d03ee00881b101f5011600881a7002201140d88114808b011490380110002171439186b90c7e1c6c8ce81350b96170c0d98dcd0f1a1be4a8a80b98206439c6568cd51a5a2f448e68d36808b00440d380b90022011408ac1b31b221b0435c82a3076102e602280fb0df202e207dc7310e361cbc00087230022066c6a785c51d5502e602286c10d7200440d982a30c8618f4650819b06221c1a022c1b1002300042e28045002202e40d585c3035a0654903910527ae48fc35c871b0f1a1bec926800708121c8c8e3816911964f9408e919d015a2ff205cc011008a171407d80b9035a4f5c6458ecf0dfe062a05cc0fb0022011400085c50e461cbc398871b0dfa12f40ca8d4f0b99004605c86c10d7203ec151801101721b0435c80fb05460114398863d0c86328419481150df252c45cc411581721cc436086b901f60a8c321863d19420ca402280010b8a1c8c397871b177e06546a7838681f706ac02240b9835a011600085c501720114095811502a218f431f80fb2a2a409c765418b897a10fa0a8c5c50172011408a8ecf0dfe12f455841158b8a000405c80450256001c20487230d7e1cbc398863d2d3605441938b87022a1e243d48f0f026a5be4b6e8c450baa30fa08ac6bf00021cbc5c380b92d361cc40a88327022a1714022812b079a062c15782470dfe4d22123c007007a390c7898e771ffe04cc711845f1042200a0a8c0b92d361714000804502561c8c39881a119f24dec910815107920e24be3836a82a31c8c3d880070f76390c7898e770266117c02682471bd504ae00384090e461afc397863f0dfa33cca8a84bd08d6040c69b8cd50ace13acb8c8d23086233f208ac0b92d365c7c022c0b900021714391872f0e621ae438d81b5033e353c02286ff09621e342e640458b8a000405c863d0c864e8c0da8045247e1cc419495151d010116398871b0e5e0004391819f1a9e06d405c85c5008a12c407d85cc808b171400080b9036a067c08a863d0c864e8ca648731065218fcbe391b5185a04740a880e9011654548138044822b1cc438d872f00021c8c0cf8d4f0b8a02e431e8643274606d4360920711a6173205cc6c10d72235405c81150546004600883b0822b02e4b5380b911aa00042e287230e5e1b04398871b033e353c08a89870021045636086b901720a7c46a8705096203cc39883291c6600042e2863f2a1647b47b183890e5e000439180b90ad6) (ReplayFast.packedGroup 6 0x9d45738aff074e00d425246718b0e16f42e386710e8248245a087390d0a597458d47398da245949b591732c2e2da49b48b508ce3161c16f85bd0b8e14ac3a08bd50b5e4bd484385cf05aa1ce458e8b19162e144c368932922e605d4592934525721d6c6af84472932289433847398e82421c90485af17aa0b5c0f1965d0d0a1ce459f8aeb16861b4c9b4917316951ce6368932922e605d49a2865b960a2a5c58445878b7a2e642de82df0b0e078e1df826b0dba1ddc16586c7063a5a040cf9345257203ec050c71f063a0b2c36e93e701424b341958feb1d32078a2c3c5bd0e8248242e38b8722e61df499d891121a2451c3778b1f0b0e33ecb0b8aab1a61161e3a085bd0b8e2e1c3be891121a2451c37786a92676173c8b9920916aa144cb2e85750d0a161c13d93450776066c540803f284e079cafa865b1d521ce467a88fb0f2d1ce66a593231acd161e2c3936917ce04cc620458797b604cc61a42df8b7a171c5bd82df2a921d045058bbf210e161c2f282d5234e0b643c2932915fe246448b8175078a28dc448889f18f62c8a2c3c74124122f5497087390bca45dc2c342df8b8e16f45bd85c924aa0b7c505cb2f234e2c6a16fc60917aa2efc25e85af14c6185c31085e505be245c368954922e6228c2c391a717822c92338c5390529161e58a973123e90b7e2d782df07a64ab216fca0b0da216bc5318917113e37b448e87cd1222434445189191076224490a8bd50e8245bc8a386af05be161c5d491a72e5a19c46348bf70eb609ec5108c6d2fd2105491a8e0f19e9161e5078c57176659741ba902b08c60fac2c382c524210b7e9948741210e042c868916f0a565874bd08409082a102c04782df234e5cb43388c6d1f4a2fda16fca0f05be315a531c7810f0a298a5bdca3f16f52f06a4c916d088e089e29c822705292efe29592f50b5e173c7729330974f49b45cec6c724ce47525ccc3d5163d2e1e36986d117812e160fd832296f731cc6a48caa95bf4d7c30b97208e570f143954ad5a67e19ca565c05f15fd0dce1b982371a052af62de8b82957700cc69f810f05e52ae605d80cf1fcd2ac69759499088e4e6c29c8d04954b1d1c9bb4a97a6d22c3a53bd30d16d929d660d8b2894e7597c9a247a19af63c6a05cc3d505ae14ac05c87a0941729cc2d78a0a94e7324c8d38c6094c72e9c5d84a618be618c2524c7370eba288251cc2d7252919ce59d867316d5284e60d965d04f642da505cc5f1921281e138868893f7237c5aa49ed86ce05cc6f849db81de4a422d6c5e116b9000600085ac856f000415b49d780024c2a253c001094d136600084d8937700047b943ab80020eaa37bc0010ded0d560008354936f000491646f580021bd2187c001061d26c600093e2934b00047e7428b80020a2a4d0c0011f1d261e000919692d700048fe43a780020e9a0f0c00103c10aae00082aa86bb00041ae49418002416a14dc001053524360008eea921300044ed48f5800233ba479c0011c2d23c600089fa8ac700042b148d580022432469c0011375232e00089a490f700046b04871800248aa42cc00113410d160008344906b00044b5481780023702401c00117091e2600096608e7700046d6473580024082398c001190d02a600080a88e5f0004c054729800246b2391c001288d1c6e0008ede8d8f0004b3b46c180024a1235fc0012c41027e000809e89b7000426d46bd800255fa35cc00128191ade00091128d570004ae4430780020c1a1a1c00106850c2600083088d1300048b045658002159232ac0012891190e0008a748c83000488a463f80021b1a31ec0010e6917f636986d1178917169a08b528b6b0b9c8ad45af8bc24af22d5c6eb2a7d160e2c18b5d117e178495a458396d660845ae456796aa3404599451b828a34fa275c3f7086d130641a85068973000435e86c5097112f65988211163912e699a84ec8293044c967949b029112ae6a49684894b1b5c59144738e860dfc346876688bf46945b6444f96ee177c5c04427884e2e5a225c16f062e46d221fcb7f05822c7a213cb83169e49ac5bc43d787a62cca1d8d41716710e8e2488d730cfd0e2e597857516610e1e5a78b6d17220c545cb431186fa2fea167d03909e1026e028809a854716d48c64295a3b64622123c0af1ab507c606a96f283ab1b74478418b8e4a275a050c0a10955056e252924082a311542c1413582c626da099c76903a904ae05c8cc4823b00e480f40fb8eee396a05cc6ab190502760ad894080bb11ac50540458386415a008c457200500363698858800f00ec7044001801a000400384090022394c2604011801a00440d280b88023000407d8f05000e11746ef854700ba02746d0849b1df2004437f8e8717ae037c00c8dff001a05a40229456822b05a4a2b40fb8002003407d81a51d8503ee3428001000e18f435c8ddf0a8e057c04e8da100221be437d8ef91d0e126c0028cd717a608e4642930119b502e60008ec2808b000408a8609001a001c22e80451e0a02746d080fb031e387404780b90936038456595aa813b394c0064045800e000422e8609001a011477c811d1b42126c07085091136226443d8f150139047631f80070002117400686090c82068c0c88ddf1c3a151c08091cf0a9656d477785511e02187c0084115801a000400384091a1e12e207dc001001a)))) (q (q (ReplayFast.packedGroup 6 0x468c117837f206a158c0b5827b072110ce0da904a82fb019453e81012b1e1fc43f3880702fa163c2ff84c509c24ef47a4406580ca152c82685551f262d5c2a890470c1a070c2198f1b0fbe3ec483e90fd209510ce826860d02c601942a58551208e10cc0e488110fe615547c98b571ede2af47d8958f26ea458c825443381ca035c824920d1e910196826860d02c629f4032904708ae04d404080e501ba035c45590491e363d2444184af27ce4114262843280cb41343068a7d2096058c0e18a250f423e4c0328fb1034223ca032cbb31ede04043ef8f1b177e019407291cf209212bc9ba4bbf94fa2ecc3ef8f1b1ede040409a912900d24dd45df95ae8fbf3dbc080816301ba1f7c89484952b5e4dd23d0c7a11781289640287fb10f2203c5128080978323bc7b744c385f2130a5dfc495096212dc0d89049208a4dd47b780e508c241425d4c04f007a114cae54b8b82c6119430695ca90b3138442c4b8588e237c253ed04b14fa2ea47e44ad58486019a53ec60902c62e147d8819f1e362b545c28fb1038616f453e8f932896014c9be803e970b058c3048b852a062e2a5c2cb851ede2ece0d9903c970b171c13c8bb302c617243048b8522d52ece06e80d71e3603a47a44b85970a2e2e78d81b520792e160e4880f100e040417c811f04f205d40e180af011e06dc0bd8393079929f65d6904b14fa412430a904d0aaa3f240aa86090f423dbc5c587fd0ff61fcc407940b03924dd406e84af1e351e860cd81b10f423ec253eca7d209606c478d8a7d175a3f2407281550c12072440788110ff63c545c295ab016a411424a95af208e412c0cd91ff1f612e16825808f03363ec253ecbad1f92039482581550c123dbc53e8f1b0392203c3f387fb2a820cb474a8f4900a200fa53ecbad1f9213d482586090c6229f40cf8fb094fb3dbc07f80e514fa203cad191290fce152c2ab9375170a411a5d6d04b175306b481e4b87810e08bc22483f520812e16ab292d71e92454caf14b1589ba4b5a56ace391e912af60cf904a91e749ccb829030895f12bc23696e51d1a03cc257846d0d8e23cc36b964c955f499c36380e893af1b744eb436981fe0da417e8fb49557095c6614a978c0647aa531c2f702fe4ae2352c6a5067d298636c8734949b1b643d98c5a947f1b4c1d94a39876e064ca414a3792aa25844b689c112ed28b65268a8f155e27045684a2580ca0722509c05f16a1283e7a383331e79282e83b8d1f28bd27ee28985f30c5d262e01f862c92f71374b07438182c60e041f6442d885a1a2c9d648fb807e18aa261c4c311dd20f63698781107a0a02474c05324a5237e8de88e90b9e4b223cbd6550b824caa193c1b3064d1d4e89b8bee8ea311ec3698bad12221e0239cc6950cfe52f4af8471581ae039426945298a522d0c39c85c90e291ce61e187390f2114a62948b2a8e731ee438ac57919a914a62948b4316821b6462d87b90afb15cc081452f87923a7a294cb030e722d0c3a582d91802219c9b188a3109614a4516837d283e4b1ca42857d0af61c541f5830101c608f429787d68e730f4c1ea8b2b2e662c5a309c36f21a60fac350949710d113e60af8589047a1f5c27c81c70c251aa6943859485d70bac5c246a39ade1e02136c3d515cd09a613682688acf036c264898a884f28fc5b1412b82564d7c2b385cf0b7a171c095877926fa109c3bf8741122243443ce83d316562ccca098b308b8b403415d45678b7a18c428984a50b8e04ac3bc937d084e1d042b38bd50b8919c65ab81b68bfb177c5844587847a403a25dcb5f1706490c5b644a5ac1a27ecb0688df0bbe2d4a220c26b077e4ae40cf8bb8807f04ac252803e83c709ecb47412b807e04ac3db8a790b7a171c2208b630976078a220c5bd0b8e161c99f84410bf9078e0f18b408bfb4c342f245978dba19022c3d33f147d02e601f80b9094b1edc2e48ad4817300fc05c812b8f6e144c53040b9817212943db8a79025612ec5fc91a089772d442ee8b60825729e42e38b410b9e078a05cc5c7094a1edc53c80b90c62523c289873f02562c5c58e92d3163104ae99f8441097502e62e385cf025617cc30a85cf0f6e171c99f87b714f24c348a7947f017212ee351930d05ba3012252c5bd16c616f453c978e888338842ee897a83c749ac5b0412ba61a2c5a05cc7530ea2338a01fc5c903c62e5c0f185c916d6078c2e48b2703c616f42e492550b8e110405c812b0c2e188425285ad169a113c89683bb268a05d40cd817f030600fc16f81e703fe2a9c5c744a587aa1d3464088cd1f663192095c5c90b8e16f492a80b90256173c77285ac825717241ea852b225a4d140ba93c90b2d02e629583d50e9a18241c480b90a261294588837d089e0b5c095927b0d522e4c25d907a894b14ac3a68c81119a28e460c40b987aa16b4295874d251e333c05c8c248883078c1d3c5bd0b922e0216fcd05088200ca095c74d05ae14ac09585df228e47cc4928923186e3a4c716973b1d35078e16f8b6d05be0e9c2de85c90b8e4d6c25281e3232912965948b4f14ea4ca498681750b9e4d1431885130bfa319c63890cf0f0a0ecc48c89171222173c44888a321f618c491784f52c3a2fbc2048a1319950e9e55e82df8b7a171c16f85870ce20e9c1ea8b1a874f0f3c3bb85af07aa2c6458b932902ea078c9b993932c12) (q (ReplayFast.packedGroup 6 0x1e40288067079e015c02a805300e201cc216842f0d3e27fc4e7868109921184814905d046a24b40ab468180ae015402990b11f5240b42ab89ee885f1f2402b80550d0210ba0abc05100ce015c02a804700a6036c2648fa7205241740ab94c4885b238403c805100ce015c02a804700a601c40398665085a4a8434f8efb02ae23dc498874f12ee42c406d90050fa61fac413927500f20144033805700aa40a4384802304f207cc70093a31d2a3cb24bbc4c90cde40b23a7c74f275923de3438c790e9f132485f42ab879e45fc49187c9124a228c377805700aa1d0415591fb0d0a1a0421792bb12ed10be9258ac48557015c02a8ac90ece4aec342868115ad04e61e7917f124e238403c8139085e01e4a3f8ad70dae0154029836d06ea0df450089d905ce456c1558f33153904e603c947f079e45fc49187c9027210bc1b683750f020df44fe89ab1e46274a217c6d70dde46ac8fd41398dae0f3c8bf89230f922494451892711c201e409c86ef23f61a14155413980f24a841e7842d0e921b5ca3f864500a2019c02982ab0d0a1d3c9d688f7099210bc0b28fa9283e0ccc4cb90152b7a42ac09c88770f0a106209cc7fb1052509409c4997aada4fc454f42ab80ae01543848e790d860aaa4aad06d0992419a455c3cf14ca4e0c49187c90f0249b44cb477b84e2477a38ac9690d172554935896c8bd725cc27645b58b6a469c5148a151432320450645b5941227ac4f98c8113c5142602b80530e4e3f6a03cc07913a110c600f8025191202b203cc0790f72260a03cc8ab13f228dc2e791bd124601e421884d514a617a44b6877b14a113562f585ef152246cc8a68a30886322ac4fc8a370b9e46f449187c90f0a01e445589f9146e173c8de89230f9210c42f58a2b26121e044cb44318a9622ac51b87950c0e46cc4aa407993f222ac2e78a37237a248c45c8927112a1bac30489a322ca11ec03c874f086251aca5a84d508c6036c28488970fce558203cc8ab13f228dc4d1847b0b9e46f4491877b115627e451b85cf237a248c3e4805500a61e0403c89c50d160db41ba8a6d0b6a27aa345d1bd124a228c37592bb23f61a1453f8a95133d01e6037807105f20e4445589f9146e173c8de89251146212c49388950dd61d2430f860900ae011c028847306fa507c55080790d16056438a867b003200ec18249a38b9e46f449187c9147a25b42f4878113464c243c28a30947b15d44b04a378f6e2ac24fcc8ab13f21edc55887b90b9e015c02a8a3d13fe1a0434a8685146e279cb4c93a72cb928de2e785eb236628da51eca5f15ae17ac2f791b315522a6ca098a3c93f322ac4fc8a7d15ba1ee45418ad693f322ac2e7935915261a143dc89ff0d2a2af455886ef275647ec49183750f92492c4fc4abd95c62804377837523f52a4e02b80550d012a0e5498a82954301bc02b805100a601c417c837d07223e647cb84c91e712a4e3a0857525c22a6c2f48aa894fb1e549ac89dd150522ae45587b7159922ae53e8bad176622ac5498aa11aae55ac5b24aa1958215cc5474a93915623a455e8a92915729f45d68bb315ea2efc474805700a22a848b28b430b8e22aa5dfca7d175a2ecc558956b12c12ece4748a9d0aea2a1a5d6c961175a23a42b98968975b040c57a896d00ae01442de88aa95eb014402b84f112b12b3e037806d00e201ccace4a7d94fa2b366d88abd80ae014c2b493330af229b2558c9dd151d29f62e4805100ae13c44ac805700a222aa507c60322da18024ffc05700aa593a4e1c6ef19e126f65c185c3172d26a63688af50ef923ce2e991d29157329c7af4817a6d245b412588e90286143c558481181e6030a3efd33319511e861be874513c221a4481838107d60fb42bc941f01c61194bf2472584f635c431e4327864e0c8a2d8c5ed0b621c94a39456f84ce0b2c4e1831c8aa31b7416592cd03ba0a7a25cc9f70c7912be3b885cb20ca1afc28689bd1b8612e21d0c3c30741114e2458d5d0d7a48e2219c4810e690ffe22c866f1dae10da1bfc2e9077a4bea056c75f159e205a04fc09f01590c4e1638f3a861f1dc436c873a8533044c989428f8aca15ba123c65907fe0c3a033cf5100ce3d2c12383131e69091e0298f3d00ce3d2c0378071048e0cb4b9c82f90721091e0338f4b00de01c41c7406780aa014c79e8a0f0aa2019c12384331e69091e1478f17006e154402b8f59004a0a64123837f08b2114c7b28f55280656dc7a28645095d0dfe2a8805500a63d1c79e815706fe041c79f81991ea10a660d38f60851f06bc7a84067804601c417c87a11e8a081403382991ea1019e03882f900461e847a282050aa201540298a0f1e8e08d479e815700ae3d6402c8f17006e1f7c79a8e8b10023d44147804301be39b403384531eca58dc7aa47df85f23c1a3d0c2fd1e6a3d440d98f608aa3014c79e80570aae3d62257c0551e8e074c0298f3d141e12bc79a8f0705f255b440f8829159912be17e8433a7323a2a1bfc235066627fa1b0c04d256105f64d481b68087010c5d68fc880cb0d844a24043a07a010c0d9904a808729f47b7933308663c6c06e80431f2603fc9fb85792251010e2198f1b01ba0194894810100863ec2032c4331e36037403286110b12412482581a11f62023cac7817d06fe1584027904686ff10cc78d80dd006e01940b18e8d0fee) (ReplayFast.packedGroup 6 0x3ea217c00f17c9075600781d4885b003c2a043f7801e32f21c6c00f13250dc60078ed48683003c6b5433d801e0d02199c00f1b5d0c36007873a84ef003c13b42cf801e2f0a15fc00f0e210aae0078c0a840b003c6cf41d3801e366a0c6c00f1b29055e0078d8e8273003c6c14131801e35fa092c00f1ae9030e0078d6c8163003c6ac40a7801e354a04ac00f235d02260078d4280f3003c6974073801e34a2038c00f1a4901b60078d0a80cf003c4734065801e342202bc00f1a09015600785188067003c0194053801e0222028cdb105f20cb41c482d70e8e0dc43688785122e2474425885511461f34b3793330af21a144d6941105fe079c02a907120a63a943dd8051041e4c8c0298b69165e0f3495d83d10dba1b1c5b397df02b6197a02ac5cd27ee4ddc1e783d517ba2db2029c75707ba45a4ac280a680a30b5c2a587470efe245c425885506024fdc19e4047801e0eec61740258c1a1844835401f8c1a184484d40178b764b7a007ca3d12d200944e88017001e014447485cf0c2a17bc2f4896112da25644c1847b21aa3c2c00f402593a2003c023802500a3186c4744047947a25a2012c6d913a2172402b8053138e1e2a010c7411435007e02b8053138e0f3c1ea84311289005e00f8a37002e2b042c08a8e802f005c00f87b3001e1bfc02a805100420afc1ef806680434d6402a805100a601c43ab88e90a121e941b592b2803f27445678a79008e019400f9675030e01b200fc065001e147428987730042007c0128493031a281c02a805107ba0afa032d38f00c901be2de85b080cb29e402380650f5201b63ac8067930601e44a2406594f2003c28e804726b21dcc036801f004a01cc30e86150bda49c403780670ee601b4010801f004a01c413d83c5018606e49df830d0a7e18f43d38065130601e64b4854f129901be007851d003e00940388073037a204414590750d3e5c6c0378071072249ca033c6c70799011e2e487b517924d643b9800f003e009403880730a26147436c88cf092618fc34f86f72911008e14f81b51f85005e1ee89731dda1cba007c07900ae014400b8139012a003c01187ab2c361d643bd897309da294c4f3854f1421008e02b80510bd629ac4b98eed0e6a0f4c508400f80f2005c09c8095001e586c3d780b100461eac3ac806f00ae0154023805100a6019c7d0909d204a426406d845503a6140c7c0889b007203fc0a987f506c21f5409290a3046a0be465990608163015c0288a8b0bda294c2bc8a588047477c24a87af0b9e586c02b80510d8a13b43458a52801f04e400b805700a2003c2f58a6a801f04e400b807900ae0094028807300ce427484c8455001e3e040e9849502ae108484b400f80460be400b8079213a015c84c845500a2019c06d80531f42025409c89e9001e1fdc4438b210a05008e00b8079213a015c84c845500a2019c06d8055204a014c7d080950272011c0118071026251fc7838f810072054c058850323c2226411982311e2a010c80895e9040a0a4479440b180ae42640298fa108aa014403380db13d2428405887eb11364ef42838fb91742427c2d19177155102c60298fa102a600e402a9025008e1f541b082350161074e06d8503112e22643f38f15277a57a47dc81971e5104c60128073249e40440988425212d04c602a9025046200ec02b909900a2019c0298fa1008e0fdc0988f071f01055e24d909f03623ca2098c45501b6054c03591e110e645dc21a40958272005c03c806f00ae01540238021004a0144029807300ce0b3c36c8c5b02ae0aac098924f084a14141998fa1213a409484c8f812022425c06d845501fe054c0e9823107ee1f5c03587d123c21f044398497082a126404a84351ac62b42199c2cf02ae1b6402b805112e61cd42768a1107a629aa167c05100ae17ac5324139802e01e4028806700ae0b3c199926d12e63bb49af872f027224dc4a2946512990cce037806d00e201ccace89731dda1cd41e9894c859f4274264909882af1b64155807100e64d6434f8e72802f01e400b805100ae173c2788f5d12b104e602a80510586171200bc017159e04e44ac807902ae4d7c4a2415780a2019c037805700e20cb41c7837512a904e600b807900ae01448ed91b309da122c09c8acf0bf61c5209cc05100ae13b424582cf13921a148d9807100e6260c1558a2d26b21a7a00bc079002e0f3c8ed91b300a2015c276848b02724e0c49188b902ae0ccc517914d14e10cce999857509a9055e5228aad227a2a1a09cc05100ae13b424582cf236627243ca805500e201cc155869f13fe1a0c3a087170f1a0f0c2da4017879e01e409c86d918b6005c52889bf2706248c45c81570f220f0cb968a1082af172c2e18a2b227a295200bc0790db2316c155924f00e60094212802100de04c4028806700ae01540238053002e036c2648f831f4e40a4854901302a603fc22d82310a8e1f5a00bc157002d0aae62d8023004a43fc96287370796172cb644017804a01cc212924f2156005c80a415780a2019c037805700e227fc4e7838d0d02255200bc05721620144033805500e201cc34f90bf12ee005a09cc07900a2019c1e7805500a601c403988ab22fe249c49188e102720aac0ab8ac9085a13247d4902d066628044ff869f11ee2b5a216c05700aa014c82e8c79140227fc56b41578f92))) (q (ReplayFast.packedGroup 6 0x105429589c108f20184305846101c200dc36686350eda016c1a3880d06ce54cc3f087e510ea141c26584c702f623ac40d82610f850d9e3b686350a5611e420a86cd15a6270458980612326234446c84610c16229c45b96f5011e594c090805b068e2034070833f0c1611842ba84c0867f22dcb7a84790eda0cfa1a3c0e1006e221c3f185070166132c26388eb1036096c00a433f899605ec12e88ea85cb057cb2941df8a56097416c839f10c222fc2cd40fb81f60ef413d833f16da03ec76e8b65077a2d8c0ef88bf3036386a0efcb6301f63b74112974303be05d41bf40fb85ca2db41e196010e822d8c4288b650baa2fe41c48a6104e21b6417280fb0c06415207dcb650baa11d407d8489091a05d40bf803325ee52ea172c3c30f66325c5fc838920b10b4e5b482c116350b462fe8b0a844b17546d84185844a087a007c535030a003a112c7b704490ae630c803e854b4c3459742978b86282a112c225051b15d459742298bba2cb2112c21f2d5e2cc210fcdb10b022cba05dd18116e102c60158027017602c20f0c3471ca1077e9a6859908f22d020c0c23d1af105ce64c972d182d000600080a0815b0abc14f40a1879621446d8407b80e61cba000c0012762000405086090dce1dc43d9807b05a24f1c056890d043e4b32056c7b30c120b4405693c680f7028400087b30c121dc4686807b05962e749e340ad8ee22e7203dc2e50f660f2c373877104ce4d44165829f278e2abc0ad8551259a4a5caaf8209068e01ec9814089a7ae48949e3400181121bec05083cb0dce1dc40008a8525de02b409f872f028a14dc03980bb07ed04fe173827b16ae0d741a88324815b1bec3738c8505ce0f2c977873b150a09ec3b8807b015a0ca418e8609017e02ec14d8cc3027e0d0c03989ac827f18248ea956f0ad226b2056c1b11d0501ee90c81b10639000604480a10c1202b4000807b030226b203dc0a101121ecc37c86fb015a000403d83cb033e0c7203dc60900f618244d6407b87961d7c09f80870d3611ac03d856d01761ccc039822506cd04fe0c085cb079604fc18e8181036205ca0c0c75f0796443489781de82e702ec05f875f079605cc2148181221a077e38f8cc7138d06063af85c30356180c4f68a99059d05ce05f912f0a0a06ac0b9413f8ebe0f2c7ab85690ad63a8c98184030e6614e41348367177223b40d881de80031bec37c87b30c120f2c4dc950b2a1a0dc4000813f037606dc2e581811fad077e524875f05e6077c9d0418181760dc41e586010c060bcc0c082670dce1dec14f41818c061804214831b1532283c1148032827f18244dc950b2a1a0dc400083cb0dce099c5dc829f033e44348978ff113ee283c18d40018c120f2c3738e570b861c5c38e873703763fc44d6831b030200042b6844504d102b605083cb015a395c38b871d168d02b604486fb0c120f2c0568169039e02fc1338bb8815b1dc43738089226204fc0f086fb0df21ecc0508609079606ec0db85cb0f0e02fc05d80ad1fad077e37394672972198c4b2828d061d02b630086030286157428280ad0f362a62012c0251f9a182c7e8413fae660282044c0a1011211c493640898c1202241e590ff04ae0a5c1b8831b00ee0b2c14b83cb26da1c74373921f21fe4c6c9b087910ee25aec83f8525033e222409f9415053e101c134413f83be04fc14d4089852e5ccc0444297a6c20f2c03f82d3017e41fa044c6e70ee2099c31f83cb26da1c743c885c321fe487c9b082a5027e135414b81b1033e022209fd6bb053e135c19582512c9e1a7a044c2d109aa406c34f8d1b011204fc44442a58796487c3048d1724d90a5e38f8717054a0a5c0b481e102f902863c587950c120f2c373877104ce4d4418e82b9120e298c3a783c1014203ec02b819f0aa244344d682b709ca581a050c90707960b2c9a89415063a099c05093e708820aec897832a87830b2c9a8941504ce0f0405092ae85730f2c18e80bf05964d44a0a82670c121b9c3b883e105722e749ab8feb2202077438293e72ade1a5c18786771a0e35544d6478b87961e2c3d98f792cb60e24165831d035649ca3c5cc3916d91dee0fe830e8e9f1b9c64282e90596110239dc38304023942397c75f12d51c9630487de8def1d041e982d906fa4b1cb3d8c010dee058c433890103da0faca0f80e30d1e210a108c21117551c560f394848e230ba413d960104e21ddc36e859705960c74b3f92ef00ae01b49f3863d21960aea37bc2d907a641a49194699888e17bc40b85688d1721a41f642218d320884991413b82aa481409d46838bb236c2340c2dd073117ae990859889f31b643d98c5b0eae1ecc58384f916360e242f59169165d17ae1be87b320b20f2c7578aee89f33304583875712be2dac1be8d1316c61dfc1ef89171222246cad387b11096228c45b87cb16a2173c8e9870d0e2614cca0f830109f20bfa028c05126662d02007c00f0e4902e600780b88b8b003c47d45b5801e262a187c00f061d09a600782688b63003c55d42df801e0b7a01fc00f007d04ae007812a8a83003c6c34519801e3df2287c00f205d14260078d408783003c1e04505801e4912151c00f0545140e0078eac89e3003c8f741e1801e078226ac00f239512660079156892f003c7b5445b801e43c222ac00f21b510d6007850e8863003c6dd40fb801e) (q (ReplayFast.packedGroup 6 0x163c301899b006a191400085cb162601d41be9017041a41ba03acb1303de2bf202fd38902ea01d2020c44304ba0b6429586350eda0b1416380b311ae4d3c209840f109a211c090883b21f6207409192d9245e0e7c02f804102ee1f8441680b50f8502ce16382c508861b3c1f1837b2ce2048442f84132c0502461f1828080c321ec241827127120f64243817f17fe00ca01acb6d002b00d413c806116262d3c00a80911bda02cc4c48346816700045cb4091877e09ac23c88a50dba5bda00acb4f162600d40008015199a01845118279144e0d1a00ac03500c20054323811f12220244000877d19ed024608f89111142223403080150c922c4c0f6864700760b6401a82790c8a11e43c281f1270a0b9424f80e108ca05743e88f152a6602cc048886282bb0004570411f80c200543248b1303d2191c01d803504f2191445b811f08f2057454681db03e21e144ab9213123205dc0bc85310415076e0ae8a8d1626018401a8015023e43ec32481e90c8e00ec16c82790c8a18d43b681df03b6207429885330b2207c423c82d90f0a0e7c48c8263041722443e1849f09461f8407080b283b72a3423c88b70b1e1c3405087850b3624640bb81791122127c251846301c2076ca9941df82ba2a345898061006a005408f8479116e19240f4864700760b6413c86450c6a1db42c7852d014220743c285590b36246440c817702f222443e1849f09461f84070953283b71f8443787c31032131c335843882bb2c4c03082d90431047e31a8cdd05b2082a00acb1305b200d403086350eda047c35381db002a3374295881d000233dc3be89171096077a00ac1db116e047c13082630d6a1a9c58982d900c2191410c8a8d151207c43c28919122e4854425865106060bfc206815d002a041608281010b35005600a9538843318d4105c76d0a561d8440e41f18b1e028208fc6450b1e047c2958b41041624440f8420b823e14ac5a086cd08f22a2454685330a622c4c16c80610c8a18d43b6858f21f623ac0508f850efa0e7c48b8179109648cc181824302ba049c3f888290f7a1f64334832f0431047e58982d90c6a1db40ed811f1039076e01a86450b1e234448881db271a07c63c280a083b745240008cf6823f2d3c39f80610c8a18d43b6858f08f21b344758667023e028420a8edb271a2b0ca3c88d908ca154c449849f01c2132c26040a18142351a08fc6cd08f22c4c45b82d900c21a143c2859b1bba246448b817702f24854425938d0ca20c0c17f8a8d1a8a10340ae81270cfe1fc410781db0f7902d60f887d8806b018458986450c6a1db408f85710a5600d45258a47178a327436781ef05b20974347820b24b243dc14282410242010405a81230fc20c0c651882d109a211c0bb921521f620743289671081e1f0c3ec833703e1082e16c81ef0a5620e4425895d03bf1d8c17f412184ba0b640f786cf0a561f543e287e11052017c09081df050a20e441b88811096257487d82ff073e59c40bc833103e219443ed840f0f7907c6336821883bf010405a405f84ba0b640f786cf1946378c0bc80b48083023c23f81de806b191408f857100c22c4c23c86cd082a010402f81ef006a208ca3c88d90b9e224c24f81f109ea0dc20f8cccd05b21d9446b405f823e2eec03086450ae21a14343805f17e6505c5d740418d0a07c45f680411796082c9b491dc841715cc5f041f18d9a07bc76d97611991047e5a78b6d00c22c4c08f86352dea2a9c0f888ba823f0c545898061135e26cc1a38bf507861b3432281752886082c08f8edb132a402a08fc4150d9a11e431a811f0946223c0f8c89f2ca60bec3b08c36823f05d44d789b3068e2fd41e184150d9a11e432286350eda02bc180849f111e223444f88b72ca644f408f82fb0b9e06dc0df8c370a9a172439f8be117da142470c80411dc607c47a64301811e07b41c9846301c202cc3f087dd0faa201c1bd812305ca22a4427830105b605ea1a3c4150d9a11e43be93291232245c90a8891113e4e34251961d05ca07b4047846301c2480218ac6cd162600d40f788231db62a9c56188d911b605d405788a7109e594c9ec811f062a4e246474315878606fc2e48d3a8593084c4188974853f17bca4c4061962619140308b410d9a0c546a389cd0efa246490a96a50c96079c0f481ed081a2d043be891121f622dc48b884b123222445ec86dd15122a34165833f1962099c60f829f015e06a40da97a109ea58c416483cf18b25b6ca7d8a1e85930b64770839b04c605dc00a87c10fee20fc1a38fc501ce0b221a3d66712920c0219fc3bf2d010c5603086450b1e028607d80010ae1018699980611626028467b86cb062a1df41be89172822228c387941e862b33dc2a388c48143182436c87b901420e845e28443193901862958b130c6a1db423c84150d9a2b4c4e0919300c2234446c84610c1622dc45396f52ca60b940478121062a2afc1a388b1101a02042a9970f02f50c56589919311b2229cb29812115a6234445b96f5011e105429582e51102245c4e0847900c2182c27a84610b9e038401b86cd0c6a1db41b383150f020dc457083472422203419f43718f724b2a18ad19311b2229c56988d1116e5bd417289c108f20184305846101c200dca9987e10faa26cc050831515c10d9e589919311b2229cb29812115a6234445b96f5011e) (ReplayFast.packedGroup 6 0x3c6458803b01364e742a5807f1d7a077c231808101973b043128ecc8137018c709803b224e374c0248e7d1c62026c3fb8c0f07d20be41c48e8e8137221401d8e3100fe3af40248e7d0c7218dc230809b1d720fa421b8e8f0a96527204dc0630076449c76095af096e06da031c03b224e374c01c80491cfa01fc75e80e703be0a6495f917b1c623a3c2a58611047e118403188b31162209c06591a303ea1d9475c804d1c9a3b2473281dd2b7101fe23680491cfa052c718807f01e205ac04d40f18076449c02991d101e606da04dc3e91d1d01fe117808300fe052c718846d009239f401d863b0c7247440a3814d224e384c01380fd0a96374c04d80391d1e10bc6698ec91cca119402680f11c9236cc04987bc829711b40248e7d0076077c31d863902d235dc14c80f7045e384c9ce9313224e152c01380fd1ba600e404d8e8f085e334c7648e6508ca01340788db301b2024c8b340f18c760a9c5208eb88137374c31b86350eca3b241288b851c9a026c73240eda24e374a04ad17b1c25012602486ff1d9901de129807680c7077c040803f1d81012603180490a9638c475e861108c20394718803b1d8200fc09a404980c638c475e861101ca00ec0ef863b0c72052c6e9803901e236cc024809501fa044c709809301d902560788db3009200ec0a58dd30072018c7188ebd0c22118407280951d1e077ca2081df1b0258d43ea8ec9047608d472688f51cc903c60318e31012a3a3c15981e881db1ef4bc4409b85fa435a031c0f502d20254747809b00a60954031409b88de018a04ad0f90077077c01d8e6503da05ac04d8eb503e608bc11b82331d9239f404a80c301ea03b40788ebd1c6236cc6cb86111c7107ce1058dd30072026c75a81ed02d600ec732804d065a077c31d86390c6e085c4198829106221cc0f9824f043639f403b8ebd08c250e43e98d9701a6036c8668db32bc23ae203bc46d01f201da10dc1ed03e6093c196863b0c6e00ec73282171052082c6e9803901363ad41a48eb1009a077cb238ebd08da35dc1f38e3083e70cb431d86370076399410b882b1042026c75a81ed02d618d472681f304f2086c23084651d7a3b2406182571cfa0c6413e8d9684370cb431d86370076399410b863503da082c419888b1062374c01c809b1d6a05ac02681df0fa6034c21786931d91082e0f6803b1cca0cb431d86370c6a043c898943305f2393411893f2813707b401d8e650416374c087809b046250cc726420b88ba00ec732832d0c7618dc02e887f1062086a0f6c03b1cca0cb431d86371d1e08d410b882b108a07b46e9820b1d6a086622e805c84173a3c01d8e65046a0cb431d8637042e20ac41081ed1ba607d472692190eca3b2423786592c6e00c421241f58c7618d417e81f483db3a3c01d8e65046a1d947648d8101363ad40f6913083e3095404a41ed88de394412382510cb256fa04dc32d0c7618dc01d8e65042e20a402681df007a11743e28ec1034e06c4718806981ba365a01dc34d1d1e00ec031c7651d91017631c86350a8e106a01dc3591d620d3474781f100c605140a180c31d7a01742af85371d7200ec06d80e11b66026c6cb405d80c6050c0618ebd08c2152c02e824b06b23ac41a68e8f06be0d5c6c0863b0c7218dc31a872f0c7a44c44fb8dd31c9a0bf40fa881f110610dc75c83e5198603d4718406386b23ac41a68e8f06be0d5c6c080630c7a25ac4fb91311c9a374c17e83e51c623b349248e810c4a3b02031c35f06ae360438e811700c600ec75c846b1409018e1af8d8100c63af407289091c61018e12584711aee38c406b82b11b6500ee22b804f00ba0d3474781df1b0218ec31a80631d6a23d47288e4d226200ec6e987d105fa43b2031c457009e077c31c86370c6a00f4035887310ca10dc2ba841a80bb092c1a68e8f06be0d641ab8d8100c601a40f6823b047e1c7408b8e4d1cfa077410c805d04162484857820702ce194c06182b124be143c465863f067a49ba10cc71d1b0218e431b854b0aba15940a18ec51d72030c21b8ebd1106131c30588970a0d082e43882bf2d9d07c61f18e7c83db360411a8243047639947648e4d06ae0d7c25c41e987ca3ac20efc1df02c638c20efc15f1ba6069c76041db811e05fe0d18d9682bb024c091c18f1c250486b8686db085902ce37785db09a501d63a9982080830dec0e283ec806b0f4c1ed401b8c8a00d45b686db0082171c00d91b11b86277428e86db090213b491c919b134a0ac4166846f0e4259f200dc03500822db4059801b13ba171c03a92a303463dea03ac5c70a3a048200dc645008200d45b68075016610246e1801b0f7214742e39151024306a4319401b8b8e14744ee801b18a6309c5d28a3f2176131c85a401b972e006c57e40b3806a01042e38b6d0c8a277451d4075806a19140208b6d00024d6ca4f40418b1e191401a80b30a1a120436d80410ee2172c25786bf20ca370c17184ed0dea0adc15a8705141e11bc18d869f2e96287a020c645006a02cc08f8b6d092a04842e782e31b860e540608b13130a26245cb8b3d15fa01d412e8041107904862958645092a2c4c4c28989172e2cf4365877d12322444354883b21f61ad477083cf02422bf403a804124b104860609355065602d208fc6db086502d61658267183d02ce5af80b316da163c4cd88dc8167))))) (q (q (q (ReplayFast.packedGroup 6 0x41c2ab8f7f2faa295c1298094820f05c452b406782963c9c01b84df210a1384849855b00963b4c08381371002019c82c89b70086053c06f907915aa24343789094829f0f8c02140678a32019c84a80430482443a0a6c1ab211d052e0a586dd01d1052e07482671da61aaa0a0c4a909661af2065d0591da608d411f8243204640f406590948277013c02c9565210900268458f2702e203d443e8009212a2aac21790852102126ca1680f19efe026e0d3908e801322143f6882f21163c9c070806704a60024807823d01363dfcaba8f9f021e4ecc0c790791f6e023c078908108ce4214ac58f5116ae3b8cb04854b0be227c44ea83ff204503c63f195aa80133c9c845817100ce094c0788ff3001103c684280f108963dfa078d08b1e4e038401b815f2122408c84780f1024706547db40f18fda562c1588f5081db3edc05bc195211d002643e87e301c23dfc228846721025f540af849b119210741d480b70c8a002413c95631fde08dc811409b81c2019c228823d02be2adc1a98f51009a30ca040c2930ca63282034c45708ba42141fd908080bb27dc204824d1da603d40348f7f2faa017482c81711556421404086551f3e155c04ac4c3072102061a7867680d303d40b6810f02224c9c0618f9f1f6e421484582b10aae1fbc7a8405d86da009c0178409049a125cbea94bd0522017437e908a80c7188c847405d9e4e07741048645297a09e4a14404982be00e4230922280771efc9ff40198482038c00c40118022025401d8df500d2374c07f806300923ad430483210ffa201402e8d971d8258ac04084571d71017601d8df500d2374c07f805d00c6012c31d86390f82023c0468e131b66144c4ed4011807637d40348dd301fe025419087fd00923ad4031863701da13140088eb9013658ac6cb40ed8c7218ec01d8df500d2374c07f805d00961f040248eb500c611b478c8d97011a3b046d984ad2c45026e01d8df500d2374c07f805d00c6012c26284df1b66035404680f080d3018c0248eb5007637d404a8ec12c4e3ae422b8069034e21cc718880521d2026a065d403005e23d204ac54b00c6012475a803b1bea15542ab8ec5162a3ae202ec039006e01746e9406380c638c475e80cb1ba600ec6fa8095020e048a04acebd00c638c40658dd301da36cc04a813b031e076c7094095807637d42aa80951d8904ee01d8df5009618ec31c83210ffa05043e040ed9d7a018c71880cb1ba603b409d8141806e05fa09dc0db00923ad401d8df50096077c31d86390f8203c43fe84c5099204dc75c854b25ad03b6065815d1ba5032e0248eb5007637d4025803901fe032c76280ed0a96155c04a8eb91b664b5c06d84c501e202340498d970322384a078c63b0c724a0a076c0cb1d8a00ec6fa80ff00721184025863b0c7218dc47781410ffa3ae43e08ec10356365c046808f1b6639ac70940cb807637d407f84610aaa182c67480cb2665018e75e8461007637d4072861100c6374c0768ec50aaa03c2076c0491d6a00ec6fa80ed1b2e03c42ab8eb92b5e12dc76040f1807637d44778ec101022012076c03b1bea03fc01c804b03be18ec31c81c9101e1fec3de88ef011a02546d9408180923ad401d8df503be21cc43c806901023ae42e395ae812b012475a803b1bea152c2ab95651d71018e0318ebc80ff0cb409d40638c22039423080491d6a00ec6fa81df0392203c44180691d7256bc24a9445098a4b5c2a595a322be018c70940698c7218dc2ab8436809318e431a804908ba086420c8dd3012a012476082191ba600ec6fa86370336384c08381a71c6201fc75c80ed0c1200fc19681b100d255ca03fd57d285e01fa076c0ed009208646e986390c6a117420c84951d8200ec6fa819b1c26041c01e804b0c7638d49718db31b2e024c3e087e881db012410c8dd30c7218d422e8419092a3b040d38e31007637d40cd8e13020e18dc26280111d7238d426e8db31d8a15549ea409b8336384a04acebd093601766cb81b11d8101260248e3110ca1fe401d8df500ba374c07f85472ccd01fe2ab91a880c7065c6cb405d807a21dc0248e3100ba384c0cd8ec080bb1fec01d8df5009618ec31c90e9020e26d42ab87bd1d8a3ae4049808f1b66575c6cb404990ee00f402e85470092374a02ec8650ff200ec6fa805d2816374a02ec877007a012601d8df5009618ec31c81a3031e365c709808f020e1ef201dc03b01da00ec02e82991c2604040248eb503be151ca11821880bb38c4031803b224e374c0248eb503be11742a3805d108a219445687f90b1a563c2a5809480c700ec8938dd300923ad431b845d0c1a151c02e8ec510ee219444187f92b1e599c70980fd22f6053c2a584eb1d71012603f8ebd013601243088e308093018c709803b224e374c0248e7d1b0205a49ce9313005e00b401380f11d92052c0f48e8f092e2094b1b87f7029903c601d939d0a9605a404d80491cfa01fc75e86390c6e18d412084630d26238c30588831d8a10dc9dd8eb8813700ec893807f1d7a012473e86370c6a026c0b4939d262603c444e882503d23b2412084630d2507a6013802d005e374c6c0814b1d1e125c11f81f52c6e3932078c03b01364c4c013802d005e4e740b480631c26449c6e98d810fee03c4764814b1d1e125cb1b814d850e39320a5c53919660bb4183875b2b79) (q (ReplayFast.packedGroup 6 0x14318407780263f7c00290930c1a36c2031ced301c6037406b903d1e4e3d440a0814a80bb03942308134809b004c7ef8005212618347698b57098a0014849804d2116013c7a884cf210a157c061404f96ae059c0098fdf01de4f9c4ed80d11e4e06f401580dd280236c484081310442058c117960f17524212026c013000a13d43188db08027026c7bf804d2116118400290930c16004c2a5805d0c52018c7db8101239e5f542e385c903563c9c026908b01c20404027880b011e01dc0bd404f800a424c026908b08c256bc84284c7009e057c01c816910de1fd43ea95b12f0a032c21082f92a1501de00281c30026152c026908b08c2424c30595af00ee4214aca849d098e03841c9808d012641e41e984c08127004cac18005009a0f841a4946714ad02360b48b5d06161df401396af1222051c5af90d121920f4c8b78b5a80ef424c8459085098e023c080815f08c2182c7a885e70ace1fdc4069785258e05ea031c005009a01740ca862880bb0134002801301da3dfc2a5908b08c2424c30581010206473a026c0630229004e03b806300ee2d5c7bf815f00724e7419694a3022e37647db800521263b4c845862908c2004c02c8f510126036c26680c90fd61f540d5805d1e4e0d141a6809d2045004e002804d20f201dc9ce960126be18a48458ed302d204fc2e481ab1e4e004c49e898912ce252c2d989808027038403b939d2946009c18584c508c218245ab8f7f02be00e4009804307c64164908834d0466408a009d4a3273a2d5c7bf8ed302d204fc1968dd91f6e001484982b1055a408c009822f07220172009c46102be3b4c08e94390592420444180130d6e5914842404da94601dc013830b098a4e7484584610c122d5c7bf815f00724edc1ac82b300ba408c021804d01ce484203bc00521260454845860b1b6101a6bea815b08da12b429295af09e5017682c8235047e090c11d80cb204640f484a900f00ba4202002c00500d201dc79380e12116187408a406980d23c9c03bc14d000901a603b905902ca02347db800502d202dc842856100d256645ab802f01fa3dfc9fe908b018e00ec24d90810276032c3eb40c7806e41640b297d50276559406595af1ea21f4424a962c816f001405b908f0c324cca061cb57026e449a05bc07720b2059422b8037009e02dc8d187f7011a3edc00293ff01e102de0468fb7011e01dc82c800502d208fc1218107019640f484a805b0186422a03bc00502d23b4c05b8077204502de2b1827b0e2e0d3412489f1277632cc01695ba80ef01dc7a8808d1f6e024c002810f00b23b4c2b1827b02d202dc06387eb02ba0cb48938cb31efe42540af84651e49057603b8f51000a3b4c2b1809d029f0534793410f81b2036c81e908b0c3a4f5a05bc0051da6158c13d8169046e566c84a409d84f6254474a82790fd620b454f900f041a494432b81d1212a08dc109408d816e001203bc00500ee186484740779dc6001202dd0812faa3952002cfdf029e02340029277211e025402d907d276e3edc83c807729b219c203bc16b02c63d441f3903d04a601dc0619081212a00f4ab087eb06c2577c811405ba0b23f7c0c080059fbe0234002907d1f6e043c8428163131a13a49f38670800b043c842808d1fbe053c82c816100d205742749565241a4f9c5ab90812faa422c793809d00b600120aec10f210a01a47ef808d029e01645ab809c821f02345ab84571fbe013c046814f013a4edc84784571fbe053c0b1808d03922054443949d1b620d440be85bd21161bb49448606813b3dfc04e97d5021e032e82c823b0195043e7bf80391fbe058cae5409d9fbe00e482c83e9207a058c08791a30fee0272087d059046a408c15789e4811b3f7c0a7854b0ac242140b1804f08ae043c7bf8039011a41640ae817f07d240f484781910cf6163445683792a3d064682c8f7f0072013c7ef97d51b6218542f781b721164a4c7a884c927a6445c065c0cb201d05fe93b817f24e505760469059021e15848428fdf02ba060693b83e9207a05fe37e8a5682bb41647bf84571fbe152c1f4903d211e0574bea84b720b23f7c6d88615007e17bc845921927ce406c7a89269201d05768e78101033e3eda046c08d02ba3edc0cf908e82bb05740468fdf02c636c42f793e7131905f630a8db082bb3b4c2b1827b011a05ac0878f7f0ac2421422b804f1fbe053c93b80f3211e0e34258819f212a3edc080815d00860f9c1209079188657dcae897d482bb05ac079838d212a3dfc03b901b2faa0604807408d9e4e3b4c2b1815d24ee05f40b5810f1efe00e42b0908508ae3f7c0b1814f2e0a4afcb1d9079069a3d44811808d018e0f9c3f5903d06c2030c84a415d9fbe043c0e08f2702c606dc95f811302ba38e47a8415d8b465804a1e414f81ca037406b908b1e4e53647a8410f82ce043c2ae8ed3028e04de3979130820f059c0878ed3046a090c11d9023212a403c4fb88f080d3118403493fd2115025622e846508ae01a43069081212a421484984ad084625ec37e8c4a80d705642ab9081212a116401b804b026e40f404a897f10ee219444191a90cde1a34811814f00d5025602590952102155c0ac8137207a116401b810711061a443e280dd1fbe026c04a414f856203547a8413788b200dc06f82410fa21f14422888312fe041e34391a8812b) (ReplayFast.packedGroup 6 0x44fc9d58b5480ff0e9c03dc07b0bde186430b812b0b922ddc03f807b0bde186430b812b0b920ae42e7852d2426230445f91c512524df4b4a8b3a80ff01ec2f786190c2e04ac2e485c7169901ee2e485830b8e173c03bc077167e16bc5a04077a61a5a4a035c3cd000901a6a4086331b61019e1088bb480c709ec1a1921880bb03cc1c6405b8e9a21b2007c775001d013e05d899a809b1dd422940238d76008a025c3d506e500f61e280b0807702a404f403987aa184a01bc7b713f500be31280b880570a74778401b8ede51f2009c7470265004600d8b9080135df403d40058012004c0028f9f002249f42ab9085005e3d44aeb802a805f002406a814e805700247698f2701c2037c84589b72079004600480d3000a3e7c0178f7f02a64fdc84797d5032a06ac7db8f2701c203548458f510c4611b401e4009800a3e7c0178f7f01fe00440158f51006e422c93b908f001215cc0ca81ab1f6e3c9c19087fd10023c543f68e5d09ee5682004c0051f3e00bc7bf80ff02a6049c0028f9f009a155c842854b002200dc845860b212611840178f7f02a600e40258ed30fee468c004905906d208d411f8243201e408c81e909503ba19e404090c7055218fa004c0051f3e012c0178f7f0072054c01b908b08c21fdc8d187f10ff601342ab90850a96004484792770012010c1208233212a408c63a9118806f00ac0088609000a3e7c0178f7f0076018c842803700563d440088609000a3e7c0178f7f01fe016c02e8fdf2cce423c3f892e3009d01760088609006e016c031908508d200147cf802f1efe03fc0a9804b1da603dc29286db092a01742a5857725ae1124271908107ea2e1c82084170c7e014c43281710ff24164094823f04860be4923903d212a0a244dd405d806e0044304805c80c700dc0158f51002218240028f9f005e3dfc22b855713d2424c02ec04d00b713d40178f7f2faa151c2368f19211e12b42928ce101ee43fc80381b6806f00ac7a880051f3e00bc7bf84c5006e016c842855722e9016e01580110c1200147cf802f1efe137401dd09324fa18347ef908f01ee01a49fb4037802200bc7bf8005006e3e7a015c0110056424c305908b01de18347ef800524fa3e7c0178f7f01fe054c01c804b06421ff440087f30076468c02d97d5024d016e236806a807700147cf802f1efe03fc0a9857f024d00ae008802f1efe00147cf802b006f15dc2bf93f68057004401b908500ba422c93b908f032a03ac7db802b098a06ac7938063007600440178f7f000a3e7c03580ff02a600e4025808f0fae019c1fa8150805703ac0028f9f005e3dfc18593e70056022c793805b00c6019c035c22f019605c402940678072590cae3406381d60044304965680bb00147cf8609005e3b4c27093e710b23c9c23684712faa01aa01bc0110c1200bc7bf80051f3e13a401b805d24ee03bc2348525211e12b4bea93f680bb004427486091da603acaeb8e6b061655bc7938fb7014a0174234885880bb3b4c845908f007618fc25a95ae807700147cf802f1efe054c84097d5093600ea01bc4e90c1200147cf802f1efe03fc0a9854b0ae6559484081270fee1f8c43e8037211649dcaeb830b1e4e022cad5403781de11a4aec852507ea12541d44011800a3e7c0178f7f01fe00e47688011006e01342a1805d210a115c03187f50ffe590c601940f05ae318ca368377047a48a2031c02f1efe00147cf81531026226c03181c91fbd018e01b804d211e018c84586232665018e8478123006e423c0028f9f00c61864713406380ba421422b9093098e141a02ec02f1efe00dc026908f2faa00147cf95af092a12b425b908b1e4e118402e80671f6e018c3f0889b2bd214047a884c52bfd018e0028f9f005e3dfc01c87ff2c86018c745406781fe56a48f3832080bb00bc02697d5211e56bc256908b1fbe171c02e404d800a3e7c01793f71efd00de0028f9f005e3dfc07f81530096152c93e8557210a15d409387f7009a5624ab18037211501360028f9f005e3dfc2ba804d1fbe4fec031c22f065a0ddc98c9058809b15d4026404fa3163c9a026c0051f3e00bc1a58f7e801306ac004403d895a019c292402f813600ba01bcb15210100be02780051f3e3f7c01e8fb7005e18240269573065a0ae4847402f9fbe00f47db908f000a3e7c0aa804b03623c9c01b80dd011e36c493b8095005e43a49f687fd1002163c78a91a3117a54d424a8279058a173481e90ff0dfa32e484a91d70b0d00be7ef804f007a3edc84781b11e4e36c493b8095000a3e7c0aa804b0a96155c84284dd08d21124017806301f2140c37e852520b2425424a8243131d018e02183e920b250cc65d829d2841013e7ef90930c1a00147cf8fdf24fa013c2da804d00fd013e002927d1fbe00147cf8155144a43a47db803d8336423a009c04d1fbd00160098fdf000a424c306803c809b0394031908a807b00f40098005212636c43188513012500f6002909300263f7c3068db1007a00140098630807b18242a5804d00263f7c00280630b6a058c3af814325461484289813125d208bc840803d08ba01dcbea804f00b2572a03bca4f0cf501360098fdf011a018c026809d0a9601dc30480050b6a1d7c951852125d24204bea845d115d027603b84c50026001484980938b6a18b42de84a50eb2523a046c01300ee))) (q (ReplayFast.packedGroup 6 0x2d8c3dc85c90f1e1c2c36c83a1009a30f438e805300e6152c0eb861d0c121dc45be84151fda0e9406181af03323e8c7958d7b1f75014e2e480db0a3a075c00b8b630f721c2c02981a50749014e3dc862c809b28cc6738ceb182628d437b8c94802f1ee42dd801701ee18b200bc5e90b761c2c3dc86d9009a03840768001014a036c304808103ae148c30e80ef1fee005c9488f2f1ec202e471c40178f7216ec30e86d90e1603bc7fb85210bd21e3c30480170372499c271805300b2429477a81631aca572c1178379277e41c2077c7b9033a55ec00b40818bd2029429487b901b602042dd870b0db21ee40c981a901de005a07bc7b9045a064c48740f19e3e418a077d6ed1ff503b600087b90b761e3c57285bb0f721e3c4838b010f7216ec3c780a5011a4a9401a8b0481cf303401a8c2081c3039c07080010f7216ec3c7890701b615c457e8b3d2ec22c4a073c0db172103860528b4e81bb1ee45d140db8f722ef2054c9dd0f6e2db204dd4910bd202a404d40d9858e2e2a06bc2e71f964324115828f03150356b808b6a81a72e042d68b968197173c1e7843081930f1400240c7906a0212055ca99006502a639982f102320aaa042c0850bd216f4a4880a9019502160558627010a499c31090e50bd25a5c06486ff0a6a524408982ab0f6e5e2c1f0821c815717a405580c70b8a17a414c86252249031e05585e90152031a055c0ab14f25e2c1f040ab81a651a42de80d9292217a4b4b91990156063c06a86c501ae14d415e96cb059a3d6c91d90012f16064c98f9549209d03662f480d30a6a312407595ff0b6d035e3db87ac81ab4c641c4824f0326116a069c5e90b89032e2f4969721ca14d48c385692c1e18a2064c5e90a6a461c2b4960f0b89031e2de912481530a642da40a383ce4bcca0f409b8ebe200a044c2d923e1021e16e83d106ea1d1c2a7913b10a621a4481833b07da0facb2e80e30482119479d400f8eae5a5c007408386ea2c7203ec3bb031e0ba463e4069809e2dfa029d47123ae1c0a022c17510b500ae21186bf2255002e174970d05d24becb5994ab00061ddc1d68081001601a42d186030d7e401a005c0031dee02046d84003800a53fc02980030c361eec4838600800701f437986f90dfe014c0158a8116ae01dc7a18083010e000c071804504822e7c06584650c1a155479d896318b9000e0018f371f8e3e2c7a08fd308ca155406c896325321f5400595ea810f014c37f86f900fa00aca7f8f4301063f043068db10a26026c252408381061d9481d408387d23f7203bd2670e6900ae04185230a4202ec28e851300fa1bcc37c86ff29fe014c174827b25f6608c2528077065219740f1819703ae00aa03bc07d01063b7428e86210a461484a7f85133046014c252831700ee5b942cb8d2080ef3dec5b18cbf00ee2daa041c053135901f637986f929fe0ba413d86270f761e4c0d38089064901ce30085130c0d014e174970d04f601f404180532956028c39d873109e204c40398db128ae145c04340a380a6020c1748271076a01f40518a8102221c42051d4d1071d014e04186dd05d209c41da807d0eee1bfc4d0968125de2ee4100806d01e6065c029872f284e0c92041c2e904e20ed4891807d04f61ddc04185230a2e147c05186f313421eec3c985a70c06100463785690a6e0d548e840a384e2020c07b85230a2e147ca5582e9076a36c40c380878c0617348f5408380fa0ba40418073010e028c19181e32dd6095c93140a3810601cc04382e904e20ed403e91d1014652ac17483b504f6056c75482bb018e061c0644073a9560ba413883b500fa09ec3bb872f0e6202a406481f700e50326278813100a6515c6d885cd0a222a5a054c7770e5e0ba41da912303c20794039c18300e5021e3bb82710d120ba41da807d23a218fc0518ffd019203540f140838eee09c437986ff05d20ed4891807d121a020c09880c90575020e37980a913421be413d87bb0f26129c043851100a60324041849903ee0c3a043c5a70a4a31bc1fe8087033600c4b208328810b00fc8cc402b9e86093c015408382220bb4127832480fb09c417483b501a6020c3bb960103c6035409780d700fa0214192817102d6028c15d868911aa0b2c2b4957b11fa0702051d63b01460a9c2b440d7a2da4c8c4ed86fd05750356b0082e9076a448c13d8777055e07748808c4b0eb6081c35c871081a701f404282e904f61ddc37f86f301a605bc05d832901aa09c41da80a901a20aec0ee910100e64cda06ac2e901a605bc194807d010a02ec37986f90dfe4da488082710eee136c15d40d3825e2a02065cf8d1f2a3e42064c249048a0c8a063c2531c6d02ee1c1838500a502e60af81591f0e2d5c7d640b7a63e1aca058c6370dd61d241cb88b4814b1b942dc84850e1631fc3dc819d25bd027e13986c1057900ee01d82de813b231c839409b830e09da04ac7730c7d007e00f8fe11fc9024e2278b96811b17243dc878f1605022e5a185df168900565c1801517210206319807b0c61009e013802d0ebe146a03fc7b717d101ee15c8adf00fe01ec2e48b9680ff022c03d86170c32020403f85bd0b8e173c0468b410f0a244445b84ba811b4c34c018cd08117186430b85ef0255020653c812a80ff16f403d86190c2e04ac53c8b8280f716f430c86170b9e01ec03f812b0bde) (q (ReplayFast.packedGroup 6 0x46e0009256823300044c04117800225f208ac0010f75044e0008b76822300045ae410f80022c9a083c0011701040e0008b6a81ff000459d40fd80022e4a07dc001079903ce0008b1081d700042e640d580022d32061c00115f502fe0008b8e80db000439e406581be4802031c06504ea0a8c1db848f09220bdc019405d82da068c8e38bb8809b00041e280bf03f61b74173804d0eee09ac97f8003076a19043dd806d2296002c6158062809b00041e280bf04061b7417387bb0186017490c8b571ad20b2c9d8926d01aa11c402640d58e4224341ad405d800202fc3dd83c5070a0c749d8805d24d9030e00080bf0f760f1436e875d01860e1406a84d50d2e19f438040d58002030c3dd86dd0e0e49e405d80f30639030e173921916ae5d1205fc3c50c860f7c0c587590f625e543b9827b150a0d7488f831701860a4405f829b2ade277a061c6dd04f6030c0e081b70b3e1e22061c20328ae471c0e780eb2c623d9c47684ed023617fc2cf81be816f0b643b48925124647c43e48bce814b1d64b3a407f814601fc53c80b716c22d0406a80a5018503562e785ed24d62d8a061cb2f14f22d843db87a90eb202e62a78b1a816f02e405280b6817301fc53c85cf0bda15d45a1930d16dd02de53c87b70f521d642ba8e20814b1edc8cf40a3800229e406a40738f6e17cc8cf406b853e45b422385ef044d019e000806a803b00045c08b7b1705006e28987b724d900565cb800180e6030c05b8001002a007400d93331799006e00a8db101460e4c00d80a5003a00043b883d31c3622fc03980b92e862d0403393070a4e1cba05cc01d00e6000405c8b9a80370074000801b15e503e61bd972a803b01cc00e8b6d00e6030e05b80c30172293461440c380e6005427c8b64803b01cc00e80b9160d007603997431682006c03980fb01862d8c597825d07a600743cf871327c103b61e98b2a81cf15d45b140b78af2030a02cc101247a049a029c6011ff100d62d283408037006c05c89070a5e2c043d9935f00a5006e00a8db101da0f2400d80b71625006e07380ed0792006c4838001002a36c402c85db22fe248c86f80b915ca2c0401a88e5160605d43cb401b802a36c45af801b160903b62e18f53120e000402c80e7002a14bc076860501f22bf459e8b912cf62c4a07cc907000200546d8805901ce02e45728b01160a00d44b88b03124644d4a2640ed802a170c2978f53120e00046d880e7196a03b400d8ae516022c1401a8b0281db2d7c57e8b910ae22c4c28a8b4e80b303f407c805901d903f61e785c3119d03e61e1852f01f1016602c80e7002a181441a954881f30f3c48380b9156a551a02cc0f90d4a1b641e789070b86055caa4802900b103e61e180f9079e55243d987ae81f35c841e180b90792551a07bc6c50922123c5ff82cf24fe14f431e40e78b8603dc24586d9190a039c10240f78f660a5a077c19d0409039e48380e701db02e4aa340e7817205d406185c321ca14bc483800115ca2c4c07385d91611039e9c1892321be239458040e18f761d5c3d8400f8bee003a053c33313ea061c2d080a681bb18dc3758e0481b71a1434383b0818700546d840b9802a36c405bc0b7002a4ccc27c89ac816f006c052c015011b4ccc5b64059936209bc5ff401b802a006c9638059043d006e000801b00eb30e4577401b803601d41be808d014701640398b2e811b0f4c90b4073802a4cca02cc015120e016200dc2f900e62e5400d808d167901ce17c800100e61cdc39c875b014315e45bc401b80e6000457e898900ea02840f3801b2289028612e82d9038a5214ba8884d108e213c36a883b21f6242c13f839f08e616244c7401b86fa1d0c31b800115fa097416c86df0ef21a1434d87670036240c86f8849073e0bfc0ba81e72dc22db42958575170626f45bc8b352dca081203ac00106fa0be41f3807515fa01cc0468b3d05b2469cb388b2910ba5efc42588a3172a0bfc3a180a2811b5ccc040ca7516d901ce0008afd05f22e443e78b3d120e004403940758c1a1d041f381c706fa00549999383124a212c451941f0b121a141208075228a079c17f830505b6257c621407587ce4e0c492892321be212c1be8015266600045778b6718d659c422682d3165d01ce00a933316c5016699980fa80a72b2c5834015802a17243dc8ba326be02da026c31b178e1a7a00bcb2d14262c6200ac8510f7200542e486330b92036c3dc81a91476070c1e18017009a02349638b2a809b06a42e4801501b61ee436c931b1ff5005e00b80dd01b6004200ac7b901ba00541e185c92c0202da00ac00101ba147400b858f01b61de4026801501410136289851d002e036c029804d195e32644e58ca4809b036c00b84f5009a147428980530e824a6c06e85c903ae1c5c3b687b90c6a01645a0808d176214ac1be9459295231ac34283b118a9016602c929f193d01662f086ef00ea4eac6038bb5124e0df4968889518d61a1426892dd1671014e06e85130a3a036c0298af700b22d0401a8cfe80b35cb4073817280a7036c0eb85c901ba1ee4029972d253e0232029c3d31682014cb3d80351839014e4ce89990dee2e6a026c5c91879005e00b83c310a1005e3dc8ba30002013400b80db16fa1b645c18053176e30243a091ab28b1014e00b87b917462e0c5b1972d1615013628e80db002e) (ReplayFast.packedGroup 6 0x4945a2404f809e0574196843f2c021bac1df96690da601ba0aed78b0039013e00e978b009d056e34a88fe809f013c00e41538da25fec5a2404f87b24e4c5859601077e01bc3c0891711464e240c9832d087e4df42e791092a96054c5be86d70c561bfc03b925c803b36c4027801d02b616045b1415b8efe244486885d5237a5a6461c82d282ab2dfc6fd8b1e809f00748c28db1003a1dfc48890d1009e438c9a2944f02aa0f549c080511609055648890d112e22c62027c187003b44fc6d8879502b6055400e804f23021dfc48890fb2d2a2ccc4828b2c803b1e54aa4879f0039056e6d887950eea056caa483d3106a25c4596848b0d8e0454033415ba2de4e040ad877f122243ec0ae8b2d1a922c6441a8161ae5a2c120aec5350bea438ca4c8175167212ac9558b25106a2c3a0adcb691a2a2d420aac15507ae2dfc0acd1710efd05562ea915d196e248c9da41538e821d9c34293b1000a019c0a990710b9e06b40d093890b69054e2e7838907b20bbc138937d147218b20a8c2c116e9053e3bf8911116e2d445aa96d1265211d443d8b3e82830cb446182d2827f0cb43a0916f228e10fc16986a10d5a017a09dc70905860fcc8be877e80eb2bbc03a857515e101d60378afd14f201d46d840fb916e490a037c0fb02762bac368813f00de2bcc8b2847915da1df40a7815112222be4868874922de54fc1368ae900be2bba037c13b15d61b4407d879500de36c42de978b018e52445748ae502ea0f4c49d413f82762bac07d8af72496244487d814115da459409f8af31b6216f4bc580c729222ba4572817507a64aaa0a0c0fb0f2a0504579806f0a6a47e46d8414182822bdc07d822502a601ac57c4153a496246409d8aeb0da21d2437595a501ba55341e7825915d24d0caa58ae4827703ec09d8aed28de2bcc0a985cf044a480c9458af90856055457b924b1232238463c415581f604ec576946f15e6054c112920315f21bac3a486e12a7e10cc574415381f604ec576946f15e605040a88af90e924bb457741519abe03ea0a7c6eb1abe2be20a0c0fb19362bdc925966912221bac8688af92d324604573413b81f604fc6d8948b027504fe3ca806f02772414579413787a60422037cafd00de2b9c136813715ca2bbc6a48ae905ae1d343bf8919122e244448e8ced1122212c86887cd0a4e04ecb4c93d121e64c142a2860f0d421ab424f8aea826f2bf40378ae7279a352457440fb95e215d4577406f8c1204d42bc8af1106a461407d406580ca2bc42bc806e80cb344c03240f9a1c605d4497406582822b9c09b806f126624d4574926105ba04fc29a8c4715d61b443c28919122e244448e8891109643ec3e6976d0d0205d41318a6921c62b945778aed06de4f6407c89a9082243d403283ea828317dc09fcae7026e2ba457897bd15dd04de0c3814726964e241ee85f9003d01be6d8918f0bda1edc03796af2e4205d468f8ae7241e04dc5a1854f165504deb908ae70da2061448f976c815b1b8c13582f5297607f40568e88824317bc48a8a98823b04745b6400b80fa002a086d5a7003d01ae289806a80b30dd42a7805881231e0448c8917122220ec42590fb012259c2084c9e112464f048e190dc80df1edc03740b9828e4d2a00fc0171b62007c2c08102803f02e45ee8141003e011c1ba80170a9636c49998b2f00b31d1c1e882dd227648c486c885310d22e2419c83ed07d6042419081c704662102023cb19163e11ec354852b1635007e09f8017003e1e8c05c8047263e2f740a080592666005c090813680b336c41c983bf0efe246448b8911123620ec42588b70f964ccc58d895f16a22d8c5838aef0b12162c23d85950b320b5c35193d903d61b4c08680590fae025c141413796360144583408382262c7459883d1246244ec578886912062e74961401f828204fc00b8db10ee61ec40008137029e044c58e808316620f4482f9231273e2bc45ce801e829f005c0a6c5791b61050609f80171b62173c3d88001026e05042eb81111632153c596414182262c740418b3107a244ec306868a827f1eac3ab80b9935a005e3b987b7028217c49af87af0f56173c2f6813f174e05342138e21002e04c49308a3f01722cba0a6c7b726be1ebc15c909e8297051c3db9168828f0f7409fc13702821edc30487590eae1c9cb86938722f6051c09f819d143a064c0cc931f13223d2c7ea8e391e4104feaff9293078d04de6d881370eb21d5c98a413787ba1d643ab8727029a052c3d7813f0eaa1c9c3b982712e1a4e1c9b981931fe226849328136829b45ec9c3400b8776002a0a5c14b0f4e1c9c9b9414b8f461d640a583bb261d052e393970c828f1d6439383f1071104fe3ab813f07ba1c9c9b88af082831edc7f1413f827e1d643ab872707ba5c349c383bb0332061c1c4831122f605043d785cf028e1b4c7ba8b6f07663ddc9fb8f9c828f1d5c08941418f6e36c209fc75702261d643ab872707ba5c349c383bb07120c449b9917b0efe2c7448b884b161204ec2c093f71f35026e04d8084812309743698091246504ee16b97b480a72dc40294137826e0e747d54137873a4c5a09ac1150009019611c806481c30eec13b400180020382069c00101a5024e00080928267000492d405180020142098c0010ce504be0008582825300041c341238002438208ec00126b5)))) (q (q (ReplayFast.packedGroup 6 0x254c06f877f000a245c0c981a510963ef47c38101011e56a40af87e10fba3c543fa88072f0a4ffc0bd8585290a08e43e840bb8352001205bc005002e06940328785123222443048f87016e173c31484f50a265874006854722ca01fc5b640b788f21e1448888b71f0e041448c889125fa487405d40178386019430482c3000a069405b80170f0a11e47c389191222247444888b70f9a04141f992fd0eca430c37e86290b9e49ac05dd30d239d02de002851d01ea072c0d484bf287607c43614017800a0b0c0e1877f123a1f341f983ef06fa0f3c5818017077603b45a7409b835a04aa037c5e12755018e3db83bf000900662c780650f6e04743a0806f010a479400686ef0b7a074c0c381390776018c98f83cf228e2494491892b1096215445187c90f9a0fb41f5809b0226043c079857505ae4ddcb3792f90af6006204dc78100e901be8f2978b0b1e0194037811301361b4c36880752ff62d0a037c00d22aa249c470806f001a163c03286c90dae026c05f8a67058203f204dc00d0f6e1df448890d1197e1d0437793ab01964b6a037c1890e6901b603287b70175019603680bd00de026c00680b716c22d8c0608b6d2cea029403f814716360b0c165806528ca2cba060c6d10dde178cb3440b781360034036806f017a1e1448890d10aea2dbc05b80c116f21bbc9d591470b9e0f3c218953f16610306b3a80a5028e388205bc73f0e8259d45bc409b80da4a94043406d817a02dc04d806c816f29e405b409b8bd202142de815717d6026c314815b24ca517205ec049002a041c05580c701e6040cbc5972d01fd01b603685bd013501be03780d5020e522c055c1130aea040a037c06f015602ee04380b7800e2e0a055d6af010f039c5b7406f80de1b6c28e85b9090a30ec077800480df01bc3048b4f2cea02940a38b1716561794043406fa54a01bc00680ab122243448aa8007168502ae03780050e821e0457583bf078a03b45958aa3160501be00686ef0e82147436d8c3b27ce522c32792d71eba173c3cc89230f921e04060806e814704cc06380d2809f18dc07e4049814600ee9998102803b2c0c8b28b0a801b00349998b50801b2d4400e8b5f14f20032013c2c3015e0a2c03a86d32e221e0200ecb510222001c006c57516a500263a28dfb07aa59741ba969912f257541c08465048215540718214800f0074003808500120034013890516a1009e00e8007010a0024006877f120a244458c88b721a2285c1ea91e90e9a451c5968b050d5a2c34b68400d97322c7c5aa874d0dde016c6a492db15e6054c5994009803a001c042800d001244fc0aa4009801a001c0048027163644fc6fd40278e9218dc3ca876b0a561dfc48b891123e2434416a916f1bf60f3caa48271076e05d4994811f162d0036035801c8013001c5928b6923d22c3c6a48b39023e29cc5a540078012007434c8049001a1dfc48890fb21a2245c45189191076131400385ef0dae144c3a080ab009e0f4ca9f8a1b19be1abc35082d5161e09ec8e4806f2eca1a1434e869b0ece11541b6862b004e5d9c193850503fe0334277803a81571a6408f81408013003400480ab120a2d6a055c00d120a5efc00340978cc602aa027cb390d322cb2024c01d001a1dac31b874900f2013c597852b0efe246448b891111c247c486882d522de0f3c05b8b2b165e14ac3a486370ed61dfc48b91f12652042c48c86d101ba025c0ec88a3113e22444a3894b264205ec239840b101258749c280490a9102de2f7875f0a165bf494580cd019e10ac21e8675041e0d8c1b5816b01760e440a2824f2efa0b7a027c15905de1bac31b801d0bde00343b583cf009e1e1423c86d1122223ac12c932d075e0edc038c1930a2618aa027c2ef26e201bc3c08911116e5dcc2628007001a1b5c08f87352d062d02004c00d120a19942c780b7271205d40a74007803a0024003807901b5001e00483d32b4a001a004c071009e2cb2003c01d000e1a64038812116d1001e9258919242a1b2c006832d003a2d445ad804f165a0c7c0bc81770456505c34288c50c9a464c20781e7167e001c2e38e710246002405e8487097d048e0b08b2c82431dfc48890d107a645bc00e869902425cb45874121801a1dfc48890d107a645bc00e869921f65a542e7831f02ea245c44f8919242a182417c812100de5a245a597e92ca648d4ae982c722d504863af93cf15725ae409085b081b72d6434c8b8c816f24145968b5b00f31d242d5404f801a01e4925891121a20b043a094af009e33940914079920a2d62038c01d00f22cdc038877e80f3007434c924b0d962464488921511c2434403c8b390a26036c32588df090247da03cc01d249601c648890d1009e0f3c17785ef0ebe144c036807100f20edc9968f4e809f00342c7813e801b050c0278b3315b60f5c00e814916aa1a645bf87490dd645bcad2800d016e2df457991c9161505260a1804f16661bbc3a0953e8287013c0ae85cf0ebe00743ba80c70a6a06342de8beb23f22b64a4886bb00da05940a1816902ce052432f81f903fa0e4403790af0da61d041e79173265e4b6a0a4d12b029105a6362802d0062346c32b83a282cf14d43ba8ad90cae5df20b2c75f0ad505760ae8535003a16f48fc949102ea216c3c18b2c82bb2ccc1eb81091616290c9c18b7d12461f247fa878515e6) (q (ReplayFast.packedGroup 6 0x12f4bdf94172d122dcc3429193011500beb0b800b0b8e1894045803f0eba2884bc7956b12262dca013c00b0f02244487d802704f22e5401583d3001a23940ba800716ea2f548f18b7e804f09e4332802b001a002c85c825d0a2600bc024800516da009c5a7930d0086173c0d6803b0135009e2408be90b8e12fc78580268093002c85c80a88057002c03a923104ba1e0448c89110da6270c0158b95206e00be054806480571edc03290ad26be2c92012ca1d077604d2009c6d32cd600ac85640018002004c5ba857516d1004e009800b14f2001c5ca4013a6662da2000c00b00ea1e0448890fb05f200040338013002a02a4885838a802b0054005401380161e0448890fb266604544d68b2f2ce20f3cad38bdd001a1d445b14001800226b400580750f021d0caa5891121a21b4c00c806d0016004c006807308be1bac6fd91bd246e585c58e8b732712580402f86d708ea0eaa009c14b295e117a000c7430c6e002c03a8781122243443698001001a00940a5801900da52bc23d8b6d0026017c5944025801a002c03a8781122243446d8933312e2009401785f716d900be2e7800d072636c445b800b0da6257c5b1895b206e59ac015c47b04be096c29985310bd50096006800b00ea1e0448890d11b6225c4999802501720452012d19116d900064b7800b00ea1e0448890d100564ccc00085cf0bf646f45b6400186fa002c03a8781266636c448e87cd05f20004286851700a22c6c6d894b3022a03ac8f5910320e100060008389137252cc08a8ef6800302740128001038635f2015c777001601d43c0891711461d0ca0f868506fa552c48e87cd05f217bc08f851300920e242e281c307e604ec161802f0e0a4704b1c920b0dae00ac07480f11691012600580750f0224743e682f90ebe0bbc28985ef0076070c0e681cb07da0fcc1e782c306ca58e49058335076d00ee0058631002b001c054400b802a002c3a0808500c21e642e7803b01124e24b00804926fa01c2024c08900c200543a0803b010a1e64024801901a5022600a8741010a01848a383d301fd0186005808901fe4e240ba89231172461403080ab020d022604c81070112248c86f88b9010a00543a08e9707a603cc47280c32f7602ae06a96f5020502660448085001602ac00a8741106a3a5c079409384ce1dd436382bd130e1b745ce870527ce296c07b8a5d183d02260558175011203540498015025e040c2958099124622e42ca817702f2040c295858f0112035404c89251146249c47089230156002c19680150ed6046408b85cf0236460494585c701fa10ac832935d0cea11cc20482e104260fe43e340898132040c0ba8925113e249c90a80ab002a1d04005876b015a438c083852b230203f431b935d255202c404482d5017e1b54079872b018502b608180150b0236c409780ab2dc6041a04cc10302ea249449180ab0a9600543a0800b065a046408b86b1013202cc06a80ad04f620d417381072d8a05dc23d847d0b260b8400687c10ffa04f499985ef0b8e4a2c7d58f030ac902ce055847708f200348718106815b040c05580150e8203cc16c8c370127513408340858156002c00a86ef0dd600348c080fc80ef00646d840618db610cc030404f883e00ca005c103001615d4089400b82064ccc087813100161b6c03b89231172013c0248085023e041c00680d308f60312005c103001602fc087801507aa03540498085020e0994059812e81270354098804f0206043c00a83d51b622acc9e68106809f040c00580bf0262043c00a83d501e6013c293852b020e5e2c6d8930512de035400686cd158e44e49c0404f802a1d343b588f9017a248c03a86dd00ed002e08781310dae01dc49188b9015a013c079873508ea024c00580c582620064083934502ea167429581028017043c09880ad009e03cc024811500164d12049c13104e200540498db10236176c051c71b0019024e087813100ee24ac3e689251146012400a83d50146144cbef4077802a0f549e888cd0dde003439a848b0126046a027c0c3002a0f543a68119022e0b5c1b7804f041e489c429885510ae2124435892512160bfc1f583ed119a59bc0f580d8809f09c41b786d7002a0f54027886b124a0fac8b782c301fa0aec03b8d50809f0b5c36b80150e9a1dac45193672cde1c5c34281030cfe013ca434093809200541ea88cd22de024c06980b380d603f2056c0dd02622f8c07986e304d61ddc024810f002a0f543a697fb14c602b406a830d001a1bbc8a3892510aa4bc40598139020e034c640810281670054087874d07aa1bbc8a38927112a11dc6d884f701660314165820f026209ac15d40dd877e04c206dc7730d8d035e2c78603218100a61378028819f1edc50140cdab0a061204fc773013d032e13d80d680471b1401140c7830e0382053c3bf014d03061ee9142805300a45ff40bd8c6a52a205dd36f117e484a00ac049002902de0b181c9189e205203ac0750185023e017905280df1edc2de8cbf16c2504c5b14043802e01943c2891121a2023c006806f008629da047c0650f0a244445b80171fee1824289862f2176173c2f780e5237e4c3493592132b4614cc7d6912916ae3e1a021c5cf0c59005e05b801700ca010c35d923917d2447400690c10bc217745a78a791685010e05d8f2f016e005c02184bf129e) (ReplayFast.packedGroup 6 0x461e285cf001e004406385bd16621a0c59e4011800a173c0078b710c42171405496170aea0ee4598400f8016008c008802b001e01ec3108625007602a43bf874107a62464488953f242a434437593830042585c13d8575005e2dd2007c0290046009c03a803d078a00b400784a50c0e4232016c02b002a0042007c02700ea00f41e2803500560044011800f001600b401985cf0c3e00c409681bb008a02a2018c02700ea00d402b86c6805b0f141738031005a0bac0fd968b06520d3c29f8308806700f4007802700ea0f1439d802b150a10d43158455038600d402089d7006610ec14a4041804e01d401e83c5005600440058a7b06da02a41e995d2807b00f4010c02b0022008c005801501520084168403d805600a40088023008200f4054800b07a62b6c08480bb16150106015802700ea4f3c006802b0022008c00580a907a624140848b0a807b002c5a78137160500d601a871900560044007802700ea002c00a80a900f2241400693cf17aa2d845ba8b4321921dfca0b95af12321a1490a91931d322dca01ac02b0022008c00a8086805700a408a80108053003c0148643004e01d436e87730046099c1ef972105961b1c8ea803d080a234cbdd84928053002c0148023004e01d43b9800f16160f7c2df8b9d16fe13f43a18685283e4574481402980820044015800f0f4a00a4013807504ce002c3db8db1001a11ec01a85cf22ba240c3b986a90a4e1c341658b9d23aa13f49f38685016a297436e8029001a1d643b9809f01a20c2c4a08f69119613dca0f8b02808300ac2fd80410a5614b45b040418056009c03a85cf00161dcc35484750d8d00d600887b700561e940138075078a15bc2fd89ac80575c840074011801e4d7c008802700ea00d4015403f800e002a01ac00b00ca24146fe800c8023008c5c1800f004e01d400580050ed20f145898b6d00220b643bf852b122e4d74bf8402b801e008c015804116260b640058db117061dfc48b803f006a009c03a8769008638445b6852b26b9010e13390c101ae1b7416584d8808336c400583d3196e2c2c16c810914361d24034403f9e1600d60058005005636c4011800f004e01d40d081b5036606b401a87190e5a379c7128e451b5204040e381c52a6a4fa43f08cb70fea049c3bf891101d6004445b92a7001a2ae4841803f05e6013c04b403f8ba218047884035801600140d681b3036a008c0d08db1004e00d42e8860100a63efc7988f89038e04049f48cb7014100d66d88023004e01d400580eb0efe001c5b68911170614ac45b88f30e460032015c005004e0f1403a4023801e009c03a80230eb20f7c16580928047009c03a87290046002c2c7802b1b620194054802185b20f4c010402b8046009c03a86dd0016099c38d800d00562d3c36887851232245c448884b21ea02bc38a80b480570f4c2ed81088047003c0138075004636c453786dd05ce20d41e2804d065204d409687590c8614ec134809500ba00d42d48fd88047009c03a86dd0b1e003c00580a500ca1dfc48890d1005602a41e98741004500ae0058b130e8200fa011c79d0b9e5ae40c6401b8016492c3c28b48801f002c011801b227621a41e8800f0056002c02c801a80574c7c1f582c300fe36c2011d1a70037003c0058aff00362ca42d980071639006e0078aff05b2009c03a800b00362c7408683cf04ce0b2c01186a70da20e6458b885d0dd2212c38a402380362c7453c8db10016003c57f810d079e2784434802700ea4c7c1f681c707d6010416582670dba1dcc16c893f12861df448c89171122212c0119485001a079c11c80f90e460a844218b1f162e02bc27d84a0804700ac262800b0efa245c425801b163a04341e7800f15fe0b6496a8175004e01d416587730d8e52140f380232086011a015c00b0efa245c425801b163a04341e7800f15fe0b6496a8175004e01d416587730d8e29e46d885cf0ba62c7c892948503ce008a00dc00f15fe24fc4a1800b0036007c1e787a08037009c03a801b0299003e0138075001600ac58d80430efe244445b800f163e012458e931d001a006c2be404980562c6c0078b1f0a56002c013807500861dfc48888b71232224490a8773072629e46d888f3001a1b7413386c70e4630c423a85e516460f14946400f804e01d4015804300922c743ab800f006a036a024c14d0b1e00ac0218795019e0192021c02b1636009c03a800b1652001c58e874b2ad62c7c36e800b007f54fc3778267014500ae8d3802b1b620164005402b804e01d43db80c8804f00ac013803f0016001c046403f804e26b2015c00b004e0974369802b007e1e04918891916361dcc1ef80cb16d226b4ad38bdd001a42b45b1403f804e4cca015c02714de09e400580271b621e0404881ef2462244445b90fb2ce20f3c0158001218a00fcad385f7001a010c95397bf16cd010ebdf8b7c807f5efcb2c8b6680570f3c3b983931636007cad385750105009e01387b700161b4c13c8a7900ca01fc002809b0586005c01b800d00564b9c2e783b328ca4d7c58d402784ba002c369827907261e048d389191076009c01f800d13862ca41118b6d0152019403383b304f6173c87594170d0a0154094403f804e01ac22f802700d6002c3c0891121f6434448c921507260f4cb4a88e502ea478cb0b978f00d6585c2e7800b2ad6))) (q (ReplayFast.packedGroup 5 0xf3cb5083d915fe4824bef400f802a5fec000400580021b7400a826b0eee002c00782ef00260efc53197fb26e204d41e7837d0022144c18680052d420fac161833f0e0a07f4342801b25823b9a002c00f0026000400a83bf026a02a40024011801e004c00080150022002c1df813500da00140068905197d004e00a82ef2f220002007c00706fa000c1c48001002a0efc002808f026900261df8134800f00540008597059602e41ee80c109ce007a000c015000e000416080070002003c00580750f0224448688015262200240068013295e25c402d8077163d004e0078003010100260058781122e228c988941f0d0a4da4004857516da005400587810af236c400c8021122243443bb85df28265a6458b82710d7d00260058781122e228c988941f08ca215400a8b79004e2c74304801900420f5416b8039154a47a40258312800f003c005800300ea1e0448e87cd1222434448b88a310aa2c4c49c8741000e4c7c57f87671bf6016c00486850cb5001e001800b00ea1e04488800f162600548c29389161605d463b80071611003e00b8db10af2008c03a80150006009458483dd000624e449e800d0016005c6d88015028e1e0448888b71232003c3d8801f17ba173c585801305822c3a012c023002a000401282c1003d008e00b8db1002a15e401180010cca0094ad38151004f00543bb800b163a09c435f8050804b0f7400a40238006003c0668b08802f052c00ac00f0046002c0078015001e0a32008c6dd014e1cd2001c003002236c4014800f00060e2a008c00f0006004459e803f0e4900560038b30802300440018026802300540018011001e002c3db8a79002e0194598877d006e2444006822901f62cba00ac003001e002c36586d10da62cdc595812500e9000e1dd8015000600941389601256e01f42e2401580160eec00280250b9e4f34036801501521d049768bd516c1004600880250022009e007821e802300440138029801e002c0038a791679009e00883bb002a0012008c00b0022009c014860900f6171c01583bb000a5f2c31080a9211201b43a080e5016e4bb4037402b801e002c59982a5165500a6013800f1b621c941dd8a1d0c02000c9a281951fad009e9e6800f0715004600785cf004e00440d68195034e00143128db10052031c2a08b31134e48942eb8661001900a60138011035a001431280ea804f003c2e085c71b622dc450e84fe8023173c0078011018e16f45988db10bb2008e0c28b3c8023002c00880750da6173c00780eb025602a4b0b86210116171401084790bbe017c598402180da002a008c5cf078a001400887b71b6203ac00780c70e49) (q (ReplayFast.packedGroup 1 0xc0048013000d000e00180050002005400580631625002e0018005002a00640058001001e007400681d50a264dc400180050e82000436e80150016) (ReplayFast.packedGroup 0 0x150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40618 : (runProg 6 (evenMask 217) (s40618,get4 s40618 0) p40618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h44 h46 h58 h60 h64 h78 h79 h87 h96 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u108 := (R u44 Z2242 44)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40618 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R Z7512 u30 30),(R u1 Z4 1)⟩,⟨Z901,Z4364,Z901,Z901⟩,⟨(R u65 Z1698 65),Z5325,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u79 79),Z6222,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u68 Z170 68),Z3641,(R (R Z7747 u30 30) u64 64),(R u68 Z170 68)⟩,⟨(R Z1098 u30 30),(R Z4570 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1900 117),Z5481,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2662 u119 119),Z6462,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4938 u15 15) u79 79),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2052,(R Z5716 u106 106),Z2052,Z2052⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z6690 u46 46),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4115 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z5034 u15 15) u79 79),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z5914 u30 30),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7144 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7589 u30 30),(R u65 Z25 65)⟩,⟨(R u87 Z950 87),Z4414,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1760 u106 106),Z5367,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2494,Z6286,Z2494,Z2494⟩⟩,⟨⟨(R u65 Z208 65),Z3707,(R Z7795 u64 64),(R u65 Z208 65)⟩,⟨Z1125,Z4620,Z1125,Z1125⟩,⟨(R Z1948 u46 46),Z5533,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2721 53),(R Z6518 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z450,Z3881,Z450,Z450⟩,⟨Z1335,(R (R Z4959 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u120 Z2073 120),(R Z5753 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2935 121),(R Z6838 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4154,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1473,Z5082,Z1473,Z1473⟩,⟨Z2323,(R Z6014 u46 46),Z2323,Z2323⟩,⟨Z3237,(R Z7264 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3548,(R Z7656 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z4506,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1802,Z5392,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6342,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z274 78),Z3741,(R (R Z7850 u46 46) u64 64),(R u78 Z274 78)⟩,⟨(R (R u87 Z1181 87) u119 119),Z4672,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z1975,Z5564,Z1975,Z1975⟩,⟨(R u117 Z2748 117),(R (R Z6553 u30 30) u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z523,(R (R Z4062 u15 15) u79 79),Z523,Z523⟩,⟨Z1367,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1367,Z1367⟩,⟨(R u44 Z2138 44),(R Z5778 u106 106),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6935,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4274 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1535,Z5130,Z1535,Z1535⟩,⟨(R u78 Z2383 78),(R Z6098 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3319,Z7423,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3595,(R Z7704 u64 64),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),Z4545,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z5444 u106 106),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨Z2610,Z6402,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z347 4),Z3789,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),Z4731,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2012,Z5673,Z2012,Z2012⟩,⟨(R u117 Z2785 117),Z6602,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1388,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1388,Z1388⟩,⟨Z2233,Z5818,Z2233,Z2233⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z7033 u46 46) u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u65 Z845 65),Z4322,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5164,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2415,Z6158,Z2415,Z2415⟩,⟨Z3375,Z7455,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3443,(R Z7521 u64 64),(R u1 Z11 1)⟩,⟨Z914,Z4368,Z914,Z914⟩,⟨Z1712,Z5332,Z1712,Z1712⟩,⟨Z2454,Z6238,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z174 68),Z3649,(R Z7756 u30 30),(R u68 Z174 68)⟩,⟨Z1103,(R Z4585 u106 106),Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z5493,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2669,Z6486,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z402 1),Z3862,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1317,(R (R Z4943 u15 15) u79 79),Z1317,Z1317⟩,⟨(R Z2056 u56 56),Z5724,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R Z2910 u119 119) 120),(R (R Z6698 u46 46) u64 64),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨Z644,(R (R Z4119 u15 15) u79 79),Z644,Z644⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5040 u15 15) u79 79),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5966,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3200,(R Z7171 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R Z7617 u64 64),(R u65 Z29 65)⟩,⟨Z958,Z4420,Z958,Z958⟩,⟨(R Z1764 u106 106),(R Z5373 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2501 u108 108),Z6298,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u65 Z218 65),Z3715,(R Z7802 u64 64),(R u65 Z218 65)⟩,⟨(R u87 Z1156 87),Z4632,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1954,(R Z5542 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2726 53),(R Z6529 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z464,Z3885,Z464,Z464⟩,⟨Z1339,(R (R Z4965 u15 15) u79 79),Z1339,Z1339⟩,⟨(R u57 Z2086 57),(R Z5759 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),(R Z6855 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4170,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1479,Z5091,Z1479,Z1479⟩,⟨Z2332,(R Z6028 u64 64),Z2332,Z2332⟩,⟨(R Z3258 u119 119),(R Z7282 u64 64),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3564,(R Z7677 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z4510,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1813,Z5401,Z1813,Z1813⟩,⟨Z2576,Z6354,Z2576,Z2576⟩⟩,⟨⟨(R Z303 u15 15),Z3756,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1205 u23 23) u56 56),Z4688,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z1984,Z5571,Z1984,Z1984⟩,⟨Z2753,(R Z6561 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4066 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1373,(R (R Z4996 u15 15) u79 79),Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),Z5789,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3010 57),(R Z6981 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4282,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),Z5146,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2390 78),Z6114,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3331,(R Z7433 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3615,(R Z7719 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),Z4551,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z5455,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2620,Z6418,Z2620,Z2620⟩⟩,⟨⟨(R u68 Z361 68),Z3800,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R Z4907 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2021,Z5682,Z2021,Z2021⟩,⟨(R u117 Z2789 117),Z6622,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4088 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1392,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1392,Z1392⟩,⟨(R Z2237 u108 108),Z5827,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7042,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z873,(R Z4330 u106 106),Z873,Z873⟩,⟨(R u32 Z1623 32),Z5171,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2428,Z6170,Z2428,Z2428⟩,⟨Z3384,Z7461,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R Z7538 u64 64),(R u1 Z15 1)⟩,⟨Z932,Z4380,Z932,Z932⟩,⟨Z1723,(R Z5353 u106 106),Z1723,Z1723⟩,⟨(R u44 Z2472 44),Z6250,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u1 Z181 1),Z3675,(R Z7766 u30 30),(R u1 Z181 1)⟩,⟨Z1114,Z4592,Z1114,Z1114⟩,⟨(R u117 Z1917 117),Z5521,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u60 Z2681 60),(R Z6494 u30 30),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u65 Z418 65),Z3873,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R (R Z4950 u15 15) u79 79),Z1325,Z1325⟩,⟨(R u120 Z2062 120),Z5731,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2927 57),(R Z6708 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4134,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5046 u15 15) u79 79),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2308,Z5982,Z2308,Z2308⟩,⟨Z3208,(R Z7228 u30 30),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3505,(R Z7639 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),Z4480,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,(R Z5377 u106 106),Z1782,Z1782⟩,⟨(R Z2505 u108 108),(R Z6309 u30 30),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z244,Z3729,(R Z7822 u64 64),Z244⟩,⟨(R u87 Z1161 87),Z4651,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1965,(R Z5550 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2731 53),(R Z6533 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3950,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1348,(R (R Z4970 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u57 Z2100 57),(R Z5763 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R Z6882 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4186,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1496,Z5103,Z1496,Z1496⟩,⟨Z2344,Z6058,Z2344,Z2344⟩,⟨(R Z3263 u119 119),(R Z7342 u64 64),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3572,(R Z7689 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4516 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,Z5411,Z1818,Z1818⟩,⟨(R Z2585 u58 58),Z6366,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R Z329 u79 79),Z3775,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u120 Z1221 120),Z4692,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1998,Z5662,Z1998,Z1998⟩,⟨(R u53 Z2761 53),(R (R Z6567 u30 30) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z546,(R (R Z4074 u15 15) u79 79),Z546,Z546⟩,⟨Z1377,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1377,Z1377⟩,⟨(R u44 Z2194 44),Z5796,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3014 57),(R (R Z7000 u30 30) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z811,Z4294,Z811,Z811⟩,⟨(R u32 Z1554 32),(R Z5150 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2402,Z6126,Z2402,Z2402⟩,⟨Z3351,Z7441,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3621,(R (R Z7729 u46 46) u64 64),(R u68 Z162 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4560 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1863 68),Z5463,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2634,(R Z6436 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z372 68),Z3806,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R (R Z4912 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2028 u119 119),Z5692,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u120 Z2897 120),Z6642,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4094 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u60 Z1398 60),(R (R Z5022 u15 15) u79 79),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2241,Z5841,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7118 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,Z4338,Z885,Z885⟩,⟨(R (R u32 Z1631 32) u64 64),Z5182,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2433,Z6186,Z2433,Z2433⟩,⟨Z3412,(R Z7475 u46 46),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3477,(R Z7566 u64 64),(R u65 Z21 65)⟩,⟨(R Z942 u23 23),Z4392,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1735,Z5361,Z1735,Z1735⟩,⟨Z2484,Z6266,Z2484,Z2484⟩⟩,⟨⟨(R u1 Z193 1),Z3690,(R Z7781 u64 64),(R u1 Z193 1)⟩,⟨Z1119,Z4602,Z1119,Z1119⟩,⟨Z1936,Z5526,Z1936,Z1936⟩,⟨(R u120 Z2699 120),Z6506,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3877,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,(R (R Z4955 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2067,Z5738,Z2067,Z2067⟩,⟨(R u121 Z2931 121),Z6798,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4149 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1469 u30 30),Z5076,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2319 u46 46),(R Z5990 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3232 u64 64),Z7242,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3530,(R Z7649 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z4491,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,Z5384,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6322,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3735,(R Z7837 u46 46),(R Z254 u14 14)⟩,⟨(R (R u87 Z1177 87) u119 119),Z4668,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z1971,Z5557,Z1971,Z1971⟩,⟨(R u117 Z2738 117),(R Z6541 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z517,(R (R Z4057 u15 15) u79 79),Z517,Z517⟩,⟨Z1363,(R (R Z4974 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u121 Z2125 121),(R Z5772 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),Z6906,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4258,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1531,Z5108,Z1531,Z1531⟩,⟨Z2376,Z6074,Z2376,Z2376⟩,⟨(R u120 Z3304 120),(R Z7369 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,(R (R Z7696 u30 30) u64 64),(R u4 Z145 4)⟩,⟨Z1023,Z4528,Z1023,Z1023⟩,⟨(R u4 Z1828 4),(R Z5421 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2602,(R Z6386 u46 46),Z2602,Z2602⟩⟩,⟨⟨(R u4 Z340 4),Z3782,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z4705,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2005,(R Z5667 u106 106),Z2005,Z2005⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6590,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R (R Z4080 u15 15) u79 79),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨Z1384,(R (R Z5006 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2206,Z5802,Z2206,Z2206⟩,⟨(R u121 Z3038 121),(R Z7021 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4308,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u87 Z1590 87),(R Z5156 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2407,Z6138,Z2407,Z2407⟩,⟨Z3357,(R (R Z7449 u30 30) u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,(R (R Z7740 u30 30) u64 64),(R u68 Z166 68)⟩,⟨Z1076,(R Z4565 u106 106),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z5474,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2649,(R Z6448 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z4916 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2039,(R Z5708 u106 106),Z2039,Z2039⟩,⟨(R u120 Z2902 120),(R Z6658 u46 46),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z619,(R (R Z4102 u15 15) u79 79),Z619,Z619⟩,⟨(R u32 Z1405 32),(R (R Z5028 u15 15) u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5855,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3158,(R Z7129 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z894,Z4348,Z894,Z894⟩,⟨Z1680,(R Z5317 u106 106),Z1680,Z1680⟩,⟨Z2441,Z6202,Z2441,Z2441⟩,⟨Z3420,(R Z7487 u64 64),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,Z7514,(R u1 Z5 1)⟩,⟨Z908,Z4365,Z908,Z908⟩,⟨(R u65 Z1700 65),Z5326,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u79 79),Z6226,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u68 Z171 68),Z3642,(R (R Z7750 u30 30) u46 46),(R u68 Z171 68)⟩,⟨(R Z1100 u30 30),(R Z4572 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1903 117),Z5488,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2665 u119 119),Z6466,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u1 Z395 1),Z3859,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4940 u15 15) u79 79),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2053 u56 56),Z5717,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z6692 u46 46),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4116 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1422,(R (R Z5035 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u44 Z2255 44),Z5954,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u58 58),(R Z7157 u64 64),(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R (R Z7596 u30 30) u64 64),(R u65 Z26 65)⟩,⟨Z952,Z4417,Z952,Z952⟩,⟨Z1761,Z5368,Z1761,Z1761⟩,⟨Z2495,(R Z6290 u64 64),Z2495,Z2495⟩⟩,⟨⟨(R u65 Z212 65),Z3710,(R Z7796 u64 64),(R u65 Z212 65)⟩,⟨Z1126,Z4622,Z1126,Z1126⟩,⟨(R Z1949 u46 46),Z5535,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2722 53),(R Z6519 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z456,Z3882,Z456,Z456⟩,⟨Z1336,(R (R Z4960 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u120 Z2076 120),(R Z5754 u106 106),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2936 121),(R (R Z6844 u30 30) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4156,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1475,Z5083,Z1475,Z1475⟩,⟨Z2325,Z6018,Z2325,Z2325⟩,⟨Z3243,(R Z7271 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,(R Z7659 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z4507,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1803,Z5396,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6346 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z277,Z3750,(R (R Z7851 u46 46) u64 64),Z277⟩,⟨Z1182,Z4674,Z1182,Z1182⟩,⟨Z1976,Z5566,Z1976,Z1976⟩,⟨(R u117 Z2749 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z529,(R (R Z4063 u15 15) u79 79),Z529,Z529⟩,⟨Z1368,(R (R Z4993 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u44 Z2140 44),(R Z5781 u106 106),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6945 u64 64),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z758,(R Z4275 u106 106),Z758,Z758⟩,⟨(R u78 Z1536 78),Z5131,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2384 78),(R Z6100 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3321,Z7428,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,(R Z7708 u46 46),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),Z4546,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),Z5447,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,Z6406,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z351 4),Z3793,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),Z4732,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2014,Z5675,Z2014,Z2014⟩,⟨(R u117 Z2786 117),Z6606,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R (R Z4085 u15 15) u79 79),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨Z1389,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1389,Z1389⟩,⟨Z2234,Z5821,Z2234,Z2234⟩,⟨(R u60 Z3061 60),(R Z7035 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z851 65),Z4324,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1611 32),Z5165,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2418,Z6162,Z2418,Z2418⟩,⟨Z3376,(R Z7457 u46 46),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,(R (R Z7527 u30 30) u46 46),(R u1 Z12 1)⟩,⟨Z915,Z4374,Z915,Z915⟩,⟨Z1717,Z5333,Z1717,Z1717⟩,⟨(R u44 Z2459 44),Z6242,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z175,Z3651,(R (R Z7758 u30 30) u64 64),Z175⟩,⟨Z1105,(R Z4586 u106 106),Z1105,Z1105⟩,⟨(R u117 Z1911 117),Z5498,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u60 Z2674 60),(R Z6490 u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u1 Z404 1),Z3864,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1319,(R (R Z4944 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2058,Z5725,Z2058,Z2058⟩,⟨(R u57 Z2920 57),(R (R Z6700 u46 46) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z645,(R (R Z4120 u15 15) u79 79),Z645,Z645⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5041 u15 15) u79 79),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z5970,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3205,Z7191,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7620,(R u65 Z30 65)⟩,⟨(R u87 Z961 87),Z4472,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1765,(R Z5374 u106 106),Z1765,Z1765⟩,⟨(R Z2502 u108 108),Z6302,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u65 Z219 65),Z3725,(R Z7807 u64 64),(R u65 Z219 65)⟩,⟨(R u87 Z1157 87),Z4641,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1957,(R Z5543 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2727 53),(R Z6530 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3886,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1340,(R (R Z4967 u15 15) u79 79),Z1340,Z1340⟩,⟨(R u57 Z2089 57),(R Z5760 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),(R Z6862 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4172,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1481,(R Z5092 u106 106),Z1481,Z1481⟩,⟨Z2334,Z6042,Z2334,Z2334⟩,⟨(R Z3259 u119 119),(R Z7287 u46 46),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3566,(R (R Z7684 u46 46) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z4511,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1814,Z5402,Z1814,Z1814⟩,⟨(R Z2581 u58 58),Z6358,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3759,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z4689,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z1985,Z5576,Z1985,Z1985⟩,⟨(R u53 Z2758 53),(R Z6562 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z543,(R (R Z4067 u15 15) u79 79),Z543,Z543⟩,⟨Z1374,(R (R Z4997 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R Z6991 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4285,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1546 78),Z5147,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u78 Z2394 78),Z6118,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3337,Z7437,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3616,Z7720,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),Z4552,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),Z5457,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2621,Z6422,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z365 68),Z3801,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R (R Z4909 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2024 u119 119),Z5686,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u53 Z2817 53),(R Z6626 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4090 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1393,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z5831,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z875,(R Z4332 u106 106),Z875,Z875⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5176,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2429,Z6174,Z2429,Z2429⟩,⟨Z3385,Z7466,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,(R Z7551 u64 64),(R u1 Z17 1)⟩,⟨(R Z938 u23 23),(R Z4382 u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1726,Z5355,Z1726,Z1726⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6253 u30 30),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3677,(R (R Z7767 u30 30) u64 64),(R u1 Z186 1)⟩,⟨Z1115,Z4596,Z1115,Z1115⟩,⟨Z1919,(R Z5522 u106 106),Z1919,Z1919⟩,⟨(R Z2689 u56 56),(R Z6495 u30 30),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),Z3874,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,(R (R Z4951 u15 15) u79 79),Z1326,Z1326⟩,⟨(R u120 Z2064 120),Z5732,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2928 57),(R Z6710 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4142,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1447,(R (R Z5049 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2310,Z5985,Z2310,Z2310⟩,⟨Z3209,(R Z7237 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,Z7641,(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z4481,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R Z5381 u106 106),Z1787,Z1787⟩,⟨(R Z2506 u108 108),(R Z6310 u30 30),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R Z249 u14 14),Z3730,(R Z7827 u46 46),(R Z249 u14 14)⟩,⟨(R u87 Z1163 87),Z4665,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1966,Z5551,Z1966,Z1966⟩,⟨(R u53 Z2732 53),(R Z6534 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z493,(R (R Z4049 u15 15) u79 79),Z493,Z493⟩,⟨Z1349,(R (R Z4971 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u57 Z2102 57),(R Z5767 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R Z6897 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4187,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1497,Z5104,Z1497,Z1497⟩,⟨Z2345,(R Z6061 u30 30),Z2345,Z2345⟩,⟨(R u120 Z3292 120),(R Z7349 u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3574,(R (R Z7693 u30 30) u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4520,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),Z5417,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2599,Z6370,Z2599,Z2599⟩⟩,⟨⟨Z334,Z3776,Z334,Z334⟩,⟨(R u120 Z1224 120),Z4702,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2001,(R Z5663 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2762 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4075 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1378,(R (R Z5003 u15 15) u79 79),Z1378,Z1378⟩,⟨(R u44 Z2195 44),Z5797,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u57 Z3015 57),(R Z7008 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1557 32),(R Z5151 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2403,(R Z6129 u30 30),Z2403,Z2403⟩,⟨Z3352,Z7442,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3623,(R Z7731 u64 64),(R u68 Z163 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4561 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1865 u108 108),(R Z5465 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2635,Z6438,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z373 68),Z3823,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),(R (R Z4913 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2029 u119 119),Z5697,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u120 Z2899 120),Z6646,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4096 u15 15) u79 79),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u32 Z1399 32),(R (R Z5023 u15 15) u79 79),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u44 Z2243 44),Z5842,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7120,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z887,Z4340,Z887,Z887⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5186,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2435,Z6190,Z2435,Z2435⟩,⟨Z3413,(R Z7478 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3481,Z7567,(R u65 Z22 65)⟩,⟨(R Z943 u23 23),Z4393,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1736,Z5362,Z1736,Z1736⟩,⟨Z2488,Z6270,Z2488,Z2488⟩⟩,⟨⟨(R u65 Z202 65),Z3691,Z7784,(R u65 Z202 65)⟩,⟨Z1121,Z4604,Z1121,Z1121⟩,⟨Z1937,Z5530,Z1937,Z1937⟩,⟨(R u120 Z2704 120),Z6509,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3878,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1330,Z1330⟩,⟨(R u120 Z2068 120),Z5745,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2932 121),(R Z6828 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4150 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1470 u30 30),(R Z5078 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2320 u46 46),Z5998,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3233 u64 64),(R Z7244 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3531,(R Z7650 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z4494,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1792,Z5389,Z1792,Z1792⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6326,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3737,(R (R Z7839 u46 46) u64 64),(R u78 Z262 78)⟩,⟨(R (R u87 Z1178 87) u119 119),Z4669,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z1972,Z5558,Z1972,Z1972⟩,⟨(R u117 Z2740 117),(R Z6542 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4058 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1364,(R (R Z4977 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u121 Z2126 121),(R Z5773 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2981 121),(R Z6907 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4266,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u78 Z1532 78),Z5114,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2377,Z6078,Z2377,Z2377⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7376 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3591,Z7699,(R u4 Z146 4)⟩,⟨(R u53 Z1030 53),Z4530,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1831 4),Z5424,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,Z6390,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z341 4),Z3783,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1245 57),Z4707,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2007,(R Z5670 u106 106),Z2007,Z2007⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6594,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1385,(R (R Z5007 u15 15) u79 79),Z1385,Z1385⟩,⟨Z2207,Z5805,Z2207,Z2207⟩,⟨(R u121 Z3039 121),(R Z7023 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z833,Z4310,Z833,Z833⟩,⟨Z1592,Z5157,Z1592,Z1592⟩,⟨Z2409,Z6142,Z2409,Z2409⟩,⟨Z3359,(R Z7450 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3635,(R Z7742 u30 30),(R u68 Z167 68)⟩,⟨Z1082,(R Z4566 u106 106),Z1082,Z1082⟩,⟨(R u53 Z1885 53),Z5475,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2659,Z6450,Z2659,Z2659⟩⟩,⟨⟨Z384,Z3837,Z384,Z384⟩,⟨Z1296,(R (R Z4919 u15 15) u79 79),Z1296,Z1296⟩,⟨Z2041,(R Z5709 u106 106),Z2041,Z2041⟩,⟨(R u120 Z2903 120),Z6662,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4103 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1406 32),(R (R Z5029 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5856,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z7133 u30 30) u46 46),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z895,Z4350,Z895,Z895⟩,⟨(R u65 Z1689 65),Z5318,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2444,Z6206,Z2444,Z2444⟩,⟨Z3422,(R Z7500 u64 64),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,(R Z7518 u46 46),(R u1 Z8 1)⟩,⟨Z911,Z4366,Z911,Z911⟩,⟨(R u65 Z1703 65),Z5328,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u79 79),(R Z6230 u64 64),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u68 Z172 68),Z3645,(R (R Z7753 u30 30) u64 64),(R u68 Z172 68)⟩,⟨(R Z1101 u30 30),(R Z4582 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1905 117),Z5489,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,Z6470,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z396 1),Z3860,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z4941 u15 15) u79 79),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2054 u56 56),Z5718,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 (R Z2908 u119 119) 120),(R Z6694 u46 46),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4117 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1423,(R (R Z5036 u15 15) u79 79),Z1423,Z1423⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5958,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z7159 u46 46),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R Z7604 u64 64),(R u65 Z27 65)⟩,⟨(R u87 Z954 87),Z4418,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1762 u106 106),Z5371,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2496,(R Z6292 u64 64),Z2496,Z2496⟩⟩,⟨⟨(R u65 Z213 65),Z3712,Z7797,(R u65 Z213 65)⟩,⟨Z1127,Z4624,Z1127,Z1127⟩,⟨Z1951,Z5536,Z1951,Z1951⟩,⟨(R u53 Z2724 53),(R Z6520 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3883,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1337,(R (R Z4961 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2078,(R Z5755 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2937 121),(R Z6845 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4158,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1476,Z5087,Z1476,Z1476⟩,⟨Z2326,Z6022,Z2326,Z2326⟩,⟨Z3247,(R Z7274 u46 46),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3553,(R Z7666 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z4508,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,Z5397,Z1805,Z1805⟩,⟨Z2560,(R Z6348 u64 64),Z2560,Z2560⟩⟩,⟨⟨Z281,Z3753,Z281,Z281⟩,⟨(R u32 Z1193 32),Z4676,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1977,Z5567,Z1977,Z1977⟩,⟨(R u117 Z2751 117),(R Z6557 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z535,(R (R Z4064 u15 15) u79 79),Z535,Z535⟩,⟨Z1370,(R (R Z4994 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2145,(R Z5782 u106 106),Z2145,Z2145⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6958 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4276 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u78 Z1543 78),Z5137,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2388,Z6106,Z2388,Z2388⟩,⟨Z3323,(R Z7430 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3613,(R Z7711 u64 64),(R u4 Z154 4)⟩,⟨(R Z1044 u23 23),Z4548,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u44 (R u4 Z1838 4) 44),Z5452,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨Z2613,(R Z6409 u30 30),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z352 4),Z3797,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1256,(R (R Z4905 u15 15) u79 79),Z1256,Z1256⟩,⟨Z2016,Z5678,Z2016,Z2016⟩,⟨(R u117 Z2787 117),(R Z6614 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R (R Z4086 u15 15) u79 79),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨Z1390,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1390,Z1390⟩,⟨Z2235,Z5822,Z2235,Z2235⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7036 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z859,Z4326,Z859,Z859⟩,⟨(R u32 Z1612 32),Z5166,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2423 u15 15),(R Z6166 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3380,Z7458,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R Z7528 u30 30),(R u1 Z13 1)⟩,⟨Z916,Z4376,Z916,Z916⟩,⟨Z1718,Z5334,Z1718,Z1718⟩,⟨(R u44 Z2461 44),Z6246,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u1 Z176 1),Z3671,(R (R Z7763 u30 30) u46 46),(R u1 Z176 1)⟩,⟨Z1108,(R Z4587 u106 106),Z1108,Z1108⟩,⟨(R u117 Z1913 117),Z5502,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u60 Z2675 60),(R Z6492 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R u1 Z405 1),Z3866,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1320,(R (R Z4945 u15 15) u79 79),Z1320,Z1320⟩,⟨(R u120 Z2059 120),Z5726,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2921 57),Z6702,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4126,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1444 u124 124),(R (R Z5042 u15 15) u79 79),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u44 Z2264 44),Z5974,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3206,(R Z7192 u30 30),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R Z7622 u64 64),(R u65 Z31 65)⟩,⟨Z967,(R Z4475 u106 106),Z967,Z967⟩,⟨Z1771,(R Z5375 u106 106),Z1771,Z1771⟩,⟨(R Z2503 u108 108),Z6305,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z225,Z3726,(R (R Z7814 u46 46) u64 64),Z225⟩,⟨(R u87 Z1158 87),Z4644,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1961,(R Z5544 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2728 53),(R Z6531 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3914,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1341,(R (R Z4968 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R Z5761 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),(R Z6868 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4182,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1487,Z5095,Z1487,Z1487⟩,⟨Z2336,Z6046,Z2336,Z2336⟩,⟨Z3260,(R (R Z7289 u46 46) u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3568,(R Z7686 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4512,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,Z5403,Z1815,Z1815⟩,⟨(R Z2582 u58 58),(R Z6361 u30 30),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u87 Z317 87),Z3762,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u120 (R u87 Z1215 87) 120),Z4690,(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨Z1986,Z5586,Z1986,Z1986⟩,⟨(R u53 Z2759 53),(R (R Z6565 u30 30) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4068 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1375,(R (R Z5000 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u44 Z2190 44),Z5794,(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨(R u57 Z3012 57),(R Z6993 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4287,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1548 u96 96),(R Z5148 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2395 u106 106),Z6122,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3339,Z7438,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3619,(R Z7722 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z4556 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),Z5458,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2622,Z6426,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z366 68),Z3803,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z4910 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2026 u119 119),Z5687,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u53 Z2818 53),Z6630,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4092 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1394,Z1394⟩,⟨(R Z2239 u108 108),Z5837,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7087,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z879,Z4334,Z879,Z879⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5177,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2430,Z6178,Z2430,Z2430⟩,⟨Z3386,(R Z7467 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R Z7556 u64 64),(R u1 Z18 1)⟩,⟨(R Z940 u23 23),(R Z4384 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1729,Z5356,Z1729,Z1729⟩,⟨Z2482,(R Z6254 u30 30),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z187 1),Z3684,(R (R Z7768 u30 30) u64 64),(R u1 Z187 1)⟩,⟨Z1116,Z4599,Z1116,Z1116⟩,⟨Z1924,Z5524,Z1924,Z1924⟩,⟨(R u120 Z2693 120),Z6498,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1327,(R (R Z4952 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2065,Z5736,Z2065,Z2065⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z6712 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u78 Z682 78),Z4146,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1459,(R (R Z5050 u15 15) u79 79),Z1459,Z1459⟩,⟨(R Z2316 u46 46),Z5986,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3211,(R Z7238 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3521,(R Z7642 u64 64),Z35⟩,⟨(R u4 Z978 4),Z4483,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z5382,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6314,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3732,(R (R Z7829 u46 46) u64 64),(R Z250 u14 14)⟩,⟨(R u87 Z1167 87),Z4666,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1967,Z5552,Z1967,Z1967⟩,⟨(R u53 Z2735 53),(R Z6537 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4051 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1358,(R (R Z4972 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u121 Z2121 121),(R Z5768 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),(R Z6900 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4188,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1498,(R Z5105 u106 106),Z1498,Z1498⟩,⟨Z2346,(R Z6062 u30 30),Z2346,Z2346⟩,⟨Z3293,(R Z7352 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3575,(R Z7694 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z4524,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z5419,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2600,Z6374,Z2600,Z2600⟩⟩,⟨⟨(R u4 Z335 4),Z3778,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,Z4703,Z1235,Z1235⟩,⟨Z2003,(R Z5665 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z6570,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4076 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1379,(R (R Z5004 u15 15) u79 79),Z1379,Z1379⟩,⟨(R u44 Z2196 44),Z5800,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3036 121),(R Z7015 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4305,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1560 32),(R Z5152 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2404,(R Z6130 u30 30),Z2404,Z2404⟩,⟨Z3353,(R Z7443 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3629,(R (R Z7737 u30 30) u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z4562 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5472 u106 106),Z1871,Z1871⟩,⟨Z2639,Z6442,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z377 68),Z3830,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z4914 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z5701,Z2030,Z2030⟩,⟨(R u120 Z2900 120),(R Z6650 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z599,(R (R Z4098 u15 15) u79 79),Z599,Z599⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5024 u15 15) u79 79),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5846,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z888,Z4344,Z888,Z888⟩,⟨Z1659,Z5192,Z1659,Z1659⟩,⟨Z2438,(R Z6193 u30 30),Z2438,Z2438⟩,⟨Z3415,(R Z7483 u46 46),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3483,Z7576,(R u65 Z23 65)⟩,⟨(R u87 Z944 87),Z4395,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1738,(R Z5363 u106 106),Z1738,Z1738⟩,⟨Z2489,(R Z6278 u46 46),Z2489,Z2489⟩⟩,⟨⟨(R u65 Z206 65),Z3692,(R Z7786 u64 64),(R u65 Z206 65)⟩,⟨Z1123,Z4616,Z1123,Z1123⟩,⟨Z1940,Z5531,Z1940,Z1940⟩,⟨(R u120 Z2705 120),Z6510,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z436,Z3879,Z436,Z436⟩,⟨Z1332,(R (R Z4957 u15 15) u79 79),Z1332,Z1332⟩,⟨(R u120 Z2070 120),Z5746,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2933 121),Z6831,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4151 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1471 u30 30),Z5080,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2321,Z6002,Z2321,Z2321⟩,⟨(R Z3234 u64 64),(R Z7247 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3534,(R (R Z7651 u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z4496,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1796,Z5390,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6334 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3738,(R Z7841 u64 64),(R u78 Z263 78)⟩,⟨(R (R u87 Z1179 87) u119 119),Z4670,(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z1973,Z5559,Z1973,Z1973⟩,⟨(R u117 Z2741 117),(R Z6545 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4059 u15 15) u79 79),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1365,(R (R Z4978 u15 15) u79 79),Z1365,Z1365⟩,⟨(R u121 Z2128 121),(R Z5774 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6916 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z702 78),Z4270,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1533,(R Z5128 u106 106),Z1533,Z1533⟩,⟨(R u78 Z2378 78),(R Z6086 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3317,(R (R Z7394 u46 46) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3593,(R Z7701 u46 46),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z4534,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5430,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨Z2608,Z6394,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z345 4),Z3786,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),Z4708,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2008,(R Z5671 u106 106),Z2008,Z2008⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6598 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1386,(R (R Z5010 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2228,Z5816,Z2228,Z2228⟩,⟨(R u121 Z3040 121),(R Z7026 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4312,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u87 Z1594 87),Z5158,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2412,Z6146,Z2412,Z2412⟩,⟨Z3372,(R Z7451 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3637,(R (R Z7744 u30 30) u46 46),(R u68 Z168 68)⟩,⟨Z1088,(R Z4567 u106 106),Z1088,Z1088⟩,⟨(R u53 Z1888 53),Z5479,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2660 u119 119),(R Z6453 u30 30),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z387,Z3841,Z387,Z387⟩,⟨Z1302,(R (R Z4920 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2045,(R Z5710 u106 106),Z2045,Z2045⟩,⟨(R u120 Z2904 120),Z6666,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4113 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z5030 u15 15) u79 79),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5862,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z7134 u30 30),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z897,Z4352,Z897,Z897⟩,⟨(R u65 Z1692 65),Z5319,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2448,Z6210,Z2448,Z2448⟩,⟨Z3424,Z7501,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,Z7520,(R u1 Z9 1)⟩,⟨Z913,Z4367,Z913,Z913⟩,⟨Z1706,(R Z5330 u106 106),Z1706,Z1706⟩,⟨(R Z2453 u79 79),Z6234,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u68 Z173 68),Z3647,(R (R Z7755 u30 30) u46 46),(R u68 Z173 68)⟩,⟨(R Z1102 u30 30),(R Z4584 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1907 117),Z5492,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u60 Z2668 60),(R Z6478 u46 46),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1316,Z1316⟩,⟨(R Z2055 u56 56),Z5723,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R Z2909 u119 119) 120),(R (R Z6697 u46 46) u64 64),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4118 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1441 u96 96),(R (R Z5037 u15 15) u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z5962,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3196,(R (R Z7169 u46 46) u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z7609,(R u65 Z28 65)⟩,⟨(R u87 Z956 87),Z4419,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1763 u106 106),Z5372,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2500,Z6294,Z2500,Z2500⟩⟩,⟨⟨(R u65 Z214 65),Z3713,Z7801,(R u65 Z214 65)⟩,⟨Z1128,Z4630,Z1128,Z1128⟩,⟨Z1952,Z5541,Z1952,Z1952⟩,⟨(R u53 Z2725 53),Z6526,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3884,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1338,(R (R Z4964 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2083,(R Z5756 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R (R Z6847 u30 30) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4166,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1478,Z5090,Z1478,Z1478⟩,⟨Z2330,(R Z6026 u64 64),Z2330,Z2330⟩,⟨Z3256,(R Z7277 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R Z7672 u64 64),Z88⟩,⟨(R u68 Z1002 68),Z4509,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,Z5398,Z1808,Z1808⟩,⟨Z2573,Z6350,Z2573,Z2573⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3754,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1196 32),Z4685,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1982,Z5570,Z1982,Z1982⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6558 u30 30),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4065 u15 15) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1372,(R (R Z4995 u15 15) u79 79),Z1372,Z1372⟩,⟨(R u44 Z2151 44),(R Z5788 u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6970 u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u32 Z778 32),Z4278,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1544,Z5139,Z1544,Z1544⟩,⟨(R u78 Z2389 78),Z6110,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3325,Z7432,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3614,(R Z7717 u64 64),(R u4 Z155 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4550,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1848 68),Z5453,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2618,(R Z6410 u30 30),Z2618,Z2618⟩⟩,⟨⟨(R u4 Z353 4),Z3799,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),(R (R Z4906 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2018,Z5681,Z2018,Z2018⟩,⟨(R u117 Z2788 117),Z6618,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4087 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1391,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1391,Z1391⟩,⟨(R Z2236 u108 108),Z5823,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),Z7038,(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨Z864,Z4328,Z864,Z864⟩,⟨(R u32 Z1614 32),Z5167,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2426 u15 15),(R Z6168 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3382,(R Z7460 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,(R (R Z7530 u30 30) u64 64),(R u1 Z14 1)⟩,⟨Z917,Z4379,Z917,Z917⟩,⟨Z1720,Z5339,Z1720,Z1720⟩,⟨Z2463,Z6249,Z2463,Z2463⟩⟩,⟨⟨(R u1 Z180 1),Z3674,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u1 Z180 1)⟩,⟨Z1113,(R Z4588 u106 106),Z1113,Z1113⟩,⟨(R u117 Z1914 117),Z5508,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u60 Z2680 60),(R Z6493 u30 30),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z4947 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2061,Z5730,Z2061,Z2061⟩,⟨(R u57 Z2922 57),(R Z6706 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4130,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5045 u15 15) u79 79),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨Z3207,(R Z7226 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,Z7637,(R u65 Z32 65)⟩,⟨Z970,(R Z4476 u106 106),Z970,Z970⟩,⟨Z1777,(R Z5376 u106 106),Z1777,Z1777⟩,⟨Z2504,Z6306,Z2504,Z2504⟩⟩,⟨⟨Z228,Z3727,(R Z7819 u46 46),Z228⟩,⟨(R u87 Z1160 87),Z4648,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1963,(R Z5545 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2729 53),(R Z6532 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z3935 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1346,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1346,Z1346⟩,⟨(R u57 Z2099 57),(R Z5762 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2942 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4185,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1495,Z5101,Z1495,Z1495⟩,⟨Z2342,Z6054,Z2342,Z2342⟩,⟨(R Z3261 u119 119),(R Z7292 u64 64),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3570,(R Z7688 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4515 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1817,Z5407,Z1817,Z1817⟩,⟨(R Z2584 u58 58),(R Z6362 u30 30),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u87 Z323 87),Z3763,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u120 (R u87 Z1218 87) 120),Z4691,(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨Z1995,Z5661,Z1995,Z1995⟩,⟨(R u53 Z2760 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4073 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1376,(R (R Z5001 u15 15) u79 79),Z1376,Z1376⟩,⟨(R u44 Z2193 44),Z5795,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u57 Z3013 57),(R (R Z6997 u30 30) u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4290,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1553,(R Z5149 u106 106),Z1553,Z1553⟩,⟨Z2401,Z6125,Z2401,Z2401⟩,⟨Z3341,(R Z7440 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3620,(R Z7727 u46 46),(R u68 Z161 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4557 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1860 68),Z5459,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2623,(R Z6434 u46 46),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z367 68),Z3805,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2027 u119 119),Z5691,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u53 Z2820 53),(R Z6638 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4093 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1395 32),(R (R Z5021 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2240 u108 108),Z5838,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,Z4336,Z882,Z882⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5178,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2432,Z6182,Z2432,Z2432⟩,⟨Z3390,Z7472,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3475,(R Z7561 u46 46),(R u65 Z20 65)⟩,⟨Z941,Z4390,Z941,Z941⟩,⟨Z1734,Z5357,Z1734,Z1734⟩,⟨Z2483,Z6262,Z2483,Z2483⟩⟩,⟨⟨(R u1 Z192 1),Z3689,(R Z7775 u64 64),(R u1 Z192 1)⟩,⟨Z1118,Z4600,Z1118,Z1118⟩,⟨Z1925,Z5525,Z1925,Z1925⟩,⟨(R u120 Z2698 120),Z6502,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3876,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z4954 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u120 Z2066 120),Z5737,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2930 121),(R Z6730 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4148,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1464,(R (R Z5056 u15 15) u79 79),Z1464,Z1464⟩,⟨(R Z2318 u46 46),(R Z5989 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3231,Z7241,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3527,(R Z7644 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z4490,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z5383,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6318,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z251,Z3733,(R Z7831 u64 64),Z251⟩,⟨(R u87 Z1169 87),Z4667,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1968,Z5553,Z1968,Z1968⟩,⟨(R u53 Z2736 53),(R Z6538 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4052 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1359,(R (R Z4973 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u121 Z2123 121),(R Z5769 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),Z6902,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4254,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1499,Z5107,Z1499,Z1499⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨(R u120 Z3298 120),(R (R Z7361 u30 30) u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3579,(R Z7695 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z4526,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u44 (R u4 Z1827 4) 44),Z5420,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨Z2601,Z6378,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z339 4),Z3780,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),Z4704,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2004,(R Z5666 u106 106),Z2004,Z2004⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6578,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4078 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1381,(R (R Z5005 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u44 Z2198 44),Z5801,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3037 121),(R Z7018 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4306,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1566,(R Z5155 u106 106),Z1566,Z1566⟩,⟨Z2406,Z6134,Z2406,Z2406⟩,⟨Z3355,(R Z7447 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3632,(R Z7739 u30 30),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z4563 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z5473,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2648,(R Z6446 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z378 68),Z3833,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z4915 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2032,Z5707,Z2032,Z2032⟩,⟨(R u120 Z2901 120),(R Z6652 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z618,(R (R Z4100 u15 15) u79 79),Z618,Z618⟩,⟨(R u60 Z1403 60),(R (R Z5027 u15 15) u79 79),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u44 Z2247 44),Z5852,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z892,Z4346,Z892,Z892⟩,⟨(R u1 Z1663 1),Z5316,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,(R Z6194 u30 30),Z2439,Z2439⟩,⟨Z3417,(R (R Z7485 u46 46) u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7586,(R u65 Z24 65)⟩,⟨(R u87 Z948 87),Z4398,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1744,Z5366,Z1744,Z1744⟩,⟨Z2490,Z6282,Z2490,Z2490⟩⟩,⟨⟨(R u65 Z207 65),Z3696,(R (R Z7793 u46 46) u64 64),(R u65 Z207 65)⟩,⟨Z1124,Z4619,Z1124,Z1124⟩,⟨(R Z1945 u46 46),(R Z5532 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2716 u124 124),(R Z6517 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,⟨Z1333,(R (R Z4958 u15 15) u79 79),Z1333,Z1333⟩,⟨(R u120 Z2072 120),Z5752,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2934 121),(R Z6835 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4152 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1472 u30 30),Z5081,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2322,Z6006,Z2322,Z2322⟩,⟨(R Z3235 u64 64),(R (R Z7256 u30 30) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,Z7654,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z4505,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,Z5391,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6338,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3739,(R Z7842 u64 64),(R u78 Z268 78)⟩,⟨(R (R u87 Z1180 87) u119 119),Z4671,(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z1974,Z5560,Z1974,Z1974⟩,⟨(R u117 Z2747 117),(R Z6546 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z522,(R (R Z4061 u15 15) u79 79),Z522,Z522⟩,⟨Z1366,(R (R Z4991 u15 15) u79 79),Z1366,Z1366⟩,⟨(R Z2131 u106 106),(R Z5777 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2999,(R Z6931 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z703 78),Z4272,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1534 78),Z5129,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2382,Z6094,Z2382,Z2382⟩,⟨Z3318,(R Z7396 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3594,Z7702,(R u4 Z148 4)⟩,⟨(R u53 Z1033 53),Z4536,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1834 4),Z5443,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R Z6398 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z346 4),Z3787,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1250 57),Z4730,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2010,Z5672,Z2010,Z2010⟩,⟨(R u117 Z2784 117),(R Z6600 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨Z1387,(R (R Z5011 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2230,Z5817,Z2230,Z2230⟩,⟨(R u121 Z3041 121),(R Z7031 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4314,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u87 Z1597 87),Z5163,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2413,(R Z6154 u46 46),Z2413,Z2413⟩,⟨Z3373,(R (R Z7452 u30 30) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3639,(R Z7745 u30 30),(R u68 Z169 68)⟩,⟨(R Z1097 u30 30),(R Z4568 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u53 Z1891 53),Z5480,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2661 u119 119),(R Z6454 u30 30),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4937 u15 15) u79 79),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2051 u56 56),(R Z5711 u106 106),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2905 120),(R Z6670 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4114 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z5031 u15 15) u79 79),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u44 Z2253 44),Z5868,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R (R Z7136 u30 30) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z899,Z4362,Z899,Z899⟩,⟨(R u65 Z1694 65),Z5320,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u79 79),(R Z6218 u46 46),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3425,Z7510,Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40618 ok40618)
