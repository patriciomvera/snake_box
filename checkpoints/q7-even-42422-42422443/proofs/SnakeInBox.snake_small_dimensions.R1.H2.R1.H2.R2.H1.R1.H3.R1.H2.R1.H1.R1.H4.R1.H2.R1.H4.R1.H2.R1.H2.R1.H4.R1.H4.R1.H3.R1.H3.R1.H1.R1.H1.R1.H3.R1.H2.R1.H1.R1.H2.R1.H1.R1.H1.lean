import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490127) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 113263388508236) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 7896161339924160348238) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 891813891356016662) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 7822203200455068467230) (lf 11745452171) (lf 11745452171)) (node (lf 5436448843) (lf 891816086956720188) (lf 5436448843) (lf 5436448843)) (node (lf 16040911055) (lf 792721501656055840) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 98964972896308) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 837764097012875308) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704738771141) (lf 675618015739559950) (lf 134704738771141) (lf 134704738771141)) (node (lf 1007675) (lf 7969840213335401267248) (lf 1007675) (lf 1007675))) (node (node (lf 10404224882845061103626) (lf 98967589650476) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105016045559963) (lf 7822257255745224917044) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389353549) (lf 828759098391920660) (lf 8389353549) (lf 8389353549)) (node (lf 3408159) (lf 972881979425620030) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 13825441870) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 1035944470044786772) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642343) (lf 972859989193064470) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797105876965343236) (lf 11543830572) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460059277) (lf 7822257243650597011486) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 8559955859918876213260) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 8560145022098342395936) (lf 958515) (lf 958515))) (node (node (lf 46732801122323) (lf 1035940071326973957) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 810743596478529582) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1153009475066789902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153061709118619838) (lf 96763332132912) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 18144022421519) (lf 102266258800686) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 98964368916532) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451415) (lf 140749837598740) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 1044953867785797712) (lf 3522861) (lf 3522861)))) (node (node (node (lf 122887) (lf 3359079) (lf 122887) (lf 122887)) (node (lf 1035923583082487942) (lf 139652339056726) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 8322416730) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007659) (lf 7010555466210603302938) (lf 1007659) (lf 1007659))) (node (node (lf 81605370651179753903570950) (lf 15435874309) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994343) (lf 8265105202209998159902) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 6936768482219049484300) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 828759099465662500) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 1144030862511161428) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 837765196524503086) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 846754801579950094) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 1044939579503476798) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798350) (lf 116560312827956) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 1008923970718318646) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 1153049057888632852) (lf 6510338129) (lf 6510338129)) (lf 3522871))) (node (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 1015920) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 846764697520144416) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 1044919782925385754) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 783720902088310828) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 8486285994806401679404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 891789697402585100) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 846767995719483430) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 95668115193886) (lf 2214797333) (lf 2214797333)) (node (lf 101716906541208) (lf 963865985285799982) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622493337) (lf 828744804740546580) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178773) (lf 140751985377368) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 15435874358) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 7896161328929044070458) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 720658410059857942) (lf 843875) (lf 843875)) (lf 3539267)))) (node (node (node (node (lf 548871) (lf 3260753) (lf 548871) (lf 548871)) (node (lf 801734203301724323) (lf 123158993305676) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13624729795) (lf 963883578277150798) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 1044936278686892054) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 6862999530218191224862) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 1044938474623098940) (lf 5167947789) (lf 5167947789)) (node (lf 16040714415) (lf 855785095008075808) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812127763) (lf 116557158711350) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 8265105209906579554348) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098997070630109380) (lf 7010456380421731205134) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2089087) (lf 855780691592855600) (lf 2089087) (lf 2089087))) (node (node (lf 102815008776339) (lf 113261241024556) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 7600977391653600460852) (lf 105015911276699) (lf 105015911276699)) (node (lf 1567305452923551820) (lf 792714903646765076) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3277089) (lf 891820483728162884) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 123159530176596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 116556555026516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642281) (lf 1153049058022850582) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743115) (lf 1089590) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 8265060166213724373022) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364581849158054887438) (lf 1153003977374351372) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811059) (lf 8560172043696106668064) (lf 811059) (lf 811059))) (node (node (lf 83418980840614172431630340) (lf 1144026464464650316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 954858784151748654) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 6936768483318561112078) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249059040) (lf 1153040263674527792) (lf 17249059040) (lf 17249059040))) (node (node (lf 52229017165839) (lf 117659421818926) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 102262634922038) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451359) (lf 855765298430066708) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457327) (lf 140753058463824) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3506535) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 983130) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1144037459111149664) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 846777895350665242) (lf 1941707) (lf 1941707))) (node (node (lf 113811198713999) (lf 917511) (lf 113811198713999) (lf 113811198713999)) (node (lf 91276186993368266130636814) (lf 86869740830750) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192721) (lf 792710505600253964) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566549) (lf 101166076264484) (lf 8389566549) (lf 8389566549))) (node (node (lf 118207768879251) (lf 7516930055) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 918829989548884014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 1153025967741452302) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 107764488323140) (lf 3293449) (lf 3293449))) (node (node (lf 88521357582479) (lf 126455917625396) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341871) (lf 117656066375734) (lf 8523341871) (lf 8523341871)) (node (lf 53332689952801) (lf 6936669408524805292054) (lf 53332689952801) (lf 53332689952801)) (lf 3473723))) (node (node (node (lf 1646727) (lf 3424627) (lf 1646727) (lf 1646727)) (node (lf 3154485291) (lf 6420241643651337650206) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 846773493613166640) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 8560027928508030550048) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 94566926385196) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 7600869300864496861228) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1153049057351761932) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 846777896827060272) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780631) (lf 112160789856286) (lf 10805780631) (lf 10805780631)) (node (lf 12416516248) (lf 95665028546606) (lf 12416516248) (lf 12416516248)) (node (lf 977398781112287384) (lf 8559964871516177481748) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293461) (lf 1153029269363392572) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 17046683702) (lf 6509830161) (lf 6509830161)) (node (lf 139650796044446) (lf 963872583160873018) (lf 139650796044446) (lf 139650796044446)) (node (lf 15906709669) (lf 7305658333195195957270) (lf 15906709669) (lf 15906709669)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3473751) (lf 548899) (lf 548899)) (node (lf 10773132748219717271556) (lf 13691224140) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 1035941172315209806) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1153024868766679062) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 918821190502891550) (lf 33538124849165) (lf 33538124849165)) (node (lf 129756131049668) (lf 17180680286) (lf 129756131049668) (lf 129756131049668)) (node (lf 13577312605488510992464) (lf 140749837697056) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 954865384510095418) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1035922479141044268) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 6493974567954688507918) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544365527102) (lf 1153025970023153712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102265185853586) (lf 123156845821996) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224218816401005428890) (lf 954862084565925940) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 846777894948012052) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 107758448410692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106501) (lf 3244381) (lf 106501) (lf 106501)) (node (lf 88858040197222780681601030) (lf 14228095060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1008923972597448790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 7010483408616565243930) (lf 909421) (lf 909421))) (node (node (lf 918813498284261508) (lf 13691297868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884109) (lf 918821193724297246) (lf 130304812884109) (lf 130304812884109)) (node (lf 130855776895174) (lf 720652911562194956) (lf 130855776895174) (lf 130855776895174)) (node (lf 2056437) (lf 87967239110688) (lf 2056437) (lf 2056437))) (node (node (lf 810731505810817156) (lf 113258624155726) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447603) (lf 95665028251694) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415255) (lf 1153018271159943182) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 855787295641944124) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915351) (lf 11677859886) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685099188) (lf 963883575726948406) (lf 12685099188) (lf 12685099188)) (node (lf 69825364353055) (lf 7969876226739257507860) (lf 69825364353055) (lf 69825364353055)) (lf 3375413))) (node (node (node (lf 204807) (lf 3391851) (lf 204807) (lf 204807)) (node (lf 7046832169) (lf 15033303136) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 139646433460336) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 140749837647898) (lf 1663147) (lf 1663147))) (node (node (lf 113811198828687) (lf 1015813) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 86869741076510) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 855785093665898508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 6936768496512700645414) (lf 2007221) (lf 2007221))) (node (node (lf 7895918115861830975622) (lf 8322416645) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 8486430111093989425198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048106303450790821912) (lf 1153030365788028942) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244301) (lf 972886383511928902) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031895) (lf 139650057355316) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705591) (lf 126452159529014) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 8559982887014198624278) (lf 53332287299617) (lf 53332287299617)) (lf 3277117))) (node (node (node (lf 1646725) (lf 3408249) (lf 1646725) (lf 1646725)) (node (lf 3959775267) (lf 7600833264370896437278) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 96763667791920) (lf 6107553867) (lf 6107553867)) (node (lf 7584210991) (lf 747685504442744864) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 918829990421299246) (lf 5436219409) (lf 5436219409)) (node (lf 3288719377) (lf 954857684640120876) (lf 3288719377) (lf 3288719377)) (node (lf 46734814781461) (lf 828743704826249230) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164312) (lf 972878686393663536) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 10603937822) (lf 12416393365) (lf 12416393365)) (node (lf 33539064422427) (lf 95665834033198) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087627) (lf 8559982885914686996500) (lf 6376087627) (lf 6376087627)) (node (lf 3227927) (lf 1044938474622943292) (lf 3227927) (lf 3227927))) (node (node (lf 88521290481808) (lf 117660227125306) (lf 88521290481808) (lf 88521290481808)) (node (lf 4094042145) (lf 1035930177198932026) (lf 4094042145) (lf 4094042145)) (node (lf 15906414757) (lf 7010555464011580047382) (lf 15906414757) (lf 15906414757)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 1335429) (lf 1335429)) (node (lf 11342749859) (lf 13825163342) (lf 11342749859) (lf 11342749859)) (node (lf 11953868503918762827780) (lf 963886876543598676) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1071984270166769830) (lf 1153025968278323222) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 13624369291) (lf 10603446277) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511147) (lf 1035914782559354910) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062962225558880396) (lf 6051198665889813790732) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312604388730732592) (lf 8560136014899087638560) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 954875280114745420) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 1035922480617537580) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 7231844330904412749838) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358887615) (lf 1153029268558086192) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18144022454295) (lf 11543740460) (lf 18144022454295) (lf 18144022454295)) (node (lf 4094124077) (lf 98963563429940) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001951) (lf 101165002522644) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 1153049061109858372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3277151) (lf 1155205) (lf 1155205)) (node (lf 127005338427555) (lf 126458199326806) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 117656066654294) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 1153009475872096282) (lf 909411) (lf 909411))) (node (node (lf 1171471) (lf 14362402902) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 8265069173412979130398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855776862350) (lf 738667310071709708) (lf 130855776862350) (lf 130855776862350)) (node (lf 2023603) (lf 1153040262600785952) (lf 2023603) (lf 2023603))) (node (node (lf 954862087250813060) (lf 116557158940756) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996995733) (lf 7600896323561772761134) (lf 103915996995733) (lf 103915996995733)) (node (lf 972895731106496662) (lf 972878684111962126) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3416479) (lf 1044938479991849020) (lf 3416479) (lf 3416479))) (node (node (lf 34636696838159) (lf 12080037940) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341815) (lf 1035944469373550646) (lf 4228341815) (lf 4228341815)) (node (lf 105785658228184424664121374) (lf 81370169344020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3359031))) (node (node (node (lf 598033) (lf 3285391) (lf 598033) (lf 598033)) (node (lf 15637749927) (lf 15435956326) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 846758100450377748) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 1153025968546758682) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842271574581174406) (lf 17046757502) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 7527055302971760164908) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 140749837533196) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 855785095410728998) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 8926494840) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 954858786836348974) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441764505) (lf 5903633724897170210836) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211535) (lf 12348801104) (lf 3211535) (lf 3211535))) (node (node (lf 855771900802187414) (lf 14227767350) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638307647519) (lf 7600977394952135344186) (lf 34638307647519) (lf 34638307647519)) (node (lf 140752589619360) (lf 6936696430122569564182) (lf 140752589619360) (lf 140752589619360)) (lf 3440961))) (node (node (node (lf 1384601) (lf 3506553) (lf 1384601) (lf 1384601)) (node (lf 12550774955) (lf 774706005648179230) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 12348842078) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 6936768493214165762080) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 95666438078510) (lf 10805715085) (lf 10805715085)) (node (lf 7583703085) (lf 94566321930284) (lf 7583703085) (lf 7583703085)) (node (lf 5704818709) (lf 5903633721598635327502) (lf 5704818709) (lf 5704818709)) (node (lf 1693419988130267224) (lf 7010609521500759752752) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14564139161) (lf 10604183582) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 963869282075590708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510305357) (lf 720657310548230164) (lf 6510305357) (lf 6510305357)) (node (lf 3162395) (lf 1153049060572987452) (lf 3162395) (lf 3162395))) (node (node (lf 1008894837821472912) (lf 12483166266) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 175926021586976) (lf 927853681746493516) (lf 175926021586976) (lf 175926021586976)) (node (lf 129757942939812) (lf 8560081966206000955414) (lf 129757942939812) (lf 129757942939812)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 116561923440716) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 954876378217087054) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 101165136740374) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 12550758563) (lf 783713204097630238) (lf 12550758563) (lf 12550758563)) (node (lf 5436448837) (lf 103360737443900) (lf 5436448837) (lf 5436448837)) (node (lf 16040911023) (lf 8560081971703559094304) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 98964972961844) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 918828889500385324) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311307415701) (lf 1153003977508569102) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089211) (lf 846773493277622320) (lf 2089211) (lf 2089211))) (node (node (lf 10404368998033136959498) (lf 11543167020) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103916399648923) (lf 837768492777685044) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402709) (lf 6936768486617095995412) (lf 8389402709) (lf 8389402709)) (node (lf 3178785) (lf 1153040264614051902) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 11611218085) (lf 139651802185806) (lf 11611218085) (lf 11611218085)) (node (lf 13758963909) (lf 1035944470581657684) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243913) (lf 1153040261929697302) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017446539126980612) (lf 11678031918) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 837756399626174494) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 5903633720499123699724) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 1153025968949411872) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 112159112429644) (lf 46732801155093) (lf 46732801155093)) (node (lf 837768498751226002) (lf 810743598760230958) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038939215151126) (lf 7305658328797149446158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118554302) (lf 1044931877553176624) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 34636831121431) (lf 112161863598126) (lf 34636831121431) (lf 34636831121431)) (node (lf 4094074925) (lf 98964368982068) (lf 4094074925) (lf 4094074925)) (node (lf 52232909938719) (lf 846758099175309332) (lf 52232909938719) (lf 52232909938719)) (node (lf 3359023) (lf 140751984590928) (lf 3359023) (lf 3359023)))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 15033172058) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 8322482266) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 792718202181648410) (lf 614443) (lf 614443))) (node (node (lf 81605370723245044590043142) (lf 15436144742) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 26941189316623) (lf 8486466131094915432478) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 7010555458514021908492) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 6936768495413189017636) (lf 8389599349) (lf 8389599349))) (node (node (lf 84022336846697872777953286) (lf 117656670568534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025317) (lf 9371783754641110941742) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 8560136005003482988558) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 140750240546878) (lf 3211529) (lf 3211529))) (node (node (lf 88521357615255) (lf 117659824472116) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228309023) (lf 1035945568885194806) (lf 4228309023) (lf 4228309023)) (node (lf 6510338081) (lf 5903651740395191353366) (lf 6510338081) (lf 6510338081)) (lf 3359035))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 15637815465) (lf 1015928) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 846766896543399972) (lf 15638012103) (lf 15638012103)) (node (lf 1941709) (lf 140747823890458) (lf 1941709) (lf 1941709))) (node (node (lf 3288473615) (lf 810742499852582956) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 783720901215895596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 76972122832908) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 1153024869840420902) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 98966650126366) (lf 5972893717) (lf 5972893717)) (node (lf 12416614568) (lf 963865985822670894) (lf 12416614568) (lf 12416614568)) (node (lf 1008925627905638600) (lf 6936651393026784149524) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195157) (lf 127555697705054) (lf 3195157) (lf 3195157))) (node (node (lf 2214846489) (lf 917558) (lf 2214846489) (lf 2214846489)) (node (lf 140200551866527) (lf 954865383100809274) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 8560009908611962896406) (lf 811075) (lf 811075)) (lf 3178821)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 126457528238156) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 113257214591054) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 140749837615126) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 7527082316872943042590) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827885064449117683724) (lf 140750105632828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712428351662) (lf 101165807829024) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 8926396470) (lf 10134659219) (lf 10134659219)) (node (lf 97318457376912) (lf 963864885774172204) (lf 97318457376912) (lf 97318457376912)) (node (lf 972894631594852500) (lf 693632414249074702) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544902529118) (lf 7969849220534656024624) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102815008776331) (lf 116559775957036) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 918833286070501428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567320846489043020) (lf 792714904586289172) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 3326241) (lf 891820484667686980) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1035945568885227606) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 6493974574551758274586) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112711552835723) (lf 1105974) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812916909) (lf 8486421095098641645598) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644899552838074382) (lf 6493974566855176880140) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 679987) (lf 891800692518862880) (lf 679987) (lf 679987))) (node (node (lf 10182981059645284720644) (lf 954876379626373198) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11363716799950764785700) (lf 95663551856686) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 119311441748119) (lf 7010555459613533536270) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249059040) (lf 1044931877553291312) (lf 17249059040) (lf 17249059040))) (node (node (lf 52231030448159) (lf 11677679662) (lf 52231030448159) (lf 52231030448159)) (node (lf 11658900734477227950124) (lf 102262903357494) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 69825364418639) (lf 8560145015501272629268) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522863) (lf 140751984640088) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3260777) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 1015898) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 126452159610982) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 855785094605422618) (lf 1941675) (lf 1941675))) (node (node (lf 96217938911371) (lf 1106032) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 1035914783230836766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461298487368) (lf 792710506539778060) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8389566517) (lf 140749837729828) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171548823) (lf 8926462042) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 7822347324439237607470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 7305793436785970806798) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 1044942878038360132) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282391) (lf 12080513076) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341855) (lf 126450683035702) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 7010456384819777716246) (lf 6510288977) (lf 6510288977)) (lf 3506491))) (node (node (node (lf 1187973) (lf 3539315) (lf 1187973) (lf 1187973)) (node (lf 3959791659) (lf 774706000950558750) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1130506872374657072) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1153011675298037792) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 94566926483500) (lf 5435957261) (lf 5435957261)) (node (lf 3288719405) (lf 810742496966901804) (lf 3288719405) (lf 3288719405)) (node (lf 5973385299) (lf 5534689832924518449166) (lf 5973385299) (lf 5973385299)) (node (lf 17114783975) (lf 855785096081817648) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 113260301500446) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 95665833852974) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627905540248) (lf 6493947549655459119124) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326229) (lf 891816085681651772) (lf 3326229) (lf 3326229))) (node (node (lf 10625756950164884619280) (lf 112162668904506) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4228358193) (lf 102262098313274) (lf 4228358193) (lf 4228358193)) (node (lf 16443580613) (lf 1153012774138593302) (lf 16443580613) (lf 16443580613)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 139651667968076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 113258020077646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 855766397941694486) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 927828389891850270) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713499443340) (lf 5903597691702104670220) (lf 112713499443340) (lf 112713499443340)) (node (lf 13577312605488510992432) (lf 7305757417884556427296) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 102263507877946) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 94565516918828) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070629994644) (lf 828750301896114190) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 115457101795695841518534718) (lf 882802289357127728) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 102265185853578) (lf 126455380754476) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227823600260169882) (lf 954862085371232308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034719) (lf 855785094202769428) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309861) (lf 1044942872669454404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3342685) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1035945569556414550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 720660608143589402) (lf 893027) (lf 893027))) (node (node (lf 7527046280383705464964) (lf 13825531982) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 7822347315643144585246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813011087502) (lf 720652912501719052) (lf 113813011087502) (lf 113813011087502)) (node (lf 2007251) (lf 1044923081460154400) (lf 2007251) (lf 2007251))) (node (node (lf 954846693886673028) (lf 963886877416013908) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973740197) (lf 95665565122606) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 855785093800116238) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 882808893406216252) (lf 3195139) (lf 3195139))) (node (node (lf 34636696870927) (lf 11677925422) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685099180) (lf 113257214492726) (lf 12685099180) (lf 12685099180)) (node (lf 105785658228184424664186958) (lf 882786897133862932) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3391797))) (node (node (node (lf 204805) (lf 3457387) (lf 204805) (lf 204805)) (node (lf 11342766245) (lf 15033368672) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 138001326563388) (lf 5436416069) (lf 5436416069)) (node (lf 1126030764565676202) (lf 8560136011600552755226) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 6420178585566483398790) (lf 1089660) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 6641611587432091074604) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 882806691430170636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16443416757) (lf 792724800190939174) (lf 16443416757) (lf 16443416757))) (node (node (lf 963853893275631750) (lf 8926494832) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 927837188803641390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297449857048) (lf 140747018469390) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260685) (lf 108863999950918) (lf 3260685) (lf 3260685))) (node (node (lf 105014032031887) (lf 12482723894) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 8322416694) (lf 34638576082975) (lf 34638576082975)) (node (lf 141302345441441) (lf 1153006177068728342) (lf 141302345441441) (lf 141302345441441)) (lf 3350935))) (node (node (node (lf 1253521) (lf 3424633) (lf 1253521) (lf 1253521)) (node (lf 3959775243) (lf 8486276979910565527582) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 140754334122032) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 8560036935707285307424) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 927837189676056622) (lf 9731956877) (lf 9731956877)) (node (lf 7583703087) (lf 963864884029079596) (lf 7583703087) (lf 7583703087)) (node (lf 5973385285) (lf 7010429358823966933006) (lf 5973385285) (lf 5973385285)) (node (lf 1693419988264583272) (lf 101166881685552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14563877013) (lf 123155906297886) (lf 14563877013) (lf 14563877013)) (node (lf 32439015923739) (lf 95665834098734) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087579) (lf 6493974571253223391252) (lf 6376087579) (lf 6376087579)) (node (lf 3277079) (lf 140750105477180) (lf 3277079) (lf 3277079))) (node (node (lf 1008894837821472912) (lf 12482986042) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 175926021685296) (lf 102262903799866) (lf 175926021685296) (lf 175926021685296)) (node (lf 16443285669) (lf 7305703369191469744150) (lf 16443285669) (lf 16443285669)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 123159127523406) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1008922871206723668) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108013067185733798) (lf 82469680971798) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7453250302387237781643) (lf 10604290078) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 86869472100382) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756131000460) (lf 6493920523659648335884) (lf 129756131000460) (lf 129756131000460)) (node (lf 974965) (lf 1153024869437767712) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 963882479369502796) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 94566322405420) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 720654011073822734) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388927) (lf 891809488611885104) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18144022454287) (lf 139649520484396) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389107771) (lf 98964368736308) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701903) (lf 972878684514615316) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 140750776565830) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 783718705347707014) (lf 14362214486) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023044291) (lf 123153624596570) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 1153012774407028762) (lf 909387) (lf 909387))) (node (node (lf 43432789811215) (lf 1089626) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 7896161313535881281566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071970524325265550) (lf 1153011673955860492) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056403) (lf 1044923081460269088) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 116555749425159) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 7822257252446690033710) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068054) (lf 101164599984142) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 140750106329148) (lf 3514795) (lf 3514795))) (node (node (lf 52228882882575) (lf 102266661453876) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341807) (lf 116555749425206) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424395685918) (lf 1044916484390387732) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408183))) (node (node (node (lf 335897) (lf 3375473) (lf 335897) (lf 335897)) (node (lf 11879653541) (lf 15436021862) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 846759199962005526) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 84668704227354) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842271574514024582) (lf 918821190502694917) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 7600842279266732589100) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 846753701128798220) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 101166210482214) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 139646903238776) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544503578646) (lf 963865983809404974) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 6051207677487115059220) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244303) (lf 127555697705040) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802187406) (lf 14362001462) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 69823216672815) (lf 918836586081779770) (lf 69823216672815) (lf 69823216672815)) (node (lf 17181712544) (lf 7010483406417541988374) (lf 17181712544) (lf 17181712544)) (lf 3473729))) (node (node (node (lf 1646745) (lf 3539321) (lf 1646745) (lf 1646745)) (node (lf 11611234443) (lf 6641611579735509680158) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 17181376611) (lf 13893197963) (lf 13893197963)) (node (lf 8523735087) (lf 7010555469509138186272) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 95666438111278) (lf 11879456909) (lf 11879456909)) (node (lf 7583703081) (lf 7822257251347178405932) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530437) (lf 6493929531958414721038) (lf 119311307530437) (lf 119311307530437)) (node (lf 1024123) (lf 7231970450385677025328) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 10604216350) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 98962086740020) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402715) (lf 8560009907512451268628) (lf 8389402715) (lf 8389402715)) (node (lf 3195163) (lf 891817186132803646) (lf 3195163) (lf 3195163))) (node (node (lf 123156108083344) (lf 12483231802) (lf 123156108083344) (lf 123156108083344)) (node (lf 175925887369248) (lf 954875278705459276) (lf 175925887369248) (lf 175925887369248)) (node (lf 134155989450916) (lf 1153018271696814102) (lf 134155989450916) (lf 134155989450916)) (lf 3359055))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 117661435084876) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 8486466157483194499150) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 972878684648833046) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 12550758539) (lf 783713204634501150) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 972880880249536572) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 1153018272367902752) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 98964368424965) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 918828890305691692) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704738771093) (lf 5903651735997144842254) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056379) (lf 8560136023695180660784) (lf 2056379) (lf 2056379))) (node (node (lf 10404369013426501148690) (lf 102266124582956) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916399583387) (lf 8264979113515059462196) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402701) (lf 7010555462912068419604) (lf 8389402701) (lf 8389402701)) (node (lf 3211553) (lf 1044939574134685758) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 12148088997) (lf 117661971955796) (lf 12148088997) (lf 12148088997)) (node (lf 14295834821) (lf 1035944470850093140) (lf 14295834821) (lf 14295834821)) (node (lf 62129454243881) (lf 1044917583902130198) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797121270128132100) (lf 11678048302) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390243469) (lf 837756400431480862) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 6493929530858903093260) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 882793493264105504) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 112159112495180) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 837765192095285294) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 1153012773601722382) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1148555360443678910) (lf 140749300170800) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 52229017165847) (lf 113261375242286) (lf 52229017165847) (lf 52229017165847)) (node (lf 8389107765) (lf 954865381221548086) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451407) (lf 8560136008302017871892) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408175) (lf 127550328914000) (lf 3408175) (lf 3408175)))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 15435874394) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 139646433460314) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 792718203121172506) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113809185431691) (lf 917509) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637904994319) (lf 963857189192777758) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 7231916387398939181068) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131093) (lf 1153018272636338212) (lf 8121131093) (lf 8121131093))) (node (node (lf 84023517438318590189256710) (lf 7516930053) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025301) (lf 7600977388355065577518) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 1153024868229808142) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 107764488208452) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615247) (lf 12080332852) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341879) (lf 117655261069366) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 6493947550754970746902) (lf 53332690018385) (lf 53332690018385)) (lf 3391803))) (node (node (node (lf 1253511) (lf 3359091) (lf 1253511) (lf 1253511)) (node (lf 15637881001) (lf 17046683768) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 846767996055027750) (lf 14564270277) (lf 14564270277)) (node (lf 1941677) (lf 1153049058291286042) (lf 1941677) (lf 1941677))) (node (node (lf 5435957263) (lf 918828890909671468) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 783720901484331052) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 140746884251660) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1153025969352065062) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 10603642910) (lf 5972959257) (lf 5972959257)) (node (lf 12416614552) (lf 963865986091106350) (lf 12416614552) (lf 12416614552)) (node (lf 8265118743802991411352) (lf 7010438369321756573716) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3227925) (lf 17181376606) (lf 3227925) (lf 3227925))) (node (node (lf 2214846481) (lf 983094) (lf 2214846481) (lf 2214846481)) (node (lf 140200551768223) (lf 954865383637680186) (lf 140200551768223) (lf 140200551768223)) (node (lf 811043) (lf 1153009475603660822) (lf 811043) (lf 811043)) (lf 3195205)))) (node (node (node (node (lf 286731) (lf 3359063) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 13691125836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 113258019897422) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 846759198686937110) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 810734801861902366) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 140750105829436) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722499121) (lf 101165807943712) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403094675) (lf 8926494774) (lf 10403094675) (lf 10403094675)) (node (lf 97318323159184) (lf 963864886311043116) (lf 97318323159184) (lf 97318323159184)) (node (lf 1098997070630109332) (lf 8559982882616152113166) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14093884496544902529086) (lf 855780692532379696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 837756402512576650) (lf 117659287601196) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150620029082) (lf 918833287546896436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 8560081965106489327636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 14227996756) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 117656066408534) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 828750302701420570) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552868493) (lf 12483338298) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 918821192918990878) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 828750301761896460) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395718072385586) (lf 8560181050895361425440) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136283283) (lf 1008919575154917454) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716799950764785684) (lf 1008901980485500974) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804250415303) (lf 792711605111881742) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249059040) (lf 140749300285488) (lf 17249059040) (lf 17249059040))) (node (node (lf 17044242358287) (lf 123156980039726) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 1144016568389681206) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232641437727) (lf 7305793440084505690132) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260721) (lf 1153049062452035672) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3342697) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 17046683738) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 126452159676518) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 972878684917268506) (lf 1958091) (lf 1958091))) (node (node (lf 113810124955787) (lf 1089656) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 1035914784036143134) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553310987325458780586000) (lf 1153018271025725452) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852433461) (lf 1153024869706203172) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 139646903238746) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 7896134300734210031662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 882783597659455502) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 140750643200068) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282383) (lf 12080578612) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148527) (lf 7516930102) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288929) (lf 693636811356061718) (lf 6510288929) (lf 6510288929)) (lf 3522875))) (node (node (node (lf 1253509) (lf 3252619) (lf 1253509) (lf 1253509)) (node (lf 3959808043) (lf 6862963501421172195358) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 855780692867924016) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 6494001599448057430048) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 810743599364210734) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 810742499248603180) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369429) (lf 5903624714399380570126) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783959) (lf 882806693846089776) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 116558836432926) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 1008901981559586862) (lf 1531963) (lf 1531963)) (node (lf 1008925627771322520) (lf 828747003763834900) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162391) (lf 1153030368875036732) (lf 3162391) (lf 3162391))) (node (node (lf 123705863954585) (lf 113262180548666) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228358177) (lf 102262903619642) (lf 4228358177) (lf 4228358177)) (node (lf 16443580581) (lf 828759098526138390) (lf 16443580581) (lf 16443580581)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1138821) (lf 1138821)) (node (lf 10773132750418941878276) (lf 116562057658446) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 11953832472922519257092) (lf 113258020143182) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365787996358) (lf 855766398881218582) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 954849988058726430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 639588118269378572) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 846764696245076000) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 1144016568860000314) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 94566322225196) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 6936696425724523053070) (lf 1761367) (lf 1761367)) (node (lf 141304358953199) (lf 882802290296651824) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 102264984453258) (lf 11543642156) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548349) (lf 963869282344288308) (lf 1548349) (lf 1548349)) (node (lf 53332690001999) (lf 882806691967041556) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326245) (lf 140750642348100) (lf 3326245) (lf 3326245)))) (node (node (node (lf 303109) (lf 3162463) (lf 303109) (lf 303109)) (node (lf 88859811120685952419553286) (lf 14362034262) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 1035945570361720918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007725) (lf 720660609083113498) (lf 1007725) (lf 1007725))) (node (node (lf 918828891447050372) (lf 14228168788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 7896134291938117009438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071970524325265550) (lf 8560009903114404757516) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007219) (lf 140748226428960) (lf 2007219) (lf 2007219))) (node (node (lf 7822230218758660702340) (lf 116557158760532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 95665833558062) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 891813890819145742) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 103366441697340) (lf 3260675) (lf 3260675))) (node (node (lf 52228882915343) (lf 11677958190) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685050028) (lf 113258019799094) (lf 12685050028) (lf 12685050028)) (node (lf 105784551419033653416149022) (lf 891794095449096212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424565))) (node (node (node (lf 204817) (lf 3506539) (lf 204817) (lf 204817)) (node (lf 11879653543) (lf 15033401440) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 846753702403866636) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1153024869035114522) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 1015815) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 783720896786710572) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 101164465651724) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1153018272770555942) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664902) (lf 8322416647) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638307680295) (lf 954858786031042606) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509781) (lf 140747018584078) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326221) (lf 140750777417798) (lf 3326221) (lf 3326221))) (node (node (lf 105014031999119) (lf 13690830902) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 8322482230) (lf 69823216705583) (lf 69823216705583)) (node (lf 17181712600) (lf 6493974572352735019030) (lf 17181712600) (lf 17181712600)) (lf 3375425))) (node (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 11745468587) (lf 774706004842872862) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 103366441852988) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 1153012774809681952) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 1035923580733145134) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672361) (lf 94564040228908) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973385237) (lf 8559955861018387841038) (lf 5973385237) (lf 5973385237)) (node (lf 1693419988264583256) (lf 1044936280431722544) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416458905) (lf 126454441230366) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 1144009971320422446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825607806998102042) (lf 828750302298767380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293463) (lf 1153040264479834172) (lf 3293463) (lf 3293463))) (node (node (lf 123156108132504) (lf 123157785346106) (lf 123156108132504) (lf 123156108132504)) (node (lf 175926021685280) (lf 102262903865402) (lf 175926021685280) (lf 175926021685280)) (node (lf 134156258181316) (lf 792716003158392854) (lf 134156258181316) (lf 134156258181316)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3293529) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 13825343566) (lf 11611185315) (lf 11611185315)) (node (lf 13758931139) (lf 116556286345300) (lf 13758931139) (lf 13758931139)) (node (lf 1108016365720617126) (lf 1044917583902015510) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 10603446279) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 86869740535838) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 7231790286609372577804) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 855771895499833376) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 112159112249420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 94566322470956) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 720654012013346830) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118619886) (lf 891809489551409200) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 34636831121435) (lf 98967723868206) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504365) (lf 1008905280899776564) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332689936415) (lf 101165002637332) (lf 53332689936415) (lf 53332689936415)) (node (lf 3375405) (lf 140750776680518) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 14362280022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 126451354222682) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 828759098794573850) (lf 909355) (lf 909355))) (node (node (lf 43433863667727) (lf 1106010) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 954849990474891294) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 1153012773467504652) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 140748226543648) (lf 1728691) (lf 1728691))) (node (node (lf 30238650327059) (lf 116557159006292) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447589) (lf 837765195719196718) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 140749837549582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 104465953325118) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431767) (lf 112162266251316) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228341791) (lf 116556286296118) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 140747421122580) (lf 1843297) (lf 1843297)) (lf 3424567))) (node (node (node (lf 598041) (lf 3408241) (lf 598041) (lf 598041)) (node (lf 12416524453) (lf 15436054630) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 846761398985261082) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 140747823775770) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 954849991347306526) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 7895990184446622285868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 1153024868095590412) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 1044936279760633894) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 139646903238780) (lf 2214797335) (lf 2214797335)) (node (lf 11437512784544503480342) (lf 8265105211006091182126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622509721) (lf 6124994653782087483412) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260687) (lf 17181376592) (lf 3260687) (lf 3260687))) (node (node (lf 855771900802154638) (lf 737334) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216672799) (lf 7822347331036307374138) (lf 69823216672799) (lf 69823216672799)) (node (lf 140752589619360) (lf 7231844335302459260950) (lf 140752589619360) (lf 140752589619360)) (lf 3522881))) (node (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 11745452195) (lf 7527055295275178770462) (lf 11745452195) (lf 11745452195)) (node (lf 927853687049044106) (lf 855787289937690684) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449731119) (lf 7305703374689027883040) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879587985) (lf 1144009971790233646) (lf 11879587985) (lf 11879587985)) (node (lf 7583703057) (lf 8264979109117012951084) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530389) (lf 828744804337893390) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040507) (lf 7305757426680649449520) (lf 1040507) (lf 1040507))) (node (node (lf 50031738740763) (lf 139648580960286) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559987) (lf 98964368441396) (lf 105016045559987) (lf 105016045559987)) (node (lf 6107603021) (lf 738671708118220820) (lf 6107603021) (lf 6107603021)) (node (lf 3244315) (lf 1153030369009254462) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 12483264570) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 954875279510765644) (lf 1597507) (lf 1597507)) (node (lf 134156257886372) (lf 846777895082229782) (lf 134156257886372) (lf 134156257886372)) (lf 3440975))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 12013887651) (lf 13690945612) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 963883577471844430) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 101165136855062) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812062219) (lf 3441021) (lf 1812062219) (lf 1812062219)) (node (lf 6862972516324592599178) (lf 783713204902936606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448781) (lf 103360737558588) (lf 5436448781) (lf 5436448781)) (node (lf 17114718383) (lf 846777895753318432) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570207763) (lf 98964972994612) (lf 5570207763) (lf 5570207763)) (node (lf 97318457409704) (lf 927836089560449068) (lf 97318457409704) (lf 97318457409704)) (node (lf 134704470204565) (lf 6493947546356924235790) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347516) (lf 1153024870511509552) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404369013426501148682) (lf 112161729380396) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105015911276715) (lf 837768495059386420) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389304397) (lf 7305703368091958116372) (lf 8389304397) (lf 8389304397)) (node (lf 3244321) (lf 140750239809598) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 14227816532) (lf 12148121765) (lf 12148121765)) (node (lf 14295867589) (lf 116556554960980) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642313) (lf 140747555454998) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797121270329483268) (lf 12080701492) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304007577765) (lf 7600977379558972555294) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 8559964867118130970636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974899) (lf 882793494203629600) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 112159112527948) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 29140480991253) (lf 927837185984872494) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038389123694614) (lf 828759097989267470) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105598) (lf 972874282844225584) (lf 2105598) (lf 2105598))) (node (node (lf 34636831121423) (lf 116559910174766) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389107757) (lf 102262098051126) (lf 8389107757) (lf 8389107757)) (node (lf 52232909873183) (lf 1153024868632461332) (lf 52232909873183) (lf 52232909873183)) (node (lf 3440943) (lf 17180639312) (lf 3440943) (lf 3440943)))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 917594) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 123153624727648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 1153018271965249562) (lf 1958125) (lf 1958125))) (node (node (lf 113810124972175) (lf 1089648) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770711055) (lf 86868935524382) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 7305703363693911605260) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131061) (lf 855785095276511268) (lf 8121131061) (lf 8121131061))) (node (node (lf 84023517546404981246148614) (lf 8926396506) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 7896125293534955274286) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 855762000834707470) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 972885284000301124) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282395) (lf 123157382692916) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228243487) (lf 117655797940278) (lf 4228243487) (lf 4228243487)) (node (lf 53332690018337) (lf 828747003898052630) (lf 53332690018337) (lf 53332690018337)) (lf 3440955))) (node (node (node (lf 1384583) (lf 3391859) (lf 1384583) (lf 1384583)) (node (lf 1400875) (lf 17046683772) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 101166881726512) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 828752502127362080) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 954857687928700972) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 7527082324569524437036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 963886882651390098) (lf 140746884366348) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986798647) (lf 891803991993270310) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893333) (lf 102265185058846) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 1035923578652672046) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627905638552) (lf 675621313334919188) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277077) (lf 1153025970828460092) (lf 3277077) (lf 3277077))) (node (node (lf 6509830175) (lf 1015862) (lf 6509830175) (lf 6509830175)) (node (lf 105015844126878) (lf 954865383906115642) (lf 105015844126878) (lf 105015844126878)) (node (lf 15906709701) (lf 828752501456273430) (lf 15906709701) (lf 15906709701)) (lf 3227973)))) (node (node (node (node (lf 548875) (lf 3424599) (lf 548875) (lf 548875)) (node (lf 10773096719422698307588) (lf 13691191372) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 945866985711370435) (lf 1008919573745631310) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 128108608413863) (lf 8560136009401529499670) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 810734802667208734) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 140754334220348) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 1044936279357980704) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 139646903238710) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 963864886579478572) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1153006176531857422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902398014) (lf 8560145030894435418160) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86871821664394) (lf 11543461932) (lf 86871821664394) (lf 86871821664394)) (node (lf 9224227824150619963546) (lf 7896134304032744914996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034767) (lf 1153018271562596372) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 972885277557784644) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3195229) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 14228062292) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1008923971792142422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541313192) (lf 6936696432321592819738) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 774698310208405636) (lf 12483354682) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 918821193455861790) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 6936696424625011425292) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023669) (lf 1153030366995988512) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 113258624057422) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 1035923578652377134) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 792711606051405838) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105568) (lf 1153049059767681072) (lf 2105568) (lf 2105568))) (node (node (lf 34636696870935) (lf 126455514972206) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916332548268) (lf 954876376337989686) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364418591) (lf 882786896194338836) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309873) (lf 140753058463838) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 126458870415456) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 8322482288) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 101165405290522) (lf 1958059) (lf 1958059))) (node (node (lf 113811198697611) (lf 1106040) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122137102) (lf 86869741010974) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901350691461298487312) (lf 846777894411141132) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 828759099599880230) (lf 2007253) (lf 2007253))) (node (node (lf 711652314142883974) (lf 126452763590758) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002839869819446395028) (lf 927837186790375470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 882783598598979598) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195149) (lf 108863999836230) (lf 3195149) (lf 3195149))) (node (node (lf 87421577519247) (lf 12080611380) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576148511) (lf 8322236470) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510223393) (lf 693636812295585814) (lf 6510223393) (lf 6510223393)) (lf 3244349))) (node (node (node (lf 1384581) (lf 3375481) (lf 1384581) (lf 1384581)) (node (lf 3154468875) (lf 7527046288075924013086) (lf 3154468875) (lf 3154468875)) (node (lf 6107537483) (lf 855780694478536752) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 828753601639006240) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 95666437537838) (lf 5436088337) (lf 5436088337)) (node (lf 3288719401) (lf 927836086473244716) (lf 3288719401) (lf 3288719401)) (node (lf 5704933397) (lf 6493920524759159963662) (lf 5704933397) (lf 5704933397)) (node (lf 16577781975) (lf 101166881570864) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 117658348077086) (lf 10805780629) (lf 10805780629)) (node (lf 33539064487963) (lf 1035923580129165358) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376087635) (lf 693635711844433940) (lf 6376087635) (lf 6376087635)) (node (lf 3211543) (lf 103360401899580) (lf 3211543) (lf 3211543))) (node (node (lf 123705863954577) (lf 116560715481146) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228259873) (lf 1008908579434659898) (lf 4228259873) (lf 4228259873)) (node (lf 15637979301) (lf 6936768487716607623190) (lf 15637979301) (lf 15637979301)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 117661569302606) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953868501719538221060) (lf 963886876006727764) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365787996326) (lf 8560145016600784257046) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 86867458834462) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756131049612) (lf 1152999579327774732) (lf 129756131049612) (lf 129756131049612)) (node (lf 13577312605488242360368) (lf 846764697184600096) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161207443) (lf 927853682350473292) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 1008900882853265452) (lf 3691405347) (lf 3691405347)) (node (lf 48934106587159) (lf 7010483402019495477262) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304358953151) (lf 8560172052492199690288) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1302559) (lf 11543707692) (lf 1302559) (lf 1302559)) (node (lf 4094124085) (lf 8486466143189543338036) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 891813891221798932) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 8560262135479863541828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3244383) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 123159664394326) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486189767) (lf 117656066588758) (lf 127007486189767) (lf 127007486189767)) (node (lf 892971) (lf 8560009910810986151962) (lf 892971) (lf 892971))) (node (node (lf 918828891648401540) (lf 14228185172) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 927828390697353246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130855776895118) (lf 1153009474932572172) (lf 130855776895118) (lf 130855776895118)) (node (lf 2023635) (lf 972865486751203360) (lf 2023635) (lf 2023635))) (node (node (lf 954862087049461892) (lf 116555749425157) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996995749) (lf 1144009971319881774) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270019068102) (lf 101164599869454) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293443) (lf 103366441812028) (lf 3293443) (lf 3293443))) (node (node (lf 52231030431771) (lf 139649654702126) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564735) (lf 963886874261880886) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664186910) (lf 8560181044298291658772) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3522869))) (node (node (node (lf 335889) (lf 3539307) (lf 335889) (lf 335889)) (node (lf 12416524455) (lf 139653010145376) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 846754801915494414) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 855768597904474138) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 1106044) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 6862972516317008347180) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 1044936278015803404) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 846777896155971622) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191810515078) (lf 139646903238768) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 954858786567913518) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764553) (lf 1153049057485979662) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162383) (lf 118759604551760) (lf 3162383) (lf 3162383))) (node (node (lf 720663361889681550) (lf 13825065014) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705567) (lf 139646433427510) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101264032) (lf 828750302432985110) (lf 15101264032) (lf 15101264032)) (lf 3408193))) (node (node (node (lf 1646737) (lf 3473785) (lf 1646737) (lf 1646737)) (node (lf 11611234467) (lf 774706005379743774) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 104465953480766) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 828759099197227040) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 95666438012974) (lf 11879456911) (lf 11879456911)) (node (lf 3288702993) (lf 1035922479140749356) (lf 3288702993) (lf 3288702993)) (node (lf 48933972254741) (lf 5682272792713718054926) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264484952) (lf 140749837828144) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14563942553) (lf 10604118046) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 837768490630168628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305365) (lf 720657309608706068) (lf 6510305365) (lf 6510305365)) (node (lf 3326231) (lf 140750105591868) (lf 3326231) (lf 3326231))) (node (node (lf 123156108132496) (lf 126456320278586) (lf 123156108132496) (lf 123156108132496)) (node (lf 1441185969645944864) (lf 1144016568390189114) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 134156258181284) (lf 792716004097916950) (lf 134156258181284) (lf 134156258181284)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 13825409102) (lf 12148056227) (lf 12148056227)) (node (lf 14295802051) (lf 116556554780756) (lf 14295802051) (lf 14295802051)) (node (lf 1908841) (lf 140747555340310) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 10604306462) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 7527109338470707314718) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784583) (lf 666609716033650700) (lf 52232238784583) (lf 52232238784583)) (node (lf 958547) (lf 855771896439357472) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 1008918475643289676) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1144008871808827436) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 8560009904213916385294) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099734106302) (lf 1153030368069730352) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 52229017165851) (lf 11677384750) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 1035926878664048692) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938767) (lf 1044936278552674324) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457325) (lf 1153049061244076102) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 1035920284480454790) (lf 14362312790) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7896134315035445444742) (lf 126452159529050) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 6936768489915630878746) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 15033491552) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 954849990743326750) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 828759097855049740) (lf 62127843434573) (lf 62127843434573)) (node (lf 1126035163149123762) (lf 1153049058693939232) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 47830836371475) (lf 116557159039060) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447573) (lf 837765196256067630) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 846754800640425998) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3383707) (lf 104465953439806) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431759) (lf 113261777895476) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341883) (lf 116556554731574) (lf 8523341883) (lf 8523341883)) (node (lf 6510338137) (lf 1044916484390502420) (lf 6510338137) (lf 6510338137)) (lf 3473719))) (node (node (node (lf 598057) (lf 3441009) (lf 598057) (lf 598057)) (node (lf 15637749925) (lf 983152) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 792721501991600160) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 972862188216320026) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 86870345089054) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 783720899202629676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 1153029266142167052) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 140749837746214) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 94568603549726) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 8486466139891008454702) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622493385) (lf 6493929535256949604372) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326223) (lf 118759604600920) (lf 3326223) (lf 3326223))) (node (node (lf 855771350710796430) (lf 15033172022) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911243935) (lf 927843786141843514) (lf 105015911243935) (lf 105015911243935)) (node (lf 140752589619360) (lf 720658409120333846) (lf 140752589619360) (lf 140752589619360)) (lf 3547567))) (node (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 7600842271570151194654) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 882808887701962812) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 792721500716531744) (lf 17114718439) (lf 17114718439))) (node (node (lf 792721505079378060) (lf 98964972421172) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 91882494582086001678942224) (lf 837764096207568940) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 7010438366023221690382) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 846773492338098224) (lf 1007707) (lf 1007707))) (node (node (lf 50031738707987) (lf 95669054717996) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559979) (lf 7527109350565335220276) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389353557) (lf 8560027921910960783380) (lf 8389353557) (lf 8389353557)) (node (lf 3277083) (lf 104459913527358) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1035940071327088716) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 855785094336987158) (lf 1892455) (lf 1892455)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p33847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34e02480d281ab012406a40b3807202ca05bc039016d04d601d8134829f012c0a74cbb807604e2114c03d045110a601f842887171c141c5438d8e0a0e321c7c705071d0e46382839087531bec1d4428f8df643c2145c28f051632ea398c73100254406069809321ff02543294e238a92388a87ed0fd05e60be457250fd96e20bac58d50fb8886102c35f50f9850a0a0c35f84e389c6139401650f78052008423e50f588121102879c09501a943c637f870117d943be6a482c31dc943b62cd8591181943ae0bb81faa1c3438450850e982f20d82873c473096d43966a38f7f09423dea871c01d003e063a870ca310afa292a86fc97b03ce29523e1c5e10cee1b9c11786048e1b1bec386473f8e7e1f0a86ec58111751c1e37d87068f3f218c3cf50db8ef2060286cc22f1db1406e13690949f8b09b47e2470d8e0e406c38647ff90c61ffa86bc5a10e15435644587dd07e5416637d90590e0d434e189832aa1a3426c86650cf84d60e6484a50cd86220d62865c7a90f911e8e44787a2a183430403050c98c9e0ada863cfd10fa9211642288750ff942a633986028e8b21b43a280608f17202c0f587d30f15083603090a90419431640a876d90fa1db2856c1752159219e44288670d5942ce0f590b30ee1430e40b876390fe1d8a860d0b10e8542fe0818144a17b15cc564474f82da053a0c3c1870e9d2df6189831516f942ee1ad88930f7b21d43de486990ea21a435647b3910a1eca40cc86d103142e63c1875790fa1d5a85bc1eb216b2064859c86d0f0d429685990a5185942ce2d085ab181942c643f874ea15f05dc856c0fd00fd42ae030820f21531e3c3a1474780c21d1c40d50a7903221b4403479190da1e427dacfb507e5064e0bc807e8323064c0108190a14b169460447cd84d60e841bc451386f21f342ba450b8a161acc28950a38816100c284482b86420c7c82547cd8f9a1f7c41550a18e061bac33f871ea13f1c041e89060901f21d44074801907e2002428c66d0b421b84428509d8fbe1f3284dc7bf108f218c423501f8e020f4480f488d8e020c541e783748e1b22343e186fd0e1a1a9c1ba50999fa2220284bc2e905bd425638083b9203d424e03e830ca1230ef47db47fb911e1fea811c5e12045423e36f86730e15423607b80d4a11710b430150899f62421e130836aa10b11cc248508388ce01fa3bcc87d0ef142063a38060a0ff097c317452389b6148a835c55520d541f638283e10e451cfe39f879ca0f719b4385485390a6191283cc6ed0e3941de2168f9c91071bec370870e8e731ce44415075897e1a52839c27f0ca541c6382827f07c21a1c39286b9072541be06884b6a0db109c248506b89ba14ea834c6b50d7a1432833c70504fe0f84343838b0d721c92410c88f10411c4637e8710a0cb19e43885063910622143eb50618dc61c3a82fc113031d159e08981568ac7158c03d85668a7f137c270802c86131c141f18724860f0c2403a83068a7314fc35b8538a0bb19ec37e86e307b61c3282dc47b08f200b282cc7ab20af1bf436f86730e19181e2f08606a0ab1a04829c43d0dde1872828c47320713ef612c82530bed21467de870a909f1cfc4278644905319141658851110a1e9239dc73b1051413e2b0807ea09b2214411504b88ee11d40164fcf9f9e208a824c029031d411e35f840d8132103408d802ca08b0be43495043a04e224a820c6e10b561c2a81fc883110a217281ec35d02ba0fe281dc1f710b540e63338ffca067050429344378c9240cc2fb84370d5e185281bc66d206b1bf438650338c9211cc23c85f70bf21b3c214503185f21a52817c0d104fe0f7c171502d84fe0b8a815c6651ff91eae80d888c8e7b1cf43d550298f4e409e43a8844a04b09a417682ca86cb0d943225023885a181a810c0fb0615407e18a8374a03b09b418a837a8e171bf4385501b911e22023d4c8630f51406611d8683047d405e026823b0d063f7a80ac039201e04c23a3c8590e8d0d4e201844086930d2435a8352a027013412a82d3047540463b1818790fe1e120c2c18700160612807c111021e1afa806c3190715402e73b82511d1d402601d817100fd18463088652a00f1b441a65005809e1024239843ea007013413a82770479400612a825305693aa68008ea908a63aca800c45b08ae3a927ffc45f09213ff638282790ca53fee0bc84691fe53fe63408ff788e6194a7fac00f000213e42094ff3809a095c03f4ff1821a04c27f7c10d02e204c27f6c17503e13fae027846300fd3fa675f868f1d693f9e08d818e9fcb1c0c37586be9fc704341a081309fc302bc0588667056902be01c80ae8f1f21fc3c74fdf84a60134100823e9fbb013412a82409fb7003c003800100c210bc3a087ef90fa1fba0e0c3d3017a07027ecc8810e7e1f0c43283750c7e1ab27ebc6330c6e1ab41ba886910ea1f1a7eac10b026d159603985649fa71a2425d4fd1911e1f0a7e7c73911213f3618c83508fbb1cf43ee4fcb844e3f2621385fc87531b2c32f83a90e0d3f0e1bb86a11f853f1e44887c5910a1f127e2c31306e93f0e1bc86370e0d3f06233862e9f7f1d5c43e88029f7b19144488365910a21421b1c36500f20d8a7ddc6c30cba1c1a7dcc6c70de93ede37f817d06f13ed63ea81f7911e22320fac1f500e607da7d9c409088d3ec603980790619) (ReplayFast.packedGroup 6 0x26128edc4d710cd47660b98cbaa3af09e41c751d585d20b828e9c0f9016d47460b48154a39f03d406c51cd8ec61dba8e5c6810ca54726045818ea38f02440c751c581e602da8e1c1ad1a2d47061279080a37f1d4c3b351bd86260e5c1bb51bb80e60c2a8dcc27f07252db633d8b6c89cf046c2738025031d46de11582cea36b044c0a851b386220d6a8d8c269230546be327839290c70e6c43151ad8da61afa8d5c073026546a634086ef087a1852420c3dd1081469e18888688c87190c1bd51a5873e21628d1c27505c5468613a865296071974581519f8d0e0f84392519d844e0d428cdc3a507e9466612d830a8e7b1f0435646458e7a1912884c6d12211465e87c8390a2eb1c8439186b922e9452623986812291465636885f4a327059c0a75191844e17da581c65f1605410e82187c2a31f1b9c11787c32137426c1ac518d8bc21b9c434518b86320e328c4c285071d461e30f86169f971b3c7e55185905e1bd28c1c0bd0cfa0b328c0c7450eb545fe32882b88a4705043748522a2fb0c541bb517b82da05528bcc7b70d5945de12b8240a2eb193c1c550478e321c5c8238ffca2e701dc0fc51718d9e14328b7c6430ae945b617583f2a2d71374286516982ea0da28b3c41b0a11451e18c834c8b6316c48a35165855e194a8b1c169029d4586113915f8cca17f28aec39904d60de28adc6890ca5456641787c6a2af09e41c5515586321afa8a9c09301b5454613c900ca29f0a0c8a6c2850a7d452e04680aea29310f4258514787964192203c40708514516375867f0e39450e32f83a70e0d45063ef8806a27f07d4751513d8c3e10ac30a51399f7a44e411d513b8a861bc23d5c7ab0e0d080e1018228a27308042fb5137845610ac30e5135880610fa899c70721320dda898c67f0dd611842348614a25f1374284512d829e008406d512b84b208ea894c17106c1449e20987ed00c1449643086f1224720ec43751218cc6108c2fa511f84fe0b9a88ec09101a5446e39c8870a23309741b45117822644560b5814e909309e41c8480184ca18ba255c47109b6210c424904d1002204c2ba84ab035a149a889c68705be0b9414080d4a2230b8c172827d047d443e04880daa21b109c287910ba01e04c2884c2270695441e3538758a20b1db439951038d9e17d2880c42709ba15543678508a1eb11cc836c66320d942fe048908ca15b024406a50a988e612c2845c25905bd41863439078a04b1a1c391501d8cc61b3c21385f4a02b1a1483c4fe78856180a7f1cd210346340a7f0c113029d3f5e29c853709ca053a5e6c57f17993f16136837a9f87098c317488f8d0a1c72442c7fd101e148243fc0f701b112ce32684b290fb100c22148758a8e1bc2289c7010a25214637e885090e709741b3486d80924402435c16f2029219601c8fe08c6b18d47eb48638df63f0a430c6e5211510de340843690b31c047e24857808642fa42ac5e12151214e13090ac8f9b1c043e6484d8ce24092425c3cd2039210637e9060827300e409c483f82e23f8a41ec08b1fcd0de63808378824b00cc09246038bc2180a109c0350425083e01a820e842300d41084415806e1052209c0370825105e01b8416814700c405140a58062029204fc031013d028601880a0814f00c405341478086051a0a2c0430289050e0218142825300cc09440bf808202fa060c0410181030e02080c2846701141194231808a08c2095c0330255106601b8418842b00d410a4235808a08d2093c033024d10c602384308867011c219442f808e10ba21ac04708691c3e37e870e8c0b178430247f9910a1fe23a1c88f0e8520ee4478840901b223c40647b9911e1ee2009c85900251fa642c87e88ea721643a9480990b2212a3d6c8590f591d7642c875c8feb216440447f390b21fd23f3c86d0fcd1dc643687708ecb21b43b247df90da1fca3e0c7df0f811ede3ef87b68f431f7c3d04813907e204a41ac86310a520ce4318860905f21d443947b590ea1ed23e9c7d31079208e3e988328fdb1f4c3f6481f8fa62132405c7d3103d1fde3e9880a8fcb1f4c3fb47af90761eba3ccc83b0f311e4e41d87928d4f21fc35347e190fe20ba3cbc87f0fc91dee43f877a8e6321f4398474b90fa20d23a4c87d0f2d1ab643586ac8e872194356464590ae19123a0c8550c8910063f0840080c31d2c03047378e92018239ac74300c11cce3a0806080271cd400947138e6e004a353c73300250f5e2d483d702fa0ddc35586fd06f2190c353863d0e26224444288230ae9419637e906486eb1c041ba437b8e020dea1bbc70106ed3eee37d8fba8e271bf438945758dfe15d2879c04f21e943c602490f28e9f012c3a7508d8092423283ec68720f941e63819078a02f094c80b5019809a40621a9c04f06a540be344902e8acf012c2b350418cf24102806c70520193fbe01d8fee9fe300ec7f8423b809a08ea11ec04d047908fe026823e848701341214443809e110a223c04f088d11060278440887f013c21f4445809e11127d9c04f1f651c8638187208e3f1c0c38f47238e061c8a38ec7030e391c9638187248483013412043938e0a0e4a05ac039016902c601c80b0826f00ec09b4133807604ca098c03b0261035e02480d681b7012406d4fd580763f520a8c04b02a1054e025815282af012c0ab41558096055206cc04901b1)) (q (ReplayFast.packedGroup 6 0x26c2967c3b9219e4b3686383f2a5970be41f952c984d60dd2961d2c313694b1e135897ea58b187c1748692a5871b0c4d952c18c3e407295fc3c5133d4a9636e899e9093224439c904d072a228c45284d50d7a13744d489ab0b5611c42ba817b109226748a68fcb2549453635e9287229a0e42424c395073e0ea44d0884912fd3f2e3338fcaa57b02b418552bb8d720d2a95cc3470a154ade35c8390a56b17bc28752b3844e199415a52b1a40a224a957c4dd0ad54ab621389a2a5571b2c1cf8706a55340ec38552a78af626aa952c9a1074225fa951c4270a2146463329190a543072c3a7529f835a487a0a4c027004205248f4529da01e49e28e5c443087e40148e5529b82a64a6608b81150d7d4a5e04480f3015e02c490980d3252b11cc34491a0a52710bc948c7e50ebd4a3e07280a10ea21f7c250842ea51b1a0c16f528b89ee040c094449b89361924249478b81de1e2c2665287863e0a0c1c8527d88960ffc0939273082549e60b78132a4eb19942fb479b8c0208cc21a87e50f353fde21486631fed499601880eb0e65498e305852d0885496e07380310086040c92cc7350ec6049a8ddc64b0ca2125a7d1c17501ea420a75fc6d10bf9339e3f28776897301cc05844b3896612e25d6c67f0e491cde39b87af05fd15161e483bb07822eb2264c54500fa01ec26483691ec915162a284c91d7a339c2de8fa70ba23eac2b581791ec93abe2e68faa8c4701140ff862304661d243c6820e8f231fb43aa44c98a8a339c8a285bd09921e442e18eb51fd2171475c8ac3958618ba3c8c4c90a8a01ec03e925b1d6a3fa42e284691d71132626484c30f212d6e1858f248993132426287918a8a170c75a44c98a8a339c26485c30b7a3a1407d8eb50b8a3ae43c8830b169f01f4561c0790ad51e468a2868724f63e8c3918d2105a639d43c8856b02f23a423c8c07b08d211840aa8ebf1d5e379430081bb0a3e2b0a264c5450f2207a42648eb48f2315146738b4f0f22170c65b8d2116b63a42735c07923752d6e041826116b603043ac90b101460a247d8836896b7065c0da81bb1c72159c6f247918a8a1e4465b85c919c91e4607b8fa30616095412d8245060e0a242a280a70ea22d6c73587911ce942ae0ff820e96b703dc7d1830b00fa339c2de85c90b8e2d6a7d1c68705ae1c8a5adcfa30ad605e47ae479183fe1e441074b4f8a8a49625a3c17503f515162de8b4f168e15148a28b5b00ee01d407e862f24ea49e434791691eb92d6e5a38545228a16f45ad81fb00f205d4317830b24f249d43478f5c96b716f45ad4b4799ce16f4940454599ce16f42a2817724e201dc03e846903f242ac93d830b1e5915162a28ce724c63e9c7d584c50b7a499493a82f3169215245a352638b7a2d3e93d81f48a8b339c2de8545057e0bcc94092750b7a49922a2d26319ce16f4943856303ea49ec93e8b4f1f4e3eac2618b4d0a8a2d2a944c46308894a1e2de81f524fa49ec9328667169e3e9c2618b4d16a61b3c21385fd0a92088c7d5928721d549f6342847324f94a1e8a285bd00ee03d4938862f24ea42ac5a792858d0a439a941c6af0d6e1432931cce70b7a498c940c17724e249fe03b81faa4c7339c2de81f524f60c1c93a82f305f22b74571854924c63eaa93ec4b7039a1c8a93dc68707ca1c8a93ccfa90b8a3eb293bc6470c9a125a93acf2d1e52171479251a18cce4682939c7ed0ed549c60bb856a96b701ec0fd4b4f96b616342ca8b4e96b72d6c2c78b4ca4c72b742c68ade99cf339c1799061202a498c7d389a50b1e26aa931cce705e6418480a9262a4df3f443ea83f4a1573e9c3478fae8c4700d431190aaa4db11a4317526b82f20da292dc36924b5498e26189a499cf41849318ce70b7a499475e85c11d6949a612d82baa4cf044c3a7526581fa0c2c03c81faa4c73cb4930c5c11e49497e07c90ea99cf339c92ecf2d0b923c92673c1e903ce0c1c1448ce70616098492dc5c31ec948a6228874499cf03ec07b85c31f4e339c6aa84c3098a020c91480c0a4b3170c742525780fa0c2a92ad19b20c6494e32b86cb074a1c1a928c8330fb5493e32486510569493627d85010d7d492e03a862ea49315cc0d88a96a48f046404583830329491618e8366a48715cc50c524182321afa91fc103024d48f609391cd10ad48ee19d8130a47314b42b4523784a608ea91ac503026548ce2978152a4630434099522f8c1e18ba916d1bf024d48ae0828126a453487405152278eba20e2912c08b0161488e04b818ea4431e4c3b4521f81060304050921da1621d6290dc6650ca60a7c2fb5219824a47340a2521780e615aa3bec109030605143b8877ca42b060c3bc874ca427022407980d48d471a8c3549211a06a483e7e38374a41b416c8e5520b86220caa904c5811411481e0ff8210a10700fc8414aed87322bb2902c82f0de521e64098878983f136c26b8c1e95fb2bf41d38beea4071b6c2a4858d0a414806369853f0a1d47fe36e86db179147f63a1886ea3f7038c0708e7ea3f3021c06044cf81de039468844cb8996016426751f782e20d428fac4f5024d47ce03d807d06d1479603a91e4a3e301d48f7c07306d547b632f86c90e0d47ae3e98776a3d3138c29d51e78d721af429d51e580e60da28f1c26d059921f622f887ca3c31ea416651df905e224a8eec3970746) (ReplayFast.packedGroup 6 0x21629c0c3e504754dfe3618706a6fb1b8c1e28fb520694386870937d26fe161c503537f944e4df62bf858114054dee25684af0ca54de608284f924f94dde28e8144a6eb0a34051522f80f201ec91750b583d642d42a751c1806a057c021845d23814dce0ae8109033242cc0a15371820a058c27a90c3824e430c2a7456580ee15928b9c17722e649c29b7c02301a5481e1239206a6db099412e85f6a47b056c08181b124794dae03980770ad14da63f99081000a10ba9b3c09305a2035a9b2c1eb2022049a9b1c03708aa42029b0c087017d334666783ed19a14d7e15a82bb01f602c29aec15b0206050a9adc767024d4d6607993578112034a9aac03d00720aea9a9c085013d49fe03d927ea6a3059c0858132a69f05bc0fd534d82de03e40fd534b80f2088465d51f786c647dc1b4420d83fe08323e7c7650f9d4d2600e806301614d1e1308368a68b022406b53438ee605129a0c169267f072c0f8533d82de32ea99dc15f0a364ce60a290c50a9d4c7628c931ca66f043409b531782ce4c5a99ac0e7010a066404f818703d54cce7e887b0a6630084058532f82ba0512996c0c7096d434637383c10f8608bc868532b82e232ea994c23f05bd4c9e0bc807f04c2097415b53258e921cca991c26506c14c8603a81faa63f19b436b9034a3231b448c847478e8e153a98ec4590b8a127c217914109994c6e323864b05c5154622783ff09ee10cc2a887f3103508161028322a63319942fa523382da48ca98bc10b02614c562708152a62705b4297931188c215a229ac613047d14ce29985350d7d4c3e3c2876302494c36085816702a54c2e1008228a407136c9015305863e0a0c1c5512b8c3a44ac30a53038bfa097c2fa52a78cce0aea952c1731fe146b694b8496a08f03d488e5033809601240ef4fe78dc640d2249c4931361267637788a492c31d743bf48a589ba46b2451c7ab0e15218695389ac89ab178443044939356229426a8fe7092626dc34289a50b3e228a452c4d51fce1adc24989b7061225842d188a3a54a26a226acfe70d6e135424989b725862674443880f105e228c4d2868525fe25844cf89b30dba1bcc30f8621135e46a430a89a9085640ca451c99d11022084443880f0f7a26d47f386b70d7a135424989b71146229423885750afe05ec4d384dd229e26a41c983b707c6267c4b086e90282149c215842d135e19fc30e822b06b926764da86571fce1af43598493136e4b0c45188a50e0a450c92987070afe16044bf899d072a269c4d182790cce403426e84e1229a0f8c4d4818f133e055c4b080230282411c71352ff8d0a0c22952c4dd26053f9e4da89ab0b0215fc4d189a725823f9c4d78493136e19fc37589b513664a944d486db13564b0c5d6830912c24bfc7f286f3260a21c44ce873924a5435e8a1903f20893f9e4da89b3254a26a436d89ab092626dc961866b0c42435c4d286850b021bcc4d1887708e6211c7f384b0a1af1b6c96191250b0215fc2a189a3134e1b3c86b530986221ba43a153019e1a0fb478152a593664c044d786210cd6124c4db86ed254a26ac96193090e421bcc43b88470c0610ac29b89b50e5e15fc2aa89a6a613267c4d99301135e18843358493136e1bb495292c3076e0f8c379887710de211c41987b90c064114215897f0a6e150413c813b0e9e0d6c190811306220e441d6899ca603124c4db86ed13664a944d5867f175a0c241db8961136a4bfc7f29307134a169c982899d24aa07940f19300a60f10f48d492fd0a8218743a78259004e08ea980c9b3133e4c141b19300a60b1b4c981d2eb134d4c064da92c3133a0c4492983a5110e3cdc3da87bd105e0ed490583590de60a24311c24f0c454bfe1db831907120df44ce836324aa0e94724819f1e6d4bee0a08de0a24b19bc2f0862122494be60b58154a5ef20ec440484980e6053a249c9ab109226d432b92c325fe1c1c2c089a308e6124c4d7868120720e9c4bf44938cda4a9c4d689b525f62124961865725fe4be44d4908f112620bc44884db0dc216044d184730afe269c38383950dfa228c45285e125ee219c18784270a124214249914f09c24534323808b0716063c0e984b6a5ff19b495389ad110207dc84789a925f64be297ec43d0dde14da97cc9b50afe16044d389a309ba155486bc4270a11423e37090d6909326d432b92c3134a423c4d592eb134e13744d490411122212497ac7390e0d21262bf8581134621244d352ad8cca0ae2847c9b50cae4bec4d292f90cda4bf44d786df211e22544498833105e4bd44d392f7255a142297bd2c30a8626cc31086f0a55b4bdc95652fda54e26b44da92fb134a4bf44d486e120824bd44d389b32602142421392fea55b1a4425f92aca6034b0c449882f0a861bc430f901d25ff268c2c089aaa5fb1c1437786bf06320c8497a89a70aaa14ec286816702614bee97a86cf134d4be62d289aaa5ef18844d952f5936a15fc4d552a7a54e26d2979c17d1ba54bc684e889720693f263678fc8a5df0f1481a52ed84b60c12975c57f13694ba618e900f06a14b9e81a863d06e94b963da882f10d20cb427686f4a5c74114970c6f325bf20bc42f52dd85f20a4a96dc6ef0c29411632d904486e718fc1b98866a5b3082c2fb52d7a3be40d296ac3631ded45e6905831122f14b4e18887429ef710b47bd52d18992))) (q (q (ReplayFast.packedGroup 6 0x3bfc93e80eb08fe4fea116cc6b02c63c04774822d261f14c4a085201804e4c3a25cc4b924023bfa987c047008a3bf49878ed0a40302ec6f781131c7e360c077941d1e0205b42349200a83b03bc0b0810109ee17449e4d3652517067c78152019b0602ec6f7816123de015c080920109d24f2492c856b008e14bc77e5201817637bc63585690a6208b28f7c5ef0b3a3bea05dc5ef1df602ec2cec4531dfd02ee05d8efd08c600a42ce926323de01cc7748021003e005c0138c6b2822138c1a18366a3df005c9dc8fea8b3b02ec77e85ef1df6360c78084f724023ba40ad80430066015c2ce80610fda106423f91ef2515500e03993891982121477f528b82b6015c01080171fd602c40ba8cc124b639e22cec01701ba3fac0ba859ca40317b46c180bb1dfa17bc77d84f702b6010c01980570042005c192831d044e4a2c1a687670fd2420420c80dd08fe3fac05981751982039c73c51298042007c00b8027240102ee6c1912928063c0405d84b8a82f03ac77f40bb8a3a056c021803300ae040401083ff09ee105c3f187970fde1db439a842f26ee037424e80bb282b065c9ff5403a7724f461b48ee8a77714542b453b982f23ba295ac4a11dfd44a622584b88c27147c781459da7a239e229acce7086512e62f78efa82530c94094405780ae3ba20a3c1772711015e29a8f05049e3b0c0138245028e08a4332824b1da208ec13a82b900ae407401084b906c1051e12280270a6a3c141258ed1047e093c761801f002e008402b853f09d2017c02d810118d60c9418e812d068626746c1861302523bf43b087670ed61fa440581471e0205e49e4856b00ee119477d8eff07fe104c23f848727f5051e3b694031bde017c02d8101028d14d600f8017004e008402b853f048a00a4635859d1b0614d477e8463261e3b441238ec322521b4c1a19263256944a687485ed2569167609691288a6b14d419283628a6b047c02b84e9280637bc02f805b048a040409487610ed61db440585351df64ee478081478a3a051c9bb854f0b3a3c0a9dcc1790bd643a492285ef06a114d6080805b00ae13a409487670fd2017c1ff841680af500c6f782450a6a3bf41b18325063a015c9dc8d83282a0d442f78efb27760ffc02f805b251613dc3b387e9082d504e2ff823ea773015c1b1831d048a009c6358111068a4ee435f8ed10c1a08fa2a8c1c5252d015e013853528260914782824b1da208fc37785ff06c6500c1278ec30682360c77e8def00ae3bec2a893bba4d63c022a8c05b0a3a154427b8629182d015e782824f1d860d8c113824506d2009c29a82451e0a092c768823f0bfe0d8ca01824f1d860d046c183251dfa37bc02f805b00ae0404014807b00e605e42148f0108fe1474a0b8cc1024a1d843b387ef0ea64eec2195417804202ba9c2c433270a105aa09c2451e0a092c768823f20321852987c60f047d14d6a018def00b6015c1228101004e31aca098f01282a14d46c1916906c639e4192831d06a25074782824b1da208fc30986bf0236505c71f8199261e07aaa0ed4031bde017c02d81010bde3bec27b928b0ec21dac3b6880b283a4cbc0f3854ea83b500ca0dcdef2833146c7814535848a009c6358171201e0d9c9dc85351da1505e2e38f02a82b1b441b15413848a49aaa08c17908d2502ca07d3c90ad55036a038cc0a81705e4a04c4690ad1501e23f940581f202c2a01cee902d609141b4540181f202ba9ffc0d51a514ff623f848527f702c4660422d8bda4a620a3c2450eda1fbc08080270a3a051c21a85ff045a4fe611f8ed0a7ef06840cd8def022638fa9fac02907fa054428a842ea7e7100c22f8428a7e3090c768522781ca128c2e085730182489c2dc53ef81d6121405053ed810a02829f5c161034a4f629f4c6ed27054f9e40388050fbe42c49dd93e5889a10ba859c15d033242cc0a253e382ee4f8607a81f8a36b070c8da53df88ca01fa9eec08301be03029edc461087d4f269e48f02a7b3040c9b253d78226054a9eac08901e602c29e9c51f085d4f269df8e7927924f460778efea79b484c1ef9344a79315549df8e79278a4f242de81eb279a3bfa9e7c25f1fd54f363c287630f061d5c2aa93bf1cf24f149e4855f0ac216f427493cd1df6140c6c181272746040400581031c7e4e746f78d29039e05429e6c7890fea1e143cb845309061e2c20993b1093a0ff421f8efca78b065c0cf81a527894f2e266880710061f9c3ab8413001e03029e4d3bf1cf215542b0816102ba360c6f793c78216054a9e2cdef271a38fa9e1c573036a25c29e0c6850e454efe2e98f06a77b147c91e53bb801e02829dcc2471dd20d0476153b781162192914c04724514ed600b801f00fd4ece807813286870d0c19986bea763113424f84cca75f122405053ada3e243aa9d5c00b014104d609a8335068a1afa9d4c1a5265d4e9e201887d087e4e963408616a747058491553a1823606529cfc33f1fdd023e046808f0ca54e7625181a901814c2e16380be84a7094c985539b894203029ccc1ad23f149660199258a72f00cc0b1845924b14e560e49296a7270ffc3008430a723074c88e5235821a48d29c7c083090a028a9c6c16d23694e2e07980aea71300e407c807ea70f112c1ff842f08264e163cb87f0a7071a143925357896611cc25892770d124d5a42cc3970776) (ReplayFast.packedGroup 6 0x47e424e843f00f64f42900c0bb021637bc1168e7902ba010c014810f02221fa407780570e66184c77e8101021a38fc6738cc1003e005c07992011e0205cc9a7c46100fd480602b80bb021a38fc0858def045a39e4014810f02221fa40ae804301de066484087890ba207aa309c0bb021637bc080822d1cf205740868e3f03321db43098144a303021c9cd47e98892116c2268f050fd23bf2673c085006203bc0ae819900861ccc84087350ef21e24858818303d615e405047e998d6114c22c8efb19ce3c02116c0bb003e05bc77f822d276a4e243f48cc099cf17ac93186be8fd303d469480dd021637bc0868e3f1e06128c2cec487253d08b61168077269e02ea116c22d277e3c02116c4491dfe02ec0858def021a38fc1168efd08be3bec2119419021637bc0af8101028a1ddc4058f030b8a13cc2a7442383623c0a116c0bb021637bc0af844900ee3bfc0868e3f02020084013851d045a3bec2338f0508461fbc3b69377032e06b4694859d01aa127421a4423845a3bec0858def02be112403b804300ae00849328cc1084602c2116c10b1bde14740af844900ee040401083ff0fd21fbc3b6822d085d1fa61ff8037021637bc28e815f0086015c0808c6b0e6649940728cc11a524a5c7818197093e4ddc67393e4897313cc20b40bb9dfe360c25c8f0109ea02ea1b3c1b3273502ee8c0939502d2480405d8f0509723c0422e83671b06015c0808021003e005c92c8127008e010400380090ece3bf469487530fd203d403f845f1df64fbca068412a72b48048c084b91e020d9c6c18e791dfe17440898e3f020213d49e45201a30231ac77f80ef01d6039473c8cc1272a34a28c0cdef09723c041b38d83020250648c08e7909ea049c3b0876d2402215a9c9c47f09994d8e3b7876323e91f963f28060a30345a4774459d8bfe18049fc44b981763c1477f845b097239e4077859d1dfa11841b38d830066015c0149397087e12749b18def022605b471f93b5272634a402093f7230247e29b1c03300ae3c0c0779362a72f03bc2978def1e064d8e2e49362a72739e40778d830066015c0638f030b924d8c6f7852f278a2274945536380860694945d081248b1e240f5459d9dfe4ee42ce50c18b9e07aa2cecd830066011c05d8f0508a2015c1b384b91cf203bc39a8797004216749da84651df60ffc9fe84148b3b015c05d8f0506ce360c01984b91cf203bc914878700ee16748608def0b7a39e40f59201834a3c0a860c5bd097239e41b381131c7e4a2c0f5459d808e015c05d8f0508a20d9c6c184b91cf203bc080925909d215b225ccf030b3a3bf425c8def008602ec7828eff08b605dc1b38d830066015c635851f093e43042328efb07fe10bc3f787e50e6649943bb80e51982215c6948197252d430624f851f0086015c00f8017271201fc66080dd01ea49947ed8d290eae06ec9cd459d897237bc02180bb1e0a3bfc22d817706ce015c00f801708c24e2403f8cc101ba03d49328d290eae020c78181bb0946030225cc177003e005c0898e3f09723bf4230852f00fe03d42b58d2903de4f0c78144b9822638fc05d8f051dfe116c0bb83671b0600cc02b8101003e005c014804709723bec232938900fe330406e8085245249643a884e9014211fc21444b9808e044c71f845b0066015c25c8cc1010a03ac86093ee8973044c71f8021280e4de21b3cd8302b201740ad81631bde3c0477481131c7e12e4660808506ce3bec8748efd07fe167477f50e988c24a3a1b3cc6b08ca43a494c86d106cd43a6298930e8b3b12149f787510fce43a225ccd8302c63c040b08e7900ba056405d8f050042007c013938908c2119477e8efb1dfe0ffc25c94070b3a1fc43cb90e989f2104a2cec3ff272610c4a098ed08973127c78140bb9b06007c05d84b902c2058c73c82bd1e0112e605d92011b0600cc02b8101003e005c25c8f0108d20af473c93b900fe4c3c06e80f30a2a34a477f93f70b3a215c6f781130a5e38fc77e8087089a46049cd459d8ede1db43b18783024e07ac27485bd0ad912e66c1810109ea049c3b387e9097211fc2ce8efb08aa106225ccd83240202ec27a933100ae040406e84b88b3b040427a81270ed6202c9008057003e3bfc9cb84590b960374077854f210639e40b4941a8177360c9008cc1017643a42ce8f0102c60404093876700ae505c9b185eb1df5167690080570202007c00b84690bd63bec9228def02b64ee403f80dd0b3a4962987d40f0ad14916234920100ae040400f801702da01fc06e924524b2112c77e928f8a5e503c9895245822638fc042801708d2007c0b6807f00ba058473c8ee9280603d4a088eff1a5214542978efd07fe4a3a874cd8318d643a40ad81631bde3c04774930f253143a666094171b06330405d90e9090e3bfa874d2010202015c92c8449024e1d9c3a9802918d602840428e3f0236046435f90e91e02498c77e844d1dfd43a6080805709734e5c77f40bb9b0612e42748d8309f23bec2f593b918d611a4010801f002e009c2b484e301761afc9228ee8817702ec35c835121d23ba293ec179264547be0bb856c897313d478042bd88d2051a159c2b30c960af2116d377093a1284a0a40bb9b0602ec2f784f91df502ee6c180bb1bde08b490084b91cf205a48f780570202008400b85ef24b23bec06e8feb1dfa)) (q (ReplayFast.packedGroup 6 0x5bc918536781ee4d9a9a2c0f326892eb63758baca2c31b448b0513588be44d280bc201202d0d4e22f8352a86b1a2406882e6a5e30f44978901ea86709ac1e88374a8631bac8955427872e0bcca13542f8f821f741ad83f9285b06840d28d3aa8570e9417990d524a54ee618e93b8a1a71b1c8695429a342123415b50c382c6430aa13c3bb259a2162768cfd106e9306e7688c1aa84b09d416f54238c6218dc908419384c2064a30cc6830c31508612d82a50619507e43387bb06b10d160b88cbb068a4ecaa0ec2310851506e22c80f10e654cce36785fa8f230e5c999441981d6121420c8791014d13fe27f85070d7d506604492130d12034aa0bc1cf282e1a2488e5417839e42b2a0ac519093e10baa09c04302be1d128cad195045150463078440a81f128c0dd80c2a81b192425b540784c239ac1b451f5820a058c8fa53b5826632ec01093b5044202ba004c0370fce1d140048412a80703dc88e53ff9f7e13329fec64f0ca212ea9fcc57327f10a1e323864f0569081e1038286a7f73b445218a270b06292a9fcc5c314854fde0b993e7a7661b448ec53c58132025c32953c3813211f29dfcfbd047d4ee618d802ca7371e140f55237840248da999c31310b24ccc19651558e0a455238fc68707ca1c7a9cbc399259d4da618d831d20b54d2e17c9143264340fc34a530f85e61a4a95ac16f03e1485e070875b0792030a172c077242d0b76172864f05b90b3633882cca51f1f148be4eff9dfe1242932c663092d490607a90aca47f03e4874c08b015d3b4676885770af628c27e4c6e50a8e4492780c6c311453bfe33380af09353bee0c187790ec13b4652a8ec38afe28a26c1c45307fe127c9e94ce782b648fa635c133133a04c2432d3b1093e4f9a3cdc4b310fa4fcc80287998d0212da05dc42927e610142584057a26a100c7fb4011817601f403c879b0a2a21940088def0216360c3cc84f500ad1e662278ec31df9015e63580bb0f3200446f7810b1b06015c0809259008a339a635c0bb0f3614540088def00f23bfc07780e51cf234a40e481548f3731ac78080111bde042c6c184f518d63c043cd8efd1d861e640088def0216360c08081270ed6202c2a785bf1e0531ae3cd8c6b1df93b0e0088def017601e403e8ec31e0a11749478f009d874fdc05d4c6b802237bc05d807900fa4a3a3cdc0111bde02ec03c807d18d61e6c227844b08a23c0477d8f050bd64c3c29892988f3702ec3cd8ce7a7863b423cdcee919ce34a401080bb00ea3f2406982bf01aa127402b825d04ca3b0c78281ff0f353f260088def029a00446f781131c7e3c0c2b98a3499cf4ad405d8ce7086a18049fc4ce7802237bc02387990216360c01980570fde1ccc0728efe8f3300446f7810b1b06044c71f80bb00f201d403e80570042017402a81631e023ba412b90e904ba09947688efd1d863c1430081ff261e14540a68f030f3234a40da8087094a030494884348f330354069849d057e1e6a008c011017601f428a80790f3221969878f008fd310fc9d284428237046c9204799a8320042211c4870106108a309c6631f9112be03c93208847037c05040118c2639e477f801102b6057c6c18ee91e0202ec03e807906c604b49df856c8463198c2fb4011808602ec03a80570202008401480111b06043408781111c7e1fa41188423095e05143b987770eda08b4840880b24ca3bec01a8cc1015e3b0c9a584e90a063c042e5854e895f02ec03a8021032e06b49ff4423846200a40088d83021e04443f4810d1c7e010c05d807500ae04040108c6b093a108c77d9397028a1dcc3b6875d21024da49329399006a3bf466080af016234a476184af095a123c14f8652884708c40088d83021a38fc0218057020208b43b98423028908c60088d83021a38fc05d80750202008463580eb01ca33046949297015e4f540cb8f030cce05143bb87d304623b44800827510ca035a118c10118d6039469480eb198200446c186131cf24a5c0cb81450eee1f4c3ba8799039a3be4781810d1c7e0d5c1188865893a4f4211ac3ff27c908c605d8075004202bc03e805700524d1415f8275046a21942ff825f0882339a008c6131cf202ec03a807d00ae040401493b9273603ac0728cc11a52484c9a28197039a0afc0a28f031df21dd43b987990fe64f147688357046a08c42ff801108823bf49efc49f27c94e6e9dc804327361dcc0198057210202ec03e802908b611347828efd0c5a11029dcc033008602ec02b93b927be420422d93f99e0a4fde1328ee8a7bf184c73c8c6b01d603946608d2927be154471f53df893a040421181450eee1f4c78193d18b824f262b985b4a78b02ec9e1c2571dd14ee63b9939b90ae4e5e0cb86131cf202ec9cac07900ea07c2309c04300ae0404014815d0c2638fc08d8119021a360c0198eff01de1fa4840877327523c0a309c6131dfd48060ff823099cf3bf43008f048c27040407785cf216508b601b8453210102ee77f822d1cf202ec0858def021a38fc088810f00ae040401480ef0fd2339c6608613006e3bec90080f3272a3c042e8941921654e5600f801702e64f7a900c613045a39e405d810b1bde043471f819903ae2262309c0290176043c08887e9045a39e4077810b1bde05740868e3f0332010c02b81010e661d5c3b681450a2a184c77e92011a52) (q (ReplayFast.packedGroup 6 0x26d453186711886411430f862114ba1b4489c861698870f8442f885b105e1e8c62154ad86c6273c4cc94a387463ba2a39c36d06320d8c18389cf133229841d194a2a8c70e3c1c6864f25d71ae43924c5f93320be45304571959e0be453c42958ae21a1c14a838507020ed418c84e9175a467c3578c5f1f6248c49a39473069d317e16f822b14c2298c52e86c515a115c614a8381060e43f46368c6f1e1a2eb44cc89b514c6292c52e857114c209a432d867128c50a5653083b5063246e487e830705291e7e246848f0ca50a5627490e1076a0c648dc839518be07841fb87db0fb21e7c3d4882f18860e4ca56826723762c5404e829498871c5c38c92eb162a2dac6218bcf109a1b14a1e822b045e187c30b8c3ea5d74bac4cc8a6313ce2134362943d293308ac117861f0c2e297262fc4e921c20ed418c91b9072a1c144cc89b514961bfca57897b295a0dfc38c83f30fb6198ca4c8c5ea95f0f8ca56cf0d0ae639028dcc3e1237152ae2f086e7045e507aa54ce6b1ea13bc677884f51b01529e04780b0a94b3cc477583f11d11528ea518ee8a6bf4d7c04582baa9470bcc4d054a188e641baa4fc4050ca5527607d80b6a937191c326849098e319c43494c5f8f52196c3388269106a0b3462f81a918e141260129048a92313a473d9437292152662358652a92f01843fb84cca92b17dc2fd845f0806198c214549380ee01ec0f854919b0a39ec27a85d31e15523e36d85470de94b6630f92d88877013c21d802ca91b01f42b454638c42518aa45c25b28dd20ee41d885aa90f0b7c16e8689215905460b68150a8ff3ec47a8c0fd03e138167af8e050a3e3d4204cc0990116125a5dac04b009207722fad3f30bea118c5664b07863e50fc1c94acda60618bc2fa435586aa1c9c833947e86ab0edc3938355159a5214a4583c107862a1a568c6d90cd6188430291230de52b361aa8727076e2c1c56886c5290e2ed45d68acd0cd61884822885f105e50f4a45ca9d078e2cd214ac65b0529521e5b883c7159d4b7e243886495a32dcc1e38ad0a1a3411460ad2df28792c1e1aa8727160e1b1460a8bb5076e2eb48cf86d525c62b365e883c3159930565e983c3159d2ed653c83c315f12e6e014941c960f2f541e18ad086ab2c1c1d68727076e2eb4a428bb5182a178433594870d8a188436c86f310ee21c44238605173652241aa89e697372e6c5b590d1179d522637f84d910cd521e5b983c117a951fea3f89e6a90b09e43328bad0d0e467c357947b05be520e7ef94819f7a17dc7e085fca8f7199415185f70bfa51d62338fc2960f1c9c1da83b7175a0c64a3a839328d2193c87e8bb5182a0c24a3d86d50dda2c1ca3b83c116e63f245b25475876e2eb40c4838528ea43f45da85e1182a19aca3d8b0728fe2cd45ea8af9179e09a4310865b0dfe11c4a31547f878251f69758b6aa8f719ac1db93e925fe1b54a3b83c115ca2dcc32d86c50c424b82a3bc66b17aa2be45e486c50c42196c2a3869325be1bc260acb7107822f4a5dacb6f07822f42583cbb5182a1b74583547586321b445d684e90d0e51cca3b84e928e951de16f82e71f6203dc099830d04c20d3aa3ac6d128ea08fc01594771f82507403d813328f30da41a754779d7e198c870547580f2095c099834ea8e708947ef82df28e30b9ca37c0f706193f263628fc8960f2c1c6098c1518221b14971c66b0c424b8aa36d2df2089204e4098526a8d717f49818228a0df1a248374fe7878a3f9aa34c27f07be0e4aa33c3cb0b521c42a32c08b0169518e822884f10b54aee35792baa8c305ac0a852c58d060b7c9628616a8bf09fc806545d818e12caa2dc10b02a1516697c815502ce0d32a2bc6e303ee3f4481a863d2129515644b87dd11261ef41fa815d06b54c3e338930ea8a700f4037803b00da0da41a45451a3ee0d2aa27c21b041151362a1944b83c2175a446c70721322232322c4710c8a460aa24d43f250d4ac6958931ea88f0ee4798544587361c1c4408fd1077e1b8c84a863d0f553b46440863d1da1510e2d4817d0e221c3c31e863b0d4a144aa20c463087d50fe0118027031d4b869708692a593008c13b935e8f431e8444547ab8f5640d28d2d2ab213246921cec313073a4b22a1ec6dd0de5465e3829196a21b1b3c88653eb89ba45c290bc1a7242d4f660ae93d890cb03ac432405788be015a09ac17102694d960b09364a24b1b9489244ab8b4e12aa87cc70521f143ee02790faa5e31b8c978441988a610629a5c65726954c3e32b930ea1670424859436781ca0d9a913c087244d3c0636b8f008b3b03942ce529f8b864faa92dc0df253d05260368148a327057492d46418216464a1b9c64106e549b6132926c958711a456146a38c721a8aa19c315286550c633f94309fcf19b47f35415889e50528c0c0e523014dd60749374a73b03949ce53a788be4e9a9bbc15f26ed4e3e072938ea75b174c9d6533582ba4cd2a1dc161024d487e06f921e9f4709947d1523988d248e2904c57b241110062f18400a84303eca10541188c65042894c12d22514f3607993cca46b05cc91a54398dda467a26ac67509a94a8608a92a0a4c711a493151fb81ca47ea267c0f1099d2c0e32b8b0290af056c42b48558dbe2152425c701109504e60b78138907f00ec41f49a189262682a0cc0f328314e2e044938aa86f) (ReplayFast.packedGroup 6 0x2556a1389ce86df27f41b78a6292a31ea441982cb0d26212e115918686df1c0c274836f0d0e0f945d69161232251d48d6436f90960dbc4f38a8f0d8a065c18a86dd254e25544a88b7104da0dd43e38fd10f7a20bc3ea835906b61bd41f983f5049204240ae85470a960bc4882932ea54f0c5454789b5251f09b417992cd06e90dbe1b789e68f83178436c948886df29844da8a8f10960dbc179867102f61b143e081e107f24a3c3ec47c1951e1f0405c91e3251e1e9a3e0c6dd03ae04ec1ad87c110f645e2947c82f22f315c4a1e4ac98636513a547c3b907762cd2425c6c513ce26d436e884b0f8e20bc37985718c3e4642276c67f0dd6185a1aac12106aa2a3c2b88a8f09da2fd46278ba3163a0ef41cb82f9259a0e72276ca8f075e273c4fe8701077a0c4c1cb8ac9073a46f42768af895931f1c7e887d507e60d8c63a8ed90dba2be417c8bd2951f298c144928f154a2b3c5478313072e2a741dc87b70f8e0dd41b984d915911ede1dc839723c20fcc17e942706261b14972437387720e5c8f083f305fa50a436e942706261c04362863f06e61ab48bc87bb10e21edc9535429a84e0e5c18986c5077247848be83f30f8e0bf4972c7b50f7a20bc86992a7865a048c311528f939e27f41de8a61251e46f427689e6a51f509c1cb83130d8a0a243e38fd10f6a1ef441787d521a60cb41f9812305fa188c4f344ed872e0c4c1de86c50dba47841fa819906b61eec3e087c50f6621ec84a832d0dea13b41b951e18dba0e5c18987010fb21f5c76c87c50c7e425276cc6c525c9188e36e943d0c46433262fc46508510d56090835518bd35e66068c2d1f9230fa2b8caa50ae22a721aac35514c512ae21684ab09a90d564bd812106aa3b644fe83bd0d8a09d4343870323c250b44f391612322089c8d0861f091a50f49538871072a4a3a651cd7919453b664bd94291cd627f476c83e7268e50b4725542992f639aca018f511db20f9c9a39428a8c71bac9c1544f84ee513aa17c6490ca20aeaa14ce891a6606a479f51ad84ea50a48d6435582420d5462fc9fd13ce317c9cb899886ab0d5413a86870e064784a14c66704ea45841139428a3c313a48d6c66522c2527c7a3519d85f24e5a2b8c571272e29e2720c03d00720aca1aac121233a0d544da897b076643f476c89fd234e09b471f8a610ce247821aac121233a51f45308ed913fa25ec179826d09d250b487086671496390438c870306aa288423991ad096d50b60be8a4aa66f08ac30b5301896e11ac41a51e1a8e63c0c1fb81b523c21f6a8d3c3991331467609081909a5706a46954f47a2c2464423384289e4f11cc24b4ed99db22a941dd8a869de32a941cc8a789db30ef41e38b409d1b1b448ce4ddd8f6a20bc19684f50de9366e36e91a69ab306a47444d19817a169c69d47a581f602ca1aad183260241343d2429584c20c12090c3550e4e048414a83e11ab111f668c81bb1bb91016202847c9af313d427c8f46852b0a546768d789b2b2b3c1798a869af304846acca6105e626d2090c29502420f84676d48520cd32ce0d281a11a8131be0fe8c6e994736542798d9a98df3a346eb81bb1a25235611590cc83fb50b470381a919f907967168e8d0362375a090ced9052a13a4a58838102420794a038e6b246207f2200cd591af206ec676426f9966324c0dd8ca283cb0c941c083e3051213a413791e527223fb43e781e512f63c2c0898f2683cb4e442008d8b03ca33ba3e7c171246110061c0836d02c225ec6378101002204943e783aa84df13a41378e770ba650dc778426f89d209bc6c0935118da25ea137c11f03fb089c1a441219db252c41f187190e2e0a54274933728c6500c09094af07f104861b181211b3a33c40f2c1a912f504861b1803302c223545308a63136a273c4bd89e729321b1436e86710242079418887a7285e21ec37986f50c3e5244314862709da13dc81586150c2e1ccc235842b0456404c20082cb03fa09bc398546389d24cdc1b1946306c625ec637811318d952c676c87190e2e0a5413c94ad29620e4427488d711a640ac41590e0a9630e541f994af8fb2526641787bd14c6273c4f386c50dba4334a1e822b230e5262a56c27906320eb41c854639cee174c7784ed9852a4544a318363175a3f7476c9499936a279c1178a5ca9232984531862114b945461d69150a8c70d8c7754f27a22a479488e8f0a98df31bc88a814f1de601cc0d4911d1a4d31be6368c6f23ca4e4278acf2709e63c52980c4d90b4e11c42ba50758cde41d2785ce811baa06ec6884c6f9e1606940d48cfa988708bc56846458c421a4a2bece3d0ae63bca14acc5f18860a5432287170e320f841f18307133229844da89e728c631bc3ed83f90e0a51242be4c6f8ce21ea4419884d293241122bec307149615f4508897b11a6235c637818f2096024478585a7096e2882785cef31a5e44540d08df698df1b4408d4c6d9de606946f64645852a1914a2f83631332273c1d18f308c8b310c14a830729223c2c4cc8a61136a25ec32d8671149609a46378c6d0c8a288498093e90b4628fa785ceeb26020d8c806864b0c9e0c2435786ed26da0da40bc816b1e1637c428d8a3e98870a5462190fd29470f8413f838ea8e73c0c0cf8e3ea8c70d8ca5189ce98870a54a3183e1060e1c6438b94730722192ca56899914c2))))) (q (q (q (ReplayFast.packedGroup 6 0xc5484a82730f8e4dfc417863509d61bd2302c67d1069153609086050242078c2de86c90736195c38388870f7a20bc4408fd111161f742a6857f13b9282e026804f0c39268e32882b692430bcc3388b1923c6066c1fb46458cd619122a6c6dd062a0ee45878aed07ea0fcc1ad82fd216509ce44587dd11023f44443882f0f7a1b7418a8b0f212a2bb41fa86f506b609cc2a681990ef9236e2bf8bea90f729d41758a8290272c4c1758b68901b1b7440641e383c61ee4090480d86223b623dcc57f148d078e09081e30c091e9e36891548c470f1c8c146058afe29222dbc3c30b650fe633586210db218120f1ccd30242078c4f983f913b916ce8a190631025149688d925287f3195c36483f90a4a0edc1e08bad0b6e16cc443882f15da2d9ca1c8c2a8a4b195c36485250b66222c3ee8813131d16ce9bf91430b6516de32b866b0c422e7c86888710e724dfc2d9c3950b65149615f8c430b6e50ac30f862311161f7440985248c47450c292cb1115d619fc37586170cc61b4489c43f98d920fe41db83c1101a2eb46768b6687f30a2436e86c907f21494443888b0f6a1ef441787dd15da50f437a861f0a9a1ee41f982fd0c461e9c833919f075a1bb45ca45258cae1492406c657173e21c439c85258f724dfa1fcc6dd0cae0afc1798c430b6e187c2928887111620bc3ee86f5289a0fe2292c2790cce4dfc1ca8a450cfe1bac30b9039246e4004a1792bd0569078e09081e30a491f6e33285f88a4b161c4ea41e383c6149409046238622188c19545258b0e27aa0f1ccd30242078c292431786b60d7418b8045264a08ca2d9d06712fd149636485870a4a221c445882f0fba2e7c3ed8813130d078e66981e30242195c2d947db876e2eb45ff47b9872a419c24947a7a3222c822d9c6dd0d92161c2d98395075a1c1c4de888706222c022d9d0671345078e09081e30dba1b242c38525110e2c8c41785430de914968a1898683c7048436485b70c3e310c33882f30b0e078c29282bf0dba13a4505867f0dd618549f985b30dea150c2798f15280e3d222d9c6eb0cfe0c2443b87a9174602f44b445258b0e1b242db86270c3e0f04a158c430ce20bcc36e86570b7a149443b886f10f61ea441987b90fba1a541fc8a0b0cfe1bac30b8ba304560d7481e81a10f15078e2c386c90b6e187c621867105e6195c0f185b30fb61ea4419869509462e8c50545b38782310c17983f9141619fc37583090b65078e2c386c90b6e189c1e0942b0ce20bcc36e86570b7a14940f1887710de21ec35588330f721f741ad869507f205740d2878a8b6f305498745b38dd619fc0f086710dba16f430f86270c52185c11585b30d2a217c42d87bd105e1e8c1ae8aed0dea2e8c0d285b701c2236ca0988368b67128c2eb8ba30a8646143d341e38b0e0f04a1586c9188619c417986dd0cae149443b887b10661f74987869507f2189c31481e28a4b45e45c541e38c3e16f40f080ef0bae13342a1880710061bd43a5887710de16e42d987a9101a06940d481e30a4a2e8c490922899a715fc0904c4fa02207aa5f8c8070fce10525d1c67f0dd62eb430b83b7236d2e7e31086d90de52df633185f89647222c3ee82f30782512c1fc4ae9897e2ba2409c3a725951d0637285e108e2167c21688130e812c6e3a585b896330eec1368378961f0ee48be4b018d8a377257cc02b083a51aa43ac6c510e92bb6362948e8f831b143e0436f8cde0dba572c08b03292b460108132951f071c0f848758db621d2426ccd50906334a425c11b03290dbe25f869086ab3ec49a34123872e2742090c72702420d54091836f075e212c5fa8c4f17460e5c1b18bd5284e511c1f28b729097212c36283af06c62a3c568868707ca2eb439286d50dda21345cf8bd1072e511a568c30721fa2b44774942715d92a3e1d78b01170e2eac1d182f90dba3ba4971830717e225561f28bac86df0dbc6278b1d05f22fd41cc92cf17a90dbe1b7884b97e62f4c58d86c50dba4e5c86790fd0f8e1a1c1f2882f0e4a1bd43768547186d0dbe36284e906de212c34383e5175a1c9436a86ed109a2c6417c8ae4909b213457c82f928ed2136310866b0bc21c04362831521a250f458791db10e1212e87e8a8f15a22554572867f0dd62c8c57c839910961f6c1f9484b8ce21ea4419884d10964112591c315234e4a3a572cb19272e2f42568cb35272e2b924aac6c50db218843358c430de651b457c436f96022eac1b783e5175a2fc43c8c66b0c4243421b7cbab168219c46218bf10cfe1bac868861f0c2e185491b86d12929048e1aa812106de27f40918c4f17460e5c18986cd0e020d8c5ea942707722dcc343827507ca2eb43928c77189a1b543768c3909ae4634a0f87d906e708ac84b83f2824704841aa836f13fa16f41b98ba1072e0c4c3628701032e0d8c5e983b90dba47841f982e902462dc4343827507ca0b7c3928c7704561bb4a0f84d7186d048e1cb91e107720fd41f980ed0dba0c4c36288590f221f1c09187b50f7a20bc0f590d306b650f437a91c10f111ede16590290c090dce090835506de27f41448b7d12aa1a1c13a83e5175a1c9436a86ed15a22e7c5e88c35072e1edc26b87c706e64252568c6c50bc2188456886f3045621c4a1a94891af12556090835506de27f4144895516462cd41cb87b70f8e42541b984d916d5) (ReplayFast.packedGroup 6 0x433c4cc8a4b062a1b741e888930f7a0d6c09d8271112220bc0bf91911f961ca430f943d0dee284434f869d0a8611bc2128a3f0a36190c1b88a610cb22142212c8d722c2109433282270da6137439b92bb0a751cde8f2936d20124faa394c8970fba22443e283d1203e4acc1f9439d84ee08ea138c8970fba22443e28893105e1ef444a884702fe0f4438486dd062a0d8c1ce835b06b23044908901f22fa3cec1f9945507ea09c40848729033203b42de873698230e5c4e746438f8a41343214b158d9e4c62582c1ad0ef92a1e32c8b0494f31b3c80e84270c3e44ec28448d182be4ce21afc04500860d7a407c6cf0a221434212904e85ff1b4c284850d08420bfa321c6430ae91ebe1e886dd213e415c8e0944a8d471b1ca1e454b88ca1442263c22b20a50bfe097807e83d315542ea417f82fe16f43848729072a1eb41e8836d0d4642941ca83d1062a1b740bf91050f7a1eb4908819703d22c542c8909f1122225c3e287dd203e099c4da835907e61a24068822b23a907a6852839507a20c5436e817f220a20bc40787bd0f5a508c90890ed0a96427c33c88951122225c41987c50fba45f4a2a835b06b20fcc1fa8043021209240f48a4b11a226d453c932f0eea1dcc3d7908105fe131c313869094f308ac2a492030dee10ac300861f0c322972351c3e921be44fa2a5c3950f5a28821ebc68923450dce0ff86a282ff0e543d68a55072a0f4418a86dd220a1ef43d692110e120db460890a502fe0fa452583d714f22a1ca2b868904ea0d643ea837287af0f5c7e3944282ff42942a58c11072a1eb40cb8b1502fe0f4498f909f20ae47062d08c3709ba155497e8c4a962b0e541e883150dba44143de87ad24222dac58a94570d12034413a83590faa08ac8ea83f2a14b0db414483b298230e541e883150dba44143de87ad0a9650cc60888910f8a45f4a16817f872a22443e2901f04e20f448be88970fba0c5436e9105105e409c3de87ad2422292ca2a817f06b60d641f983f501da1cda608c3d10dba0c5481a909f20ae19e485291c1182150ce1ca83d1062a1b7488287bd0f5a152c135943325e242743398679112e304484f90a5238313742aa91c08c7718ec2ba49058a761bbc1a9454b8a960e5451887ad8dba1b0c8b644d58c42135239bc1eb04921e0c3c4876d0e921eb411982ff0c4221549bb86f68e6713742aa92fc8d471e4c107454b872a0f4436e831506da1b14a2b91050d461f5443787bd07ea0fcc5e6943d06b60574076854b0c3e0ecc18a86dd07a244143de835b00860d641249211288e0a2448287330e6e1d243368b9f25e209c41194905a3222412a26c43d0a81512e98f90350cf2304aa23c6dd22db0c541e8916ca88b09d417042a78dde1a0c30b4297852e0a9c32952b384ce0ba495951c18dde47021cec3d1073a273aa18c57f13e546c617691b0883b198c825841d00594ab613c92aca85302f469d441d883a1242a09d4230f554b6e34192da82af04540ab5337804650c2911c67f0dd64cda607c64f0e0a2e8c376811b244520363368679181d1f063e08871173d1a8e1e883150dae1c0488286a310194e5e11787c70f7a0d6289ec46d0d2244f425352eba532055a589c27d16254b9e16e8259222119f6136867ca5cb3f7c16f437b8ae60dea971c25904814b4e11783f8a59f1884301507b8dae41ea7e7cfcf211d4b36336908ea5974f140ca52c581165012908c3d50cf609b4908467d8cfa11b4427460588e2181295ec0d103b94a9e32782b8a4df107420746078ce6181a43ac72f2141148636d854709ae203c4178521227a21d28f6c3a123d9495e07a80d4a453087415b51fda84e26b28f0c39b14a9476e37686be8f9b42643e64337866e1afa84bc72f0e41188e3d48622a0c719ec84b4af3a0c62bca0b3c16728b547061ad813b0a7546de1e289dea25710f43778681225546b61e283c91659461e1e49154a307460c4c850d1a5d60e4a414c5e10cee08bc4144b8581a20b7258bd0d1170a0e945f74afd962e2bf2808d01114a946164178b9ea3070e9c52a46ad8dfa1ab28b6d42328893f6638087c51fb1455633d9034a27319b432b87aaa20b1f1c88246ad8d461ab4434909d220b224c97346a38c7e1a8a869c1dd03b2024406b50d187360e5c5ce50978cbe0e9c3d540a38106037c051507389d24fea822c4650ad90c1612a8304962f0e6c1cc8b16a07b1c0c3439072a05301dc92b5011874a271a800cf771a8a06ec7084b2196420e4a7ecc6a910cd2e8e376830895e70e9c5d1451388e205f41de85a70a2529ae5358af29e930f949c1484ba78a212a535ca6b19da2b5278acbcd10de3b6636e92d29bbb1c0418a86dd23fa2f326bcc67f0c2931c61798c7090b30eec1cb926f10b133b63768bea99a70bcc338869498571bb429b4c1583ce0f0c1fa4bff81ea21b25f5c68707ca1c925e6c6dd0de92e8e1e0916c972b1d944034b8b87361bec1dc83150dd218d47ec870696473f443544b2184f20ed2354c63f0d520dd258cc2e9056d2c4e11c92c4871f0e4c1c7831907692c461e089a0892b198c24a4b0188b64a2a575c45b0999153613f83df071d13ae18c94688243048439341e38afe2932090c12103c6153427583b9179913ae2758a5e94eb42648a144eb8afe278c139c39b0d9213ac139863726fd13ae1cd86c90dba)) (q (ReplayFast.packedGroup 6 0x53d603281faa36b05a48da54f381f207ca90ed21d013d53c64b0818295a32b440575209a41229542bc8a108b0b292c2c28a06a9df170c0ae81eaa7c307249f054eda0e6153aa75c8710de14e4616b9390a9d3121c0534a8f81f205d454754e3820a538aa73c16b268d5396022824b0e69538e0b08124a9c30f14592503f8d2640fca5854df877227a2a6ec0f52569536e1c083b0a9b327a409189fea9af05a40f854d58cd6435aa69c2550619534607a81f08e83136c3a050eb81f2174c875400b801650eaa67c65f26fd2c86590838ca81b191ca0654cd85d60be447b54cb88ce02eaa64cd53094a3e6aa63cfa71f3a12846aa51798cf245e2a62c67f0dd6282aa61c4610961530636186570cda1b5ca6094c307d64b82a61c6c325631b5c95854c18cae1b0c902937ea4a30bcc9288cd2a887197ca2153cf807a4f3aa5fc461246614bc014843ea19b1b8c1e290cca593199410e92c8a97b190429d5107a20e030242ac85513ed42163339084a977146428e8e26a43f121c251921ea973057c3be534f87e20fbc7b3509b809e4d3a811c31507721ba4117909b20450b3e0e8926685930b3c31e82c88c470ef42d381c108e209b40be85130aea0fc43118826a93f19dca4f470d8cf61c32a5bc3631e85351e0cd8d46a96b1a8438350238dca408a446c65f111930b63738c2ca81f11ec06684ba96471c04383888911022c8ca07437984da0de2a59c33b0a21483e1df870d8e1a52cc350920ea96740d434d870ca963195c38354af8c3a185c2049440a93f0f3480d822f21960b2aa4cc6d1246e08ec12b834aa8470c7c1418392a3ef095c8fb434d8da20d441a6825d22d120a613482eb1051504e20f85108c7707dc41084db0b4218ec84750d9885a3d4a811c67520450f661ec90d8a2130f04a154e8d875a52b418c8e8d22123f2c3e746a58d561a9434f839b1da30efca1194131da21c1aa48c1d901220772394c72913fd523e368803d00760d3aa3cc6d100de00f401d806d28f10d16368834b068a0d42534c2f914d12bb6375867f15da3032928d25107ed2bb65768616a91346444c25485a1320deaa3ec121228951de69e8e0b03423a42a3ac27313c52f4e5e9827317e50836022820c9d4f19fca2d447d88fa3a9aa39c39b1f8d2c3e5878fc5877a1b7418a8fc4a18f1cbc2644fc586b606641fa4c1589b605f42ba47818732433c8638c14838305f423881c10f0241343e285750d563f1233ec7010cf951b63288490860b03dc16a8304a4830714920545b82421c723d5c39b077e1eaaa2bc57f1469481636b9205110d51567d385d31d61513e1e583c512c951360bf89e6a8970e6c4fd437987a60de2a23cb3307a22cfaa21c26906c950ce32884ad05cd507e17482e2a81f09b430250658b4a4192293d1370a4d1c463368710911b09ac1d0888c89571b9425553978dc645b299cc1210e5d2bce5799142a60f1a0498347cd8f9a47b297ec64f0e49436e86d87608c0f10ac11586068e1719e42d2870aa5df0f8c39052d991124b1e419930ea5731c2409052b393e609cc4ee52278d0a12c290cc4b124231184221520385e619a28efc0fd061946fe8df8ce6a3ab109c24d51c19aaa068471351a785f219a28bcc6d70e15456e36785f6a27f0bcc1fb513b8dc64bba882d1df211d0836123820c817f020c05f50ed8d8e1ed4417920b25b21a8a852c16f1fe1311619083928e6f0fbc7a141e38e6e078c622509f816a51941428390820f041c2779364a0eb09fc8ad50538c26109c95c4b1f823e1442091c17f06da2c7c1b1812307621c9c79d4b1fa0a641d43618b1ea0eb05fc4cd8a7514cd414e0bf8a670d863e8c4389178a09f23440018746a03f040c92c4fd98c3e1a8a7d1c39b1f4529d653a90ce98a3136c5c54b1f82fe31448ce8b1e9f8f1b0c5e688711f471f1439c90951bbb18dc3834af98cc62be2583c283160d35e61cd91a699230394a074367810e0d9a36fc1b5244d052603281488c0f1b7c3034c4b8dda1c82623c0491f4530fe7f5807f009212ca616c315272e406a60fc26d258d30363758d7896d711942b44b058c664aaa576d2372929214633f86eb246e185a3e0c0d11fa51ebe32b91328f5b021c58246c582da4a640a744c782064862212c17f149909ce139907286f709b41ba42738f5a10941dc817f0242131c1bd82730d8a31023d6c39b02fe0484263837b062a1eb436287af228a2972362cc0d0d8a451461f8c431f922dac8308c2c8f5f1b143e047ad87362982334c65920e9131e0bf84c70cd2311239bc57f14cd10960bf9073024213641dc86c50dba0c54212437b86f641ca394c39b14cd0dee1bd83b904e605fc09086c509d2311480a9145185a30fc60f85470bc23772334c3b904e50dee2bf817f02420ee436286dd062a131c80a91450cd221c43e294890c7e0dec64846698d8a2bb4a1e8c370c4230d2263c57f02fe299a212cfd90fae21c41fa8bcd03c2150c2ec42718dde51320bfc271084a1b141e886dd02fe40d433c86690c72415c84f931f18260f4418a87011882312c26c85a1283e131c61b46d388ba1d1a212c27102fe0f4498f8425184e1ebc620442584e205fc1e8909f263e31042c88c4686e315bc434417f82fe09c61cd87ac82ff22443e290cf133205fc1388893105e464430f943d0d8a28c20bfc8910f8a) (q (ReplayFast.packedGroup 6 0x5406b8039003600fc22088e711be231c252848919c5231e00b82f711ee12fc03588c691bf00e42448ce0918f0fec00a80d7118d0bde46f82f712a5237e25f801700d601bc46f830b05e63bba46fc06d00de0daa01dc03b007200f464f83291971231e01c803f1a9a122464a43fb87f61f66379895712ba005c47e881f24a62224419930f0c3e00f401f933312290fee00b83fb0fb223e21fdc8e507f51f6640f86c7118e0fec00b801900de0bcc47d9253110e20bc5cf88f5047623bc7ec84ec8dfb069c0dc8dd487f7207c00b806d00d601bc18583fb11f6254c37e8361121a0f0477583e3284e244a37ec3fb12a6005c47d806b00de0c2c342881f00da00ec01c8015007a00fc06988df078e439c1b589270cb23bcc7608d811dda32fc6938329090a06a492843fb903e0e9436586fb002e01ac037830b093a01b400c836b07f6297c47b8c670476242c4a38ecf078208bc1f986fd0fb2136c6cd43fb903e0e94365801724a6221c445882f0fba0fec47c8b9f07e623d41db946287f7207c929888b0fba2224419865700de01b41b583a5002e01ac185849d007600e401f930f19a6116ca158ef71b023bb465f83fb078e1cbc24281610b7a1e2a40fc017007a00fc48388ed1202195c33882f311fe0f04481881f0dba16cc970891d11c5250e1db90a085233c1c66682911d8924961dc8c2c923708ec27648eb84da527a473cf8b1a9a353c24f8d4a91cb0bcc46348d3890e3c4a466c6d11f991bce37988d2916b00f401f8b7c9163199c01c803d007e50bc24c46f38de600e401f849a9137005c0358039007a01bc333827906160ada379c6f30b0e22c2379c6f311691c361ea870c8de71bcc44d48bb8e7252c2379c03d0c2600fc86e86f30cda00f449286c3129a246a379c2f70de51c36136870c8de71bcc01e89390c26248a40fc6c30d96240a37ec017003224bc4a1912b129d1bce2bf88ba89e30f1417c8fb51fcd0dce371839b22d90c9e3368692862f3c642428ccc85ef16044a3402f8086407a00bc01711a6233419386c32286222c3ee8887105e1ef41d3865f0dae0afc01784f112160f14a1e8bcd06e641641fa845d02ca094417b862b062e207c021806089e301bc0368369002e0c9c144870900d60be4393830d1ded0c9e46988cd002e00f401f88e7064e1bcca60861f0bf2198c27846f3864e23a2278c58711c90c9e33288eb002e1c24469872711ce233436186d70dfa01b401d803d007e01bc2fc91610c3e0dac4808da10de631ec7a68ecb064e13c2475c275002e234c46686c3007200f401f866d0cae199415b935505d20e54a58888910661a4c30f85f891cf233446988eb002e00f401f88e71272530448ec61f0fb523ae46688d30d8623ac8a18e41002e481446648eb919a005c01e803f26661b3c2fe861f0cca23a4a6088ea92371b5c01d803f0a1654642a1891b0de2441448e4933807200fc6748f99090a3ea2494c31928f1226e367893286e70f141f94017807a0dcc00b889b0c2624a2499c06d007600fc038893291370dcc00b889b12b9390601e803f129b187c99949338a164abc288489b8b02253200bc017113624cc5f54c118766514a53ac1b5035a37824adcd1d036233e24acc7bb0fae3f124a0c1e71d2124d66fe8ccf266a3922456ce6706523a1a00bc68712661c74397806f00da0da44ac8197002e053c49986870e4a1c7401d803f0a1624d42e9894105ae22b41d88e411af23a1c79b81a51bf9250601f803b0a161a1c499871d0ba625024acc03b007e1b44a47894b8d7a14424a0c06f00da0da40cb8017029e31ba49ec39b182124d68cf8933807600fc488c6af0d6e1442487c3c324a9242671891c31bb52376127845723251d0e2cc92fa86e71d0c1b9890e9153368427c8f4c8ed303449fe943486e71d0c1b98017002a06521b9c74306e61da4488890900da005c830927b02a624cc46e814125e624d23b4c76912b215fc4a54769915a09cc45443738e864ce4488893d06e60edc1f2890911ba0c5449f893907361b0c7d186570f761f5c7e2913286e72444484893d00da00ec01e806f0dba0c541dc83691d8e364c725893f07363f1c3618fa302c629d43dd922b06b21da412383728e8722d448a83e126724092278c86f09e21d0a48ac1e31281243e487894112b609cc48a40bf8106037c90e80bea237446c37c551b88821502a8cc03b007e15542855083a10645841865411a8220b4c307802b0479545e0c4832128d14d860d99360a03340648d1823a973701e403e8cbb02661b445cd551589fa141435f4f918af627ca753d1a913ed160e2c186cf13dd160e75389f50b0627f2753c9fb1d4e3e444fe5431a86227ba7c8c6d1076226ec1d287090e4e0d8c79d4ea78da226ec4ff86c10d5e27e436789fd13de494c443882f173e3a9c4fb4f8baa2a3e442508f8aaa2b12942518f88aa2305bc0f945358a6a215a02cc05500b254440a2551387fe10baa88c7730fe610ba005d0b10ec6002c050550f820a066c9b2550d889a4202a85c45121014e4607b9390aa13041492c550784ca420a853c459099a429c2a7550583325402a81c9db02fe27c2a2bd457147d540608488d0a013099480454ff8b964dc2263c15b098d53f60e59114a03f056c80f477d8ae6147c3be54fb8b022862a7cc0f9256953de07c817703e1) (ReplayFast.packedGroup 6 0x104c0078182a16b11349e950af88b241cca8050a785320aac9bd436789420d9c9488430a137059485a4bf188a62fc426650998226518283ac0ef034a121c49987830f0a1db485893ab2751416e08193a891ef0c4c1cb86cb11ed29d60cd8a74895712ac4c64d079a0e38ac0d08dc4a0b30824016432380460c8a825ca370b42290a823c2ed11d5411607b807ea06352440ca501f92e6406e4fa817d14850c8e01083229ff7013412c807e96a319c4337866b16a13fce2d085a5142d12f626284bd14393fae5288a09097e286a7f1ca4d13e60f461e889dc9ccb391c72e868f1cc93f66068931a9ceb05044964e3b81b603640118075047537ae15f85ff045e45dc692910f01b6036471d802100e603d40a78e75033237aa321c6430f753f361a98c2a868b0d14368807904ba4ecc8034fc787860c4437f84db0282219c3dd91b29f8b3ee48ac91bc9f7f0c840c4838c9f6b04340c74f999f7a08ea7c6c3a704d6483a7c5c25f04ca0d3a7a6c6612061152e2a5850c9e2b1554529439d84ea0e72778c0fd05464bb276cc0df26a53b4608481ad0305238e084851b11c5030e25180c29d9b0f8c8ba4ec78d560dda591c3bb16453a36136839b0ce20bcc32b89510f9222241bd8e678d4252c2591c39b164518363068fde9c9704c401382289c8302d405b80212355366e33187050ca640e41428af90059353e1dd928e9a9b07b40f7807e9a97199413c83ad295a089c746935e916300d4022932511612216372842d0cea167c23884db110a129a00ac01521350bfe00a82fe901f00544074c3f802a30fa20ec015083910ee00a843a99c700549b44ce1802a4ee20c9c0150325331600a9326997300548a74c7b802a4532633c015241930b600a9196982300548f444e3802a138a5d4c01521f1103600a840c90a70054429482b802a20aa5cdc01520b52df600a904a8a7f005429f4437802a10da5adc0151fe52c7e00a8ffa94db00547f5402d802a00b203fc01500fd234e536848911a529b66648483198926764d082eb130d12ae4c48993131e12ac4af43db99ba0a3476643d5a88e0f6c1ea8ba892bb1a8c481c90310dd255e38191da92a71adc35d86b325d5253e343867f047925367f181b9034e37924a3cb9b00f2089465d493f82be147425090a69273128c2e081bb099a3efc9ee47418cea1d0247ec04711f900f622c803c83f305d40fc400d849a0032005c0e7001524ce07394ee92631beca2141c187a60702106c035041924be384945a925b1b741ad492b8e0a41d2494c64d295d249e239932c92471c24a3e49218d1250ca255c6750955148e2d185228013056c004491f8896544a01fc47b007d24761d394ce8073118401c491b8da2451a1a5c6d106950d4636883509233071482349178d621acc3578505026924561e9892092271b1c78a490d8da25162485c6ef260d181637f8604920f196c96e49038d8e3b62480c6d125d123fe00a846904c642ba092d39d0b9242e4422401b83861902004c1030249001e24280090ea20284003800f003523f6077950c91f706ec0ad81030a3e10bc9a1403d8b8a00f247ccef107360e9c536432f8cca1b3c2138613041608741978b1f0933005421384e10a7e412c055849891ef1b8476848f582ca1bd2479d0a90966506493b48498226212488e42af855e0a749bd438387660ed41c1834f8da20d3a0fcd1f103f123c685b94ec91df0224a0248ed8ae6121c50348e9a412290a473c51f216500361469375001a083a472c1732a2a4f9a471c19902892386070950e91bf298c463ca0f0b02292245ac3a5074e2602217c75d0fe60304007842e91630934160920091370ffc2258416908b06a40f5481f8a0605cc82247d98e0a0c644ce47c180ee492a39bc6db0cde10b431086f38c062114253469381a21a241ef911e829b005434486ef087a18743e0940f0472416c271814d0a810fee229845b1f190c5e33788330ffe12fc89e42f7905e1ef436e86a306b2187c91140cf89c2063a038c7371d2101be0e8911680db1b4418e835080d7057c0a2403f8502033c04d403d82c6146c0dd94ed218a215a01dc0e50942030a01cc52f246600a4221401b806e12142299126802f406c84c8fba802b005401f9161002e304400a401991164dfa00bc929002b005400c861f002e22d449340178032187c00b80150fb20fec40f86f3007a00fc00d88f11246245c9298657111220cc66984c3123e4ccc2fd85f912321abc323945a8037006430f88b48033005c035806f06160054379806d007a006c491801911d253341b58613007624e200dc01b002e01ac037830b002a207c379806d007a0bcc01c89270c260dac49f803ba6723bda01cd2d924a5006e00b801507f6207c47d88f711e623c4365866f21ae238400cc89b076222c200ac01907f6005c00a88f3125e19c4498865d103e1bcc01e803f24a60bcc44488330d2a1a4c262861f125a0484999892a8033005c0358039007e01bc00c801b06160c5a00dc3fb002a24bc00c80710fb201bc3478933228a18ba00cc3fb002a24bc00b88f305e601ac00b806f16b5005600b82f711ee12fc036803f00de00541b08f44802b1f6400a801705ee23dc25f866f11f6197440f801900de006c44488330d22187c48d401b8cba1b2c38384890075005600b82f711ee12fc035807107f6)))) (q (q (ReplayFast.packedGroup 6 0x3d6c7364d879b8a067c6fb4d6b8332068c0d28e569abb381c0cf8dc69ab706640d28e4e91cf357c4738ded01da07ac3c287630f1e35ac6ae90ab1ab535ae9d18dc691cf35ac07681eb0f0a1d8c6738d6d1b3a239c6cb4d6b9bce35ac6c58d871b1203bc4734de799ce040c3b093650eda03bc42b8f1b0a3e3c826c9cded07de52926b0c3ef1b2504ae6f3812a9abf05846b04cfb99f6357c0d48df691c3173c4704e43a3f633bc721810526c94abe6ef8d7728aa3aac9de8e32a4031c0c38b837d0d7d3d6e7ad8eab1bbe35dc9578eb29eb71a3c7ad4d6981e235a27a5c2631acd35ee3478f4a99ef35ec67b4f9581d232c27add201089a3ab278bc0eb1f2935ee229845b1e2d35ce6b9868f1af53b26900868f1f29367e6c0868f1b3d335673b868f1d1d23767018d991eb63d1476488dd19a94c6e204843ea61f3aa40178dde9bd3011c0228de8a18303bc8604de79bce0ca46fe53079d52116c22693a71d5932b66eb8ce70ece1d4c65684231a2548367428d31034237ea8cace85033237ea37ec6fd19f7357c67d494d929a352475181a11c3109f6325827d04ea465282dc0eb01be354a736cd731cda3a0c1258f94a08b0b1c05f4fd382c2056c6eb4fa988a6105a7cfc1791e47095c1b44f13809241126f9c0dd154e012403f4cff8872338267bcf2308ae3c4a665ccf919fe069c0d18cf6998f331c7d484511f35331e22d844d1f3d1df60d8877c994b096c130834881cf00cc0b0812b0ec21d9c3b68ca501ce331c94f8df9241a37ca663cf2b241a3c72652cca51996331c28f905a999306ac0d18df6992b325407380ef1991325665580eb1cfd324e5cd8fd2954f32546499306898b13142618aa6992703ac0728c92a60f32c406f8d1a992b039c07780e1192916262b98588a5f71c9c38b81d8a5e738e469081ad1bc93e5673f8e831baa116c0174eb19bbe06ec7584d5f834206946974c9b9b1a362464d8d731b16357c22d9075090e3e540d2851f0f16361c24e928ea5db354c0d08e1e9ac305746b0520787ca07728fdc5cf0b863c826b2c04901e601fa683ca751a0d33be6b58d8919de1b7c6c54cf3a3f6133c6964ceb9aca33cc6754d859b0a3b12784c1d7051a076a6f8c25b04c20d3a37ec6fd034237c2721ce2b1ad6390c6e284cf27b1337e6c78dfb199a337c0418d309b0b481c76a469988d215aa34bc6990c621a5a661ccc31e1a361473d8df11e1203ac94f503f8cae1b0c81f52e99e3e363c7238dfb277a3cb256fc2f905e62b7a90ec2f315c52b6e17c82f315b53e963688f8b1fca18ba53bc2f914ed397606480fe9b73366466a8d37243a380a6becd7d1e7536d67058e51035a34f26bfce5d1d6a066470f4d7d87e23a426b7c6b91416107c6704ad995b2160456f4d6981c6346a6b3c62f298a01fa653c04f08be01fa64fc10903624cea58dcd671ade36e40ae81990ae6239c0f58db50f064a3c3a5849d0b7124ce6b48db71b7e35c40ae8199251e15cc0f5849d16361e0a146c70302a61c5c94c421584a21a3c64f8d671b7235f40d2828d12661e143c78214830f53a465340a781da35a46508d7f1b7e121c0d280a7030e24ca70ecdbb1f4a4a7c70e52dda4d609741a852d99af60fbc6d540a7851a029a627c161189e04aa957c451005d4a3e89a843f08161442928cbeb01ad05ae0b593d69b6f36fc6b88d6911ce36da925ce290342355a90ec08319bd483e0d481a11c4935960d081a71ac90fae1f58e86a41b011ca854cf3834633ca902c16d02a548066bd802f1bc5165e2cb858d149947a62b5856d0a2a13a48e6c857239a339a8eec4610a5e05b42b551db88fe13a49f951c390ae1dbc263877b073e06128dfc48326f1460628a891f89424604948891e9dbb140c9a8433b8da20cec35f47a5854a1e92767cecf04a2092476e4ecf9d9e092c77a51ab85a639aa8cbd2731135464e0b68014a31346240164f639de63d643478f62a2eb0d6c0af86f492bb1784310895ca2371b0c1d2911b26fd34064c389eb0e7e27521ccd1dd13760e644c04cff9b9638c40d08d0899f333fc0d9819d035e33e267fc9090336066467f4a7592b629d40cc819f1a0145be4b984c912ed256e8b78a7512b545be6828dc3037638d27cac15d02b635ca6a8c1cd239d23ee226849f11f5337e8df809e90631294418497f92fe121c2418cde92ff3e542448ce48e3f531c251849f1aa10f6e38f898d22de264c4c18985204625fa148c453000d0a2e148828b07b545be4478988a2db048c4f449078b2228d239fc26b0732433c39f8906a2b327a40918a64a29f0c644fe83192862453c35e86b50c26109ca59514f863227ac18c914d8b0227ca87cc41b00593fbe17986dd0d864b84579861f29112c4618c90f913a62c4487c83191fde1ae44e983c517d627fa893c57b13b943e635c8fef21f20ee4893514787720eec4cf513d88c60d4c566512787762fac4cf511f8986221287cc3b921f1441620f85faa1f30efc4f44fef9fde0ef41dc89649fdf0c644b383c313a53ede19a8fee87430e84135865f296a0dd2410c17d10423f448b78fb6a1bb0f8ca398b3aa0732df481c50c584ea41763328652866f1b4419b5043a086417285bc4dd0aae143a7fac10d239120c606f88fa905b120c22980eb099a201c40287e721623fd49d741838b1220c441687e70ef2) (ReplayFast.packedGroup 6 0xab437c83630da20cc48c8915f09f63e92248d24d09211be604b82ad05620aa42e9855f0ac216f427482890e061c2437c8a7d0da20d3c947915f0d720c7407981530c26107c9a48ce10152023c0458ffb1ace1a1c38c8f09048a24244738f0f8ba63cc49574a7d8df2025c15682a105620aa438183b114fa1bac5d6837d249a1b3c8af4a7d8ba6157c2b084e90e121f0431786cf0c264c0ca4080b1244a4f5427d82e100423c2490081531e9e24246798e4314fa1bda37cc09705620ab458a85010bed184638184ed181a4c6c30846f787de3cf204bc703012e1bdc93e926d06621bac92691608def025c8c883628d37199c24b42998dee1a6c37c40978abe1c0c04b87190e2e3c3c14c8f2b1ed6089c3329161069e0adc13d8d6e9ed7025c38c8f0f0532157c2b083b104f20f847b5825f246e2b646b34f6b8e06268c82e4f4f8ba63a2c4ad8f3194fa37da795cdf90c5e1b3c332915f1346019c15b841f249a3ff413d8ce107610a662af85610e063d2c15182ab0532098c7e18ad90606194c367861322be504499b84049e1f464404b87170e060ec41be924d1629025e04b855f175a3c3c6fc862f1f861b3c332915f00ce3cc415b841f076209ec78dcce1069d3c3e04b8f1b0a023cac15191911e1d3d0664a84e91c2e45ec0a9819702023cd4691d3651a453cd666a8e8a9e1f157c5d684450ba615842de83b116420c847874f2b812e3cac79883b1069e1ae4392864721913cc613c90d10c8e0ada795cf1b0a022eb4a3d4f1b8abe2eb422280970ba615842de870312962444392864f07260ec4368834f066e0a8c2708f0f82a6385a04bc6650ba6157c2b08f0f129624447958bad1e3637e404b4f2b8e06536c38c8381069e0cdc9e293a09e373c3c58a4f17992a2a12787c5d30abe158438184fb1e1e17bc785809729b61c647d293c51ade33840338fc0812f2eb43e08fc3056e025c13a838501ae06449eb81dc9e1f140427d87031e1e1c6438b920110953c3e89a8c0d0a02174c2af856127ae51ec89a85bd1c2d24860688689096612dc02784791736248411c844295d30be490e4ae795d22b9a785c6cf28253b5e367941300593b2636792749c7f528c11d42e18d0e0b82706c02301264ca2569c2f905e62b4a69fcdfd1e620d5c76b49a38c92268a694cf031c7e1b7c6944cdb9b463dac7b88e0d1ede34fc66d8451106138f61e08eea9a4f3bcc71e86df1a4d39c6016853f081d373622b84511f11367e0b08d9e9ae33cf41f68f3499df1c242678cef0d1e37349b28d711b7e1b7c67a4dcd8e123aec71b86df1a3d33be2678cef26ca37da456c8ad1ae935860b693d69a4735846c04a878cae196c5434d1b82c2542265fc6cb296132c67388cb11d3a411468d4a9d808e01140208d22952f3254767849b09d207647648007052237347378a97153a16045484291997e1a3c1484ec983b23354a2a8e6f1bbe49247194e6184b651c41834e259bc6219624388649bf311a483f4c9d806600dc0188c9c9bcf1b3c566821d0a22531429f41a3834636a26c6cd8d1bce37e26bdcd89192b32547124cf79fa635d2554c4c51551001e67b80071ddd335e1f78f4099933ec473042919af60a4466b4007997e3254003418799ce061a0d1c1a30d1e332207bc0f71e260c0406980d9004a025470dc443244d3826182908d04122e6c2584cad995a35d2432c51f10c932fe7048e1a800f3bb40038cbe9c1305746f6868f1c113a3e0fe81ea992b03b464a4e25992a03c47ca4dab99563a3c3478e8a95af0fbc56b4c99806600d40188c9883473b240768dab0356068c7124ec99e5637e40de8f0e9bab39ec74081bd1ba93aae3478d869cc30b94849856a840b13b41028fe49ba337440cc819f1c4937466e881a51cc1343653a8d071a1a3a963478dcc9cff12cc23088fc87d7024425b43af875e39fc75283ef07d53a961d78e7707da3ba273fc3af294933266648caa9c2f13a46d48e1705fa0bea70bc4e91b5232ac70b81a31bd90bee17d83ef1eb5385e2748cab1936379c6f64da99b52330a709ccad1d6136a667d80ed1b561a3c7bf8da9253e384a6d5cf851b564a7c70b4cfb9d421a3c74e4caba01635cc73f8f1719552b8e4698a8b15c333ec7854ad785f20bcc5698ae115c62b5c36c8fc487f711341fd412b82561e126bbcd771d4a38cc7558fd326f1257626d895c9cdf3cf470183571db5332e1ab8e6e9213332c484494b8d6a252a758ceb11a3536be01980371b5d3aa6325946c9c370574701412b8ec604aa686d20f1a1908b66fe8f3301de010c0ae822d248903ce079808924a2484a6e6cdcd0332067c70d4d7b9af63bb2736c0f30112484c06b83e52849396e5cd86529bd337543478de29b2b03cc044921301ae4bec5f54ad98f821bac33f861d15631b3c947412b99ce04aa53fc2f305f22b6253ec2f314fe12fc53e4a859bd235ca53dcd9514f6446c5424aaf9e6a0fc47774a7194e22adc17c857c955733cc7218a6985e629a2545caaf15561884537ca6f155e2ac4545865b223537de7158d110dbe3a026f4cea920163b2498748fd8d0a12dc259847908851e1e07781eb0f0e1e243a288fd07f5373672d81a51b9937160218de89b2f12947a74cf381da33ca67ccbad0d0e4442484c90919f234140dc8dc29ae735cc6bb4d8b9b1235a66b48cf29b13)) (q (ReplayFast.packedGroup 6 0x1c1309227018a1bac148c87d122103162b0855f04c2489c14882af056617bc9e78665018a379a157c2631e250a4613092270d0a1c0c3678665162a4b2482e93a704ea3e62130c4ad1c2633d2003c23900921cbc2af8561012e36e400393d702a600a413086af0dd645ec22180c71b1a489c03f8223134509869c181d522f5001e04b872f0abe15842de8db9000e1abc38b86eb122221f4913947b134637e4111822706c2385a003c2390e5e157c2b080970d0a1c0c003826105220abc1d8905d22c209ec6b7924c855f1a14815429d85e629ea148c64908f618b47898a9b134509867e18f2a800f025c9c182391b721c0c0038c0d274a429c15782db04c246441d84261a7060edc2748703075a4bfc1c0837d06c649346d5849311ba383c6e88d5b1d55001e39780970472157c6dc868509d21c0c1309227053a429c43e8443192a252c01590fb0da20ec41b1919f04863b3c6d5800705222372130c23900921cbc2af8561012e37cc4d18f1301ee098497f8dbf076137ce23d87031be508e604b872f0abe158434288fd096e1baca62864908f608e467a942f04b62a6c03f93a5060648da11cc72f0abe025c47e8bad0dd615846dc82391ed61b441d892ff22f508e634284b708f619242598439175a1bac38182391536268c7a586cf060617f46ddc4fb249a48046dd42398d0a12dc23d8649175a53143758703274a3a0c36883ad19c63f94499853f03ae08e41f34e838dd62eb41db94db0762075c8cf8363092631bc7074e739e7a256c68f8e69927a259a712c9c723fa27d26ddc6850e060ec467083e70092013c6dd4e13a44e12cca17825b1e25383e4bd942b12c537ce8c88b15043a0a5c1d88321249936fe671834e9b7712ec0eb8649126515e64b489710af225ca6dcc5d3250135c62e981f49a4712f4557caaf1d1532d66b88e8a996302ac0568efe929f022c067493382360e04965486782624c5c01080d703ad1016276843f005608ea04bc703012e14142818665162a4c0c2fe84690c5e1bac0c3439d9e720fc477a423d8d1e37da0c3c173201e48ec472410787c6063a054c08b021a065204bc72f012e1c0c2b0855f0d9e1994947818701521baca62867f181a18b430e8d67020e0ae4159827b1535041e332808f015a4b2414b90f7073a4172054c1870abe1b3c9478665020e174c2b085bd012e13a45668427259202a402493d505720acc64a827b04ea09e48a98df9044e088c14b823d032e0dac0808ecf053e0a346588d7b1a2a4d944d982f319350a7e64a88df1a2a348c65a40a98d9e157c3328acd084e061c04b886701521f046fc80b1011a0ad2054c6cf0abe1994566842710ce4d242b081070ba63c248bd80972592061c27487030e1246442fb829f044601fc1b580dd0152101482e86870e32253c7a789090df2239c72148678ac21b3c08385d31e1245ec2af8665159a109c0c3928f0b7a025c274870905720acc13a8df9044e088c658836b1e9e34346db41878abe1b3c94781070ba6158404b8d8d030e1baca62867f175a3034316861d00fe03ec8ea92c92025061e36786650b7a13a414487091f8646442fb90872842096c67b8f131be63c244338e8f0f0a42c43b18db91c3a061c4994db983fa36de4ba862112f136363328f6b175a3f0c2fb825b02aa3c4c0ed4d758b0225a2675ceff016132d671b8ebb196a23b47594cb1992a32c46e88db71b1a4d941f881031c1d32864888724820f157c2b080970e06041c0458ca127ae1b3c9478ceb0dd65314606862d023601fc14b80ad259133ae33286cf0116174c2af85bd09d21c0c5668427269248949ea92c9052e01d406e91e50f82040408d8cf70e2e077480c8ecf1b163a3c3c28763024e360467588e725b1347e73c868f1d29328608380fb2842184c9124107812e041c6508cf51a3e1bac8158f6e9a3f025c0838cf50d36158465093d70ba6325415985bd09d21c0c6fc8f7f205641743678665044e088c0c8827520064b2c1b5819711be040408d8ecf1a2a1c5c6bd8d8d26ca4b6267ac64922fd32c675d8cb51d6638947564ca18c8e4a9a083c0970e06041c37594c50cfe1b3c332811b278a0a5c8ea92c8852f14fc76b4107812e157c14487031f8646443678665159a40742fb841f2592096c0838297278a1012433ccad1b71041e2e9855f0ac237cc78990871f8616f427487030a861c543438719129e493408d830b061e018c01680811962041c9c68cf71d1e1e14858809f19a1041e0cb818b051e237c68a8f391cd2178436c81071b7e328467a921f1b75041e62781070d8e219ca754d158c4227dc4d79427139132c668a938d1aea32b47098cb09a2b065c0c58cb11a2a39a473986211d7632d490f8d1e9ce7512c5314e69927a27da68accaf1a2a487c74b4de387c607726afd1310c2133de6af8cf691633b3c6b48ea11cd23a0c73988b11d42332c6f14e6f8e0605b494d44bd9fd612f42618a00953717bc6f348e78d1e39bc4738a9a9eff11842224f6f8e061b3c332884a853b0a748b24f6b82da0a3279ece371d66347c36f8eba9e6305cc8854cd78e321c0c0eb83e501ae09ec87f4a9982da15ac98a854a94fb39ac814856a91cf188454c4331975a1a1c97240978e5e025c281916106611be666b8ef4866313f4282856102623fc41d8810f24022c8204bc55f012e) (q (ReplayFast.packedGroup 6 0x4d94774810515ad002e64a8cb50b0a03146688d9f090e002c9cd49338e5e174c00383b5075e52445da93051f7e0a5a37ec6fd1ba9237614280d691630e149e18652915b29d46598dc88fb70d244568ad31cf117ce45a89990746273a2c2cd1f1d310fee64e83fb14f5133e64a89a31b1111f65be90f91ce10c8e7df8152856f4c147df918885370e041d94281a412161452140998e06046c35f818d0502024419182e11fbe0d2202bc3b3076a0c641c7924d0c96440a003c0071ade015c0b991d90ad21b44234912080af001c2b185d30b7a256c23e8d6f015a026438187090a860adc34290e7215242146c3919310fa015c5d69295252e0a6c0cb8121155e133c1798e771bda031407793d8899f2d5c5ac90dd16510ade003895b1ade199c23e80ab01322aa415b8dbb0dd619fc5d684cf020e17ac2f6924f1961041e381811b020e212a15bc0071b0e0ada267d02120ce0f940c842b79ade199c3ed8aa90be61c6423e8703099e508414d82b68fb730346af91351d51133e0038d6f0ac61c0c23e8aa90be61c6446e86c112b6026438b80f31ac2174c33387090a863dfc499905d1ffa400c7678121155e22c426787db073a3622499c71701e616f4384848d249e087411f8121155e0fec30845f3800e35bc23e895b00d2026438185f320421a1c49945f38e0617cc357871511b917ce05587030e4a19341438cb10be6087408d841c9553001c6c380070ac635bc2e9847d015a199c3848aa908d236ec2b486eb175a05b40798cd71573048421b896c9553001c2b185d312b611f404c87090a862aa438b80f31572408483383e5154245ec21b4ab995521c64003806908fa35bc055870311ba1acc35a8ab920ba32c413b8465083a15a40b6811c95731c0c23e80071ade2aa438c88dd0d6a46442b1871701e6256c33380990e1219449278d5f0722087411f82e10242160c4e09427134d2aa600385630ba611f46b780990e12150c8eb8aa90c9a1c5465880f308ca076c2b4816d12122a82554c70312671c9435788dda632123490d48b198322f946148c1d18a22ef23edc62113ee3094a398bb88d37031408093648c232a747678aaf099e33dc6c58b1b006603122fcd24f096d131677483291d8111f604c80070e12150c6778d6f0cce3c9c24d91bb057611942f78611024228945178a31145628543619124847b131455484bf15710266003823d0546026415885f9175a35846dd847c8bf31c6438b94db0da224ca23ec0071b0e33bc5d6823d000e4dac1518099244a11fc15682a912b6174c2de87030bf24a5c9428cf91efe090423e869b0d5e49d223ecbad08f91a6e6e28ecf19ee35cc7458d6900664c1c3a288b1100e1a3c2668e81093e39f22fcccef0ba6001c11e82a326d6026491282a1055a1c0c46e82b78f3e1f6a151c173246102660038cef12b601a411e936b0ba635bc33391bb0d363c9c24d84650ad233140b6809919ea0a8c6dd86eb175a0b4c49442a399de001c2e9936b047a01a44ad8d6f093611948dd8667198a15a40b68099054649dc8c885f924e9026624d869b0cce3c9c89a809923761c0c15b85ef0be608743088b7d02361c5c198824121a6035c7678709080211f66378db70df110060908d7a84df09bc2008eb1105a11f2550c121157a2afc54a947315412c6e637928a95031e1c6e6928a92b701f4540406980d201942b448dd8d0e1c6434290d28d1b0c6c1a745f9a9b61abc392423d800e33bc9b585d30e06150c11e82a905420ac42fc861f08d2502c6dd85690dd6531433f8bad02e605b43298de708fe3fe458d879f200a03cc66b83ad20e21a346378cf30e122372346c7091aee256c6fb868d0539379e2fc80071b7608f438182b10cfe023c9b580b08bf308f46b782b105420ab4381919124ea17e41d886b50f3e1c64590423d800e08f46b786650da21abc8dd849b0be60adc67a919f076136fe7678dc50e8908f6003823d0d721c5c3758dbb1ade46ec34d849b072611d4232941d044e0ec26ddc4690c5e2a0603c8568847b33bc2e980070e064fdc6b78667237649dc34d8f2709361c942328f6b0ad201e4039817919ae43c4553823d0c5e17bc49491ab056d08f62e980070e12357c8c8947b07622a6c8cf823d11bb048446e8a80847b3a2c11e8f3c9b1b04844b64d8782f252349354d6f800e4382686ce0f1347374475289a299eb40a4735856899df001c2b149338e0624cc3924405a26210146064b1b85420ac4329808f055a11d49fb8f1b07612a6e686895a9347268c6c34a7ba1021e240f585c91ec5268e0d281991c8923761798e428873256c7348e86886f07f44ad43f1874a27f21b0c6470c9e0cdc15b4007800e140c282870306c21bac0c3915e86c3001c281872f0a0a157c1574097812e2392157c6651599098638186eb1fca025e19c8f30800f025c87a800684734d94062cd8107e23642003c007012e1cbc2af85bd1b721a149a493d511fa12dc3758bad0c9211ec058807501ba03ec062924f15364e941008b9b0d9e3dac080938109d21c0c38486cf2322046c71f8e731a1a4d946778b1a818b001c04b872f0d0a4f5425b847b016203ec32886490966157c47e8439175a1bac6dc8703055a031430782e10d9e17f47b58dba818b157c47e8685086e12da003c097000e199c79340078e5e157c2b080970472) (ReplayFast.packedGroup 6 0x9f473045f18abe3f0c2f844ab80ae039c0058167002213f46b880070a861a6430f8df925760d2c3d387db229e12ac6bc82f906091a6602b80e70686157c00581670a0635c400885430d321c5c3688acd0c9640340c887db13463cd234cc057002217c636883378e06061a073c05709fa004436882610a060d1c1ca800b02ce35c400380e70abe0ecc19b87150e2e17c47e185fa8be317ec30f862f0f820964981864b071e0b7c8568b510956237c17c903f0dfa25ea207d0712846090a19bc05700221b44381809681cf015c27e80110da209841a38503158617ea02bc0e700ae004417dc67f0dd644c4368928f181a187410a91e5163d039e02b867f0dd644c400886d1000e2eb494780e70c3a0b4c18340e780ae00440058bad0cfe1bac8988d710da2001c9478c0d0c3a18b439785611ace0ecc07f83e11c7502668ce896480af002c6b88011000e150c7bf872f0ac245ec02b8099268e029e93684e90a8649ac122825d04ae23340c884cf0fb5026636884e9200e246c1a482150d721af48a787db066e3f7c6bc8099194a51bc66d81fd1959026604c8ecf099d015e397856100ae4d1c02b926d00220cf436880a709f617ea053c00b1ae2325402b926d000e1cbc1d980110da245ec2af85bd1efe0c94274920124d63e7c6d482451af60bec0738c9a80af0044003872f07660c64368800b22f6157c2de8f7f1ae213a467b834f1bf2015c64e8911233e0c1c7ef8c951d9e371470b829b1e2e133c3c38a811c39015e00880070e5e0ecc18c834f1bf21b44005917b0abe16f47bf8d710e0613ec92692010e2a3f7c70b830704fe398200cc5030935002e8ea80110da2001c00584fd150e015c30f80190dd62eb47f28beb076e0c3c8a78c1f1af20dd43e487c7106620bc63889b3258650f44cf401980ae001c0538a870022002c27e8173278e174c2af85bd025a140c3688f7f24da18bc6fc87c11f86019c12c8acd0c92192c20785f125760d2c34c8beb061e0edc8a78aaf183e35e41ba828f213a43f400c8ae88be30ce41d9820907c6524401640578022002c2f880568d33434ca2f86988be31b4438186eb030d015e02b80110016029c0b993c70ba6157c2f84699a92206540ec45f1825a140c3688703159a061c325871725f6403481840578022002c28186d100ad029e0538342830f140c0c3933286872d3c0038db9199249ac69140a780221b4400581730d32140c02bc3470bf5002e0cb80110da21cbc02b800b07c60f947b580a7042a099493542158692401c2f7894a814f174c0038307192a0044368855f251e16f419284e9066e49ac7cf824504ba35ec1a88c4f229e326c6bc8215014e368a19bc3070b7a0d248038aaf0416453c6808d79097e2b6c147400b80ae00445d6800b24da37e41a4400b8e5e174c02b801109d2001c00583370d724b7219bc00709d2004439785d300ae002c38187250c8e1b442fb910309f60d0a005c5bd032e401c35c914f17d635e4183800a80af1cbc2e980110da2001c1d9831907c62eb45da8057067a49b414ec3e30bee4414325838f1f3e06240c5905880af1cbc00383b307c62eb40088319069e37e42e98bb50da2157c94785610b7a1c0c112821f00ae1adc38a89111e1617c44588f091e263d0202bc3b306320d3c02b8337031614fa008c703002205cc098810f11ca1c5c1b180070022140c24d8929150e157c4338d7109fa14140b98131021e3f9401093171fe2150c499861f0c5e3f0c3e0930301aa191c9738909053a2b8a499c007076a00440b98131021e3fc41c685030936219c6b88021262e0e6465a8741064610dc84689a2925300440b986990a06001c5a78e4b2665219e008850502e64c5c7f8870310ce174c97d8f3090cf004498b81731fe20b9494081d907ca219a476c253125104ae06c8e0d01a900468ea836300221cbc2e98007076a150c095830705ae419c1f2917b18de1f6e4bd897912ca51cc4b3412b825645ec39785d3000e0ed400883b702561f6c1cc8a870a862abc3a0830505f21a3c4cb898122362662432c68f22351f6e1da9067092645ec70782f3073b17cc182cf031cf206946f7428f878e3c0c6608efd1bde147c83a412b80221c5c38c872f0ba6001c2af85bd09d2065c1f183e5156204ac3678f6a82570ed45578399192a0a3c67b861d078e094c0f5812b01890a3e67b83b5073232542a18f7f155e29d41e382531bf203141ce8ecf1b8a00cc580401186c61cbc2e98007076a2eb47bf855f0b7a13a465a8011060e3f0c8338399051e45ec1e38741060a42fc0fe430581de10dc6e88d6b28de0c1422d8dc91ac609146e28d1a8e8325ac25f8968878f3a5c6578e9310ca3762147c3070d0e1c9435c8bad1efe15842de84e9032e0a3c0a993d702020c8c07793651b210c8e7178e9711da32ba147cbb5032e13a467b81dd292251bc1829367048a096c6e28e870412326407782972516040422d93651b49004639785d3000e0ed42af85610b7a13a4008917b192a2eb42a1828f0732068c6fc87c11ff6444c53a87db01b207f20d1ccb50b0a068c005428fa0ce124c1798cc3078e0f044b240118e5e174c64a8543000e0ed45d68a870abe15842de84e9032e24cc09d83230732002c6fc87c11ff629d434382df02a6099c00882f9051e263c4c4898d0e82264a53ac7db018a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c00580c500321a1438180568033002c00c80cd021a02dc34281d307c612dc23d8194816f001c00580191ac203143428db9019a05cc28185050e5e16f42af80d5009e04345d6872503ba524449092110d72031c0ca83fd002a02dc12e9009053902de1838c950936127405b811711a62fc4776411794fe43f206ac68528ba12cc25880490c924c0c03f40cd801600640668685096212dc0e98bad05221c92066c00b00321cbc2b0855f000e1a146dc8d610e06192423c80cd095a48446f186eb0d9e212a066c6510c921a14a2e84b30092074c068807f0e4a1abc35c936d019a08941a740cd860e0ed41c583ae803300640058007018b4e2c34284b7250a11ec05a40698e060d3c42890fa80331c0c00586850032015e8708039893646ec23984651fee100c25840199b72002c0cb80070e061cbc2de855f0ac200e4281850500324f1c0eb81d925f6012406380d107c601fc18383b3048a3cc44728335229e2abc6bc822d064500e6397856100161a1402b8153022e0454034849b215214047f2803880d336e4003800b0e5e158402b81530052045c08a8069020216f427481970d0a031435786d127062fac18483630732075418384ab154e08e2062c0070e5e36e4005856100ae054c0148117022a01a4080804b0b7a13a40cb86850a863c241468fe5018e03441c69211101e0c1c2588c950c924db48038399053e097c53a40698d0a0ed41d986d107c643447f286512431015e00590f50d9e001c3978db9001607641f183b303ae034418380490ac2157c063807f019a4bec2de81970d0a1c0c02b8649096201a44a5851121f614fc3168219266501a664a84e90e06179c27d924d083e21f49d38ce104ae081434d8daa80af001c3978db9001607641f181d7009215842af80c700fe4bec2de86850e064c0c54383b303ae03441838c9509d2065c2a184fb00d2015c1b18399095a12ac55780c5051e313c574886521f901a60eb80d1009213ec9268ce300af075c06686bf040e194a005c0070016061c2e9806912b64dac02b817300fe44c4234812b24620c340b381330042035454d84368257015c0b9800b030e4dac2e9923102664d4497d802102a1015e003812b00ae4e2c13e412ba2f604aa02bc00b030e4dac2e9800704fa43a4057802100ad09f6005895b00d24dac095816d00fe11940d1c49b21c104ae09580070016061c9b5895b061a174c2de870921d20a6c13e8091215a035c0e98beb0d72361c17d9067200e0e6409081a285f70ecc1c1827f06610a6e003800b030e4dac874895b061a174c384940b1b762eb433f86eb0536100424d80e70cc617ac083427d825609f482493db181a09f400581870ba6361c637843684fb04ac003800b030e4dac874895b061a174c381870903ba378c38b829b1b0e0bec200827d0bd6126a200c121155e285425f8a0285f704ac003800b030e4dac2e981dd0536361c903895b061a16f438484051efe09040908aaf142a1304308412b800e002c0c3936b12b60c342e982fb08021c5437587170256242421b440185f6001c005818726d6256c18685d30e12150c20c8d9501b203548388687004a361c550872527b60b6c30e8dbb13463b3c20044198016061c20c940b05f6174c3848ab888ef0ed41d9831907c248dc1a7441985f6001c005818726d6256c18685d31536106423b80af004a4f6c606843688ef49dc24d91350c2a10de4ba896f12da25ac7e489788833002c87042fb8016061c9b585d325f6075c0a88d9501ce438213ec11b01ce0652130c08b0165061e005856282a349440eb40e788ee499205bce8b0dee3bba008c4770135002e003800b271600440b993c7016e48fc045810d031e378c0ca40b7802205cc28284fd016e3f949e3800700164e2c87581d70e061bac7988319066a150c21b87da816f039c0a8801102e64f1c003800b271602dc05a91d3293a1f0401081d7153604c424888f90f82161454d81d70a0614143818709030e4ccc8f287171fbe1be455788e71a51054600884fd0a0a0984073801109fa141413081730a06001c00580b7016a1f040108131068e4cca008c01104fa001c0a886eb05f60dae30988ed20d9054600880e7a03a37e4309401184fa039c2e98561000e002c9c584e90a86519405a949d004a00849ed805702a2004460682fb0c3e49f421b841914dd004605b80dd00ea5274a32938b0e121f0454d836b092223e42c280111c860be453b862114e5124618c909e86d72a2c1b5841994e212fc557427d8016001c38183b3076a0c6413e841905360e14248879f1941124638186470c9a1c54248441984fa039c2af8007076a1b4494783b3063241c420c86eb0cfe187491b8612883340747c5862e84fb039c2af8007076a1b4494783b30ba61584005938b09d21c24a3280b7016a5274784907100ea008c010815104762b6454d8aab1e1d039e005800705ca02dc057847720d9015e90281d680233dc46a18da511c2394a005d1d500ae004428184fd0da2002c1a083351fca49b42fd400b80ae039c00581670022140c27e8d710da213a4003854304fa1bac7f28bad0f4e06441f3914f0fb610dc6bc82d7155e0c1417c8f330832333a255c3231d290d0e60684ed046e0b6c07f801484fb015c07383430abe140c008800709560c1c7e186870be21c5c95d8fdf04b6) (ReplayFast.packedGroup 6 0x13a493d817705da1b441a886b91cde464418383db05f24ba21a8d00722320d42176c00724f645147bf80391d9a1c241768d5103960ebc18380fd0616096c76443af9cca237c68a8d571f5e1b7c1a142ed82ee00e40038ecd24f64514390872320661abc35b86470c9e152c93881ef00fe0ae493483068573193c32382b911be0e6468a8f788073001c01c888f0d721adc357854b27820f8c1d88fa505d90e360e68e7e851b0e346b0828c871b07642ed8a98851b0d84869403980720a321b0c5db05c90a36003809b8bb60a0201cc0070072244439081c7000e00e4488871d0c9a193c39081cb24f635444a591451efe0d84368851101361384146897f06861c7c500436192221c841f183b0807305dc00391451efe13a493d846509f6140493881ef071a00e40e681c501ae1c8404986b900323e948c842eda3220eca01cc4e90072451438183b323223f0c7d286b906c21c7201cd27b06320eb41c38fa5060e4f5c07f80cd0072124c1768cc71a6237ec78f88311e590e360bb8007228a49ec1d892ef070e1ae49eb83850312062c920828d076a0a241d8947b007303fc249905b00710e1e1f192ef06fb1c8c35c91ae8687331c70f8ce51b7a3e6c7d388311aa50cde32b865914210c8e24f90b4860b1c7c56d42fb8cae4c84a5842d183a6443a150c1611b410a7e4bf871f17f22d145ec91a517110a766e981a51cc50a6e86591e2851f0a3c2b442978256002c066826f27b20542148cec9043a0a5a147c46509350a36234862f1b7637e4033825904120a5a137c00b24964834347826e84fb15e425e826fa5da3ad211cc50316d508b62348dbb0c5e097c309421592f225b44b2827312cd081e6bc8985074e27f2102c9710afe25b20fec6670542194a0cdc15b1c15061e2628d8082a338a46fd868f1c3d04ae6798d68823b0d5c7a1411981f63d2a088c2d710fd043e6be8ef6807f002c73281991afe00fc3478e2881ff3334674868f19c903562e7928a819b363c6e0868f1b79031e0cd8d48816f25ac3a0897112de22144ba40a79b1e13e478c4097a5e6025c68781a11ba5025e0cd81991a0501a670f8dbd198e00ba01fd1951c8d00e61798cde80330e3c1d9400b9fd23a12003c03f007205cc918800b007e00e40b9936b0032059c00387030a8635c465d81330da20084088810f1fca36ec73f80d320e24fdc38b895b061a031a01fc00b007200646b884fd0a0a140c0b38173000e1c0c2a180690e5e16f42af80c5016e1c5c053810f1e62025c18d831907ce00fc06680d51e960b5c7e1806319fe324a06ac0c50936453c18c83350fb635e4255830505f224d2066c0390a0a02dc38b8336816f00e4034872f0abe002c282850302e600643428007175a1c9405b80cd100237e41d98acd2576192409884b10052484205bc00b007201a45d68e7f0a06001c00c8d7102ce150c05b80c729164cca05bc00b007201a43978bad000e140c06280191ae2059c838840f060e02dc54b4069801613f4282817300321a140868ff10322438ca1f9049031e0c645cd80911fca484425a4039807200640c8800700d24dac00c803912b60c346c380d5223a0f8417d906681ab002c034928521c101a600c80390016035438b86cf00d1035601c800b000e006439780d50122063c08c80cf0d0a0644a1f90490abe16f40628d71271a2eb439292110d5e12c43248651277e0e2c1da8fa50bee398419e8e1681ab002c34280390032001c397819121c650fc2de80c51ae24e3424e8703096e39fc5cd840d175a1bac08c83b707c21e9c92683630926383c0fe826e814f1c0c35f40698d0a1c0c08d943f21c6015e0c78b9b07d500e6003805700161a14381803900ae438201cc0c50071015e00c800b000e015c7d8830702aa41c41d98d710a86031401f806905a60b5c73f84ed268e085421c8399115a1f6a034cfb1060e05543428bad0e4a39fc35786b90d6e0124a4582d1023a144443e8e0880af00648bd800b21ea001c034800b0e5e03142b0855f003235c42a180a700ae0ecc1f38e5d187e099410a839909561f6c6ad8dfc80af00646b8800700161cbc06280690766157c2de8685175a1c944008911042a015c65a887d07320f1c6b58d92814f00646b8800700161cbc0628069076615842a180c701aa0f9c9358363068609741a880a710fa252a06ac543003235c4034800707662abc3ed89a319a9031e3ed89a3018d01a6005872f003235c40038069019a1b3c38b8685018a157c38180d5009204ac1da837d01fe3e2c935412ba50e31ec28886bf0bce0e1c1908e5a81ff1c0c1da837d24020dfc7c5834f09c218bc10f85e918cd03562b080ff096639fc3168014819b41c43428703175a434473f87c10c9621b2034d0710016001c06280191ae232542748493016e01a435786d10a024e0c54283b71a1902de342870323ca3e7c2768e7f10da034c3248025243101a6838800700161cbc06280191ae2124c2af85bd09d203341db80691236383c4d18daa80d31c5c00c8d7119ee001c838800b0e5e031464a855f0b7a13a423b920100d23b3c27d80b7099e371464e8a8107f63872066c685175a1c94488887d1c2d01a61da837d00d1031e0638e9d1bbe06bc71940c79bd2031c3478cfb035e38da063ce7b035e38aa05bcc951eb632aa02bc95f12f60e9c17c8ee88033)) (q (ReplayFast.packedGroup 6 0x44c8e442b381c22112092c0ef0249030e07280c2855f059447141c18b4e070214fc6ed125d02a607c80a8853b05bca79428f8d9e4412146c47524dd0a2e0e7884884fb19c44a8426f82be413a131c6750de509861319082847b0f04414422d9e22391c0db8f2c84473c346958e7a83fb12cc29781de80e301c477b412b825607f45118591143107f62c7859b149904ae52b8a1b0b4a290a08cc0871da1045e36792a282230f540888bf7079a2f5a088c3d516e9043e0878ff3143216ac51a410f948229342cf8a2281ff40dc81d832681ef18b443e40f3a7aa42149c540cd909a121c2448f44816f088c764409b85e60be456e409786060c0403f406980d2295c2cb8a4080d3412c2cb8906805f4aa434a400b801638e46f281b11d79002e14e8199033e389a003c069005e002c003868502e6176c2b594c308e6026a034c02f0016001c9e08173228a0e34a688e7e805f001c03485630bb601a4003802f012e002c0b982b8812f49ec67a406980d2001c2ed800b0a06001c8a2802f012e09f2034c00b005e03f40039145012e05cc0f8800b000e140c017927b162a0c1a017c007005e158c2ed8007001605cc0179145016e01a42b4846526d6256c7bf8ad124f2526c013823f1cda023417e40b780d2002c0b9802f051d02a6998927880d34384017c305000e026c017806929f2002a034c02f0016001c93d9345261a01a40eb8de3015101a6017800b0a0a140c003914500d211a411682af23a501a6017901d01f2001c93d9345228a3dfc2a19225070e237c04689d713da51cc510402f800e451414680070136001c8a2800b02e600bc0f887c101fe03d48b9855f02ce14142818f7f0a860abc56685fb0c960a2c7ef82e1016e045c159402f800e45141468007005e191c3918069038e026a034c007228a0a34003809b000e00bc323872300164c3493d8503228a3dfc6a8806924da001c93d802f0c8e1c8c6a883e3076e002c38e8655261a140c8a28f7f00d237e433283b325760a7c7ae406981fe3994145897f011a387c92d8d52805f001c8a2800b0a06141488184691599002e0038069001649ec8bd400b8016001c087800b00d200bc06680fb02da4cfa066c007228a01a4066822d02da1c8c172949a819b00bc00580fb01ee01a2005c0f3000e45141168069019a04448bd8007228a05b40a9802924220404013927b0396075412185db001604ac54e8563169e15ac0b084e906d211247679258822303cc003806902da1c8c326949b08ca41b42b440f380d203cc0cb917a81e701a40b6802f000e451408885db0ac62b0c2b584e9019a002c2328911111e03cc0a9812b020213249b2411180d200bc07c80f782da4cc40a9409788d23f0a034c119000e4514034822d0bb608f2034c1fd005e09bc08c8069000e03dc07d8007228a04442ed85631586025c04582610f4a3b22156c1a9034a340a137c007005e04640fe8069228a1c0c2ed8ac3252e09ba0fec11900d2001c2ed916e823300bc07c817700d207c207bd14501ed023638f94c9298d01a6003927b02320234034810f8bb629f2046c179000e04641b485db169d01a60038119021e00bc0349247000e046404683b307620ab41a7408da4f60f8c0468de280d30464034800724f600bc38181d7268a1a1423981fd27150d0e10e85fc8233001c0bb8069228a04646dd856908ca526c38e86af22410bf650a8a210afe2862176c0e501e234c208cc00705da01a6870802f27aa001c017806906c248940eb4069805e001c034927b039a02369e0934480d300bc07c817709d2001c93d91450e06150c73f8f7f068601a42af81191bf2489405891d30d9e19942fe81df070e023404782b509f61c6c1d886bf25d2237c8a782f3136a51cc4cf4069800e49ec8a28e7f1efe00bc0bb83430abe4d249c4824501f2474c91284e900d20a947644069a5d20bf417980690e3e26921a1d25f005d0c1600382eda28a0a36116901c805f001c01785db051900be0178007228a08b40bb849b05cb119480e8568851b001c8a2802f045a08f680e85628073379475e81bb1a4100be01c917b000e451401c802f047a03de9e08e7f05ae0c1c8148e6b01ed0446088902510fd09f658a8cc8847b0a3400385db005e0a3401c800714fa409416b827c807f0e04087402f807245ec003828d228a176c561856309d22d3c172823d007200fc856911d111e4f0416d891124d63b3c43e802e807f176c01f8578847b001c8a28e7f1efe0a3401c85db158645ec2ed826f047a0d0a15cd36b03e100be07f80cd198e00bc074c0e901d63c92017c02f1c150ace6fa8f21037634b214bc37d0e410a360bb8039000e45140f88f5101ea1f0407f8007228a39fc7bf8039051645ec1a1428b8e3e121c5004039a1c200e4003914505660a2c14684691f8649b4087428d800e0a340e98d6109d2001c93d84c9000e176c53e8296851b49ec39093c10d5e0a32145c007056600e4766927b228a05dc0e389190e421c8c9e086af0d721adc7bf83510a960d8c93881ef05723f0c6fc828705163d745738305030d0ae632382b9233217da159c0070072451417684691f8637e493682b30692001c76683991e750bb601c80071d9a49ec8a282ed111e4f0435c838d09920ebc1e3c35102f2401a1d7c5db1c490bb6003809b000e45147bf80391d9a) (ReplayFast.packedGroup 6 0x20c2400c92d2a022f3202bd43f00ad1b6e2b3894c8a4f47cc400435d8db60504293835c921b0f0c49645f78bee1b6447c45a18b42276a483d339184d23e633592ce91ef048451848f1824228ba476cfdf1cc20cc221dc6ef162610ec96d48eb877e274a276c963074a25ea255c1af095613b46b58dca91d34ce461444b5a6722ff21b0c1ab09d906ce1b081b3036e06ac0df8d0483670d8425a8e35036634721b0c8e911d60d8471848eb833e06a468448e9896a3a7a473c3bf12cd238e81a90570dc62782470c121146506761db819c881f168420744c5898a4fca458c4871161055e0ab890c8957067c255436ba1ea0daa46ec6dd22e923360b288f08dd31ba47e348b181d624e2456c0e5127d221695c8726910725ec1cd896690ff0f144ec487b8c820d3a346d2370d1a08ea43ac3b300320c64a3488dc90cf29a443d46d38da6382a432c4ff2765124629f850c833b12440d3819d1a1d0476772811d1c3121467ba85cb1ee5213607e9510909701ec72548499ffe1102422cba9072520c615b818b005920ae36b92d70de91b4e1ab8ede892f125c0e3818b260a0e2c35c8828892f14e40278496858f1b4c79242c185823c4476a82c71a611b4e78f8d311e32247c72345bf894a47e224bd2b7092d15162e686d2892f14ec3d286bd1859048e8dd849710560e4a088c5bf0222151459b8123168514f626e853c829317140a448298a72013c60847a58d5e1acc29d476981ca128c8fc426f96ce0bcc61e4231808609ba10cc04f27e6329c1a9841d0c5a0864118460f8f4a1da47d084571f1d133e267860f0f81203626687a588b21e923edd1a3202e0b72011c2430482008c03a80d68bf30a1c2fc4137a0d604da3d2c45308b63e5a3c3d237202e40b23b4c45508ba3e4a3a0c033006e36ca39dc3c50dc642ec89d45bf877e16fa39bd0e721c11c7e5ac8b3504e62d0238ecbd3184d1c6e59e8b5504e62cc20a4c4590e8d04de65d813723b20522387d06b0e5d1be67e6850a8def05bc88546f382d24a6a370c79f0a151ab603194f48d372fd458e8a5f16e62f548238c4c8d331b1c5e6440f89b6103a1d7c02300420ebc09b468b9a4e3bba33ac2eb1615164631083c10b2118ee1e083f28c37188482144479efe428c22346158d060b8a308c59f0e6d180e6018273176517de8918b9e8be349dc24d887d215117a6986929b0d6e143a1edc3b907b5179e36186f08b7f0f24a7045ab8d921b0c5f243f98cd618841fc8603045610ac3b443db8d860f6a2bac61314f208741e645358dae455228bc7c906d1126600385d887b70c5428b9472879b199c24c43a1946e0e841e6853507b627d229ac9df062a295452994730d860ee428bcb8b1f46145c3dd892c879b28dc1d085ab14a2286c521859f08e2136c52a83cd149e294c26a86c31086413439c8575296205ec29a455f94a6290c361855e8b57294452a86570b56293c4fa8a1b146e478452984d525ee4dfa2d5ca5113ea0e8433f86eb0b560f944d6859b14a916ae43a83a08b370eec7464591a31e1a84621454d90be31c2282c3151a9d0f6e1f1854a85ef0c4417b43cd87c621d21d7c6630b210ea641d86908743290c1d483a10632295c51b86e1075e26441e6888103ee18ec8c3817b28d226b21e6ca55123a294a1d0ca55146e295c4fa83af132201a41d043af87522954521857f0b0228a47e58a088753295452b8a370dc2271c1d483cd0a6a0ebc4c88a55138e1b2c1da854d135a46b483143af8d96295c51b86e1117e0ebc4ef831100d2290c38785810afe224c5048a290f6a0cba1d4ca55138e295c51b817b148614144c883db0751141651b83cd00d223a43338a55138e1b2c52b86e114a2141432b90111145165e26f91668b23109c367946a8b0b03949ff91f88a0b20342828473125515e67ba8e110a363dda18bc659062d158e310903e8ac33f2c140455f98a2277a2a5c72f278114d680894ad2305144618883c1295514163368b6c8a0308dc94644fd8a3e3db227dc2c5058e3b4a23cc65121a106be0d784791d3d13b62558e31037a370a267c463245e3fea262c0b7194d130675b819d1f01101e1708406835f11e40d7446788ce3fea25ecf031a820b0c77044b5896a06746a344b59cae069c685447988f235ac6e781ab1b9512ae0d881b71bb5124671c8d2103663a8a1f6d34f1e0e0fb47884479833a066470a4477823225849cc44758a7e459c0164449a17247e21a1c66506850df61be8a52835f38d40d78de088731adc2844437aa0628f220cc6e10dc6276a1cfc9cb14c20e7c4fc438d93fa0e34531440f8cda3f3c2ba440d8d9252c2202c65f1f190e861df888311221f1439c83a0880309dc01643eb87d63abc75e43fb8e7615d21f5c5bf0b863ae21edc63b11010f561cd89f4879b294c58b83cd18622fbc5ce8c3b18921b6c26d86c706260efc35643cd946e271c4fa88f714ad0ebe8db8a56873302ac23e438da89a299a1beca5713be05fc4fa437b973612da1bbc3e318950da61dd837a86cf185ca8d4361836a345a160d0ef05820b146924351889a14d21a4c44d06cd06e61a481b9035e06cc68141b99a1e06e46e943499a9238640d68e58824b021c092430f87fe112c21943058b9207aa180c61b0d150b96187914f16220dda156c2f311d500e601c82ad23810b863318f268573))) (q (q (ReplayFast.packedGroup 6 0x6c42b98177023e029c27485bd27e611fc988851510ae131c3b783250ef61f840c2858b06da470c1d88f0683d317540ad80e91c8e0424093876b10461d843bc8f250b7a05dc79681b10ae648f42c489ad0232145428f847f090633346988f1f238a3c6407c8ca701ee1312074cf2508263c640748d3105da07a41708d8f14fe3cb42ea88fb1e3e44d42aa82fc85c3104c1708f1883d3104c78c81e91b1e0b8691a85d483d3127479280e905da34c417084131e32010c2de803302b6040c53e8ccd01f24b144d3847f0966329c122949708b63cbc47a8ef681d30b8479285bd18e603d40e285512482333424e92b501d2363c0ad810303d23c7c22684ad890e13345ca812683d3071407a92b51b1e040c0ad8c730aa2333492089ab05c2104c78c8043095a132c0748f250baa07a40bb8015024e091407b87672102116c79744cb88263c6493293f285c3104c78c8c7309d250dc6c784f51e52119426585511232490434482e10175132e27494371b1e3cb42098f191e4a34c417688fb1e3e4fcc23f84131e3213a4a1b8d8f09ea3ca42328403099614543cd93da899713a42098f1927e6100ca1b8d8f09ea3ca47968d3103763c9425182ed0b7a31cc42b876f0ee61ddc85887f50fa6108c57584cb0b6a16ec6668f2f0afe498c2f5945705fa298c4bd861b02362b92209c41114da029c5368d8f1e4a16f46398a7f082615444168ccc88273c9453f89b708a616f469882ed099a201c40187e70eae104c00780c103763cb253fc49d248234c42518f2c94fb48b42114a6d9e5a50dc2748f25136e114c2de89af1a620bb40dd84a3279526de23f848513674b1466649af821a07148e349ad81d20214050c487242a02823e7c573010a52e2227c16b1c8d0fb628d8a7e82d7497477b89ad007e1f3c4b186d102d6363c9cf883f1f6e26dc01f87cf13520fb20b5cef7135a113c3e7816b00de37ec01f89a900121d8c3c283eda1823c920b5c9a9007e258c1f6939f1b1e26bc0b58dfb00121d8c3c289b303d526de3c2878f23ee36123e7c1e1007e3bdc4d6844f0bb61f3a4d7c6d118e614544d747cf98e6271c1d086d10a2a1f3c6c789af898e37ec037852b0a623c4458886be8f9f05e4639810d0f9e20fc7db8c6b246a49b4999444f9dee00fc0f08c731e5217342278dfb135e3cb42ec851b074229fc29c8d8f085604340b88fb718d6294c5278a550d8617dc52849af9e52173401f81e114d9113e79485cd135a3bdc01f81e118e601bc4d78f110a2a26dc3688b110a663c7c22788cd14db17644b948cd9e52173401f81e1039e176469880e1119926de2ec89c6936703bc79249afa13217641d049ad864a4b5201fc03f1bf6069479649ab98e600c494b8ccc807f065c79681a9033e06ac6988e471e22044c88a809103c200fc0c649a982ba05846fd86411b1d269e0ba8ef6922b04340cac08b247e45440ca48f584ca29b2420c8411a763d642508f529083210469a849f1a6d21062518d968f6f29f470243a98ce218841d492d287470e8c45a89ce8b3b128c2ce46838d121a0c1a946778cee08bc3db48218e36297a24cd01509311e860a08e228e770e6ca5888891102222c3d48fd10fba2452371c3db0a89190e47a83f48c67040c27c81268c63197c42787a105250a6e1dd829b06d118167e8817d077a3b1c4104517873609b4591869d0d42181428b440d87361032277c66b0ac50f760be864312190cb61e182f683ff1b0c36b9138827b0f7437186fb0d960c441d289a71082450c38386310c6640d439d8893112e04f43da87bd10d21f74905832d219a466c12681ff041e13bc910943a90830f7437188871102222c3de81f70fba46cc42081a52335269e1d286cb26fa0fcc31892f50fad1f1e3e287391cce0da22a2c39b04da42547e887d50f8e20bc3de8315077618ec361947304e650f446e82f105de15141fa40dba2a643fc06d486186e621824d0c9a106e64b444d649a186e61cba4cfc4db0b4620821b9c9ab136a26844d88657228e26841b98315133d0dce96189a1136a0e6c383888706e614544bf43738f7a26844da92c3135226cc4d384d9135e0dcc4db49af93421c04961829f0cfe26bc8c6899e93672a044db899f0dda41ac09d892d13652a064d089b525860dce1b9899e909f197c38346bb8cde213a358c6b10d761432200cbad27d2110a13dc27b080114de26e8555250614da217c0e5094210ba53fc15f02064d8c42b4a7d8a3a146c7a94a7b835e44b40d944ab84ae521a1b0d4df13fd06be0d78361095529de368945094e729cc559859f157529d65dd8be307b6305a00bcbbb17f6005c5f1493f8cde19c449f4a738b46169c6004a718dba46ca409cadf102529be4fc89fb13a629a62c889f6945328b451789d90b2228aa511c61f0c423a9a497c92f13d5283ea3a8a5e94131b8c4b240178736005a4d2ca5b13ca27ec50f90231479268e81189e292ff26d44d489a12586267c62889aa92c329744f3859114c1256e4bc895192de0f6c4b2494d89ba30aa4a5c3df0d2640bc8a894d28c37279ca5091490926186c52e493f96722d4c5938273169521163688319108924e61ff8432926b0f2495f49338cae1974506492f93aa05fc507492b878a279a494c6d70dc627921bdc68506f524863428bad21a221f43289226923f37c4a374831a60a) (ReplayFast.packedGroup 6 0x1f741c58bcd0a860b84941825512fe4c5c95e42e1979a18ec1e082e105e60bbc17883f50c86117446488c525150e2e4ee858113a902d61f1844925fe1ae411e8b2103161a141b688b5076a419c1c58493060e192c23780b5087210a46608ef9090e0f044ea446f924e43a47934449847a0f8c3428bad1746292c37f89cf1496279c51f8a5d14c62574530423da5fe1adc357868507c64f045d68ba30e121cbc11e844903de252c4308255089f048451442558a121434490887d135e12ca11ec6851746095411e8007148e1604506444987c64f042eb872e8873218458188df08524dfc444888b10661f74669863b13c510a64ce85811025108e94190e084ab0f8c8a88bad0d0a2e8c06285f0847b0f8c3428bad14c608f44938961129626d211eca4b0dfe0f8c8a88999175a29744f393c10d0a2e8c508846f0cc208f4249902f0d2609543978a6123be001c2eb4413a926110a204c4d90c450fee32b851687a311c41cd817d0c0a0ef4440886329621f2c34f83fa867f14e43d284dd120a44ba185ce911ca2067c7b240c79d46031c72c42ed87860ee455142e18f861a8c4e442c7860e006a14ed16323a21bb494c425d8d8a14c48bd4247a90a1c1a0b5c3a112e504d6085813502a5055635784388293465c09340d5889a0352094c30b0035029e50389eb02fa25a201fc3a1053900f61a082528037006c742803d014d006e01e803f003649744b94045a52647e201ec03d1d0a01142274079a42e16ea022cf2d007a3a1400d93f8807b3cb40aa8dfb008a00f479481770252391c0a48d31009203d400a807f1e4a3c7c232851f1e32360c3ef883700f1052600d81490a2a49841d04149817204a401e8f29032e05242328461058d05260aa8dfb0252391c01e8f29008a05240a38ccd0b3a3c920a4c01b00c62d1c77b4129807a3ca40bb81551bf6011400d81c51a623c9425181291b1e50dc91a84e908ee170478c83a108a614542ab88b1270e333478f804f271104a60e28d311e4a128c176803d1e5205dc0aa8dfb008a065c00d815b020623ec78f804f08c200540a38ccd27ba1d6c3b28771028a145477b856523e213a4094403d82aa37ec00d825d1c8e0714698814902de00f20a4c01b24fe1ab412e8e4702aa37ec28d815f008601140b5824703f64e24a1b80dd199a13a47928031029109760aa8dfb032e006c792851b0b8a42ba123cef702d6150c0aa801b107e3b1412782471e5e3b5479285c50742133c29c416b838a34c40aa8dfb003600f66c7803d1e4901e60cb93d11e3e127c7964045832e3bdc0b58e851e4a03bc13282e104ba3b1401a807500fa01e45ad8ed5008a091400d925d251605740b281611bf63ca46c7810b103e245c2fd42e19e5e116c792416b803612ba0aac01b02aa34c40b480a703f63cb40cb80f9199a487c792415582d24f82053c1f50037029c6fd801b02b2055479481631b1e042c0a980a71bf6006c0aa8f2902ca3a1477b81631b1e042ca7e8155014e37ec00d8f291dee05ac7238f2d0ae6058c6c78f1118964c5c19f81fda3163f8a0aac01b014e37ec63981551d0a058477b8d8f021607f400d81551d0a029c6fd81611b1e042c0ac815282ab05ac723801b00aa029c6fd8f251e5a15cc0aa81970392072c6988f110dbe128c8fc822d8eb21dec1e8818482ab05ac7238f2d0ae63c9400d805d02b2029c6fd85bd05c208b40aa85150aaa14bc78f849f0b6a2adc41b88f30fbe08d49fa8c5f1e31055600d8159014e05546fd42e1814e37ec95082e125f23bda170c0a71bf631cc298852b0d7e1b4496a416b803605640538dfb02d60b84742416b82d614540538dfb0226006c02e8c7302c226a44668ef71b1e07f62aa81358a6214ac09a416b814e37ec8da816b1d09015e07084490565006e2ed84291e52029c6fd8f251e5a10242978f1f093e006c0e181c9039607f49218e46803710a47948f251e5a029c6fd84090a5e3c7c24f844d008e156c02585bd082615cc723801b00ae363c92080331a620bb423b84cd292e201412290b1028e108c666441388523ca40538dfb0826499c72340578226012c25980f5282e015a209c4291e523c9479680a71bf610242978f1f093e11342ad85550a2a05b426293d1156e20dc47987df046a104a262c17b014e37ec2148f29081214bc78f852b0ab614c42aa85151e5a3c942de8c73045a06d49508d310d7e03d43688fd51b1e46fc78c92df199a484ca0c9357017510267968f25014e37ec8da8e470ae613146c781050812065c0e48d3105da021c25184c7a9e20302262c0a7261a37ea23bc47f090e26ca214c5430ba9104e9fa84291e3104960b081248813029c8e88dfa85c3070c7f041e98226070c8b140a78bb6029c2ea40e9804a102467540a7814e363c0b780e91c8e042479285bd1e5a06c42b989ad199a03e40f48f1f08c2005420982e10a2a11dc26293d488ef391c2b98d3105da11da262c461200a022467585032621104e07c8f2518e612742518d3101124f5494b938b268a073413a850106a643cc77f42e1836204249e8883710721dc43fa875d028a017402a9399099a34c423f93d483d306c4084844d093e147c9e8883710721dc43fa842f028a34c402a939327a9029e0748e471e4a3cb40d880a71e3e127c28f93d123d6215a053c0e91c8e07a427a8f291e5a)) (q (ReplayFast.packedGroup 6 0x1b0c3c883db0b02257c25889668927124c4b640998132259a258d05112d1124e4bd857f12e1007600e857484f7007413d4491803a20c21bdc01d06f5120600e884488fb00742484123803a048a23bc01d1a9911d600e8474873300741cc4097803a025a148c01d05210ade00e82b688df00747384449803a11f221cc01d207110a600e9506883b00746cd43cd803a0f32197c01d065d053600e814c828f00740a3440f803a23fa202c01d2011098600e826085ff007417f43f7803a203a1f4c01d0839064e00e8192879700749c442bd803a0af2193c01d19710bee00e8c7a85cf00742714275803a214a0c6c01d16f904a600e853e805b0074016407f803a01fa033cdd719963a22032d12713cd018e4528ec31485013e4729006805f19b4017404d9f5652ec7ce404b87361b0c17982fa80930b0c00d401f88523c7200ec8d700ca018c00f801d0092012c033827511b2232c026889f009e07c41e5871111221ce492988a7025224240c6915111420c3417c86fc825309d402683e9009a438c465804f04ea2364026889f07961c44448873924a6229c031806503e201240258067295a228418682f91a0d013e026889f04ea23642d488bc809b09d4465804d10c21c9c094404d864e05ec17388af117a232c13a88d900ca018c027804d003e0124033869307be22cc16e857b08e20c3445f857f081e454445b88b9026214da173c2e711550c9e455827511b2232c024804b1fce0f1444888970e721f7492988a705ce22bca5684eb11420b840eb83a703c20fda173c8cb04ea23647f388910e72494c45387c5112a20cc336865700c60074202839b081a228484a88b704ce19948c882271f96187c0588b19064d09d646588cf298a230c13a88610b2222aa13ac8cf0d865314461862129aa2284335804d00921a1c13a944505ce0ba41f08563073622ba094c06300ce0afc179812884e319e420241e583ca356c6ae40c9a35211a482a82590dde1a04505843904e205b403f84b328ba0324485443989ba139435991a920aa1bbc3408a0b09624524a658649173608042fe44299a5e1284790441f8a92163426d869918f2240a175c2eb13290e2e33a8b6085c30bcc430429b800e278a05ac39b13a5005e17080b50d0a0e2c83c8ced053600ac384841f1042297c99c8016883f0b841c5868520f233b414d802b016a1c2499c914917c60e5e1cd8bbb184224945aa438b853600ac05a8a5f0e3a29d450789f886eb305c1ed8bba853700ac05a829b19da297c4f18a6113f20f6c51d42e18056298214dc02b14c202d401589f900560a6c4f182e1129225141ba42e18b020b821bac6e314bd0b8687a8a0c853700ac4d840b985e602e211ec473071500ae11e82f300560ba44d0868507ca3d240688fd9175a0b8c35792850bea4ff2015c23d05d21b3c01583e501a23f6467c8fbd170900ae274823d05e600ac17081970536152c39783b709922cb45298369862a0e6c32b86c307b63e8c89987bb10e250f43138800853708f4179839712fd08f601582e10736195c380868501720a6c1db83b9175a08f459984ef165d08f69c186d5175a1a144f2823d13c10a6e170802b0736435414d42cd859a273214dc68501720e6c32b937f081a1c1c350829b0c7a19ac1ba87c91fa220cc3ea83f706d21a5c30f841f203a237a20fcb5712aa308a1b4c1e10b9e294c2eb800719da15545ab429b8cae0e6c38386a10d3a4dfc206868501721c0c14d826704d6265c82e847311bd0b368c8899685371c041ba87c9106620d434a846b090241bc5ab90f5169102e61cd86570e0219c413683bb059a1c1c34e86a105360da405c93010f910b3613686710e02222444087a91fa20b3435480b926010cde1cd8d4f07e61a8445d87d68057107c015927b10c100ae015841f14c647fc1708701016a1a14384872f26720cdc38f83e529422eb425a8c250cb208f219bd1ff0e021a1487a8373066e0f9411e8bad14b9107e2148a6305c22584a1390f50e06531437589e7139e46742828999072a19948b082272592107c480827b18cd10a6518907312460fe64b08a62853f2d642c88c2480571a1483c872f13ce10a4676868520f20b84384829f00560e5c5ac859111d10e5e9f4868520f21bb42aa870f0396175a015c3f9072e29748958733229200ac7a38b9288531a1483c8ced05c202d487e83070e1235e41d9872f26720fe42ff869b0c423c142938ee887f30fe42828b6f0e662d621fccbd10e662efa1c5c6670ca50b8617085bd218d0bc637382f30f8619dc81386370a990bbe13e89f685c302d417786570df61a1417089f705e20f947a486d5047a27ea178c2f10e5e40541d042f1816a0b84537837285c302d4177865705c21b4438486eb228a2fac397933905e21ccc4bf89d313f619c47f742f18cae2cec5d285ab17ca19c417986dd25c2187c57642ef816a27f2170c0b513fa02d417089f70dd62eb45f583b705de0bc45d683b713760bde92982f7110d0b8605a82e085e327348848b3e85df2ddca158b2485c3274c4fd862113761494351423d87f2409c42f80d1047a1914133941e84ab198c566423d8bc219ac1fc884306ca11ac83740b587c64f0497f86d50d6e1ae43578685175a2e8c0cb823d08921cbc2de80b520a2455c870893311be0e54361937f1112221c4458847105e) (q (ReplayFast.packedGroup 6 0x10ec02585ff013a21841fc86590bc2480c42d867d10ba1ce4179820508da19bc4989253044e188436c86c325c1089e4fd8997096a273204ec2c7074610ec025846d08fe2fac67686d5044e10dc216827b013a298a13dc6590c4223e441d836e844f33b4196809d14c61844525409d84e2237a025c04b013a29742c08a44813b1bac33f8bad233e0c241db8861040a02f4236866f05e6480c42d87a30ff60b2489b84a8809716f4274846d0cb2136402589a10d0e02743758beb099e081421b85ad062e1efc40888271112141413d839b044d09ee531835d13cd089e7dd8a48813b296c52e89e10d860e6c1dc83151f4644cc4ac8368809719bc04e8a5b0096297204ec7030dd619fc5d683b705e609b4380846d0cde1964334827d10ba216c3e487f906ca1e8c35482cb072a24f4103822b0cca4584113861d0822100c480848b04f6027225fc70911e110ee23f90e08833263c07f8a4c874753ec510438f8b1a2862163c2c7097e53ea169c2a724a50b1e25f8a20854f220439c81f705a505361698fe7058e274c0a688610962279a0a6c66d1fce0b1c4e983bf206a1064471838f13ae0534153438f9fce0b1c4e983bf071d0b1e07f8fe713060b4c39c843b10c20b1c4eb85b1040a0f7c8a889b924a6279a163cfe701fe260c16987390cda0b1c47183b722a226e4929892a858f10ec4308fe7058e19b40a683a2887724a48c343a3840a519c4ee438fa0ca2772169c2d31fce23ac98f89e485a70b4c33682a7840a519c15342d39fce19b4153908f13b63f9c15388431252461c385886113ae0534068869313c2181c25942a79fce277207fc0ff054e0e9c27840ff81fe298a163c9db259a2772153c9e501ff196c17c86d7054e03fc1e2854c854f188430f82f905121c2439382c700363ec421d838f078a13c41aa8f43072a0e9c1d183df05a60b5c52e891b040a3d44153930d28ed10ee144820709e223ac0ff89e6871f0be4384872700360a2421d838f07460ed48448f3a88770edc4f383a703fd0e3e14487090e4e0b1c13f86210c3e196c336838f28be0e544f389e103fe3c0448e944f1112545c0c5883313ba10ec2d0454da982279a2a5c66b25c102860d88573020a021407580a0834332a464b81a1196d10de51d8293886e27c451f839b052615344ed45378d0a4142149c88124a610344e18a250526152c4c642939102103451286570f3a0be41358293041614da2a6cfd1219e263429f8a3c8a97089c29bc6130a6e281229fca3f14821b0c29f88870f7a20bc2a589f113b650f418a83b90dba2e7c30f8359244628e22a5ca3f13b6352c4e19109065a268229fc6570a7e4dfa248cfbf092114fe1cd925313e2352c4e1432d947e0cb44c682f90cb628f448e86c3111220cc3228a390a7e29043758beb040a16dc4ed453f874e13c44ed432d947a28fc1968a410a7e270c1d281ff078a276a196c6c307c245444e19253110e20bc5cf8a390dd62fac102832d13b514fe6a584368a6f160451a433f867e4c5c9f54527a3b24cf42ef45258dfe11c435d401380264d6a282c5a318291406975917b0c824a0a276c1df03b203d406b44eb89c20c8435f435d8786050448686ab06b9139617b8887230a27da271cfad1c52146c7d744d9a29a27f20b3c16722f6254c8b844cf99da13742aa86ed099752f49f544c997ea2eac5f48aa5170e0d8c3638c790dd113160e485d6858f0be416342bb8856215209bd317026d027604e82ba8987193c38c900c896b0f8c8a844b187361f1a1b9c813058d0c768a894b684e31b0c21685f6842b15545178543042a09c44f742998cd60e6c2b14271946251cc4ec42158aaa28bc10a8a33145a1bb42a1943906e609c430f862114562eb46068a310a5227643d389c1076e0bda138ca2d145e0a6451892c710ed08562aa8a2f0a861b5c43f821504e221bc0fb903520ae28ac33c80c9142909c636b85e7146108562aa887f1462155451786c30c3e08542a1882a842b19cc33c8a2b23522852064c43d019108164bb897b040a22040fb831d12fa3f9c4b24205898608144af83a7042a213a102c2051a96258c9298976840b0c744be896711ce220c352827112be08144b186cb25560c4c504863484e30c744be91ed04e225b487a896a840b3f2c102431d813225ec1d384ed1106352c4af42158d8625e204cc21512be25dc04c896512f608544af865f12ee0be44bc937f111220cc32289750dd6222c3ee863b233e218210ac2151a960c72249d3c5020d0c764bc83a90e124ce44bd89630d96124c18e831112c9124e4bd94b112ed0c764b6896312f61b2c44387b5105e0cac10584930c3e3b2210ac9670962218425a831d12f225ec4b186cb12ce12d44b2821507721b741ed94731f4625bc2a187bb09ba14ec09d91b2896b25ec376895a863b25e438186d1063a1afc4b8897b0afe25b426e8950863b25c4343897b0e060c7418d8d75031a4682258c96712f6226444e89790dc62592249d43d12c90ea64bb897b12f20ea4258914512ea124c3108faf096a43d4261cd7512e112d64b7897512d64a2483b43a9a28a25d44bd901520c212d44b5897710c225cc32b84c312ca0ea44bc44b1896225bc80a896b096a25cc2c78970896b4054376849309ba451483585550c821be2258c977228a25d44bd89710b3e25ac342897912ca) (ReplayFast.packedGroup 6 0x320449c87f10f2e12e2088cc6102ba4c3428a803b18fe01e46428455008a318462982630da214cc19a8c7480f3321c0b6807927ae3174630930d18b2054c0808029008a065c01d8c7f00a2049464094bf08c2127402b8c5703aa034463e8fbf08020442092c05109f2052203cc045032e00ec63f85e10a2a14bc6438c81089624e43ef883700ba31749e48c81093e320a036c0e10b7d017601d8c7f0896178449c87df106e01140cb8c61039e074462b8c7d094a01e2022cc61008a0b346424045808a190462c803b18fe014422a84f7048e1e5c3f688170ed6153c9d185150ace3172022c05d190500ee64180450076318402ec5c9190d00ee01d864102d2458c13d803b23a201143208c59006609f46348c8301e2094402e8c850b8a321a022c03b0c82320c13e8c690bc204940b49163008a20240368c8904a2116c347862a808b00ec092916302d21904022827b991201b663a93230bde01b2022c767007604948e8804518ba190462c803304fa31a464180f104a201748fa8c84824b011462e803b0c82316463081250ece538c192836318e9049601d8c830bc61fcc092917b0a2a14bc64393df190104966418c8508b2011401d864104f6145497c8c74808b00ec88b8c74807709f4634803b03d20744022403b8076321a022c2c718c100ee62e8c830076321422c819704fa31a4078805118a617140228c8108be100c09281cb039231f462b82c50946030c2c2875b0ebe11fc40c87f727e6134436784e90d1e153c64485150886182c379412598ba320c01d8c850b8a11640cb827d18d203c40288c610bae0b240ea8c57024a128c0438c5901824c343ad8515103253b2164c2c718d10116641803b190a171422c819704fa31a407880510bc6505424f85190fde011440a8c57098a53b201dc03b18ba0b24172403b832e320c13e8c690bc6044c1678d61039e321c9198c7d0a2a315c64082c527be4a4401d42c9860a318413e8c69061a021c164430d820a0c146308033032e09f46348c8301e201442f285e3190e17240b293650f0613a4398804726263202182c197190609f463485e50bc617840f481cb0392317463e8c8718ae0d241628041010e320406192330eb2040408586a700663162166d26718ba0b3464342e59dba3162166c19f04090b2662b81d5058f0fbc63e427da9ce31d213dcc59190a4dc462e4263832e3f54274909a84971154123c5e309ee105a0b2c0ef0609058e2e98c8a80bb14bc640804700a2017422887e482bb03bc641405d8bc6178428a852f19021144219405b8492092c634840f1911014e2f18fa9190501460288c6102ba316c0b08c59021631d40b28c8500ba056462985e30bc24c3409a92330a2a13a42818c81270a31fa028c05d00b6178c02881e918b6056c62c8c75286e098c27487950fda09ea028cc7518ba091c62c836302b6316c0b18c85020a0154029805100b6314c2f285e3064a1b4412e81970396072463e8c57010e1a9c38987590f264d849858211057e319491b8c62848f017462985e30bc209f43f8824718b64c3498b85150da20cd421985331901091e029805100ba016c0ac85e50bc6057c0848c85058e091c3c687950e621fb4043808518ae315407a93d508fe105463f850308ca311c4a3807e858f4eb4645427d80ba016c2f1878f0f2e091c98b932b18b613a413dc15f082e32142818c7e848f17941928341048d098e2f290a5107e0c94123c21118c505ae6f8830c81733cfc0dd8d3280c729545288657044e27d4131806310c202e400b8a1b0a2e290a05cc227058e081413d806310c2089c4fa83790f9202e44c8909d111605ac52a824714a102e63d4822713ea018c43083d304c6295452891b114361a1405c406384fa05ac368822713ea2954164899115fa018c44091ed109e306c36184dd1e2a1424165c42705010b26528816b14aa0b240318881048f52c4364824680c7098c13e8ced04f61bb4381816b14aa3f4417280628593089c163c3d514a909f652a8a37044e157c4fa427b844e407a131c22706f9091e2b08c1a82d7089c4fa816b10c2271c1898a550d962c5c52886570776091a0b5c227162e271c4fa8a5114aa098c0b58cbf11023f441de901b2379098e52a89c70d96089c58b89f504c6295a0b5c97319da05aa131d39713bd089e4ef8a5114aa294c361872f044e26446a589c72212494c1698861110e295c41783e1173e4284527422794aa1b0c52880ff0f2216cc52b8943149d027638186d122a2124ca56402f858e0e8c025802f044e02742c38a32844f19bc32c858114921b0c36b82d308321eac4e28d4b13e500be5338a4b0cb219bc53186d70b4a00bc38588951066224c3de846d0ffe129c21586910c422974348861f01fe0bcc4cc886113ce464430c83c511aa273a04ec04b14ca1b0c1d1866f058e196404e836f10be20bca1e89e8813b2994361934b1336187c36786652322274492983a5110e43b44f4404b88fe0a0421d84e907460b1c025809d14c61b6413d842b085a28fc10a894c813b02740cb82c7074610ec02584e9044e098c51e86ed042a1374265426388da19bc2d686e5085a098c253861f13ca1ff43fd83c302821ef442d91b31e9a0b32113c7090cde196431086d90d8609ec1b7842b085a217c41785e70a864d2c4a6853f1319027610282c70746))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c2f2805f08b6322420785ef18d2318c107800d051248fc62a40358bc617841a84027832e005463f8001190a119401d8c5b18a6321c0dd81bd18ae31f407a924112320b643448ff70176100c9ab40038a0650da000cc830076316c2a1802718c2000400180530206042409f8c59006a3172029c0010076316c0298c570376321a029cc83004e3184000805b00ba3174028805318b2314c2a88c552482127407584590b9613d4256405d80a6316422c94fe80a7150c001803b18b600d462e81b1190d00d62e5816f08b20144a1b90a509d20c94029854e8007065c00a8c7f0076316c6298033006a00c462c8c6318aa03e494b8c57035a3174a1b90a5021a4b14045883d0a0e0bfc10b84748003009c6308c8300f231640b784590076316c02885cb0002000c0848c5d286e4294274832500ba014e2e58459002a31fc01d8c5b0086014440a881710361fbc85887f500a6320422f80610796329c62a80dd01fa03d4243908118d2315c26982f50145018640e8793101600ec62d804300a217941228061042203c4631825b18d1000664185cb004e318403c8c5902de116400a8c7f0076316c02180510162315c07a805b00d6234407d87730eda13a400087f3286e014c62e8c81010a329c62a82450272506c4a3826118d103ee0b7801518fe00ec62d80430bca178c03588d10ede1dcc27486a70fe600d4018805318c603ec62a40b19906172c0138c6100f231640b78459002a31fc01d8c5b016202a401a803118c6315407c805b00d623443b984e9085e03ee9da845f1901016e01d805b18b502a6072801518fe00ec62d804300a217942f186a701521dbc24e84a1028a320428a91348163172c03c8c5908b2150c00a8c7f0076316c62980810106021c62a8c5d286e0434962923f09d2141c23a847f0842106c24788d1115a09dc28a91cb190101e603c8c86815317942f1910680f300ec62d810308b2146c2e284f511a1009e64181e10a86175c01340538bc6178428e8432804f174403140158bc600540138c8508aa12e2013c0271905010601d804118b5009e2f18015004e316427c8fa8804f00540288c530bc605cc0298c8908ae105420b847f09d201e46308c75190612140778c55026647649fb8e41004e00841928341051202c49b58c63041a01d4377823f18c901e62f1801500a6322422b841709d2105423f80a909123152029cc8300f232042f1801500a6105c274841508fe05cc01d8c5b090a3154054923118c231749ea819918ae4604a0440798bc60054029841709d205cc629923927ed01060d28c86802b014c00a403d880a31d200ac03d18c2057403c8c59006e1fb40208c850076316c021805100c20054634824904a2093463a8c651912318c58f834123e1005601d8c5b008601443f6803700c209140208c8500f231640b987971906005462b8f1308d23224a72824f18ca318c16a9236802b0104642807918b205cc3f387510fc61fbc01b810b1902005407d8c5501064fba085c5e30bc2128421840798fda1dac01d8c5b00a218ca022cc53049209441268c7518ca3224631927d040217b4a05860d066604a435f4041807a31843f6876b0076316c0208c59020613dca1d4041808205c463a40418fc600f463080410f2e205c02284e90076316c02885cd00bb153c02dc51b190d01169188c5c80831db401d8c5b055e321a01ec03700a60114274803d190a13dc62c816f24624cf40208c5c807b014c3f387510fda1f8c01b803b18b6010c02885e50bc6320c02e80dd01fa03d407c806118d2315c62a805b049a4e3c0418c6518ea318c1448731007a040c62c405d990605dc02987e30fde00dc01d8c5b002a32046c18c86802b1fb401d8c5b008601442308015048a01840788c69032631d2029c453190501163f6876b0076316c0228ce718b101163f1876d006e00ec62d804300a2314c2f285e302de0114080810d0e623174043808518ae315407a9297032e07340a28143190e31f428f83570a36320463a8c65190a095c00a4045806e05bc3f587930fda49e40988053190a010462e805d18aa01e40b1804480f300ec62d81c5190e315c4588c8280bb0c942f280f9247e4b14144821318c6088410d80150731010619287e30fd61e4c01d8c5b008617942f181090e62021c0428c5718aa4e2c14482130081014e6438797102e00ec62d80510a3601e2022c03b18b6010c0289511109a03746348061049a010663a834118c500ee02885e3007631fc643804118b2042c986851500ba32049198c8508aa011420b8797102e01e2022c04118b2042c029804480bb01140208c59261a1454085803b18fe178418787f10f2e226c029c4e924f1010602281e918ba00ec63f80370bca178c082805d0392315c02080870e621f8c27c805280bb0114643803b18fe01442f091d10a2a01743f88817061e32042978c8508aa13dc03cc54f0b8a320a02ec04503d23174082803b18fe00dc2f285e30f2e092c642852f1902011c22586a7082a021c042847f18ae23bc62a4045990e01142e18c60808b049462e8c87008a316498681110a2a01746404045808a049462e8c87039e315c01d8c7f00f2321422a8c6100a2091c3cb87850565049601d8c7f00f2321422a8c61024a316427b824724e64e8a092c03b18fe01e464284550bc6178498685150222) (ReplayFast.packedGroup 6 0x7cc07a900080a301140238ff519ba3ddca1b803d1c22140c7b48453116226bc6a240479eee17040868045286e4294001803d1c220e840e381c50baa35142818f6908a622c40ca8cdc80070114001804700a2429402d943680a3000c7b480471eea115401e8e111caa3ddc02884f3193d01464288047808e000c02285550502497c24d4047991e4fdc02294371caa000c7b48515007a38442968f771eda06c41ff8f730646127c3ef883727a1000e28a8045007a384402385030006395408480510b7a3dcc7bb81b100a614b47b6849f27a220dc41c87df0ee21fd49ef814507fa015462f847f2761014e0238c8f0a064fda028c045008e140c232816f0ad9011e2ea803d1eee3dd428a80451c224d3466e80471caa0b2ca1b404783621f3a022ce9b1eee170c2ed80628027118400992108083502c79d403d80a60104022805d007a3a6c0b6806b261a054c6d3810100c24d92022c03d1d363ddc2e1805f1eea13a4989803d1d36018402f8f7500d605b4274805d008a3ddc7b680471ee611349868d6102a601446d38e55005207ac3c5803300ae1e0c3c4847f251635143f787f518be09142688f6907fe12142188cdd0c4a35942348f7880d7017401e8e9b1eee065c0cf938d1ca901860778f7280bf00f42a185d920e5017601e8e9b1eee3dcc2e48063007a3a6c02e8da702c217742978f6d0aaa3dcc2de85151eee017c0d5819f1ece39540378f3a80bf1134022803d1d363ddc0b2878b0f0611fc3f7823527ca3da41fe8c5e80bb00f42ee85550a62323c9fb405182da00f474d8c8f02c23cec09a8da6808b00f4022849d1eee3dcc2ee849f00a1014e01e85d9008b018c020c03d1d36170c7bb403d807a01140bd8f770ae601047ba80531b4e190498b81cb1ece312c0fe405b8da244ba029c573023e13d49f58a26808b47448da8e5500823dd47bb819703923514043930d1caa369c08291f50ae63bea020cf771ee601048da8e550ae601140cb81c9039635147b3808701ca128c36f822d018101168bd804180823dcc2de81691eee14542ad852f1eda113424f8f3b04ea006c078804501f20f2c5ad82651dc63de4347860109a2450421a4045a5be3372020c1e91caa01042978f6d0a2a3ddc7b9844d093e01140cb81c91a8a10bc41c93d0808b323c12e86d103f23cea020c16902a645ec8da8e550082337404281011eee065c0e481cb1f7e351406f804480a352fc7b6404580c610dc2ca858d098d010607c816903f500f60f48e548077063424a403584ca3de422d8f72804f116c22c8f79081e3dd200ac073025e0ebc057400d8dda41aa000c01518fe314c2f08001190a11940068033118231640b9850327ee004e3778568801b320c0068c6101de0004642801518fe00ec62d80510bc600f464385c900263164081936503d613a43c187890fde1db43fa8323265e320428a80348027009c009403d801a01046304035a26a4fcc24e847f15d63224a058c74804f00046428015246a31fa009c00d18c2320c01d8c5b18ba04240cc801318ae021c0544013801a318401d8c5b18ba066464180ef002a31fc02886390c7e009c040808518aa004c3bd85cf216643049b985150f061d2c01a8c81226a321c24e85730b724bc40c2403599060034630805121821e0c3f780ef002a31fc0008c8508ca00ec62d80430bc6178422680d508620914022849d1aca31a49a2817905ae0b5469f40278076316c08480430bca178c35380138f0a0034630803b18b6066464180512181003600a8c7f000232142328c830076316c02180510bca178c0bb800d18ba04240098c55006203ac04286a70e621d843a6803518ae03d403f8245004e1cd462c844d27da48ac8ed8c80806b00ec62d8109035a02a2013c5e30bca00ec62d800d18ba04240098c550062010c04286a7190603ac00a8c7f00023214232805100ea091439a803d08b63222009c001190a05dc00a8c7f08ca314c07c8147002631642818139276a251c9fb84292575004e00a8c7f00023214232814701f200ec62d800d18ba0424641804300a217942f18033004e13a409380130ed6020441180350a2a321c2e0851f0b12320423f80b301ee02da01ac03b18b648f46434027802a31fc0008c8508ca051c0068c5d004e005463f8001190a1194641803b18b6014464381b10ae6215c01a87ad0eee320462b87d308064f4424e93db268a0d4c294852d0d0618b411b8366804f05dc00a8c7f08ca4eea006c001190a00340298c55004e155492f40538002321400a8c7f001a13a401d8c5b00063164081817708ca320c02180510bca17840758a7d024e315c3b080f512321d2403f82bf048a08cc92c8c6508b6119c64440278002321400a8c7f000631640198465190600ec62d804300a2314c0a38551258a12341228c5701ca009c640844d0fca042a013d1350f3221f2006c01518fe000464284650076316c629800d0a2a321c28f8c8127e644d4331879b0aa23c9a006c03b18b6005463f8001190a000c62c81030066320c02185e50bc6009c42b876f0ee61a9c01a8c8127e6198c006805318aa3c9c041924118ad014e00a8c7f000232140018c5900661194641803b18b6010c0288c53028e15441228c5701ca4202006c01518fe00ec62d8c83000232140018c59004e00d464093f308fe215c3b790b10eea)) (q (ReplayFast.packedGroup 6 0x2622058c9951332265c00ad01d0c3e184c21386d720f61b0c449882f0de229e42a184e120da126c285818d002a087c09840a38146292a057c2530111028e5238a49131e028c36192c121ad028e5238a490d8602bc526898f0ce219ac3378861148a28643758017040a467c05189dc815f291c07f898e814722344f9406b939a272c4e780a3138a01ac4df805113a21b5c38588910e721b0ca58857f1382224c417801d1169028e03589bd005e272a035c9cf138a16042bf80af137901464e689cb00a2270c05d820500d6168c4e2406b939e02c44e0806b138a160487a89bc80d700bc4de806b0166273c3618709014626fc33790d71302199c02889c304e2272433f86eb0176081403180070e06271403789bb0bae467c1b18bff2852218205dc9cf00a2270c00b89bf04e22724375867f175a2fac18483b710c201844dd40b380a2001c4e1854901660d8c7af40b380a2270c2c689c4816301ac384933880d726e44e689c50162081403589bb079e0c5402889c30282136c2d183dc80d7272c384806a8163272c93d9145137221844e48591139901464e789cb016241844308051138a26fc38486570a2e01ac4dd40b180a21c2405880630242270410a833e816316f43974051938a01444de8581139d01464e293e9076e273c00b820500a226ec0be803d13021f34057d0f5138101469f48473002e01444e489cf0a6e50e445a83b500fa0c1c43089b9289208bc9f840a98af6018a051c9d10e06273430f8621139219fc3758617181a08ac05488611372028c36e89bb04e6467418a83b9138226041ac901d218a1eec4de846b209a00bc7a4843d040a0a4c28289c48153187c4e889cd0c422724375867f0152185a051c9d1139a188405189c8815326e44e682bf246e273c99c86c315e62704764898080d727344e8806b0c4202a2035c9d100d602a68a289c880d727444dc806b20fa2182051c3e117590286508802f14c1026e0178a1081131874a208616810b0c1c00d807d90c20b84175407998821ee4513406f8b4e0f42036c09b071501ae1e082f080c30bcc19b405f82761eda02ec19f00d9016e363920a80b3005c4b240558e060a72029c70509d501468d4905504b210f4064868109760b6c11d86ef1fae01cc9b74047832e37aa021c6b10dc101060c6841c807f1b4c08e403d8cce1c0c9428f27002e4a5a01ac40301d100c603e855705fd00a60b98238804f03d40e494d6801f02240734009801e0024428400f80123dd40018da7001e13d40048f75007a38440018da70206430c22c8f72801f002401e8578801300f470880031b4e040c0ad8c8d000200c42de800f1d360184013802926ca07ac27487830f0a1db43b1885726ba002428a84d70d9a0c449848f3b0f62502c195824f1ef100a60148f73004e00c40078e9b00c216f401e8e110006369c081815b08b63de49b281eb09d21e0c3b688570a2a0102014c0270062003c74d80610b7a00f470880031b4e056c01980432515009e014800f806216f401e8e110006369c0ad80330086323c7b98f77001e40040d881bd1caa3d9c48c855124824e4416d8cdd093a006c77180eb090e20b412494971ed2116c7bc8c471e75003e0188f771ee600f470880031b4e003c3b0876d10ae147c7b68461040a3ddc01e8e110006369c3b0876d26ba1de423b8245004e39542b98119030a35141dc81cd1ecd009e3b087570ece00f470880031b4e056c0198043038a071c6a28f6701ca324484082c5004e3c1a007c03d1c22000c6d3810302b6049c0bb8031040a07bc0018da709f23da4232807f048a3ddc7b985bd007a38440ad80330086002400781c51a8a0394251921f19ba4b1423f9497006a3cea007c177006207bc0018da709f23da4232807f048a13a47bb8f73007a3844081815b1caa15cc0508cdd001e3db49f98403091e1234525803f109245140f182d3148d00fe5258a4700560b4c0f1400f889a1df424f851f001e01647ed4031807a38440018da70206056c01881271ee63ddc01e8e11007e39540d8805112e6172474d81770006369c3b0876d008e215a028c03d1c223ddc01f8e55036200c47b980031b4e014474d8177239a011e28a851f1eda11842b5403f8006369c01e8e111ee6011c0188f7700a23a6c0e28d4501ca23ec7b6846102ee00fa028c197020603bc2e49364808f3ddc7b9803d1c22011c74d81a50b9225ca023d3e31eee3dcc01e90010b8225ca022c1e700c500c60018da7008a1194018404589d247bc7b98e9b0b9e018a01fc19723d100c627c8f6880533a6c01e8e11034a3dda009ca3f0af628d2001cf73008a000c07c8cdd01ea35140238e55007a38442ce8f76800700c47bb85c1008e39542b9803d1c2206c4084800309d2140c7b484530906060a001c003008a05bc01e8e11191e49e49fb8a270052004c27e945680633dd422c803d1c22057c0238e55008a05bc0218851007e3374018848701d64fb43a8875510321d143fb824509a601fc02884e90a9e154c28e86291eda118c7bc40519eea116466e80eb090e21440238e5527da1d543fb84cd093a00f470887510ee204240018051032e4ddc7b691351ed2126c2798a0280a33954022803d1c2249e41028021035a495c6a2403f90a2000c02285d5007d011e022800302de00f47bb85c1008e01442bc85d51582) (q (ReplayFast.packedGroup 6 0x479488e827f0d0e0b7ca1f8035047d03160218029011e0c6400780c5222e21ea062d15118de03348a880c4819b09fc343835505c5031618380c48087003c5d6800f011e00a40598042818b01f437e4043a2a2031432787250dda159c328904901ba010c10240c5a2a20c1c806833d040a01f47758ef3035639da059c00f22a209fc10f8225175a1a1c198823f1cc100a60079151175a02cc13f868711da02cc83394390d0e09fc007808f063245442eb8d61000e481c9c580290706247c7cf82de80534e7c014849b019a2832059c08f0316003c18c91510da202cc0ee80c5174602ac4ab8c0f0296130c9a882e7043e0e0c7918208818b003c05981dd011e35842eb40b3802e023c2eb818b01ae003c8a8938b23ca02545d1809d8aaa49dc87040958bae001c183886100fa38f44f1408f8632003c8a891b90726462c183864b011e005c0ed938b10ea048c8f2807d0afa03c2047c00f06320e4c8dc82050366454c9f485d722f606ba03cc319069900de183868b1026219c03685a31c9e34ec0d68e06801f0f8c38b8719001e00dc102838907020f8c1f0870300f24d64a01911d05164ab48f285d700fa013c1ce407987c601e493385d680f30f8c1f08703008631bc1b180db0da2046ca1f843880870c1c03e8ae0806f0f841db870910c200dc47b88f102421b0c4ec8a2d15e650ac4c594ad00d500de1f1800f09d2175c1028543042a001c51d8a5f13c6298452386c3179a21e429140118c8203e2007c3e307c21c5c38c83b70e124e548b4800f1aa20044a5480370d160814430806b00fa02743658043108234642158a4713ba29242fb82f704dd010ea158a1c806f0f841f194a9272a45a41c090a5006e50fc114806b00fa061a00fc86105fa3464179807880230f840078d5107c64e548b494930ba61c5c38c87030da20c643d3805500864a7448d834f075a0e041bf8ef1003e01f4008401fa802474c331808e8023004400f82fc8023102c870843f0022087c414401f8a72007c384812101cd010e1f187170f4e0c641f0800f1aa24e548b494930ba61c0c45284df087e010c1c0894f0166126c42080c480870f8ca4987170f4e0c6419383e11aa24e548b48719295a0c1c021807d0129010e8e994f90085025626f8703114a10fc4208095084e03160788a210b02280204ac49b11a62802007c3e3272a45a4a4985d307c21c5c381800f0da20c643d380c500a6137c04a940d06f6087c1a7816f10ca3afa04ac703114a45a407a80d3256a02541a7868d0a16489c2f787e8818b0f8c36887a7272a45a4a498703253a246c1d680c5080e068a007c3e30e32033c00781f101ea1cda007c0cf0e321cdc1f08073019e0f8c069800f21c1033e1f083e301f64e542e987190e0641a408180731cd6033c069911d10da024c1c886650769033e873940d096e529c328847b07ee1b3c23e80cf01fa4a1a081c3e301f6174c9ca94930e2e1c640f88f51079603d4a0684b70ca211ec367917108fa041c17d80fda4520ed207dc7170e0605bc99e86cf221503e69f5816681b70f841b191e5280e0eb4a5692252559027643081970e060284510866701b6027452583631a3103de15183c6811302244c540f1940e00bc52340ef8b2a0e3a075c34b04ca29da074c651050a0a0c23740e587660022071c361078a23aa06fc861126a0f044f440c985ba031e1608860816f067406340ab89ba255a034c64122d500d603a84aa805b4ab4002928704f20e4435c8321006e01a41f183df039a032401694ad0d6a1c1443586bd00d6497c2e980350bf2037a01ac0f924be039487080b707ed00b607c82790cce02ac21c82b5005a405c072803509660c02064c279006e01a40e58497039a0f7c00294ad07c60e4435a92ad0e0a1ae44358321250e03e40718667015610e40358861056a00b480b80c901d2043c01a84b281d31ad435e850d097a3d7c1d28a3109ea3672071c279000a52b41c886b5255a1c1435c886b20d2438206fc0df014103260ba8872806f09e400283910d6a4ab438294ad0d7221ac07c81f102ee41a4190928721c202ac1f44005800a1c9c064403390820bf2002c069038e4ab4064904903ea03e40f8817702b22a3c7fa9493258a199c23f934104f24edc38285510116419c29b87190e2e48dc3cf8043020e17b43d287e9006634ec0028ef28067328c073400581c603a40198037000a1d046d78db1263a36b2074c0e30c1e16f46df880701d23b6c40684a109463b9a074c2c310c1039e5398a2681934ab403481c703ea03e40f881770ba901a695680f904f21c148eb8551276e1f6c3c388610582455c35e86b5255a475c064806921d61432034d2ad23ae1c142a880f904f24edc3ed808b258a455c1908861260a00b421c878703d201a429b867f01ce221451440e78d7a1ae492f927f1052111414640698d7203e4073925f168e20a40348f3f09f634ea073c0f911c2174c414803509660bf408783c921c9039612f82bc81bf0e9400440dda23a443c03b8e1a81ab24bc50940c9922a429205cc0b91bfd03060d981db040902ce18c84ff123502264ca808900c6028c2bd8998816306440be8e34811302cc4cc9101131a02244c98271132d022636780b11336001c213850909c205542cb8613093a19fc04482010177063483640b1814602c42d280b3a1ea) (ReplayFast.packedGroup 6 0x4008801d040e274c36194b1110e20bca1e861f203a00f41e185b31309004652f8bf3174e2bfc361891d110e13644178bdb258250f2000c019001e00444fc89d3002e27ec36e804b13fa27ac36189f31f961bec1b1805107620c4492983a50002221c1b88f368023003c00889fa808705040214011801e274c00789f9040a003c4f98019006600443688037001e10dc00c803300221b4400e8703006e14040078141008616047e580a6803b003c4fe4011801e004436186c7170d004600c8033001e007401e83c300220034033805f170616045bf406797da13242d18be880bf1394929403d89b22a7a00ec019001e00f400e8aa51cd22a24a588311110e1ed4197401d803a2fb45ef85a72202132200ec01d10e21ce49298050803b1b7400e40198e12048400789ef097e006438481210e06017c4f18a95177e195c361839b0e0e1cec4408b291fa21a1c513839b077a01bc0be9091175e45742c0826715e208f4501405f897e1c2409085bd11ee0ee418a86dd0d860e6c1ed94731f461eec3eb8871125a23741af83f307ea50f412880ed08ba1d1ca8287af126d006625f805f002e1c24090800f003233b40338be717c62f744fb827117c1019e2de801919da017c00b81970e12048403388f700d22ebc5dc8271176d01a61dc836880cf0dd4483401980be065c3848121001e16f40338019072e241a00cc06917722efc00c8b2880d30ee41b4829e80cf2f8c5d28a6910c1017e00b87090242003c5d6867f0dd60edc1f2807300ce2f9c5f185ab174a218402f82f30cae24fca1586dd25c215c45c0406780d21454384800f024219fc3758bad07ca01cc1db81970b7a23dc03383690e3624ec49b854480d31c2400781210cfe1bac5d683e500e60edc0cb85bd11ee01a44f7407394be2f94474859b16ad01a603383db06d2305a033cbbb0b362ca202fcbe310c200a457d405b86362b2410d834b04ae29da021c5a30322373a01bc069001900d61db86a88067155400340298cae0bcc1d3891d04d213bc177888880430e6c1de899f09b6144c4408ddc803f297c1fd8a1e80330bcc14c400f801e007c00c80330da20c6402a802100860e4c9ca864f22d200da010c019003e00cc3688055001e45442e9939528fe00848b48cf928be02cc4d78382804324645d6904929264e54014844122d2090429c88410042017c5a640338032007c007803322c647440f481150dda4bf41c94033803e0d8c00c800f175a174c38180350086016c01b864f0e2a0e4c35a86bd0a76524c37b84450a1a00ca01bd0710e121c9486886ed04f200da02dc68508f212da021d07101ea036406986850126434201acbad0e06429401a92410aa24fa49c185f1084500d65d681e12092524c01484410a72017c4208c0917622ad45c7890f180d00a65d693e911f90086220853900be21046028bb107b22ad200cc00f003e2eb42e98017004200640e181c5006a0d8c02d88612872419c02180291f660ed4155903c80b7174c1b18073002e00342859135005100d6007801f0032071401081ef22a20c640b580430316070c03c83850069010e343902c806b1b4400b8bad0ba6010c006847d088e00d40144043975a01cc4304035867a45dc10440198042007c0f7800f0ba6508c01a86d122a2462c00c8285229646ec23e90e0806b007c8388021001e2eb42e98b2110c241a40394021803e07b400b800f006a41c402181df09da00940108093056e04c419c839280874c3498b86ed090100d600f8017001e2eb42e981c3038a4294a1b86d1063200342238029273e0d0424880eb051d00a602f8841142d007e033800f00b6010c014819718de01d403b8197209231bc0898bad029e159c3a7807b1cd6110401a894d003d01dea1c856680eb4fa42b34029801e2eb402d802900ea1a1c816919f20ce1abca3d83b480eb003c02d8043005208140ee806b027621845d683f910c22eb403a8a5f2212279203ac3a500ea278c4f082f309dd01d636586fb0dba0c441e091091e7e31dc5388a470ade1cf2039c709089d019e02d800f0181016e02d8029001e1c2403380730bae01d42ae855527d229ec6c64075975a45ec00381af14be278c5418ac715962a3456286c70dfe136c2884073801e019c5d6805b00521c0c38481d900e64c3459088610d6a1ae435e929b02da143422740738bae1c2403940678e12019c2eb807382420852033c04300b60a2c048800f175a00a403380170312434c04a807700e61f042eb85691fe20a42033c28b01222eb4069940300ea175c120800713c6019c0478205028231b40628e070b4609ba062c14107b2381c2d18b68811f2d8461983d91589016e007827f0d0e2eb4047907100524ae402d85d680bf017c7028e070a32380202dd067072a467c36a800f175a50e42a18007254a297c0628911019e278c3638fb910e21ce43d9805b0416033461b884f1d922c2a066c0cd14b1033e5d086c30dea21c439c8fbb084e2e32066c5e10d3221c439c87b300b6082c06686ff09b6244a066cc410d8e1c1c32a915a818b001c52f85430e122eec6108b91182e241c2f086fb1226136c513408f811e3f0c845862e811f11a42eb404380520d8a01ac223006a06fc0d58d10806b34bc0d38e80805300a4102800f175a010c014808f0632031404880351f6a0d3a01ad15106aa)))) (q (q (ReplayFast.packedGroup 6 0x2c1ca548243019100460008c4b000e02740cb80750322004a006c00100521762002c0110002176c01683e1001a0e041f18011000252a400d800500f90036006802d07c60044012c0010751003601683e30dda47441f083b70022000400686eb006e001c0198141007e168c731804d035a355407a80d3004a104a01fcbcf06e62caca56942b16f500de4f181410067374c71381b51a0603d47f68e0a805b0044000907d006600b41b191e522a20a52016c6eb00663f74008802d00021bb401b8297001e176401f829a808f1b6c05b4037806600b4a544033805a004400086b9013a023437580c7160e090a016c011000200b400d803306c6454403e4033805a21840088001070e01c40e287230c8e1bac3579483058100b600880011d9a1bac357947b060d004e05b91d103710046113806500261bec00686eb0dda00dc2a4802d00220f8c00b80ef22a20d8c035841f1ebe291450c8f7f21b1004600680370a921bb40fa8205002245ec0198742806f00dc009402d805a004a01bc57b149100b603982808047298410280070f41004e00686eb0dda29845318a5d000e152400880171496447c51040118dda1abc102859902823eac710871700aa159c2608e5e801b004c00686ed01362c241d0897304f22f0435c802307861c5c8a8839306c607d42b380108047004c0068a530dda2f0404d8b090dd625cc1e1831d07c22d7401b8c2e801b000483e80470dda1bac04d8001014e0edc1f1800d005a02640118bc9178a50ac0368b78804700dc5628c07186602f41178022806f164461a942b1a962e5a016c6ed0dd600040068b6516be2d8c5b086c3000e195c01b8b9f0bb20ba4438802d0e720e549bf404790c21bb404d8047013330e45e38a5f013244244e640478dda1bac0238bc9186a164461b40478dda1bac0068537140a1974361804717862f141798036808f1bb43758a390dda164451d4023808e3b7c0118d3c814f029c00086eb0dda00348a883631dbe276c430822f1471029e37586ed0d5e48dc97192750019027600093c0811b0234887839281370a24376800d07c2007c81240138dda004a006c01f001902666a58b0c812b0ed42f980088127007c2ec408f803e382a046c27f22a501ce03193fb0af6028a028c0ff133100a601480010ba900a60009079005253dc04e40298aaa156c00090790dda1c0c23b83e300e601a400c8029194a0142014c0010aaa4184047808d00522082046cbe311b62fca014c1e10002418480a808f1aa245140148c0b011a21641b9835322c22e62014c00120c240542aa808f14be354430180010aaa156c83c8647228a4054830802908ee0ec41d986d10442023489e9494805307840e094f7005249dc28b865d1559023e0008555228a41841ca81e1076e023c04989610e3d023e1ca81e1076e023c049c861227e1f5c39c84b10b5652c2047cb7317ea31341568bd481130c4c37d8893112221a439c8b0480f315fc95940778002451203ad1cf0bbd01ce29392790da2403a036c2bf05e6007c00d830720523f0c8c8404b8d9e012a034c06b00cf0ec40048061927a0fc2006c3070019017e08290db024d0166044898680a30884143404b8c262be405740378db200da022c72d0011010e7b084f51b4100f650980ff130d00de310854a80670114102402998822fcc5678c2716e21024609401f8e4e0004397401da9264e543174019840e0392008cdff1d12069479f400f83d2499c2ec400d80da006a000c709001e048400c80010022298452f800d032e16f44f1839b0d860c541dc86dd07b651cc7d187bb0fae21c41ad83f507e650f4076825108ba08c2006c9e305da0c5436e8a610d860f6c7d187bb06b628ec09d800c8023000400c87090242003c38185bd0066004400f8029007a007402586d1006e1404028942d086e010c525405191060262025c5bd0e120484000801f007a00740078019002200a41b1893d07623cdc0c88e49285a42f201ec9e70022007c007870902420064000802900660e6c32b937f11161f7404c83bd0bae07841fa4029832e16f401489dd00d2292a014c0170052279c4eb86570a2e21841f28ced175a10dc13889e08053005c0cb83b900d2026c0148861284e00d67e5806a8053005c51083e519da2fac5d684370d5e111c01a8a5c803f0064000800f14c600a400b8a1f13ca0ee4524801f10c20f946768beb175a10dc357844714b600d62cf8f7a80530004531839b00521b04a5888811fa229241cd89e5077245f40be82048053003c00c800100661c0c01b85011492279451e820502fa010a008c00100321c24090801114c6000400c8709024200444f289970e7e082c30988c6802316f40088657003a00a40cb8017006a2bbc57a851714d62b5413883e5175a2bda01ac01107361b0ca5888810cae09ac17c8299009600f400b803507ca2eb44f0404b8776018201acfd1164e2cbc2928035175900f65e5867f0dd6166c5f58b2a805316f400e839b0d8652c44448833005209ac17c8631041600f402c8a93234e184c548403d8b7a00741cd86c3296222047e8909113b900a62de8983003b0e6c36194b111161f744408fd1110e1ef45878068802326648ce89e6800300640078001002200744fd89fd040e261417c84ef13ee19fc3758bad17d60edc0148860803b003c4fd8019001e) (ReplayFast.packedGroup 6 0x4600883b7003250ac035401580660812005c2bf000a40541bb80250022005401b82050076002c1688038807714ac00787a706c60c2a012c2bf00c60ddc0fa80050e0a0db40428025229e22941d694ad01ee0faa012c20503ea0d8c4a04017804a005a01bc0150bb100d60da87688003000444740318352015a00cc031145a291c530858100322832019c00525dd00c63dc8a60803300c400c8613043a0f3408b4019a03a00643098031084e37e42854019a1ea00640168031006619348364033884e24440254031a03a00c40198469006d00ce3098031043a407412f84270d9e0f342848173007e4752018c613203a097c01680191096184c80e825f084e18bc1b5815502e6392a016c613043e00b408b84e1017500b6309821f025a02ea00cc613203a097c21386630d9e00640168319043e1f6487a862f1bf244f485b912901d211241a3803b01160e42016c01909ba184c80e825f084e1b3c016850f262e00c4377862f08c614e2018c42709ba1b3c016850f262e1c1480e910d00a61afc29e807b063e09543048040805b1c1426e8613203a097c36785570ab237e403f86ef00a61afc18f8203008202b493b4019803244041cf802d07620112016d01d0c261b3c2138019225e37e437787030059006600c84dd0c26407412f862f0f8200c200cc0190c261374377833b022d00667e591010e061cac00c402d89ba109c36781171e6244ba015c49d094a52fc7aa40298bb2171c03140219d223d9418581a90041008e9a9809f1ca2020c010d3911a7900769c892ac802f00141f19096802b00a400840138122417a006c003074a01ac1d38d4b0059000e010801314c6000c00b8a21001a00045258015086e41848a2896110c100562388011076e00541028505104a1ef44f383151ce90056000801107ca00544f3400d8026005c0068a4b00c6004c510858f000624f41d883631e6d00360318013002e00340508fcb146215dc52540178042004c001801d1332006400b8001040a018c3c089e6803b00741028017004100760108013032e008c000807700d2405453086d1003a10da011c19703ea004c86f80630006292c0cb859301610086009838c802b4514430902314b9004e00180230056008c001801f22da004c01186c3002a000c830927b086e08141ed89d700422772009c023002a004c031800d00060e6c019801f00120ec436894d920c249ec03b843707b6278c00ec571000e126400e805509c500ce011800300570e6c1df81ff000605fc4f14023801a000c0118a650066297c0a688910e7210345178fcb118d008e00a801300c6000493d8205001a000c0198a5f004601dc24c801d2321008e52f8a1f00de292200ac01300c6000c4308015000200ac01a901514be287c32b8022806b00ac0098063002a00048a2801110c20f9c00b89a48057004c0318015000221840068003073600241d8802b006a10da015c6d100020e6c0049145002200a42ec947b0a86006ca39802a806b00340098063002a0004001839b00120ec4368914510c20f6c1cd800928f6006c015c2f313c5008e28b8a48802b000c8ac8861002a01e436180030d4a1b5c1dd8535011201ac001839b0e1a24cc001839b0e1a195c0068fcb14590056001839b10c2000c136867b25e22792009c0030af6292400989dc801b007c00c4003800613644f54003800627ec4fe800d002a27fc4fc802b00690056023801521ea27b200ac9fb001a27f400a89f8801b27e4001804d00c600344ff8011000245141f28a6f10c100364fe89fb0d860a9ca5840038066008c4f6804d00c627f44fc89fb0d860034a58888103ee000c21b904113fe222442384d513ee19fc00086eb110e08142d6852113de0024003802f20a627aa001c9fd13f227ec361804d00c6008c00694b1110207dc4f682050b0627cc2bf85a713de08548bc84dd13fe45ac4ab80010dda04dc19c8002804727e410289fb009a018c4fe804f13fe008c21b8a2313e616a42bf858120f627bc4f588950e6623cc42382ba804727e402789ff0cda27ec36b89fd0cae081436185af1146008c87a9430809f27e4102804d00c6160c00090150932274c21b80550282389c2d189f2809b3e444fe4047a86227f201fc0ad00fd00d6026804700460134051803f0069013600680a8802b27cc011803f00d615fc2d289ef1f960052023d2b3144d00361cd82070d8600fc03589ed001a038c39485712561003601f806b229e0e5400f800d086e09c48a289f6801b004438186d101561bb4006834524d6013a011c047005e008c1cd89ea808f008c02380d50b02277421289f2808f011c05a8022808f00ac102803f00d60e5400f8207202a10dc00381570282388c031888f093201dc00886b9069a0074a49816f07ce025c0a84023807e01ac1ca80a113ce0e340158205003e405451f81570282008c705806323ca3fb424c403f864a018201bc6cf084e0d0c1e68508806701ac00f8066805b263c4cc857f0b020162012c3e30021004ea3986c307360ee47d187d70b9a0fd2008c001204a00046258721005a428404e8011086e28744fc886113462962008c0011896001c850809d0e06004439085d90d5e00b40f68861052629bc4d291471f0e3e0c28c851b0a8e3df470c8a29226a17a2008c0250002312c003809d032e01d485080470022)) (q (ReplayFast.packedGroup 5 0xb72004c011000a005c0038d4b06c60024013800b01be03440074009800a005c6a5800706c60024009801581be007c7a140138022001400b80071a960d8c95e800f8256043c00f800d8bb2156c2ae809700e100260088005002e352c003836304f21c140e280f507261ad435c86bd06421bdc00580df01960344095810f03da479c83585410ba6085410c88a8800b001c6a58011001200141b18205037a023a004c2790022352c1b1800700120814013800b036e06ac0098e2c8017001c0024009840a0024005800d1ab234ca006c1bf0356344a005c1e9188a458a004c0b9037e06f467e40079a960d8c00493170016081400694dd000e0792006c00b040a352c004931706c631bc852801f1b69002e6a5800906c600441b68197001600340e3816f0262040400f8e511a7a021c00e400d8016004400b8d4b00124c5c1b181d7002a4a94049400b9a96004400b800906c60a240e981cd002a007c2de93171ca2382c74885d9266a47642818cd901e64f32004c3b71a960d8c008806b001e005c1ef88610012073400c801f001619c4748800d0d8e20ac2a180288013003c00880091a960d8c1b68289003600840eb8023004a007c72840258b7a00446a58363003e1764748802b054200c2011cd4b06c6007c69e4021832e072c011802119e234f467e85d307da34e2011cdc71ada39442e983ed1c99008601085d3004600d43ac877b0ae60612011cf571b320fb47014021810e3684082801d83021dfc3ae80351eb9006e00b819706da018c3958e511b4234f4082808703021dfc3ae87531db2336400d81cb24fe12bc0a3819b0086017a00dcd3d1ca2075c74885c700ba3d848ee8f54801f08140048d4b00d60edc1b180110002003c00f8a6700320c2c0f09254801f16a4525813d13b9002600481d3000d00266a594db06c600440078017038e074467b8009002b018c39585c31d2100261ef88610022352c0358363051216f400f8e911b4234f4004832901c20acc7658785246e42c476f82c300360a940118cd8801f005400f800e802b08146a594db06c607d463782b9255a1cbc010400f840a352c1b18011000e003c69e81bb1c15004600f8d4b06c63d92006c2d314c5002ea158a66800f0e0438292970039001600f831c8003007c83e8861003e005c00280010016006400381f507d5001603180018032002c00382bf000a1c141b68033000201d400a8011064a1b443d3831925d602140178289075a52b402d800902365264273818f129e020400687d10ea602940d08cbd192e52a4024400d801a0eaa008c015000a000400c800b000e0afc019807506c6004469e80bd1441) (q (ReplayFast.packedGroup 2 0x540048011000a005c6a58007032e0d8c3828289057e545c00f8d3d017e3364005800f001a04aa007c3d7252a0c0c912400d857e065c0878515001a07b40988da103d2382c42b87730eba030c7ae400b9a96001c004801f06c600140cb82bf051234f405f8cd904f2475c1c9942305520ac435a8615277e) (ReplayFast.packedGroup 1 0x6400380030002007c00280950832160401e80090afe00b4519400981fe15fc02c4005800a000a003c0030002299c0288005800a005c0038d4b06c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33847 : (runProg 6 (evenMask 217) (s33847,get4 s33847 0) p33847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h91 h96 h104 h109 h111 h114 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4838 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,Z5708,Z1680,Z1680⟩,⟨Z2623,(R Z7241 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z175,Z3873,Z175,Z175⟩,⟨(R u117 Z1065 117),Z4927,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u46 Z1926 46),Z6541,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2844 117),(R Z7431 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,(R Z4298 u120 120),Z387,Z387⟩,⟨Z1209,(R Z5113 u126 126),Z1209,Z1209⟩,⟨Z2176,(R Z6914 u111 111),Z2176,Z2176⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7647,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4752 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1476,Z5330,Z1476,Z1476⟩,⟨(R u46 Z2356 46),(R Z7107 u28 28),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3462,(R Z7788 u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,(R (R (R Z4857 u14 14) u78 78) u126 126),Z901,Z901⟩,⟨Z1749,(R Z5779 u120 120),Z1749,Z1749⟩,⟨Z2671,(R Z7284 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z3980 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1110,Z4969,Z1110,Z1110⟩,⟨Z1984,Z6746,Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z7459,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z450,Z4493,Z450,Z450⟩,⟨(R u121 Z1280 121),(R Z5200 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R Z6945 u64 64),Z2210,Z2210⟩,⟨(R Z3260 u111 111),(R (R Z7675 u104 104) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z710,(R (R Z4770 u14 14) u78 78),Z710,Z710⟩,⟨Z1509,(R (R Z5413 u120 120) u126 126),Z1509,Z1509⟩,⟨Z2413,(R (R Z7127 u28 28) u64 64),Z2413,Z2413⟩,⟨Z3534,(R Z7835 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3784,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4875 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1814,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1814,Z1814⟩,⟨(R u53 Z2734 53),Z7334,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z303,(R (R Z4029 u14 14) u78 78),Z303,Z303⟩,⟨Z1134,Z5022,Z1134,Z1134⟩,⟨Z2036,Z6819,Z2036,Z2036⟩,⟨Z2946,(R Z7501 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z512,Z4586,Z512,Z512⟩,⟨Z1328,(R Z5233 u126 126),Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R Z6998 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3351,(R Z7703 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z729,(R (R Z4789 u14 14) u78 78),Z729,Z729⟩,⟨(R u32 Z1558 32),(R Z5474 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2456 46),(R Z7172 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3829,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z6309,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z7395 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4122,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,Z5068,Z1178,Z1178⟩,⟨(R u121 Z2119 121),(R Z6863 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3011 57),(R Z7594 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4734 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5281 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2281,(R Z7042 u28 28),Z2281,Z2281⟩,⟨Z3412,(R (R Z7726 u28 28) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z758,(R (R (R Z4808 u14 14) u78 78) u91 91),Z758,Z758⟩,⟨Z1594,Z5542,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7199 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3692,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z859 u113 113),(R (R Z4842 u14 14) u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1698 65),(R Z5723 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z7246 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1076,Z4938,Z1076,Z1076⟩,⟨(R u46 Z1942 46),Z6561,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2848 117),(R Z7435 u28 28),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4330 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5158,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2183 u110 110),Z6923,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3211,(R Z7654 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z637,(R (R Z4757 u14 14) u78 78),Z637,Z637⟩,⟨Z1485,Z5352,Z1485,Z1485⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z7112 u104 104),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3472,(R Z7797 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,(R (R Z4861 u14 14) u78 78),Z911,Z911⟩,⟨Z1760,(R (R Z5786 u124 124) u126 126),Z1760,Z1760⟩,⟨Z2684,(R Z7292 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z257,(R (R (R Z3990 u14 14) u78 78) u91 91),Z257,Z257⟩,⟨Z1116,Z4995,Z1116,Z1116⟩,⟨Z2000,(R Z6763 u64 64),Z2000,Z2000⟩,⟨(R u57 Z2927 57),Z7466,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z464,Z4510,Z464,Z464⟩,⟨Z1305,(R Z5212 u91 91),Z1305,Z1305⟩,⟨Z2217,Z6972,Z2217,Z2217⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z7681 u64 64),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩,⟨⟨Z714,(R (R Z4775 u14 14) u78 78),Z714,Z714⟩,⟨Z1518,(R (R Z5428 u91 91) u124 124),Z1518,Z1518⟩,⟨Z2417,(R Z7139 u104 104),Z2417,Z2417⟩,⟨Z3540,(R (R Z7842 u64 64) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3791,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z5852 u126 126),Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R Z7343 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z317,(R (R (R Z4035 u14 14) u78 78) u120 120),Z317,Z317⟩,⟨Z1150,(R (R Z5034 u109 109) u126 126),Z1150,Z1150⟩,⟨Z2050,(R Z6823 u104 104),Z2050,Z2050⟩,⟨(R u57 Z2952 57),(R (R Z7516 u28 28) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z523,(R (R Z4635 u109 109) u120 120),Z523,Z523⟩,⟨Z1335,(R Z5255 u124 124),Z1335,Z1335⟩,⟨Z2248,(R Z7008 u64 64),Z2248,Z2248⟩,⟨Z3357,(R (R Z7709 u28 28) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z736,(R (R Z4794 u14 14) u78 78),Z736,Z736⟩,⟨(R u32 Z1562 32),(R (R Z5479 u91 91) u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2463,Z7178,Z2463,Z2463⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),Z4904,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z6453,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,Z7409,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),(R Z4174 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z5077,Z1182,Z1182⟩,⟨Z2136,(R Z6883 u64 64),Z2136,Z2136⟩,⟨(R u57 Z3015 57),(R Z7633 u28 28),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4739 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5288 u109 109) u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2292 u124 124),Z7051,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3418,(R Z7747 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u32 Z778 32),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5557 u126 126),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u114 Z2599 114),Z7220,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3721,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z888 u50 50),(R (R (R Z4847 u14 14) u78 78) u126 126),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1712,(R Z5745 u126 126),Z1712,Z1712⟩,⟨Z2658,(R Z7256 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1093,(R Z4954 u91 91),Z1093,Z1093⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6705 u64 64) u111 111),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z2880 u64 64),(R (R Z7443 u28 28) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4382,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5167 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u110 110),Z6934,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7659 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4761 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1498,(R Z5378 u120 120),Z1498,Z1498⟩,⟨Z2404,(R Z7118 u28 28),Z2404,Z2404⟩,⟨Z3491,(R (R Z7805 u104 104) u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3745,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R (R Z4866 u14 14) u78 78) u126 126),Z938,Z938⟩,⟨Z1788,(R Z5800 u126 126),Z1788,Z1788⟩,⟨(R u53 Z2721 53),Z7298,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4002 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1122,(R Z5000 u126 126),Z1122,Z1122⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6787 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2931 121),(R (R Z7476 u104 104) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4546 u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1315,(R (R Z5218 u91 91) u120 120),Z1315,Z1315⟩,⟨Z2225,(R Z6981 u64 64),Z2225,Z2225⟩,⟨Z3317,(R Z7688 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z718,(R (R (R Z4780 u14 14) u78 78) u120 120),Z718,Z718⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z5455 u91 91),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2421,Z7147,Z2421,Z2421⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3803,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4885 u14 14) u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),(R (R Z5871 u120 120) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R (R Z7352 u28 28) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z327,(R (R (R Z4041 u14 14) u78 78) u126 126),Z327,Z327⟩,⟨Z1158,(R (R Z5054 u124 124) u126 126),Z1158,Z1158⟩,⟨Z2055,(R Z6830 u28 28),Z2055,Z2055⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7568,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z541,(R (R Z4713 u120 120) u126 126),Z541,Z541⟩,⟨Z1339,Z5263,Z1339,Z1339⟩,⟨Z2266,(R Z7021 u64 64),Z2266,Z2266⟩,⟨Z3375,(R Z7713 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z743,(R (R Z4798 u14 14) u78 78),Z743,Z743⟩,⟨Z1566,(R (R Z5501 u91 91) u126 126),Z1566,Z1566⟩,⟨Z2472,Z7186,Z2472,Z2472⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3859,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),Z4910,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),(R Z6481 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2810 53),(R Z7417 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4206,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1190 32),(R Z5092 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2145,(R Z6890 u28 28),Z2145,Z2145⟩,⟨(R Z3073 u64 64),(R Z7638 u28 28),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1455,(R (R Z5308 u120 120) u126 126),Z1455,Z1455⟩,⟨(R u46 Z2297 46),Z7066,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3425,(R Z7757 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4817 u14 14) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1620 32),(R Z5579 u126 126),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u114 Z2605 114),Z7229,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z894 114),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R Z1738 u50 50),(R Z5758 u124 124),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2662 u113 113),(R Z7264 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3973 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1104,(R Z4961 u91 91),Z1104,Z1104⟩,⟨(R Z1975 u110 110),Z6734,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2885 u64 64),Z7451,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4474,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5185 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z6938,Z2194,Z2194⟩,⟨Z3246,(R Z7666 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z706,(R (R (R Z4766 u14 14) u78 78) u126 126),Z706,Z706⟩,⟨(R u32 Z1502 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2408,(R (R Z7122 u28 28) u104 104),Z2408,Z2408⟩,⟨Z3505,(R Z7817 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3754,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R (R Z4871 u14 14) u78 78),Z956,Z956⟩,⟨Z1803,(R (R Z5814 u124 124) u126 126),Z1803,Z1803⟩,⟨(R u53 Z2726 53),(R Z7306 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z281,(R (R Z4016 u14 14) u78 78),Z281,Z281⟩,⟨Z1126,Z5005,Z1126,Z1126⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6800 u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2938 121),(R Z7482 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4574 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1320,Z5224,Z1320,Z1320⟩,⟨(R Z2237 u111 111),(R Z6987 u28 28),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3331,(R Z7695 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z722,(R (R (R Z4784 u14 14) u78 78) u91 91),Z722,Z722⟩,⟨(R u32 Z1554 32),(R Z5468 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2425,(R (R Z7160 u104 104) u111 111),Z2425,Z2425⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z6129,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),(R Z7369 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z332,(R (R Z4048 u14 14) u78 78),Z332,Z332⟩,⟨Z1169,Z5061,Z1169,Z1169⟩,⟨(R u57 Z2089 57),(R (R Z6838 u28 28) u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3001 57),(R Z7579 u28 28),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,(R (R Z4722 u124 124) u126 126),Z546,Z546⟩,⟨(R Z1363 u28 28),(R Z5275 u126 126),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2272,Z7038,Z2272,Z2272⟩,⟨Z3384,(R (R (R Z7720 u28 28) u104 104) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4803 u14 14) u78 78) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1570,Z5521,Z1570,Z1570⟩,⟨(R (R Z2503 u110 110) u111 111),Z7192,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3863,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R Z4919 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R (R Z6521 u28 28) u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),Z7424,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4242 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1197 32),(R (R Z5100 u91 91) u126 126),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u46 Z2154 46),Z6902,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7643,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1471,(R Z5318 u91 91),Z1471,Z1471⟩,⟨(R u46 Z2350 46),(R Z7079 u111 111),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3441,(R Z7768 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4822 u14 14) u78 78) u120 120),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5661 u126 126),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7236,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z4839 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5713 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R (R Z7242 u28 28) u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z176 1),Z3874,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R Z4933 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u46 Z1935 46),(R Z6545 u104 104),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2845 117),Z7432,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4302 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,(R Z5134 u120 120),Z1211,Z1211⟩,⟨Z2177,(R Z6916 u64 64),Z2177,Z2177⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7649 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4753 u14 14) u78 78) u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1479,(R Z5332 u109 109),Z1479,Z1479⟩,⟨(R u46 Z2360 46),Z7108,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3469,(R Z7790 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z903 114),(R (R Z4858 u14 14) u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u114 Z1750 114),(R Z5780 u124 124),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2672,(R Z7286 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z251,(R (R Z3982 u14 14) u78 78),Z251,Z251⟩,⟨Z1113,(R Z4975 u120 120),Z1113,Z1113⟩,⟨Z1986,Z6749,Z1986,Z1986⟩,⟨(R u57 Z2920 57),(R Z7460 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z456,(R Z4498 u120 120),Z456,Z456⟩,⟨(R Z1282 u91 91),(R Z5206 u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2212,Z6964,Z2212,Z2212⟩,⟨(R Z3261 u111 111),(R Z7676 u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z711,(R (R Z4772 u14 14) u78 78),Z711,Z711⟩,⟨(R u32 Z1511 32),(R (R Z5415 u124 124) u126 126),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2414,(R Z7131 u104 104),Z2414,Z2414⟩,⟨Z3536,(R (R Z7836 u64 64) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3786,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u91 91),(R (R (R Z4876 u14 14) u78 78) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1815,(R (R (R Z5835 u109 109) u124 124) u126 126),Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R Z7337 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z306,(R (R Z4032 u14 14) u78 78),Z306,Z306⟩,⟨Z1135,Z5024,Z1135,Z1135⟩,⟨Z2038,Z6820,Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z7502,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,(R Z4606 u120 120),Z514,Z514⟩,⟨Z1329,Z5234,Z1329,Z1329⟩,⟨Z2242,Z6999,Z2242,Z2242⟩,⟨Z3352,(R (R Z7704 u28 28) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z732,(R (R Z4790 u14 14) u78 78),Z732,Z732⟩,⟨(R u32 Z1559 32),(R Z5476 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 Z2458 46),Z7173,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z4901 u14 14) u78 78) u124 124) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z6361,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R Z7396 u64 64) u111 111),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4126,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R Z5070 u124 124),Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R (R Z6871 u104 104) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R Z7596 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4735 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5282 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2289 u124 124),Z7043,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3413,(R (R Z7730 u28 28) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u32 Z764 32),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1595,(R Z5547 u120 120),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7200,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z4844 u14 14) u78 78),Z864,Z864⟩,⟨(R u65 Z1700 65),(R (R Z5728 u109 109) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,(R (R Z7247 u28 28) u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z206 65),Z3879,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,Z4940,Z1087,Z1087⟩,⟨Z1947,(R Z6565 u64 64),Z1947,Z1947⟩,⟨(R Z2857 u120 120),(R (R Z7438 u28 28) u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4354 u91 91) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5161 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2184 u110 110),(R Z6929 u111 111),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3232 u64 64),Z7655,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z639,(R (R Z4758 u14 14) u78 78),Z639,Z639⟩,⟨Z1495,(R Z5355 u109 109),Z1495,Z1495⟩,⟨(R u46 (R Z2372 u14 14) 46),(R Z7115 u111 111),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨Z3475,(R Z7800 u111 111),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z4863 u14 14) u78 78),Z917,Z917⟩,⟨Z1765,(R Z5791 u109 109),Z1765,Z1765⟩,⟨(R Z2689 u50 50),Z7295,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z264,(R (R (R Z3992 u14 14) u78 78) u91 91),Z264,Z264⟩,⟨Z1117,Z4997,Z1117,Z1117⟩,⟨Z2003,Z6781,Z2003,Z2003⟩,⟨(R u57 Z2928 57),(R Z7468 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4514,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1310 u28 28),(R (R Z5214 u91 91) u109 109),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2219,Z6973,Z2219,Z2219⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z7685 u111 111),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z715,(R (R (R Z4776 u14 14) u78 78) u109 109),Z715,Z715⟩,⟨(R Z1525 u14 14),(R (R Z5429 u91 91) u126 126),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2418,Z7143,Z2418,Z2418⟩,⟨Z3543,(R (R Z7847 u64 64) u111 111),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3797,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R (R Z4881 u14 14) u78 78) u109 109) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R (R Z5864 u120 120) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R Z7344 u28 28),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z321,(R (R (R Z4036 u14 14) u78 78) u120 120),Z321,Z321⟩,⟨Z1151,(R Z5047 u120 120),Z1151,Z1151⟩,⟨Z2051,(R Z6826 u111 111),Z2051,Z2051⟩,⟨(R u57 Z2953 57),(R (R Z7521 u28 28) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z526,(R (R Z4638 u109 109) u124 124),Z526,Z526⟩,⟨Z1336,Z5258,Z1336,Z1336⟩,⟨Z2256,Z7009,Z2256,Z2256⟩,⟨Z3359,(R Z7710 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z737,(R (R (R Z4795 u14 14) u78 78) u120 120),Z737,Z737⟩,⟨(R u32 Z1563 32),(R (R Z5483 u91 91) u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2465 46),Z7179,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3841,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4906 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z6456,Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R Z7410 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4182 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1184 32),(R Z5080 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u46 Z2137 46),Z6884,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z3036 121),(R Z7634 u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4740 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5290 u109 109) u126 126),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2293 u124 124),Z7056,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3420,(R Z7748 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4814 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u32 Z1608 32),(R (R Z5562 u109 109) u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u114 Z2600 114),(R Z7226 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z889 u50 50),(R (R Z4848 u14 14) u78 78),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1734,(R (R Z5748 u120 120) u126 126),Z1734,Z1734⟩,⟨Z2659,(R Z7259 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,(R Z4955 u91 91),Z1098,Z1098⟩,⟨(R (R Z1972 u104 104) u110 110),Z6716,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z2881 u64 64),Z7446,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4414 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z5168 u109 109) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u110 110),(R Z6935 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3237,(R Z7661 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4763 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1499,(R Z5380 u126 126),Z1499,Z1499⟩,⟨Z2405,(R Z7119 u28 28),Z2405,Z2405⟩,⟨Z3495,(R Z7806 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3749,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z4867 u14 14) u78 78),Z940,Z940⟩,⟨Z1789,(R Z5807 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R Z7301 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z277,(R (R Z4008 u14 14) u78 78),Z277,Z277⟩,⟨Z1123,Z5002,Z1123,Z1123⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6790 u111 111),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2933 121),(R Z7477 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4554,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1316,(R (R Z5219 u91 91) u124 124),Z1316,Z1316⟩,⟨Z2230,(R Z6983 u28 28),Z2230,Z2230⟩,⟨Z3319,(R Z7689 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z719,(R (R (R Z4781 u14 14) u78 78) u124 124),Z719,Z719⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z5460 u91 91) u120 120),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2422,(R Z7149 u111 111),Z2422,Z2422⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3806,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4886 u14 14) u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z5914,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7360,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z328,(R (R (R Z4042 u14 14) u78 78) u126 126),Z328,Z328⟩,⟨Z1160,Z5057,Z1160,Z1160⟩,⟨Z2056,(R Z6831 u28 28),Z2056,Z2056⟩,⟨(R u121 Z2982 121),(R Z7575 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4714 u120 120) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1340,(R Z5265 u124 124),Z1340,Z1340⟩,⟨Z2268,(R (R Z7026 u64 64) u104 104),Z2268,Z2268⟩,⟨Z3376,(R (R Z7715 u28 28) u111 111),Z3376,Z3376⟩⟩,⟨⟨Z745,(R (R (R Z4799 u14 14) u78 78) u91 91),Z745,Z745⟩,⟨Z1567,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1567,Z1567⟩,⟨Z2499,(R Z7187 u64 64),Z2499,Z2499⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3860,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),Z4916,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),(R Z6492 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2817 53),Z7421,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4210,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1191 32),(R Z5093 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u46 Z2147 46),Z6892,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7640 u28 28) u111 111),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4744 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1464,(R (R Z5310 u124 124) u126 126),Z1464,Z1464⟩,⟨(R u46 Z2299 46),Z7070,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3427,(R (R Z7758 u64 64) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4818 u14 14) u78 78) u109 109),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z5582 u120 120) u126 126),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u114 Z2606 114),Z7231,(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R (R Z4852 u14 14) u78 78),Z895,Z895⟩,⟨Z1743,(R Z5761 u109 109),Z1743,Z1743⟩,⟨(R Z2663 u113 113),(R (R Z7280 u104 104) u111 111),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z225,(R (R Z3974 u14 14) u78 78),Z225,Z225⟩,⟨Z1105,(R (R Z4963 u91 91) u124 124),Z1105,Z1105⟩,⟨(R (R Z1976 u104 104) u110 110),Z6736,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2914 57),(R Z7452 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4478,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R Z5188 u120 120) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z6940 u104 104),Z2196,Z2196⟩,⟨Z3255,(R Z7667 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z707,(R (R Z4767 u14 14) u78 78),Z707,Z707⟩,⟨(R u32 Z1504 32),(R (R Z5395 u109 109) u126 126),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2409,(R Z7123 u28 28),Z2409,Z2409⟩,⟨Z3506,(R (R Z7822 u64 64) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u91 91),(R (R (R Z4872 u14 14) u78 78) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1805,(R (R Z5821 u109 109) u126 126),Z1805,Z1805⟩,⟨(R u53 Z2728 53),(R Z7331 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z290,(R (R (R Z4018 u14 14) u78 78) u109 109),Z290,Z290⟩,⟨Z1127,Z5012,Z1127,Z1127⟩,⟨(R Z2029 u111 111),(R Z6805 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2940 121),(R Z7486 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,(R Z4575 u120 120),Z493,Z493⟩,⟨Z1322,Z5225,Z1322,Z1322⟩,⟨(R Z2238 u111 111),(R (R Z6989 u28 28) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3337,(R (R Z7696 u28 28) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z723,(R (R Z4785 u14 14) u78 78),Z723,Z723⟩,⟨(R u32 Z1555 32),(R (R Z5469 u91 91) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2426,(R Z7161 u104 104),Z2426,Z2426⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3826,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z6193,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),(R (R Z7385 u104 104) u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z333,Z4073,Z333,Z333⟩,⟨Z1172,Z5062,Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R Z6842 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R (R Z7582 u28 28) u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4726 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1364 u28 28),(R Z5277 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2273,Z7039,Z2273,Z2273⟩,⟨Z3385,(R (R Z7721 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z4804 u14 14) u78 78) u91 91),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1571,(R Z5528 u120 120),Z1571,Z1571⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),Z7193,(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3864,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),Z4921,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R (R Z6529 u28 28) u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2821 53),Z7425,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4246 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1200 32),Z5105,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2164,Z6905,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7644,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z599,(R (R (R Z4749 u14 14) u78 78) u126 126),Z599,Z599⟩,⟨Z1473,(R (R Z5319 u91 91) u109 109),Z1473,Z1473⟩,⟨(R u46 Z2351 46),Z7080,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3443,(R Z7779 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4823 u14 14) u78 78) u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5668 u120 120),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7237 u64 64),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z4840 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5720,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z7243 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R Z4934 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z6549,Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R Z7433 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4305 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),(R Z5136 u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2178,Z6917,Z2178,Z2178⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7650,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z4754 u14 14) u78 78),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1481,Z5333,Z1481,Z1481⟩,⟨(R u46 Z2362 46),Z7109,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3470,(R Z7794 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u114 Z905 114),(R (R Z4859 u14 14) u78 78),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u114 Z1752 114),(R Z5781 u126 126),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2673,(R Z7290 u111 111),Z2673,Z2673⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z3984 u14 14) u78 78),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1114,(R Z4977 u126 126),Z1114,Z1114⟩,⟨Z1995,Z6752,Z1995,Z1995⟩,⟨(R u57 Z2921 57),(R Z7462 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4502 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,(R Z5208 u91 91),Z1288,Z1288⟩,⟨Z2213,(R Z6970 u64 64),Z2213,Z2213⟩,⟨(R Z3263 u111 111),(R (R Z7677 u64 64) u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z712,(R (R Z4773 u14 14) u78 78),Z712,Z712⟩,⟨(R u32 Z1513 32),(R Z5421 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2415,Z7135,Z2415,Z2415⟩,⟨Z3538,(R (R Z7840 u104 104) u111 111),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3787,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R (R Z4878 u14 14) u78 78) u109 109),Z970,Z970⟩,⟨Z1816,(R (R Z5837 u109 109) u126 126),Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R Z7340 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z311,(R (R (R Z4033 u14 14) u78 78) u120 120),Z311,Z311⟩,⟨Z1137,(R Z5025 u120 120),Z1137,Z1137⟩,⟨Z2044,Z6821,Z2044,Z2044⟩,⟨(R u57 Z2949 57),(R Z7511 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z515,(R (R Z4633 u109 109) u120 120),Z515,Z515⟩,⟨Z1330,Z5247,Z1330,Z1330⟩,⟨Z2243,(R Z7000 u64 64),Z2243,Z2243⟩,⟨Z3353,(R (R Z7706 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z733,(R (R (R Z4791 u14 14) u78 78) u109 109),Z733,Z733⟩,⟨(R u32 Z1560 32),(R (R Z5477 u91 91) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2459,Z7176,Z2459,Z2459⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z6409,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7397 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4142,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R Z5071 u126 126),Z1180,Z1180⟩,⟨(R u121 Z2125 121),(R (R Z6873 u64 64) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z7604 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5283 u126 126),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2290,Z7044,Z2290,Z2290⟩,⟨Z3415,(R (R (R Z7731 u28 28) u64 64) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u32 Z766 32),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1599,(R Z5548 u124 124),Z1599,Z1599⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,(R (R (R Z4845 u14 14) u78 78) u120 120),Z885,Z885⟩,⟨(R u65 Z1703 65),(R (R Z5730 u109 109) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z7251 u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R Z4948 u120 120),Z1088,Z1088⟩,⟨Z1957,(R Z6567 u64 64),Z1957,Z1957⟩,⟨Z2875,(R (R Z7441 u28 28) u111 111),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4362 u91 91) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5162 u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2185 u110 110),Z6930,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3233 u64 64),(R Z7657 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4759 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1496,(R Z5359 u120 120),Z1496,Z1496⟩,⟨Z2402,Z7116,Z2402,Z2402⟩,⟨Z3488,Z7801,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z4864 u14 14) u78 78) u120 120),Z926,Z926⟩,⟨Z1782,(R (R Z5794 u109 109) u126 126),Z1782,Z1782⟩,⟨(R u114 Z2696 114),(R Z7296 u28 28),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z270,(R (R Z3994 u14 14) u78 78),Z270,Z270⟩,⟨Z1119,(R Z4998 u120 120),Z1119,Z1119⟩,⟨Z2016,(R Z6782 u28 28),Z2016,Z2016⟩,⟨(R u57 Z2929 57),Z7472,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z476,Z4526,Z476,Z476⟩,⟨(R Z1311 u28 28),(R Z5215 u91 91),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2223,(R Z6976 u104 104),Z2223,Z2223⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z7686 u64 64) u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z716,(R (R Z4777 u14 14) u78 78),Z716,Z716⟩,⟨Z1531,(R Z5430 u91 91),Z1531,Z1531⟩,⟨Z2419,Z7145,Z2419,Z2419⟩,⟨Z3548,(R Z7848 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R (R Z5866 u124 124) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R Z7348 u28 28),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z322,(R (R (R Z4038 u14 14) u78 78) u124 124),Z322,Z322⟩,⟨Z1153,(R Z5049 u126 126),Z1153,Z1153⟩,⟨Z2052,(R Z6828 u64 64),Z2052,Z2052⟩,⟨(R u57 Z2956 57),(R Z7530 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z532,(R Z4646 u109 109),Z532,Z532⟩,⟨Z1337,Z5259,Z1337,Z1337⟩,⟨Z2258,(R Z7010 u104 104),Z2258,Z2258⟩,⟨Z3372,(R (R Z7711 u28 28) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z739,(R (R (R Z4796 u14 14) u78 78) u124 124),Z739,Z739⟩,⟨Z1564,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1564,Z1564⟩,⟨(R u46 Z2467 46),(R Z7182 u104 104),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),Z4907,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),Z6457,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z7411,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4190,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R Z5086 u126 126),Z1186,Z1186⟩,⟨Z2140,Z6886,Z2140,Z2140⟩,⟨(R u121 Z3037 121),(R Z7635 u28 28),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4741 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R Z5294 u120 120),Z1447,Z1447⟩,⟨(R Z2294 u124 124),(R Z7057 u28 28),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3422,(R Z7753 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z791,(R (R Z4815 u14 14) u78 78),Z791,Z791⟩,⟨(R u32 Z1609 32),(R (R Z5564 u109 109) u126 126),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u114 Z2601 114),(R Z7227 u28 28),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z890 u50 50),(R (R Z4849 u14 14) u78 78),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R Z1735 u50 50),(R (R Z5750 u124 124) u126 126),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2660 u113 113),(R Z7262 u111 111),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1100,(R Z4956 u91 91),Z1100,Z1100⟩,⟨(R Z1973 u104 104),(R Z6725 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2883 u64 64),(R Z7447 u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4418,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5170 u109 109) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6936,Z2189,Z2189⟩,⟨Z3242,(R Z7664 u111 111),Z3242,Z3242⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4764 u14 14) u78 78) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1500,(R Z5382 u109 109),Z1500,Z1500⟩,⟨Z2406,(R Z7120 u28 28),Z2406,Z2406⟩,⟨Z3496,(R (R Z7807 u64 64) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3750,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z942,(R (R (R Z4868 u14 14) u78 78) u109 109),Z942,Z942⟩,⟨Z1790,(R Z5809 u126 126),Z1790,Z1790⟩,⟨(R u53 Z2723 53),(R Z7304 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4010 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1124,Z5003,Z1124,Z1124⟩,⟨(R Z2026 u104 104),Z6791,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2934 121),(R (R Z7478 u64 64) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z490,(R Z4558 u109 109),Z490,Z490⟩,⟨Z1317,(R (R Z5220 u91 91) u126 126),Z1317,Z1317⟩,⟨Z2235,(R Z6985 u28 28),Z2235,Z2235⟩,⟨Z3323,(R (R Z7691 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z720,(R (R (R Z4782 u14 14) u78 78) u126 126),Z720,Z720⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R Z5462 u91 91) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2423,(R Z7152 u104 104),Z2423,Z2423⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3808,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4887 u14 14) u78 78) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z5989,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z7361 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z329,(R (R (R Z4043 u14 14) u78 78) u126 126),Z329,Z329⟩,⟨Z1161,(R Z5058 u91 91),Z1161,Z1161⟩,⟨Z2083,(R (R Z6833 u28 28) u104 104),Z2083,Z2083⟩,⟨Z2999,(R Z7577 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4715 u120 120) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1352,(R Z5273 u120 120),Z1352,Z1352⟩,⟨Z2269,(R (R Z7035 u64 64) u111 111),Z2269,Z2269⟩,⟨Z3380,(R (R Z7717 u28 28) u64 64),Z3380,Z3380⟩⟩,⟨⟨Z748,(R (R (R Z4801 u14 14) u78 78) u91 91),Z748,Z748⟩,⟨Z1568,(R (R (R Z5506 u91 91) u124 124) u126 126),Z1568,Z1568⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),Z7190,(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R Z4917 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),(R Z6493 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),(R Z7422 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4234,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1195,(R (R Z5094 u91 91) u109 109),Z1195,Z1195⟩,⟨(R u46 Z2149 46),Z6899,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7641 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4746 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1469,(R Z5311 u124 124),Z1469,Z1469⟩,⟨Z2321,(R Z7071 u28 28),Z2321,Z2321⟩,⟨Z3428,(R Z7762 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4819 u14 14) u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z5584 u124 124) u126 126),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7232 u104 104),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3730,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z897 114),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1744 114),(R (R Z5765 u109 109) u124 124),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2665 u113 113),(R Z7281 u104 104),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z228,(R (R Z3975 u14 14) u78 78),Z228,Z228⟩,⟨Z1107,(R (R Z4964 u91 91) u126 126),Z1107,Z1107⟩,⟨Z1977,Z6740,Z1977,Z1977⟩,⟨(R u57 Z2916 57),(R Z7455 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z436,(R Z4482 u109 109),Z436,Z436⟩,⟨(R u121 Z1271 121),(R (R Z5190 u124 124) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z6943 u111 111),Z2198,Z2198⟩,⟨(R Z3258 u111 111),(R Z7670 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z708,(R (R Z4768 u14 14) u78 78),Z708,Z708⟩,⟨Z1505,(R Z5401 u126 126),Z1505,Z1505⟩,⟨Z2410,(R (R Z7125 u28 28) u111 111),Z2410,Z2410⟩,⟨Z3527,(R (R Z7831 u64 64) u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3757,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R (R (R Z4873 u14 14) u78 78) u124 124),Z966,Z966⟩,⟨Z1808,(R (R Z5828 u109 109) u120 120),Z1808,Z1808⟩,⟨(R u53 Z2729 53),(R Z7332 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z301,(R (R (R Z4020 u14 14) u78 78) u109 109),Z301,Z301⟩,⟨Z1128,(R Z5018 u124 124),Z1128,Z1128⟩,⟨Z2032,(R Z6817 u64 64),Z2032,Z2032⟩,⟨(R u121 Z2944 121),(R (R Z7487 u64 64) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z505,(R Z4578 u124 124),Z505,Z505⟩,⟨Z1325,(R Z5231 u120 120),Z1325,Z1325⟩,⟨Z2239,(R (R Z6991 u28 28) u64 64),Z2239,Z2239⟩,⟨Z3339,(R (R Z7699 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z724,(R (R Z4787 u14 14) u78 78),Z724,Z724⟩,⟨(R u32 Z1556 32),(R (R Z5470 u91 91) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2454,(R (R Z7162 u64 64) u104 104),Z2454,Z2454⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3827,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z6253,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),(R (R Z7387 u64 64) u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,⟨Z1176,Z5064,Z1176,Z1176⟩,⟨(R u121 Z2112 121),(R Z6847 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3003 57),(R Z7586 u28 28),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4730 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1366 u28 28),Z5278,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2275,Z7040,Z2275,Z2275⟩,⟨Z3386,(R (R (R Z7722 u28 28) u64 64) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1572,Z5532,Z1572,Z1572⟩,⟨(R (R Z2505 u104 104) u111 111),Z7194,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),Z4925,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u109 109),Z6533,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2822 53),Z7427,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4250,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1202 32),Z5108,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2166,(R Z6906 u28 28),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7645,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z615,(R (R Z4750 u14 14) u78 78),Z615,Z615⟩,⟨Z1474,(R (R Z5325 u91 91) u126 126),Z1474,Z1474⟩,⟨(R u46 Z2353 46),(R Z7089 u104 104),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3445,(R Z7781 u64 64),Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R (R Z4824 u14 14) u78 78) u126 126),Z811,Z811⟩,⟨Z1659,(R Z5670 u126 126),Z1659,Z1659⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7238 u28 28),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5721 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R (R Z7245 u28 28) u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z186 1),Z3876,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1070,(R Z4935 u126 126),Z1070,Z1070⟩,⟨(R u46 Z1939 46),(R Z6557 u111 111),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2847 117),(R Z7434 u28 28),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4306 u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5146 u126 126),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2182,Z6920,Z2182,Z2182⟩,⟨(R Z3180 u64 64),(R Z7651 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4756 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1484,(R Z5338 u126 126),Z1484,Z1484⟩,⟨(R u46 Z2365 46),Z7111,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3471,(R (R Z7795 u64 64) u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z908 114),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 Z1755 114),(R (R Z5784 u120 120) u126 126),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2683,(R (R Z7291 u64 64) u111 111),Z2683,Z2683⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3988 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1115,Z4991,Z1115,Z1115⟩,⟨Z1998,Z6762,Z1998,Z1998⟩,⟨(R u57 Z2922 57),(R Z7465 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4506 u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1296,(R Z5211 u91 91),Z1296,Z1296⟩,⟨Z2215,(R Z6971 u28 28),Z2215,Z2215⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R Z7679 u111 111),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z713,(R (R Z4774 u14 14) u78 78),Z713,Z713⟩,⟨(R u32 Z1515 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2416,(R Z7136 u64 64),Z2416,Z2416⟩,⟨Z3539,(R (R (R Z7841 u64 64) u104 104) u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3789,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R (R Z5848 u120 120) u126 126),Z1817,Z1817⟩,⟨(R u117 Z2737 117),(R Z7342 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z316,(R (R (R Z4034 u14 14) u78 78) u120 120),Z316,Z316⟩,⟨Z1146,(R (R Z5032 u109 109) u120 120),Z1146,Z1146⟩,⟨Z2047,Z6822,Z2047,Z2047⟩,⟨(R u57 Z2950 57),(R Z7513 u28 28),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z517,(R (R Z4634 u109 109) u120 120),Z517,Z517⟩,⟨Z1331,Z5249,Z1331,Z1331⟩,⟨Z2245,(R Z7006 u111 111),Z2245,Z2245⟩,⟨Z3355,(R Z7707 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z734,(R (R Z4792 u14 14) u78 78),Z734,Z734⟩,⟨(R u32 Z1561 32),(R (R Z5478 u91 91) u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2461,(R Z7177 u28 28),Z2461,Z2461⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1023,(R (R (R Z4903 u14 14) u78 78) u126 126),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z6449 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),(R Z7400 u28 28),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4150,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,Z5076,Z1181,Z1181⟩,⟨(R Z2131 u109 109),(R (R Z6882 u64 64) u111 111),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3014 57),(R Z7615 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4737 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5287 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2291 u124 124),(R Z7047 u104 104),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3417,(R Z7740 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u32 Z768 32),(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5549 u126 126),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u114 Z2598 114),(R Z7204 u28 28),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u50 50),(R (R (R Z4846 u14 14) u78 78) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1706 u113 113),(R Z5734 u120 120),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2649,Z7255,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1090,(R Z4950 u126 126),Z1090,Z1090⟩,⟨Z1969,(R Z6568 u64 64),Z1969,Z1969⟩,⟨Z2878,(R Z7442 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4366 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5163 u126 126),Z1235,Z1235⟩,⟨Z2186,(R Z6931 u64 64),Z2186,Z2186⟩,⟨(R Z3234 u64 64),Z7658,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4760 u14 14) u78 78) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1497,Z5364,Z1497,Z1497⟩,⟨Z2403,(R Z7117 u64 64),Z2403,Z2403⟩,⟨Z3489,(R Z7803 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3743,Z35,Z35⟩,⟨Z935,(R (R (R Z4865 u14 14) u78 78) u124 124),Z935,Z935⟩,⟨Z1787,(R Z5798 u120 120),Z1787,Z1787⟩,⟨(R (R Z2717 u120 120) u124 124),Z7297,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3996 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1120,(R Z4999 u124 124),Z1120,Z1120⟩,⟨Z2022,Z6783,Z2022,Z2022⟩,⟨(R u121 Z2930 121),(R Z7473 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z482,(R Z4538 u120 120),Z482,Z482⟩,⟨Z1313,(R Z5217 u91 91),Z1313,Z1313⟩,⟨Z2224,(R Z6979 u111 111),Z2224,Z2224⟩,⟨(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R Z7687 u64 64),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z717,(R (R Z4779 u14 14) u78 78),Z717,Z717⟩,⟨(R (R Z1548 u96 96) u126 126),(R Z5454 u91 91),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2420,(R Z7146 u104 104),Z2420,Z2420⟩,⟨Z3550,(R (R Z7852 u64 64) u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4884 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R (R Z7350 u28 28) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z323,(R (R (R Z4040 u14 14) u78 78) u124 124),Z323,Z323⟩,⟨Z1154,(R (R Z5052 u120 120) u126 126),Z1154,Z1154⟩,⟨Z2054,(R Z6829 u28 28),Z2054,Z2054⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7567 u28 28),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4694 u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1338,(R Z5260 u109 109),Z1338,Z1338⟩,⟨Z2264,(R Z7013 u111 111),Z2264,Z2264⟩,⟨Z3373,(R (R Z7712 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z742,(R (R (R Z4797 u14 14) u78 78) u126 126),Z742,Z742⟩,⟨Z1565,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1565,Z1565⟩,⟨(R u46 Z2469 46),(R Z7185 u111 111),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3858,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1039 53),Z4909,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1879 53),Z6459,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),(R Z7412 u28 28),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4194 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1187 32),(R Z5091 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u46 Z2143 46),Z6889,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3039 121),(R (R Z7637 u28 28) u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4742 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1453,(R Z5305 u126 126),Z1453,Z1453⟩,⟨(R u46 Z2296 46),(R Z7062 u104 104),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3424,(R (R Z7756 u104 104) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z793,(R (R Z4816 u14 14) u78 78),Z793,Z793⟩,⟨(R u32 Z1614 32),(R Z5570 u126 126),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u114 Z2602 114),Z7228,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,(R (R Z4850 u14 14) u78 78),Z892,Z892⟩,⟨(R Z1736 u50 50),(R Z5757 u120 120),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2661 u113 113),Z7263,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z218 65),Z3886,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1103,(R (R Z4958 u91 91) u109 109),Z1103,Z1103⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6730 u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2884 u64 64),(R Z7450 u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4470,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R Z5176 u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2193,Z6937,Z2193,Z2193⟩,⟨Z3244,Z7665,Z3244,Z3244⟩⟩,⟨⟨Z705,(R (R (R Z4765 u14 14) u78 78) u124 124),Z705,Z705⟩,⟨(R u32 Z1501 32),Z5385,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2407,(R Z7121 u28 28),Z2407,Z2407⟩,⟨Z3498,Z7810,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3753,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,(R (R Z4869 u14 14) u78 78),Z950,Z950⟩,⟨Z1797,(R (R Z5812 u120 120) u126 126),Z1797,Z1797⟩,⟨(R u53 Z2725 53),Z7305,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4012 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1125,(R Z5004 u109 109),Z1125,Z1125⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6792 u64 64),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2937 121),(R Z7480 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4573 u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1319,(R Z5221 u91 91),Z1319,Z1319⟩,⟨(R Z2236 u111 111),(R (R Z6986 u28 28) u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3325,(R (R Z7694 u28 28) u111 111),Z3325,Z3325⟩⟩,⟨⟨Z721,(R (R Z4783 u14 14) u78 78),Z721,Z721⟩,⟨Z1553,(R Z5464 u91 91),Z1553,Z1553⟩,⟨Z2424,Z7156,Z2424,Z2424⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3809,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z4888 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z6061,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7367 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z330,(R (R (R Z4044 u14 14) u78 78) u126 126),Z330,Z330⟩,⟨Z1163,Z5059,Z1163,Z1163⟩,⟨(R u57 Z2086 57),(R Z6837 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3000 57),(R Z7578 u28 28),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4718 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1358,(R Z5274 u124 124),Z1358,Z1358⟩,⟨Z2270,(R Z7036 u64 64),Z2270,Z2270⟩,⟨Z3382,(R (R Z7718 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4802 u14 14) u78 78) u91 91),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1569,(R (R Z5507 u91 91) u124 124),Z1569,Z1569⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),(R Z7191 u28 28),(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3862,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R Z4918 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z6497 u28 28),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R Z7423 u28 28),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4238 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1196 32),(R Z5097 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2151,Z6901,Z2151,Z2151⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7642 u28 28) u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1470,(R Z5313 u91 91),Z1470,Z1470⟩,⟨(R u46 Z2349 46),(R Z7076 u104 104),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3430,(R (R Z7767 u64 64) u111 111),Z3430,Z3430⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z4821 u14 14) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5585 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7235 u111 111),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z899 114),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1746 114),(R (R Z5766 u109 109) u126 126),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2666,(R (R Z7282 u64 64) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z3976 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1108,Z4967,Z1108,Z1108⟩,⟨Z1982,(R Z6742 u104 104),Z1982,Z1982⟩,⟨(R u57 Z2917 57),(R Z7458 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,Z4486,Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5192 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6944,Z2207,Z2207⟩,⟨Z3259,(R Z7672 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z709,(R (R (R Z4769 u14 14) u78 78) u91 91),Z709,Z709⟩,⟨Z1507,(R Z5410 u126 126),Z1507,Z1507⟩,⟨Z2412,(R Z7126 u28 28),Z2412,Z2412⟩,⟨Z3531,(R Z7832 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z967 u91 91),(R (R (R Z4874 u14 14) u78 78) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1813,(R (R Z5830 u109 109) u126 126),Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z7333,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,(R (R Z4024 u14 14) u78 78),Z302,Z302⟩,⟨Z1129,(R Z5019 u126 126),Z1129,Z1129⟩,⟨Z2033,(R Z6818 u28 28),Z2033,Z2033⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7488 u64 64),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z506,(R Z4582 u126 126),Z506,Z506⟩,⟨Z1326,(R Z5232 u124 124),Z1326,Z1326⟩,⟨(R Z2240 u111 111),(R Z6995 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3341,(R (R Z7702 u28 28) u111 111),Z3341,Z3341⟩⟩,⟨⟨Z725,(R (R Z4788 u14 14) u78 78),Z725,Z725⟩,⟨(R u32 Z1557 32),(R (R Z5471 u91 91) u126 126),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2455 46),(R Z7170 u111 111),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3828,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z6301,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),(R Z7389 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4114 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,(R Z5065 u109 109),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R Z6862 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3010 57),(R (R Z7587 u28 28) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4733 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,Z5280,Z1367,Z1367⟩,⟨Z2279,Z7041,Z2279,Z2279⟩,⟨Z3390,(R (R Z7724 u28 28) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4806 u14 14) u78 78) u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1593,(R Z5540 u126 126),Z1593,Z1593⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z7196 u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),Z4926,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6537,Z1924,Z1924⟩,⟨(R u117 Z2843 117),(R Z7428 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4254 u91 91),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1205,(R Z5111 u120 120),Z1205,Z1205⟩,⟨Z2171,Z6908,Z2171,Z2171⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7646 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z618,(R (R Z4751 u14 14) u78 78),Z618,Z618⟩,⟨Z1475,Z5328,Z1475,Z1475⟩,⟨(R u46 Z2354 46),Z7093,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3446,(R (R Z7784 u104 104) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4825 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5682 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7239 u28 28),Z2613,Z2613⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33847 ok33847)
