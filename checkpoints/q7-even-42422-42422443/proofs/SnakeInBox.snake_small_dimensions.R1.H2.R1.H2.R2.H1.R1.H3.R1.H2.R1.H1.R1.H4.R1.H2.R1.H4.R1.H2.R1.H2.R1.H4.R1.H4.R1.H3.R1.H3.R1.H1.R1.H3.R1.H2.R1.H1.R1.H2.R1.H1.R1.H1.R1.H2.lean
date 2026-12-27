import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40102 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14020088513050675347516) (lf 108861583835156) (lf 90117)) (node (lf 11745435815) (lf 16912449543) (lf 11745435815) (lf 11745435815)) (node (lf 140200551866543) (lf 837764094328520748) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826911) (lf 16845635616) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3309861) (lf 990910675612794906) (lf 1138699)) (node (lf 130304007577765) (lf 1008908577555300359) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286981) (lf 1008905279020679220) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 1044959922079203408) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14027071633) (lf 3342673) (lf 990888686185218086) (lf 14027071633)) (node (lf 3557187619) (lf 1144039658604183652) (lf 3557187619) (lf 3557187619)) (node (lf 100949364644899552838074382) (lf 1008923970718318676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 7231916387398939181068) (lf 1958059) (lf 1958059))) (node (node (lf 12483518610) (lf 3375485) (lf 108864805060676) (lf 12483518610)) (node (lf 11511308765289616048152) (lf 126457528238156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12544308436063486509076) (lf 1022413881966198798) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 111830139851395718072385586) (lf 8560181040999756775438) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1204359) (lf 140203773386943) (lf 96767089967126) (lf 1204359)) (node (lf 7046832169) (lf 94564040146949) (lf 7046832169) (lf 7046832169)) (node (lf 1441184869865881632) (lf 9371972904725949218860) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 123160269340878) (lf 1022424878693253158) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 5167489035) (lf 3457327) (lf 8191147090228696973344) (lf 5167489035)) (node (lf 26941189349391) (lf 1008918473160097799) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 9150503897146556252218) (lf 5302231115) (lf 5302231115)) (node (lf 1071984270166999238) (lf 15571116136) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 12013756563) (lf 3473755) (lf 8560145030894435418160) (lf 12013756563)) (node (lf 29140480991253) (lf 123156845821996) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781587041621250719886) (lf 8412724221582542372950) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389500973) (lf 118756651761676) (lf 8389500973) (lf 8389500973))) (node (node (lf 1279055281267048460) (lf 11543814188) (lf 14765572166) (lf 1279055281267048460)) (node (lf 105016045559979) (lf 15301640276) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976631447) (lf 1022420479438716948) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 5903651739295679725588) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1613957) (lf 3211529) (lf 990879889286758426) (lf 1613957)) (node (lf 3154468899) (lf 95666437783598) (lf 3154468899) (lf 3154468899)) (node (lf 97926681079912863791333380) (lf 9150512897748741242926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 16845766704) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9961593089371192508422) (lf 3277119) (lf 8560172043696106668064) (lf 9961593089371192508422)) (node (lf 131403519221927) (lf 123154228576340) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124497688531386436) (lf 9150620990736868098106) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121032745) (lf 7674512144379207122956) (lf 8121032745) (lf 8121032745))) (node (node (lf 1252047976952643590) (lf 3359079) (lf 8191210153817619808312) (lf 1252047976952643590)) (node (lf 134702859493557) (lf 136351119769646) (lf 134702859493557) (lf 134702859493557)) (node (lf 114912858317001) (lf 9150621013826612281444) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449927727) (lf 7305586271203111387150) (lf 7449927727) (lf 7449927727))) (node (node (lf 2886000675) (lf 13825064965) (lf 127558247841886) (lf 2886000675)) (node (lf 33539064504365) (lf 16912449626) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526426865737) (lf 1022435872735952918) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800679) (lf 7969714097152671875092) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 79791760605869320014184452) (lf 3227925) (lf 101165404979226) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 1008905281503756340) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821735768226848774) (lf 8412553066105004310580) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843875) (lf 936853182742134846) (lf 843875) (lf 843875))) (node (node (lf 3288473615) (lf 3260743) (lf 122056528871456) (lf 3288473615)) (node (lf 3288719405) (lf 125353386082394) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629901) (lf 9371972922318135263308) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 7674539165976971395084) (lf 892971) (lf 892971))) (node (node (lf 10268893333) (lf 3506545) (lf 8191291220809935880252) (lf 10268893333)) (node (lf 12416508055) (lf 113262180548666) (lf 12416508055) (lf 12416508055)) (node (lf 5704933443) (lf 1022413881831981068) (lf 5704933443) (lf 5704933443)) (node (lf 1657385143260479536) (lf 7305658328797149446158) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 125906229436579) (lf 15033475168) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399665325) (lf 139654889193596) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117012018962432152) (lf 15234973722) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905574121656) (lf 8560081965106489327636) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 155659) (lf 1139548161054703804) (lf 999920073488187412) (lf 155659)) (node (lf 15503515811) (lf 17046683655) (lf 15503515811) (lf 15503515811)) (node (lf 4228358193) (lf 8265060173910305767468) (lf 4228358193) (lf 4228358193)) (node (lf 53332690001999) (lf 1022420480512458788) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 5033385995) (lf 3227943) (lf 14765211674) (lf 5033385995)) (node (lf 103915460010125) (lf 1135009369000722437) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 8486511179185817124916) (lf 7047159881) (lf 7047159881)) (node (lf 8707908163813707907236) (lf 1022439175700070488) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1543675923) (lf 3490133) (lf 101166210285606) (lf 1543675923)) (node (lf 11289668610479358230546) (lf 1144040758115811430) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 131405666967751) (lf 136347495645268) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056363) (lf 8560081960708442816524) (lf 2056363) (lf 2056363))) (node (node (lf 2214813717) (lf 3473789) (lf 114362363281476) (lf 2214813717)) (node (lf 136901614280873) (lf 13825114190) (lf 136901614280873) (lf 136901614280873)) (node (lf 48934106488855) (lf 1022435872199081998) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 114358739402766) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597579) (lf 1148555359906676926) (lf 8191201127926667378710) (lf 1597579)) (node (lf 12416524455) (lf 1035922481221517356) (lf 12416524455) (lf 12416524455)) (node (lf 13624713411) (lf 8264952088618760306734) (lf 13624713411) (lf 13624713411)) (node (lf 139652943757518) (lf 1022439172344627238) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 8191183119025716002848) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 1117004866700378188) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214667) (lf 1116994970223018042) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 6124958620587021942796) (lf 1908841) (lf 1908841))) (node (node (lf 5704458261) (lf 3318163) (lf 107763951239216) (lf 5704458261)) (node (lf 33538661720085) (lf 138550008840236) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 1026943867054456922) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 122055186694156) (lf 15906676909) (lf 15906676909))) (node (node (lf 794657) (lf 11678031918) (lf 8191327260602071187536) (lf 794657)) (node (lf 105015911276699) (lf 17046683732) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917878962176150) (lf 1022435872601735188) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7852564565) (lf 7010456383720266088468) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 319495) (lf 3326217) (lf 8191093043734633545754) (lf 319495)) (node (lf 3959775243) (lf 1135002772535476270) (lf 3959775243) (lf 3959775243)) (node (lf 125907840344261) (lf 95663552102446) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 124809335210040) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96216999387275) (lf 3408193) (lf 8560181050895361425440) (lf 96216999387275)) (node (lf 105015105904807) (lf 136348368306260) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082829) (lf 927853679464792140) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915945) (lf 81373255860236) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 963853893275631750) (lf 3211625) (lf 114361557975096) (lf 963853893275631750)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085573265) (lf 9372063007504822370404) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718439) (lf 6493947546356924235790) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013838499) (lf 688133) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860077) (lf 136354475212896) (lf 68723570860077) (lf 68723570860077)) (node (lf 103972048137830297584074776) (lf 1022405086678351898) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66528440295481) (lf 6936714443421567451156) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1646727) (lf 3227927) (lf 103364428267546) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1035926879268028468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023109831) (lf 918833286070501428) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859779) (lf 1022425980218163268) (lf 1859779) (lf 1859779))) (node (node (lf 5435957261) (lf 3375437) (lf 8560081973902582349860) (lf 5435957261)) (node (lf 401449) (lf 139646903238746) (lf 401449) (lf 401449)) (node (lf 8707854109071898132620) (lf 1026933971449708622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 84671790792716) (lf 811083) (lf 811083))) (node (node (lf 10805780629) (lf 3424627) (lf 118759872987196) (lf 10805780629)) (node (lf 12819161239) (lf 123157785346106) (lf 12819161239) (lf 12819161239)) (node (lf 6107586579) (lf 1022425976460066828) (lf 6107586579) (lf 6107586579)) (node (lf 1657384043480219696) (lf 8560081961807954444302) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 125906229502117) (lf 15301910628) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916332548268) (lf 783720898799976492) (lf 103916332548268) (lf 103916332548268)) (node (lf 12765696389844703002698) (lf 1022413883174158368) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1024123) (lf 8560117993903508357140) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 548883) (lf 2089087) (lf 5903651740395191353366) (lf 548883)) (node (lf 2751782949) (lf 810742494416699397) (lf 2751782949) (lf 2751782949)) (node (lf 4228259873) (lf 8412679162496524402732) (lf 4228259873) (lf 4228259873)) (node (lf 69825364451415) (lf 1022431475628900388) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13624254603) (lf 3375405) (lf 7674584212968361459744) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 927853682350473292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 9150611980239078457396) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 138003609256030) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3422773267) (lf 3211609) (lf 990893084902883376) (lf 3422773267)) (node (lf 12148170899) (lf 95669054717996) (lf 12148170899) (lf 12148170899)) (node (lf 131405666967695) (lf 1144039658134208596) (lf 131405666967695) (lf 131405666967695)) (node (lf 893029) (lf 990895281510252556) (lf 893029) (lf 893029))) (node (node (lf 4093861909) (lf 3383707) (lf 122058944790596) (lf 4093861909)) (node (lf 34638710399003) (lf 125358150811726) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038389123694614) (lf 16845488142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 14765113358) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 14765178902) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 810743599364210734) (lf 15637749925) (lf 15637749925)) (node (lf 14161633475) (lf 7600977388355065577518) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 1022424879364341808) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 774698310208405636) (lf 3522869) (lf 990895282852429856) (lf 774698310208405636)) (node (lf 91277957880799342247591950) (lf 113258623877198) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13893214411) (lf 1026922976333479994) (lf 13893214411) (lf 13893214411)) (node (lf 7047274569) (lf 78074720927756) (lf 7047274569) (lf 7047274569))) (node (node (lf 810731505810817156) (lf 3473761) (lf 114361021104176) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 112161863598126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412305) (lf 1117018059967332442) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135037413527748780) (lf 6124985643284297842702) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 123156108083344) (lf 12080685108) (lf 14765654096) (lf 123156108083344)) (node (lf 9224227824150619963546) (lf 126458199326806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 15234924564) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 8559982885914686996500) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1368199) (lf 3162383) (lf 7231916395095520575514) (lf 1368199)) (node (lf 11611234443) (lf 918833285130780677) (lf 11611234443) (lf 11611234443)) (node (lf 1026932878448541828) (lf 1026916379263713326) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764496) (lf 1022425979681292348) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 783705509597364358) (lf 3547567) (lf 8191291205416773091360) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 1008923973335646294) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 8486466156383682871372) (lf 121510062301381) (lf 121510062301381)) (node (lf 1117020816129425576) (lf 82472767504396) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3825410071) (lf 3457387) (lf 127555697705016) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 12080332852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8265082710607389065360) (lf 9372081032898448162936) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718383) (lf 84671925010446) (lf 17114718383) (lf 17114718383))) (node (node (lf 55528894275619) (lf 14362386518) (lf 55528894275619) (lf 55528894275619)) (node (lf 8389107765) (lf 136354743648356) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509721) (lf 1022418280818081818) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466164280) (lf 6494001592850987663380) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1646725) (lf 3195163) (lf 990899680496353306) (lf 1646725)) (node (lf 97318390292645) (lf 1144013270325116980) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489772093574) (lf 8412643138097551884340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280644) (lf 124809335324742) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9731956877) (lf 3539277) (lf 101166076067876) (lf 9731956877)) (node (lf 797232803100295312) (lf 1135030259721961479) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523139599) (lf 9298122896727891165262) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958125) (lf 7674566187574735667212) (lf 1958125) (lf 1958125))) (node (node (lf 14563942553) (lf 3252619) (lf 107764890763326) (lf 14563942553)) (node (lf 104465954029718) (lf 138550948364346) (lf 104465954029718) (lf 104465954029718)) (node (lf 48933972369477) (lf 1022439170599796748) (lf 48933972369477) (lf 48933972369477)) (node (lf 958515) (lf 103363622961166) (lf 958515) (lf 958515))) (node (node (lf 8412526040113556504708) (lf 15435874311) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 9297942734051098345516) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 1022425977802244128) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 8191201126827155750932) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204357) (lf 14093884496544902529086) (lf 7969714098252183502870) (lf 1204357)) (node (lf 3288670245) (lf 918828887084204037) (lf 3288670245) (lf 3288670245)) (node (lf 3825606689) (lf 1144008871808548908) (lf 3825606689) (lf 3825606689)) (node (lf 123710025162959) (lf 1044959919126413348) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 11476885643) (lf 3506477) (lf 6789194540624220913696) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 112156226453509) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 9372080995515052818484) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777095) (lf 2056412) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3342681) (lf 990895283926171696) (lf 14161191059)) (node (lf 12550824099) (lf 113261241024556) (lf 12550824099) (lf 12550824099)) (node (lf 122609439662223) (lf 1144050653250650196) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501029) (lf 104463000387596) (lf 8389501029) (lf 8389501029))) (node (node (lf 4093911053) (lf 3506559) (lf 114362497499206) (lf 4093911053)) (node (lf 94905178124558541550600218) (lf 139651802185806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110881991) (lf 1022407285298987028) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 5903633724897170210836) (lf 2007157) (lf 2007157)))) (node (node (node (lf 565253) (lf 3514795) (lf 6936696432321592819738) (lf 565253)) (node (lf 8560118009301034123428) (lf 927837189676056622) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412161093) (lf 927837186387722286) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 124809335144496) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 918828891648401540) (lf 3440955) (lf 8191210140623480274976) (lf 918828891648401540)) (node (lf 105015240155307) (lf 1144027564110495822) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893197963) (lf 9371954898024021098554) (lf 13893197963) (lf 13893197963)) (node (lf 7047258153) (lf 6789068428839538032652) (lf 7047258153) (lf 7047258153))) (node (node (lf 98966248267908) (lf 3391845) (lf 122057602613296) (lf 98966248267908)) (node (lf 103915996995749) (lf 11677679662) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448785) (lf 8486529217773582450784) (lf 5436448785) (lf 5436448785)) (node (lf 909391) (lf 7305577264003856629774) (lf 909391) (lf 909391))) (node (node (lf 123156108083344) (lf 12482723847) (lf 14765719640) (lf 123156108083344)) (node (lf 4094124085) (lf 15033172058) (lf 4094124085) (lf 4094124085)) (node (lf 66526963769431) (lf 1022420479572934678) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 6789122476433113088020) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 204817) (lf 3293455) (lf 8191147086930162090010) (lf 204817)) (node (lf 12550758563) (lf 98961684070407) (lf 12550758563) (lf 12550758563)) (node (lf 56630687948871) (lf 9371954891426951331886) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976446263456) (lf 124809335242812) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 927837190347636870) (lf 3260741) (lf 118757993938976) (lf 927837190347636870)) (node (lf 8781505959783715618958) (lf 1144031961552699399) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 9298167931624653324364) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117020815994978472) (lf 6936669403027247153164) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5972893717) (lf 3408241) (lf 107764756545596) (lf 5972893717)) (node (lf 12416606375) (lf 136351522422836) (lf 12416606375) (lf 12416606375)) (node (lf 1008921229187940496) (lf 1022401787203895308) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7315726417) (lf 990879888481452046) (lf 7315726417) (lf 7315726417))) (node (node (lf 88255274378863047984037892) (lf 1089626) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 138553901154406) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930329) (lf 1022435873004388378) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238713) (lf 7010555462912068419604) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1384601) (lf 3522845) (lf 108861986488346) (lf 1384601)) (node (lf 95119232770189) (lf 102260219002885) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416071) (lf 1116991671688134708) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 1022435876628267088) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10805715085) (lf 3178833) (lf 108862657576996) (lf 10805715085)) (node (lf 97318457376912) (lf 1035953267681312868) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232104501263) (lf 9150611994532729618510) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941675) (lf 90169349013516) (lf 1941675) (lf 1941675))) (node (node (lf 50031738707979) (lf 3449251) (lf 122058542137406) (lf 50031738707979)) (node (lf 3825639449) (lf 117661435084876) (lf 3825639449) (lf 3825639449)) (node (lf 12544308436063486623812) (lf 1022398488803180558) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974899) (lf 8191237152325639897102) (lf 974899) (lf 974899))) (node (node (lf 10846892702916925472774) (lf 16643981319) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 69823216705583) (lf 8264952087519248678956) (lf 69823216705583) (lf 69823216705583)) (node (lf 16913268957) (lf 138003474546720) (lf 16913268957) (lf 16913268957)) (node (lf 1711436586065756268) (lf 104463537258516) (lf 1711436586065756268) (lf 1711436586065756268)))))) (node (node (node (node (node (lf 155653) (lf 139104664395965) (lf 8191291198819703324692) (lf 155653)) (node (lf 15503532199) (lf 16912539772) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 8264979109117012951084) (lf 17114325167) (lf 17114325167)) (node (lf 53332690034775) (lf 1022408385884373028) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1006739467) (lf 3326245) (lf 118757591285786) (lf 1006739467)) (node (lf 103915728511117) (lf 1026922978548154426) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 1116991671688183860) (lf 7047028805) (lf 7047028805)) (node (lf 134705543946405) (lf 15235416144) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14027202705) (lf 3375445) (lf 8560081975002093977638) (lf 14027202705)) (node (lf 3557187603) (lf 1144039658738401380) (lf 3557187603) (lf 3557187603)) (node (lf 122609573945547) (lf 1026938369496236116) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859787) (lf 7674638245168773726220) (lf 1859787) (lf 1859787))) (node (node (lf 12483518602) (lf 3391869) (lf 7969930296323065118788) (lf 12483518602)) (node (lf 16711622837) (lf 136353133035596) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1022425976594284558) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 108861181181966) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1335431) (lf 140204511707358) (lf 101165136543766) (lf 1335431)) (node (lf 7046897705) (lf 94566926204972) (lf 7046897705) (lf 7046897705)) (node (lf 1597507) (lf 9371981911925203976236) (lf 1597507) (lf 1597507)) (node (lf 139653010940118) (lf 1022425978204897318) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 3020038157) (lf 3227955) (lf 96767761055776) (lf 3020038157)) (node (lf 34637904994343) (lf 1026932871938015237) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107537483) (lf 9371864826031473524794) (lf 6107537483) (lf 6107537483)) (node (lf 1071984270166999206) (lf 16846225512) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14161240211) (lf 3490139) (lf 104465416306736) (lf 14161240211)) (node (lf 33538930286629) (lf 125355869110316) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125297806) (lf 8486529212276024311894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315497005) (lf 999920072951316492) (lf 7315497005) (lf 7315497005))) (node (node (lf 1318945) (lf 11543085063) (lf 8560289158177139441734) (lf 1318945)) (node (lf 105016045559963) (lf 15435874388) (lf 105016045559963) (lf 105016045559963)) (node (lf 118211661586583) (lf 1022425976996937748) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 6493947549655459119124) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1105927) (lf 3227913) (lf 8191075029336124031002) (lf 1105927)) (node (lf 3959808043) (lf 95666437832750) (lf 3959808043) (lf 3959808043)) (node (lf 97926681115941660810297348) (lf 9298086850338686091310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 1022420481854636088) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81605370723237347941498886) (lf 3309887) (lf 107762877497376) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 125351037140997) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124497688531386380) (lf 9371981919621785370682) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 108807751456828358694338600) (lf 990873291277369356) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 118207768879251) (lf 3408231) (lf 104465953177656) (lf 118207768879251)) (node (lf 101716973625493) (lf 138550143057966) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573325) (lf 9298194966416557129828) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735119) (lf 82472901722126) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422871587) (lf 13825515598) (lf 3422871587) (lf 3422871587)) (node (lf 4094124085) (lf 17046683738) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865689) (lf 124809334931478) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800663) (lf 990879888884105236) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1187975) (lf 3277077) (lf 7674692296060883664922) (lf 1187975)) (node (lf 24741897609229) (lf 1008905279020367879) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211393167559) (lf 8486340042399976734772) (lf 118211393167559) (lf 118211393167559)) (node (lf 811075) (lf 1022431477373730878) (lf 811075) (lf 811075))) (node (node (lf 5435957263) (lf 3293511) (lf 127554087092256) (lf 5435957263)) (node (lf 401455) (lf 126452763508826) (lf 401455) (lf 401455)) (node (lf 8707854109071898132676) (lf 9150621000632472748108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 990876589812301836) (lf 909411) (lf 909411))) (node (node (lf 10805780631) (lf 3539313) (lf 114361826410556) (lf 10805780631)) (node (lf 12819259559) (lf 12482936890) (lf 12819259559) (lf 12819259559)) (node (lf 5704933395) (lf 1022418279878557708) (lf 5704933395) (lf 5704933395)) (node (lf 13577299093589848621104) (lf 7674593210272011567118) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 99517413531813) (lf 15033171975) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021045) (lf 6641611587432091074604) (lf 139100906021045) (lf 139100906021045)) (node (lf 9150593986187843141784) (lf 16845586458) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905573990584) (lf 96766955749396) (lf 136905573990584) (lf 136905573990584))))) (node (node (node (node (lf 286731) (lf 1139548161054572732) (lf 14765162516) (lf 286731)) (node (lf 15503581351) (lf 17046757502) (lf 15503581351) (lf 15503581351)) (node (lf 4228358177) (lf 9150503889449974857772) (lf 4228358177) (lf 4228358177)) (node (lf 69825498701911) (lf 1022424878559035428) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9597722763) (lf 3260711) (lf 122056126218266) (lf 9597722763)) (node (lf 130304812884133) (lf 1135009369605242938) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 9298167918430513791028) (lf 13490512069) (lf 13490512069)) (node (lf 9003056068993060733092) (lf 1044959922616074328) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812111379) (lf 3424599) (lf 103365233573926) (lf 1812111379)) (node (lf 1482931) (lf 1144040757645852679) (lf 1482931) (lf 1482931)) (node (lf 114912858267791) (lf 139646433181780) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 96766418878476) (lf 1663147) (lf 1663147))) (node (node (lf 2214813709) (lf 3506557) (lf 8560262135479863541828) (lf 2214813709)) (node (lf 136901614280857) (lf 117661569302606) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232641372183) (lf 124809334865934) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 8191327224318187470862) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335443) (lf 1148555359906676926) (lf 103364159832086) (lf 1335443)) (node (lf 15637749927) (lf 1116987274514333740) (lf 15637749927) (lf 15637749927)) (node (lf 14161584323) (lf 7527109347266800336942) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 15235072038) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 3391797) (lf 101165807632416) (lf 112709673787531)) (node (lf 34637770711055) (lf 1135019265209892940) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107521091) (lf 8265105217603160948794) (lf 6107521091) (lf 6107521091)) (node (lf 7047274597) (lf 6493893502061884063756) (lf 7047274597) (lf 7047274597))) (node (node (lf 46732801155093) (lf 3342687) (lf 990900781484392496) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 139649520484396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465229) (lf 1035951066443415642) (lf 5436465229) (lf 5436465229)) (node (lf 16980484301) (lf 127552744914956) (lf 16980484301) (lf 16980484301))) (node (node (lf 6509830169) (lf 11677319175) (lf 8560262142076933308496) (lf 6509830169)) (node (lf 105015911211163) (lf 14362034262) (lf 105015911211163) (lf 105015911211163)) (node (lf 972895731106496662) (lf 124809334915092) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 7674539170375017906196) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 581639) (lf 3178765) (lf 7010510430214329516058) (lf 581639)) (node (lf 11745468587) (lf 1144009971790233646) (lf 11745468587) (lf 11745468587)) (node (lf 918844288368394372) (lf 1035923578652622894) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 1044959920468590648) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 113809185431691) (lf 3440961) (lf 108862389141536) (lf 113809185431691)) (node (lf 96218744414351) (lf 136347495596039) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849541) (lf 8412643151291691417676) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899593) (lf 5682272791614206427148) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1253401) (lf 3342697) (lf 118759604551736) (lf 1253401)) (node (lf 6936804533563976614036) (lf 113261777895476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 9372081021903331885156) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 7010456380421731205134) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476983971) (lf 1089620) (lf 11476983971) (lf 11476983971)) (node (lf 8389107771) (lf 138553498501216) (lf 8389107771) (lf 8389107771)) (node (lf 103972048137830297449857048) (lf 1022407285701640218) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 66528440164409) (lf 7231862348601457147924) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1187973) (lf 3277079) (lf 990896381961420826) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1116991672560844852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7896134315035445444742) (lf 8265060178308352278580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859747) (lf 15235317828) (lf 1859747) (lf 1859747))) (node (node (lf 3288604689) (lf 3440973) (lf 96768029491236) (lf 3288604689)) (node (lf 401425) (lf 139647037456474) (lf 401425) (lf 401425)) (node (lf 8707854107422429315212) (lf 8265105228598277226574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 6493974566855176880140) (lf 811051) (lf 811051))) (node (node (lf 12416393365) (lf 3473779) (lf 14765490236) (lf 12416393365)) (node (lf 104465954128038) (lf 125356808634426) (lf 104465954128038) (lf 104465954128038)) (node (lf 14430134467) (lf 1022431474018287628) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 96766553096206) (lf 974965) (lf 974965))) (node (node (lf 6641602578041397330052) (lf 15301927012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 138551150198964) (lf 7895990184446622285868) (lf 138551150198964) (lf 138551150198964)) (node (lf 12765696389844703002650) (lf 1022418281220735008) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1040507) (lf 101165002326036) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548899) (lf 69826975096895) (lf 990876590483390486) (lf 548899)) (node (lf 3288670247) (lf 810742499852582956) (lf 3288670247) (lf 3288670247)) (node (lf 4094107697) (lf 1008900880974168108) (lf 4094107697) (lf 4094107697)) (node (lf 69825364451407) (lf 1022435873675477028) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 10403045515) (lf 3391789) (lf 990882088712699936) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 112155823800325) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 9298185932829023305780) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 127558584336488) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3227993) (lf 8191183127821809025072) (lf 10134659219)) (node (lf 1532083) (lf 98967589650476) (lf 1532083) (lf 1532083)) (node (lf 122609439695047) (lf 1117019159478976596) (lf 122609439695047) (lf 122609439695047)) (node (lf 1024109) (lf 8191201122429109239820) (lf 1024109) (lf 1024109))) (node (node (lf 4093861901) (lf 3408255) (lf 127556503011396) (lf 4093861901)) (node (lf 33539064487963) (lf 126457662455886) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610110882003) (lf 1022399588717477908) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 8560289127390813863950) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106501) (lf 3326211) (lf 122055857782806) (lf 106501)) (node (lf 12416589993) (lf 837765197128482862) (lf 12416589993) (lf 12416589993)) (node (lf 8338874188302428700867) (lf 918829987535618094) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 1022425978875985968) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918813498284261508) (lf 3309881) (lf 8191201133424225517600) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 1026933973664432206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980291) (lf 8412724206189379584058) (lf 13758980291) (lf 13758980291)) (node (lf 7047274537) (lf 5682263784414951669772) (lf 7047274537) (lf 7047274537))) (node (node (lf 83572884127876) (lf 3490145) (lf 118759067680816) (lf 83572884127876)) (node (lf 103916265447603) (lf 113261375242286) (lf 103916265447603) (lf 103916265447603)) (node (lf 5436465169) (lf 1144039658134208602) (lf 5436465169) (lf 5436465169)) (node (lf 1957999) (lf 6493920524759159963662) (lf 1957999) (lf 1957999))) (node (node (lf 15033704600) (lf 12080701492) (lf 8560289163674697580624) (lf 15033704600)) (node (lf 9224218816401005428890) (lf 136353804124246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287348821) (lf 16845537300) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114357) (lf 84672327663636) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1630343) (lf 3211535) (lf 7674638252865355120666) (lf 1630343)) (node (lf 11745452195) (lf 918833288956182580) (lf 11745452195) (lf 11745452195)) (node (lf 1026932878649892996) (lf 1116988373153300526) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8302034753247350751392) (lf 1022431477239513148) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 927820697673220230) (lf 3178821) (lf 114359947362336) (lf 927820697673220230)) (node (lf 8781505959783715651750) (lf 1035945571099918422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 1008918473160212556) (lf 130306155323589) (lf 130306155323589)) (node (lf 1049465172316979368) (lf 5903651734897633214476) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5972893719) (lf 3539307) (lf 990896384243122236) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 123157382692916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 941365585509941392) (lf 1022395190134030348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040714415) (lf 6493974567954688507918) (lf 16040714415) (lf 16040714415))) (node (node (lf 55528894308389) (lf 14362001415) (lf 55528894308389) (lf 55528894308389)) (node (lf 499757) (lf 138553766936676) (lf 499757) (lf 499757)) (node (lf 136903762043081) (lf 1022420479841370138) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466033208) (lf 7010510426915794632724) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1253521) (lf 3375389) (lf 107762474844186) (lf 1253521)) (node (lf 103915728511147) (lf 918836583665713157) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489704943750) (lf 963869282075836468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 1022439174492110918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10805715087) (lf 3408207) (lf 990895283120865316) (lf 10805715087)) (node (lf 97318457409704) (lf 1144037459110920199) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232238784583) (lf 1008919572671840334) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 990879888347234316) (lf 1941731) (lf 1941731))) (node (node (lf 14564139161) (lf 3375481) (lf 114361960628286) (lf 14564139161)) (node (lf 104465551376534) (lf 139650460008506) (lf 104465551376534) (lf 104465551376534)) (node (lf 48933972369429) (lf 1044959917515800588) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007735) (lf 104463134605326) (lf 1007735) (lf 1007735))) (node (node (lf 8412526040113757855876) (lf 15436144742) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341807) (lf 9371729710346070769708) (lf 4228341807) (lf 4228341807)) (node (lf 139103322218701) (lf 1022431475360464928) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089211) (lf 8560136008302017871892) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335429) (lf 14093884496544902398014) (lf 87970996813846) (lf 1335429)) (node (lf 3825541157) (lf 94563637493765) (lf 3825541157) (lf 3825541157)) (node (lf 1441185969646010416) (lf 8412724198492798189612) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 140202833862871) (lf 15235055652) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 13624369291) (lf 3522861) (lf 6936768493214165762080) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 112159112249420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 7600977394952135344186) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777063) (lf 1044959923018727518) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 3359067) (lf 103365904662576) (lf 10403111059)) (node (lf 12550824083) (lf 11543412780) (lf 12550824083) (lf 12550824083)) (node (lf 131406606491791) (lf 1008923970718351446) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693645) (lf 107761535320076) (lf 7315693645) (lf 7315693645))) (node (node (lf 4093812749) (lf 3539327) (lf 8191327255104513048646) (lf 4093812749)) (node (lf 94905178115550791936065562) (lf 14362001492) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881943) (lf 792714904921833492) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 6789077440436839301140) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1155205) (lf 3547567) (lf 7010483408616565243930) (lf 1155205)) (node (lf 1400875) (lf 927837185984806919) (lf 1400875) (lf 1400875)) (node (lf 55531042054213) (lf 7896134300734210031662) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401054597152) (lf 1044959919931719728) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1171471) (lf 3473723) (lf 104464342564896) (lf 1171471)) (node (lf 97318524510351) (lf 117656670355540) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 8486529196882861523002) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 6936642381429482881036) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1237015) (lf 3424613) (lf 127555160834096) (lf 1237015)) (node (lf 103915996995733) (lf 123156980039726) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510223433) (lf 9371972933313251541088) (lf 6510223433) (lf 6510223433)) (node (lf 909359) (lf 990873291411587086) (lf 909359) (lf 909359))) (node (node (lf 2617548835) (lf 12483354682) (lf 122060286967896) (lf 2617548835)) (node (lf 4094124077) (lf 15301640282) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348761) (lf 1022424877619511318) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523817079) (lf 6936696429023057936404) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 335889) (lf 3326223) (lf 96767358402586) (lf 335889)) (node (lf 12550758539) (lf 98962086723589) (lf 12550758539) (lf 12550758539)) (node (lf 98530627489893313900199942) (lf 9371981913024715604014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013430876934635680) (lf 1130525564877914172) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1187857) (lf 3162439) (lf 999920074293493792) (lf 1187857)) (node (lf 8781505959233624260750) (lf 123154362794074) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 9371954907919625748556) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 7010456379322219577356) (lf 909421) (lf 909421))) (node (node (lf 3825475609) (lf 3441009) (lf 7969885255928744820796) (lf 3825475609)) (node (lf 12416606359) (lf 138550545711156) (lf 12416606359) (lf 12416606359)) (node (lf 1728595) (lf 1022405085738827788) (lf 1728595) (lf 1728595)) (node (lf 7315529777) (lf 87970459942926) (lf 7315529777) (lf 7315529777))) (node (node (lf 88255274414894044227608580) (lf 737287) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723570810925) (lf 139653412798566) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117015867454570696) (lf 124809334964250) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641107641) (lf 7674638249566820237332) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1646745) (lf 3178789) (lf 990906277566218266) (lf 1646745)) (node (lf 103915460059277) (lf 102263507550266) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286983) (lf 1135006070466052148) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132901) (lf 124809335406672) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879456909) (lf 3211601) (lf 122056797306916) (lf 11879456909)) (node (lf 97318323159184) (lf 1117018060839911524) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364644900102929465414) (lf 9371972923417646891086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958115) (lf 7010510422517748121612) (lf 1958115) (lf 1958115))) (node (node (lf 10404369013426299748362) (lf 3473785) (lf 127556100358206) (lf 10404369013426299748362)) (node (lf 8120639541) (lf 13690945612) (lf 8120639541) (lf 8120639541)) (node (lf 12544182333624451366932) (lf 1022399588314824718) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811091) (lf 107761669537806) (lf 811091) (lf 811091))) (node (node (lf 88859811084653856798556166) (lf 16644104312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1432213954964701230) (lf 9297969755648862617644) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 138553499295948) (lf 1022439171941974048) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347516) (lf 8560172037099036901396) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 548869) (lf 139104127525053) (lf 114359142055956) (lf 548869)) (node (lf 11745419427) (lf 17046683653) (lf 11745419427) (lf 11745419427)) (node (lf 139650796044462) (lf 9371783753541599313964) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690034767) (lf 1022413883442593828) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1812045835) (lf 3162407) (lf 999920073890840602) (lf 1812045835)) (node (lf 130304812916909) (lf 1035930177802911802) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 1144013269855060020) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229124) (lf 16846028880) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7674638256168252850316) (lf 3424597) (lf 96768163708966) (lf 7674638256168252850316)) (node (lf 3959840803) (lf 1117019160351539302) (lf 3959840803) (lf 3959840803)) (node (lf 114912858300559) (lf 1035945568885194836) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 990888684440387596) (lf 1859755) (lf 1859755))) (node (node (lf 102264984453258) (lf 3416479) (lf 8191291225207982391364) (lf 102264984453258)) (node (lf 16711622825) (lf 138552156323916) (lf 16711622825) (lf 16711622825)) (node (lf 52232775721031) (lf 936826794463068174) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 990906276760911886) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1204363) (lf 140204511707326) (lf 7305757412386998288406) (lf 1204363)) (node (lf 11342766245) (lf 1026915279751708677) (lf 11342766245) (lf 11342766245)) (node (lf 4765294659) (lf 7527082325669036064814) (lf 4765294659) (lf 4765294659)) (node (lf 139653010940110) (lf 936839988602601510) (lf 139653010940110) (lf 139653010940110))) (node (node (lf 5167521805) (lf 3277107) (lf 6936804522011184791584) (lf 5167521805)) (node (lf 26941189316623) (lf 1026932874152804428) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214723) (lf 9371873833230728282170) (lf 5302214723) (lf 5302214723)) (node (lf 1044962122311188646) (lf 5682236762817187397644) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 7969876242132420296752) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 126455380754476) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125265038) (lf 9371972927815693402198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 1044956069225103372) (lf 16980484325) (lf 16980484325))) (node (node (lf 270361) (lf 11543830572) (lf 122059079008326) (lf 270361)) (node (lf 103916399648923) (lf 16643981396) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976533143) (lf 936830092997951508) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 6789095454835348815892) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 122887) (lf 3260681) (lf 87971265249306) (lf 122887)) (node (lf 3154468875) (lf 1026916381478387758) (lf 3154468875) (lf 3154468875)) (node (lf 97926681115943860034904068) (lf 9371873826633658515502) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025179297) (lf 936849884207251512) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9961593105863934074886) (lf 3350935) (lf 7674737335355692335136) (lf 9961593105863934074886)) (node (lf 131404458762415) (lf 125353251864660) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124496039062568972) (lf 9372062984415078187066) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835916005) (lf 8191020978444014092300) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429659287) (lf 3424615) (lf 107764488110136) (lf 14429659287)) (node (lf 134702591025301) (lf 139649654702126) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912858316945) (lf 9371981942711529554020) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735087) (lf 5903651735997144842254) (lf 8523735087) (lf 8523735087))) (node (node (lf 11208532131) (lf 13825064967) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 125359358771296) (lf 68723570860085) (lf 68723570860085)) (node (lf 103971162662587912732344344) (lf 1022439171270885398) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798679) (lf 8191075026037589147668) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1253511) (lf 3162391) (lf 990895282449776666) (lf 1253511)) (node (lf 26941055082509) (lf 1026919680013271092) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211393151171) (lf 9297996781644673400884) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 15235268670) (lf 1876195) (lf 1876195))) (node (node (lf 2214731789) (lf 3342663) (lf 91270471270436) (lf 2214731789)) (node (lf 3288702993) (lf 136348368306266) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 9371981929517390020684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 8191048000041778364428) (lf 909387) (lf 909387))) (node (node (lf 12416393367) (lf 3359091) (lf 990910677894496316) (lf 12416393367)) (node (lf 12819259543) (lf 117660227125306) (lf 12819259543) (lf 12819259543)) (node (lf 6107619411) (lf 1022420478901846028) (lf 6107619411) (lf 6107619411)) (node (lf 1657385143260282928) (lf 91268994875406) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 125905692598437) (lf 15033491552) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021037) (lf 7527055302971760164908) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117015867454455960) (lf 1022407286104293408) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121530463204868280) (lf 6936804515414115024916) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 548875) (lf 1139548160517701820) (lf 122055723565076) (lf 548875)) (node (lf 8486285992611741450374) (lf 783720902088310828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228325425) (lf 927836086876094508) (lf 4228325425) (lf 4228325425)) (node (lf 69825498701903) (lf 1022425978070679588) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 10403029131) (lf 3309863) (lf 127553684439066) (lf 10403029131)) (node (lf 130303739076749) (lf 1135009369000722439) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 9371954894725486215220) (lf 14027399367) (lf 14027399367)) (node (lf 9003074083391570215076) (lf 15235481688) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3422724115) (lf 3473751) (lf 104464745218086) (lf 3422724115)) (node (lf 12550840499) (lf 1144040758250029158) (lf 12550840499) (lf 12550840499)) (node (lf 131406606508239) (lf 1035953265466703956) (lf 131406606508239) (lf 131406606508239)) (node (lf 9224444023323630321834) (lf 990893082486964236) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 4093911067) (lf 3539325) (lf 118760409858116) (lf 4093911067)) (node (lf 1116994424494424216) (lf 13825163342) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103367511432038939215151174) (lf 1022439170734014478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056403) (lf 118756785979406) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597587) (lf 3162371) (lf 107762206408726) (lf 1597587)) (node (lf 11879653541) (lf 1135001673023848492) (lf 11879653541) (lf 11879653541)) (node (lf 13624729795) (lf 837765193840148526) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 1022418282294476848) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552835723) (lf 3424565) (lf 7674692299359418548256) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 1144026464464650316) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107521035) (lf 8412679170193105797178) (lf 6107521035) (lf 6107521035)) (node (lf 66527500755045) (lf 7010402336126691033100) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5704687637) (lf 3375457) (lf 8191246178216592326704) (lf 5704687637)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 1135030259721961562) (lf 5436465225) (lf 5436465225)) (node (lf 16980484269) (lf 5903624714399380570126) (lf 16980484269) (lf 16980484269))) (node (node (lf 6509830161) (lf 11678048302) (lf 118761215164496) (lf 6509830161)) (node (lf 9224227824150620029098) (lf 123159664394326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 999917878962077846) (lf 1022439171136667668) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7852433461) (lf 990876590349172756) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1171591) (lf 3195149) (lf 91269800181786) (lf 1171591)) (node (lf 11611234467) (lf 837768490630152197) (lf 11611234467) (lf 11611234467)) (node (lf 8412634141899923931268) (lf 9371909855430677545006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 15235219512) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 113811198713999) (lf 3473729) (lf 7969930276531855818784) (lf 113811198713999)) (node (lf 105015105872015) (lf 138547391594580) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 9150512914241415659596) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 5903633720499123699724) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1677910037) (lf 3359083) (lf 14765457464) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 12080283700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 9298276032309361573990) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911023) (lf 990876589946519566) (lf 16040911023) (lf 16040911023))) (node (node (lf 8338730055520019054755) (lf 1106004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094074925) (lf 139653010145376) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 1022408385213284378) (lf 123709622509769) (lf 123709622509769)) (node (lf 66527500640313) (lf 990882087907393556) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1253509) (lf 3293463) (lf 8191210137324945391642) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1116991671687872519) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486430125394151096454) (lf 8412634130898297126964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1022431477910601798) (lf 1876069) (lf 1876069))) (node (node (lf 5436088337) (lf 3457357) (lf 990893084097576996) (lf 5436088337)) (node (lf 97318524526761) (lf 1026943869269082208) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898083468) (lf 8412679181188222074958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 6936696424625011425292) (lf 614443) (lf 614443))) (node (node (lf 14563877013) (lf 3506547) (lf 122058407919676) (lf 14563877013)) (node (lf 104465954128022) (lf 126456320278586) (lf 104465954128022) (lf 104465954128022)) (node (lf 14430134419) (lf 1022435872064864268) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 7305739393590442262542) (lf 958563) (lf 958563))) (node (node (lf 8412490009117514285188) (lf 15435874309) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138551150198956) (lf 783720899202629676) (lf 138551150198956) (lf 138551150198956)) (node (lf 12765696389844702937114) (lf 1022420480244023328) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007707) (lf 7674692292762348781588) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826438225983) (lf 84672461881366) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 837764092583575557) (lf 3825541159) (lf 3825541159)) (node (lf 4094107681) (lf 1026915279752085548) (lf 4094107681) (lf 4094107681)) (node (lf 69825364418639) (lf 124809335046180) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 11476787339) (lf 3440941) (lf 90170691190816) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 112159112200268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 9371972909123995729972) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 1802339) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3277145) (lf 8560118009296671146032) (lf 10403094675)) (node (lf 1466531) (lf 102266124582956) (lf 1466531) (lf 1466531)) (node (lf 122609439694991) (lf 1144040757645852756) (lf 122609439694991) (lf 122609439694991)) (node (lf 893005) (lf 103363488743436) (lf 893005) (lf 893005))) (node (node (lf 2214764557) (lf 3441023) (lf 990906280519008326) (lf 2214764557)) (node (lf 94905178124558541550665770) (lf 136353267253326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748167) (lf 1022401787740766228) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 122055320911886) (lf 1728691) (lf 1728691)))) (node (node (node (lf 172037) (lf 3416479) (lf 127553416003606) (lf 172037)) (node (lf 15637815465) (lf 918829990421299246) (lf 15637815465) (lf 15637815465)) (node (lf 1613893) (lf 8265060175009817395246) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 1022431476434206768) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046280383705464964) (lf 3359035) (lf 103364830920736) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 1117005966212005966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 8486511182484352008250) (lf 13758980235) (lf 13758980235)) (node (lf 8121032805) (lf 5903624713299868942348) (lf 8121032805) (lf 8121032805))) (node (node (lf 810731505810817156) (lf 3514795) (lf 1044956071641022512) (lf 810731505810817156)) (node (lf 101716973740197) (lf 11677630510) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 1117019159478976602) (lf 5436448841) (lf 5436448841)) (node (lf 909415) (lf 7010429358823966933006) (lf 909415) (lf 909415))) (node (node (lf 15033704592) (lf 12482723845) (lf 122059750096976) (lf 15033704592)) (node (lf 9224227823600260169882) (lf 138552827412566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 48934106603593) (lf 1022405086409916438) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549861) (lf 6051252713483388846100) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 139271) (lf 3244303) (lf 7969786158045244817434) (lf 139271)) (node (lf 12550791339) (lf 98961684070405) (lf 12550791339) (lf 12550791339)) (node (lf 1630279) (lf 8412724199592309817390) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 1022435875286089788) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7600842263877932630150) (lf 3195205) (lf 990910676015448096) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 1117010363385823237) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 6493947545257412608012) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214797333) (lf 3285391) (lf 104466221613116) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 125356405981236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229322190992) (lf 1022398488668962828) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1144045712428351662) (lf 7305631307199385174030) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 55528894341157) (lf 14362402902) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107757) (lf 139653278580836) (lf 8389107757) (lf 8389107757)) (node (lf 136903762043033) (lf 1022425977399590938) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496542763149099064) (lf 91269397528596) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1384593) (lf 3440925) (lf 990900780007997466) (lf 1384593)) (node (lf 97318390292621) (lf 918836587491065914) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 98962086985780) (lf 1646665) (lf 1646665)) (node (lf 107598382910851810972958756) (lf 1044959921408114758) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 11879456911) (lf 3440975) (lf 103365099356196) (lf 11879456911)) (node (lf 797232803100295312) (lf 1144037459715145824) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523106831) (lf 1144027563506221134) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 8191075021639542636556) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 3408249) (lf 118760007204926) (lf 1269787)) (node (lf 1515577) (lf 113263388508236) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 15234859020) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 7305793436785970806798) (lf 974947) (lf 974947))) (node (node (lf 1368103) (lf 16643981317) (lf 1368103) (lf 1368103)) (node (lf 8523341883) (lf 6862999537914772619308) (lf 8523341883) (lf 8523341883)) (node (lf 138553499295948) (lf 1022435873407041568) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056379) (lf 103364025614356) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1597573) (lf 14093884496544365527102) (lf 7231916392896497319958) (lf 1597573)) (node (lf 7046766629) (lf 94566926155820) (lf 7046766629) (lf 7046766629)) (node (lf 1441185969646010400) (lf 9298167914032467279916) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 140202833862863) (lf 1022418281623388198) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 7674638256163890004000) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1008918473160097797) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 8265060181606887161914) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 15235530846) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3391835) (lf 7674701315354766327856) (lf 12013723795)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 1026938369496268886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 108861046964236) (lf 7315693613) (lf 7315693613))) (node (node (lf 1279055281669750804) (lf 1105925) (lf 118760544075846) (lf 1279055281669750804)) (node (lf 94905178124557991190806554) (lf 737364) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441649815) (lf 1022413882368851988) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 7969669061156398088212) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1220741) (lf 3383707) (lf 7674566195271317061658) (lf 1220741)) (node (lf 3154485291) (lf 927837189810274350) (lf 3154485291) (lf 3154485291)) (node (lf 55531042086981) (lf 927837186790375470) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212121) (lf 11811971120) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 43433863553039) (lf 3506491) (lf 7305793446681575456800) (lf 43433863553039)) (node (lf 105015240155303) (lf 6040485893) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388921869) (lf 9150611983537613340730) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738601) (lf 7010429357724455305228) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1252013892092182534) (lf 3457381) (lf 990895284463042616) (lf 1252013892092182534)) (node (lf 103916265447589) (lf 125356003328046) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223377) (lf 9371981940512506298464) (lf 6510223377) (lf 6510223377)) (node (lf 8523735143) (lf 8191020979543525720078) (lf 8523735143) (lf 8523735143))) (node (node (lf 2885984291) (lf 13691297868) (lf 14899970142) (lf 2885984291)) (node (lf 499771) (lf 15435874394) (lf 499771) (lf 499771)) (node (lf 66526963769429) (lf 1022425977131155478) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 7010483405318030360596) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 598033) (lf 3178773) (lf 990893083426488346) (lf 598033)) (node (lf 6862972516324592599178) (lf 98964972716084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217785703672605851654) (lf 7527109350565335220276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 15235252284) (lf 1859683) (lf 1859683))) (node (node (lf 1140973581) (lf 3211591) (lf 1044956070567280672) (lf 1140973581)) (node (lf 1450033) (lf 125351037190149) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 8486529206778466173004) (lf 130306960629957) (lf 130306960629957)) (node (lf 893027) (lf 7231817308207136849932) (lf 893027) (lf 893027))) (node (node (lf 5972959257) (lf 3457393) (lf 8191246184813662093372) (lf 5972959257)) (node (lf 12819308711) (lf 139650057355316) (lf 12819308711) (lf 12819308711)) (node (lf 5839167571) (lf 1022407284762116108) (lf 5839167571) (lf 5839167571)) (node (lf 7047094321) (lf 7305649321597894688782) (lf 7047094321) (lf 7047094321))) (node (node (lf 99517413499043) (lf 1106010) (lf 99517413499043) (lf 99517413499043)) (node (lf 8389107765) (lf 138555109113976) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 1022439171539320858) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136904835801273) (lf 990888684977258516) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646761) (lf 3195173) (lf 8560226083593100328986) (lf 1646761)) (node (lf 103915728511141) (lf 102260621656069) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 1144013269855010868) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644037) (lf 138003474939984) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14026940557) (lf 3244369) (lf 127554355527716) (lf 14026940557)) (node (lf 1466419) (lf 1117018059967332359) (lf 1466419) (lf 1466419)) (node (lf 100949364581849158054887438) (lf 9150621001731984375886) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056431) (lf 91268860657676) (lf 2056431) (lf 2056431))) (node (node (lf 102264984453258) (lf 3187075) (lf 7674737355146901635140) (lf 102264984453258)) (node (lf 8120639529) (lf 123158993305676) (lf 8120639529) (lf 8120639529)) (node (lf 12544308436063486623764) (lf 1022401787338113038) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811059) (lf 7969885230639977381902) (lf 811059) (lf 811059))) (node (node (lf 10847144904496058220550) (lf 16912449541) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819325103) (lf 9371756731943835041836) (lf 12819325103) (lf 12819325103)) (node (lf 16913244364) (lf 1044959918857977888) (lf 16913244364) (lf 16913244364)) (node (lf 1711436586065756220) (lf 107762072190996) (lf 1711436586065756220) (lf 1711436586065756220)))))) (node (node (node (node (node (lf 155655) (lf 1139548161054703836) (lf 118757188632596) (lf 155655)) (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228358201) (lf 918828888023990316) (lf 4228358201) (lf 4228358201)) (node (lf 69825498701915) (lf 1022418281489170468) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1812062219) (lf 3211559) (lf 1044956070164627482) (lf 1812062219)) (node (lf 130304007577741) (lf 1116994971095728186) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 8412724202890844700724) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229092) (lf 124809335472216) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1204243) (lf 3473749) (lf 8560118003799113007142) (lf 1204243)) (node (lf 3959840787) (lf 1135033558861054054) (lf 3959840787) (lf 3959840787)) (node (lf 122609573945543) (lf 1117010363385823316) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 8191147079233580695564) (lf 2056395) (lf 2056395))) (node (node (lf 102264984453258) (lf 3441021) (lf 8560226106682844512324) (lf 102264984453258)) (node (lf 16711622809) (lf 139651667968076) (lf 16711622809) (lf 16711622809)) (node (lf 52232775720983) (lf 1022431474152505358) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 8560226076996030562318) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335435) (lf 140204511576254) (lf 7969840199041750106134) (lf 1335435)) (node (lf 11879653543) (lf 1026915281966759980) (lf 11879653543) (lf 11879653543)) (node (lf 13356277955) (lf 810743596478529582) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621446862) (lf 124809335062566) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 5167751181) (lf 3309875) (lf 7674674284960909033504) (lf 5167751181)) (node (lf 34637904994319) (lf 1035940073407561804) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107553867) (lf 1026922976333430842) (lf 6107553867) (lf 6107553867)) (node (lf 1071983720075411622) (lf 5903597691702104670220) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1220629) (lf 3162463) (lf 990899681972748336) (lf 1220629)) (node (lf 31339638464533) (lf 136350985551916) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092016033906830) (lf 9371981935014948159574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 14765096972) (lf 15906676941) (lf 15906676941))) (node (node (lf 270353) (lf 11677319173) (lf 127556637229126) (lf 270353)) (node (lf 103916399583387) (lf 16912449620) (lf 103916399583387) (lf 103916399583387)) (node (lf 999917878962176198) (lf 1022431474555158548) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8389566517) (lf 6936669407425293664276) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 188423) (lf 3293449) (lf 990882088310046746) (lf 188423)) (node (lf 3959775267) (lf 1116988374025961518) (lf 3959775267) (lf 3959775267)) (node (lf 125907840311491) (lf 963865983540953134) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 1022435875017654328) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9961593105863866925062) (lf 3375425) (lf 7969885240535582031904) (lf 9961593105863866925062)) (node (lf 131403519221903) (lf 126452763508820) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301387) (lf 9372080998813587701818) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835915977) (lf 8559955859918876213260) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14429642899) (lf 3457383) (lf 8191291218610912624696) (lf 14429642899)) (node (lf 103915996881045) (lf 102266661453876) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085573321) (lf 9298276031209849946212) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 6125012664882062114830) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476967587) (lf 13825531982) (lf 11476967587) (lf 11476967587)) (node (lf 4094124077) (lf 126458870415456) (lf 4094124077) (lf 4094124077)) (node (lf 103972048106303450790821912) (lf 15234940950) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2039929) (lf 87970862596116) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1384583) (lf 3211543) (lf 8191201130125690634266) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 1026919677798285319) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023044291) (lf 7600977391653600460852) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 16845881406) (lf 1892579) (lf 1892579))) (node (node (lf 3288473613) (lf 3195211) (lf 990888686051000356) (lf 3288473613)) (node (lf 401453) (lf 138547391594586) (lf 401453) (lf 401453)) (node (lf 8707800064226900869260) (lf 963883575726997582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 8559982881516640485388) (lf 909355) (lf 909355))) (node (node (lf 14563877015) (lf 3391859) (lf 8191327249606954909756) (lf 14563877015)) (node (lf 12013854871) (lf 12482986042) (lf 12013854871) (lf 12013854871)) (node (lf 6107586627) (lf 1022421578413490188) (lf 6107586627) (lf 6107586627)) (node (lf 1657385142991847472) (lf 7674638246268285353998) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971885) (lf 7600842279266732589100) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909840411) (lf 1022408385615937568) (lf 52232909840411) (lf 52232909840411)) (node (lf 136904768684216) (lf 990893083023835156) (lf 136904768684216) (lf 136904768684216))))) (node (node (node (node (lf 286739) (lf 9335178535360133824700) (lf 127553281785876) (lf 286739)) (node (lf 1384489) (lf 783720902222528556) (lf 1384489) (lf 1384489)) (node (lf 4228325409) (lf 1116987273641623596) (lf 4228325409) (lf 4228325409)) (node (lf 52232909938767) (lf 936838889090973732) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11476770955) (lf 3326247) (lf 6493992592248802672672) (lf 11476770955)) (node (lf 130304812884109) (lf 1144016568860000314) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270279) (lf 8486529193584326639668) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 124809469722718) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 3178841) (lf 8191237165519779430438) (lf 1812127763)) (node (lf 12148170915) (lf 1135043454465704056) (lf 12148170915) (lf 12148170915)) (node (lf 122609573945487) (lf 1117018059967332436) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 101164465455116) (lf 1941613) (lf 1941613))) (node (node (lf 1812111373) (lf 3359103) (lf 14765555780) (lf 1812111373)) (node (lf 1531963) (lf 123159127523406) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 15234875406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 999920073085534222) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597603) (lf 3195139) (lf 114359276273686) (lf 1597603)) (node (lf 12416524453) (lf 1144008872278605868) (lf 12416524453) (lf 12416524453)) (node (lf 14161600707) (lf 8264979110216524578862) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 1022420481317765168) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552868493) (lf 3473717) (lf 7969840204539308245024) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 113258623828046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 99739700883462732043010058) (lf 1008908577555562554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032807) (lf 7674485122781442850828) (lf 8121032807) (lf 8121032807))) (node (node (lf 83418980840614172431630340) (lf 3408225) (lf 108863462883376) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 102266258800686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223439) (lf 1144037459110920282) (lf 6510223439) (lf 6510223439)) (node (lf 15906480301) (lf 6051198666989325418510) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805772432) (lf 12080021509) (lf 999920077514719312) (lf 10805772432)) (node (lf 9224227824150620029082) (lf 125358687682646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 999917328870719638) (lf 1044959918052671508) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980582645) (lf 8191048004439824875540) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1237127) (lf 3244301) (lf 6936768489915630878746) (lf 1237127)) (node (lf 12550774955) (lf 837768495663366196) (lf 12550774955) (lf 12550774955)) (node (lf 1026930679425286276) (lf 1008901980485795886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709622460577) (lf 16845832248) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 113811198697611) (lf 3522881) (lf 990906277968871456) (lf 113811198697611)) (node (lf 131403384938639) (lf 139646903238740) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793849485) (lf 8265105227498765598796) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117020816129425608) (lf 6493929530858903093260) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214797335) (lf 3391851) (lf 122058139484216) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 117659824472116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229322191048) (lf 9372063008604333998182) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718415) (lf 8559982882616152113166) (lf 17114718415) (lf 17114718415))) (node (node (lf 1351717) (lf 14362001413) (lf 1351717) (lf 1351717)) (node (lf 499765) (lf 126459138850916) (lf 499765) (lf 499765)) (node (lf 136904298930391) (lf 1022413882771505178) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164312) (lf 90169885884436) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1384581) (lf 3326231) (lf 104463939911706) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 1135006071070359604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 8265069185507607035956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 1022435875957178438) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436219409) (lf 3490125) (lf 8560118002699601379364) (lf 5436219409)) (node (lf 97318524526737) (lf 1135030259721961477) (lf 97318524526737) (lf 97318524526737)) (node (lf 1695823) (lf 8486466157483194499150) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 7010483400919983849484) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416458905) (lf 3539315) (lf 127555966140476) (lf 12416458905)) (node (lf 101167016493206) (lf 136351925076026) (lf 101167016493206) (lf 101167016493206)) (node (lf 117661905731730) (lf 124809334849548) (lf 117661905731730) (lf 117661905731730)) (node (lf 958547) (lf 101164599672846) (lf 958547) (lf 958547))) (node (node (lf 8412526037914533249156) (lf 15436128358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 138551150149804) (lf 9150368781461153497132) (lf 138551150149804) (lf 138551150149804)) (node (lf 12765696388194831515674) (lf 1022424878290599968) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 990895282047123476) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529118) (lf 6789122477532624715798) (lf 1138821)) (node (lf 7046766631) (lf 837764097616855084) (lf 7046766631) (lf 7046766631)) (node (lf 4094042145) (lf 1116987273641672748) (lf 4094042145) (lf 4094042145)) (node (lf 12913288357932668993614) (lf 1022439172210409508) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 13624270987) (lf 3457325) (lf 91270202834976) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 963882479369502796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 9150620987438333214772) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563297027211302) (lf 1859804) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3293529) (lf 101166881374256) (lf 12013707411)) (node (lf 1466515) (lf 112161729380396) (lf 1466515) (lf 1466515)) (node (lf 131406606491847) (lf 1135043453861691476) (lf 131406606491847) (lf 131406606491847)) (node (lf 892973) (lf 990896381021896716) (lf 892973) (lf 892973))) (node (node (lf 4093911061) (lf 3473791) (lf 8560226107782356140102) (lf 4093911061)) (node (lf 94905178124558541550665754) (lf 138552290541646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 1022405086275698708) (lf 119311441748119) (lf 119311441748119)) (node (lf 1126034062429536434) (lf 127552879132686) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 303109) (lf 3449251) (lf 6493974574551758274586) (lf 303109)) (node (lf 15637881001) (lf 927837185984806917) (lf 15637881001) (lf 15637881001)) (node (lf 55531042021443) (lf 9371864819434403758126) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315872) (lf 1022435874480783408) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 918828891447050372) (lf 3391803) (lf 990896382364074016) (lf 918828891447050372)) (node (lf 97318524510375) (lf 1144027563506122759) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893198019) (lf 9298167921729048674362) (lf 13893198019) (lf 13893198019)) (node (lf 7047258185) (lf 6493920523659648335884) (lf 7047258185) (lf 7047258185))) (node (node (lf 98966046916740) (lf 3375461) (lf 14765391920) (lf 98966046916740)) (node (lf 101716973740181) (lf 117659421818926) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 1144050653250650202) (lf 6510223437) (lf 6510223437)) (node (lf 1040495) (lf 7231790287708884205582) (lf 1040495) (lf 1040495))) (node (node (lf 123156108083344) (lf 12483338298) (lf 127557308317776) (lf 123156108083344)) (node (lf 1548349) (lf 139652339056726) (lf 1548349) (lf 1548349)) (node (lf 66526426882133) (lf 1022413882503069718) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549813) (lf 6493974571253223391252) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 598021) (lf 3260687) (lf 990888685379911706) (lf 598021)) (node (lf 11745452171) (lf 98964972666932) (lf 11745452171) (lf 11745452171)) (node (lf 56630151012419) (lf 9298167915131978907694) (lf 56630151012419) (lf 56630151012419)) (node (lf 1013431976714698912) (lf 120958896332860) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 927837190414786694) (lf 3227973) (lf 8191327234213792120864) (lf 927837190414786694)) (node (lf 8781505959783715651726) (lf 1117010364258517078) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 8486511192379956658252) (lf 130306960662733) (lf 130306960662733)) (node (lf 1117020816129196200) (lf 6789095450437302304780) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3825410069) (lf 3375473) (lf 990899682778054716) (lf 3825410069)) (node (lf 12819308723) (lf 126455917625396) (lf 12819308723) (lf 12819308723)) (node (lf 1008921229322158224) (lf 1022399588180606988) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449944145) (lf 7674566188674247294990) (lf 7449944145) (lf 7449944145))) (node (node (lf 88253503491431971867082756) (lf 737285) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1024061) (lf 136354877866086) (lf 1024061) (lf 1024061)) (node (lf 136904298930377) (lf 1022431474957811738) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 6936768486617095995412) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1646737) (lf 3490077) (lf 8560181047596826542106) (lf 1646737)) (node (lf 103915460059301) (lf 927843786745823290) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528773) (lf 1026919677798547508) (lf 4899528773) (lf 4899528773)) (node (lf 107598678058756990325784612) (lf 15235334214) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14026940559) (lf 3457359) (lf 107763145932836) (lf 14026940559)) (node (lf 97318457409680) (lf 1035953267547095140) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232238784527) (lf 8412724217184495861838) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941707) (lf 87970325725196) (lf 1941707) (lf 1941707))) (node (node (lf 6107389979) (lf 3424633) (lf 14765506622) (lf 6107389979)) (node (lf 3825639465) (lf 13690896460) (lf 3825639465) (lf 3825639465)) (node (lf 48933972254741) (lf 16845471756) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 7674728318260832927758) (lf 974931) (lf 974931))) (node (node (lf 56628003282983) (lf 16644087928) (lf 56628003282983) (lf 56628003282983)) (node (lf 8523341871) (lf 810742496966901804) (lf 8523341871) (lf 8523341871)) (node (lf 15034196172) (lf 124809335013408) (lf 15034196172) (lf 15034196172)) (node (lf 2072701) (lf 990896381558767636) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 7674638250666331865110) (lf 1138823)) (node (lf 3825606697) (lf 963864887183458348) (lf 3825606697) (lf 3825606697)) (node (lf 1441185969645944864) (lf 9371954890327439704108) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 140202699579599) (lf 1022420480646676518) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1155085) (lf 3408175) (lf 990888685782564896) (lf 1155085)) (node (lf 26941189349415) (lf 1008918475643289676) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 8412634134196832010298) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 16846143582) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161207443) (lf 3440987) (lf 8191210149419573297200) (lf 14161207443)) (node (lf 31339638579237) (lf 11543461932) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 1144031961552732246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501005) (lf 114358605185036) (lf 8389501005) (lf 8389501005))) (node (node (lf 1279055281669750796) (lf 11543085061) (lf 999920076843630662) (lf 1279055281669750796)) (node (lf 105016045559987) (lf 15033172052) (lf 105016045559987) (lf 105016045559987)) (node (lf 122609976631495) (lf 1022418280415428628) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 82473304375316) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1351813) (lf 3178761) (lf 7969714100451206758426) (lf 1351813)) (node (lf 3959791659) (lf 95663149137925) (lf 3959791659) (lf 3959791659)) (node (lf 97926090784102505085681668) (lf 8486430111093989425198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 15235153968) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 9961448974183116652550) (lf 3522875) (lf 990899680899006496) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 8926216276) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 9371972912422530613306) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032777) (lf 7231790286609372577804) (lf 8121032777) (lf 8121032777))) (node (node (lf 10256777027746147745798) (lf 3506533) (lf 103366441533496) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 126455514972206) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553310987325458780586000) (lf 9372081019704308629600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 81373390077966) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422855203) (lf 13691314252) (lf 15571058792) (lf 3422855203)) (node (lf 8389107771) (lf 16643981402) (lf 8389107771) (lf 8389107771)) (node (lf 53332287332377) (lf 1022431474689376278) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147479) (lf 7674566191972782178324) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 598057) (lf 3195157) (lf 8191183115727181119514) (lf 598057)) (node (lf 1417261) (lf 1008905279020367877) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 837768492375031860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827491) (lf 16845865020) (lf 827491) (lf 827491))) (node (node (lf 2214731791) (lf 3227975) (lf 14765260832) (lf 2214731791)) (node (lf 3288719405) (lf 125353251864666) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 9150611993433217990732) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 7305604284502109274124) (lf 893003) (lf 893003))) (node (node (lf 5973155865) (lf 3482023) (lf 108864268189756) (lf 5973155865)) (node (lf 12819308695) (lf 112162668904506) (lf 12819308695) (lf 12819308695)) (node (lf 6107603027) (lf 1022408384273760268) (lf 6107603027) (lf 6107603027)) (node (lf 1657385143260479568) (lf 90169483231246) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (node (lf 8389107757) (lf 139654620758136) (lf 8389107757) (lf 8389107757)) (node (lf 1117015867454570648) (lf 1044959918455324698) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905574121688) (lf 8191147083631627206676) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 7379454317793767374980) (lf 3227941) (lf 114359544709146) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 102263507599418) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 9150548929844295155764) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644005) (lf 1022439175163199568) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879587985) (lf 3260753) (lf 6789194543922755797030) (lf 11879587985)) (node (lf 3959857203) (lf 1135032459349426276) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465358) (lf 9371981930616901648462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 6936768482219049484300) (lf 1958091) (lf 1958091))) (node (node (lf 10403070090) (lf 3219847) (lf 8191246189211708604484) (lf 10403070090)) (node (lf 8120639513) (lf 125358016593996) (lf 8120639513) (lf 8120639513)) (node (lf 12544308434414017740820) (lf 1022405085873045518) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 679987) (lf 990900779202691086) (lf 679987) (lf 679987))) (node (node (lf 10847144907794660253702) (lf 16912523388) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17114325179) (lf 7527109346167288709164) (lf 17114325179) (lf 17114325179)) (node (lf 138553499295948) (lf 15235022880) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065690684) (lf 8191246162823429537812) (lf 1711436586065690684) (lf 1711436586065690684)))))))
set_option maxRecDepth 524288 in
private def p40102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25fc426532d82e24cae07f807ea6530fc41b5532787920f14509532589321f7a630c3d1077e3182570cae115be01fa991c06103b24c8643e8840908b172c030884512294c7e19f83eaa6374c6c421531d92264c6e4b888fca6331fd41f6487f92e221fa98bcb01160601fa98ac0f700fd4c4e8e5841aa62305cc03f49238fea06020c1c7c30c2215942f58923126a22f44cc83990dce207a0c0c183004a0602987d1d10f4a1b7c3fc530d873222fc2f8530b86e60dac08d816502914c2608081b700f6155a983c72107aa1ffa982c31b06324a62956c7f30ea24ab245fc8bf11a22492981c7f30e922092980c63923f747ec48d51f987ea47e41cb481d8fda181c40e490b92f2242a97fc10300fd483e3f78177241d4bf646888be928f257c4a3481d87ea20724c7c98f116a20663f588190ef20e5297dc92f0c6d4be68fe8980a5ef1d8416e82d2a5eb040c2ac92f380fa0bea978c1b31bfd4bbe38b926ea5db261449752eb8f821cf440b52e984160b52973c0f501a54a2622c86928bbf177c94452e58d561d82971c6d125c308cc1c652df8b4a0dca96ec3d525b70b7c20f52d9892e01fa96bc84500c122ce49488b290531fd42008828a5ab1a7436a483d907a2242963c737258d4b4e92b8816a5a3062c13552cf8e6e205a4a8c9510ddd20d641a8982a59b14ac3b252578fda263c4c9883d106a260448e92570dbe1ffa965c2550e194b2694c870ca58f1fb42ef92891236205c41e876b13021fe2962c99112354a263f685ed0bd61b9494452c38fd62072960c07700f606c295fc4690369477e3a1881c926706cc87045df8fd2263c4c9883d106a260448e85de907320e4499489d8fea477a2efc5ed0bd61b7c3b787f88bb7176c03d85de85ef493444e42f385ee01d417952bd8c024aee3fa83ff10554ae625c84b700614ade3f587f9256b498c959c7eb0f821cf440c46978cc21a5a958c6670e9611a435352af896249d2956c40110494aae2018824a55308ac1128686a54f199c335820c929b20f44a686eea54b23bc49a8898a54720e449152a18e3e4a7e30987eb253a1fe44c0883d1236263c8f8529d8c26129c3a187eb0ed61dbc40b85550bd14a6e4c2891ca53312d42598030a52f205c2aac55512394a56016817e8863026c218812300614a4e1f2872d05254a4615e82f8a51f0b9c3b0528d8d561a52945d26113294a263bb8816a50f19a43358030a50b1f0c30a8816a5072624476c95f11d94a062f9872b101949fe38b852b0942029c261527d8ec249ee4c1898512b149e68e48956a4ef1c5c92e8761113a26444ab52758e5e48e2939c73724e31fac40c526f85ce1d92936c6650f6a1c94343526ba17649a67fc81951e31499e12a82d6a4cb19943949238a4c749344c7526192f2251292fc243055d497611e82e1055d253e4a786ee921b251c4af890ca4b703ec17c5259903e492c15752578fda17a43b787fca4ab1bec3789254902f1fac40b52558f6a1a1a929c5e90986246c4c888e8a4a3090c17182aea49f246c926c991130122864af88a0a49722844af8996908b25544225249862e1e5c08f836ca48f109c23642c180a21a6c160820c86ab00fc11281c503dd0d2e1a5878906a9491607f81b8816300ec14180b0822f046408b8796a4870c341d6524186160db2866c03d0f6604e2863c5930f2d431686290c708f24332862c47b090a431291fc03d02d601fa91ec1c503d948ee029842d096211aa864c227044a0a4a860c7270da542f685e90c908ee430285ec47d090642f212ec1cb04b9470e8e1923b08e211bc283842709c548ee245848d09c5470e28991c2a4731fd4127870ca46f1d2c91ac4b10e1948ae125922aa4670144114807e8263045409840018016000410d81d6a46304540b58130a45f167c3cb522d82de06ba915c74d05a948a6029849100fd489e871875d21a5489614182faa447199c910c7f30f2d487e1449216a43b485c059872f0525486e1d1817ca43303e40d75217807602c243ec97f10f948560b781b691b725f446d52138a9601fa400c83d13022002908c7e9116a22f441e88391302248c2f585ed0ede1b7c400520f87361dfc2f7520d83aa0f6441b520b8fe21c943da8808a413126c03f5207a40e20044c0883d116a25941ca86eb0f01481e36e86e10f020e54902c96912f222e2901c113026d20de21e87a9014e197c33c893b106e23ae44a88eb04da1bb4262520180e617728ffc7530a4d47f64c888b4a3d747ac31a51fb932224b22aac8351325153e2a780770aa947e63bc8818a38f0b7c8e3426d8e4609b28fbc30d06a547d63328684a3e721a44b88854a3e31fac3a184a7102e1ddc2f448cf9336107c41dc83b119d47be24a87dea3db0c4c3cb51eba39224b28f4c7ff0dc20e528f3c7a70e420f6c3fd51e58fea0c4c1d651dd872e1dc48ee51e3932622de4c288b684db029c13651e185fe0e528efc31304aa0eb28eec3990dc21fea8edc4970dad47663f5891b123a20f441a898113261fe436d8816a3af1bbc4c9894f930a253a8eac5b90f7e474e3d0837b0fa547463f6855f0bd1473e213848b0f62113a8e6c2df0e8a0fdc20d88192397231c8e4c991131d471e0d483d3083d47161e980a7033d06d6333874d04161a9a0d9c1b300e606d28e1c42d08e51b46039807905f51b3e367807d0da1) (q (ReplayFast.packedGroup 6 0x1fbc1cc46718cbe19c2349c6610d25076601b81d883af00dc0eb44418072110221fc039087d110e01c8442815300cc054413f808e04fa0a0c047028104f6023813c825f00d409740bf808a02fa061c0450185030602280c0818f011406340c5808a03120fdc04903f507f602481fc83f301240fc4445807211120edc03703b507fe02481fe88bb012c22e445f8096117a22dc04b08b51186025846090371fac40d46958cc21a52449c985112524d64c289389147264445148ff9322250246cc95511b1222e4aa888a90af255442b48e192aa23fa46fc95511c1211e4b8884691af25c446b488992e22222434c97110d121864b8886091a325c446f48b191a222c244dc8d1113521e64688878921324d448448ef926a23ba43bc93510ed252e4af89509277257c4ae492b92f225da456c979115924164bc8904925325e449d48c5918a24aa493c8c51295246646289189203231448048e5918a2392424c9291091230e49488c2911b24a4446488192522202257c97f095d20be4bf882e91ab25fc46a487192fe21c2416c97d1059239e4be8926910b25f4442478192de1e02453c96d0f0122964b58780914725943c046ef92a61bba257c8e7095d0c2645283089093229c184484791460c22030c84900c121064238060907f21040304833907e018200ac833002920c64188014905f20bc00a53b7887a1c6c3d484c5013e0a640e78678a51b1cd4330928c923b264c4c2891d0be1477e3f591de872b1fbc1ca439d8fde0e721cbc7ef072d0e6e3f7839a8ff31fa43fc47ff8fd21ffa40fc7eb103d17b63f685ec8be31fb42f845e98fda17a22f5c7ed0bd517be3f685ee8ce7197c33946778cbe19da33ac65f0ce919e632f8678a41b1c8c90653a3809a4e8a973c04d25cd20a63a888288583089c16040b181f602c2954c6652551491e0299246a527093c94952818fe24a02942c7432509490e3fa9242a47b089491e5231807a48c2098c03d02614ed6046921e841b0144106446f80a611ba239c05308e511b6029846c88d7014c235447180a611c2413c7f3104d20963f9882490471fcc411482b8fe620aa0f6c03f03d90ed63fa83b490171fc440540b7807602da059c03b0165073633581cc886719a42194137807a04da099c03d0265035602680d481b3013406c46a78cce1a9a901c03d24050526027814881af013406b40d1809a0342069c04d01a502d601d80b4817300ec05c4135807a04d209cc03d02711a1e33286868d17199434546a58cce1a92351c6670d451a8633386a083d700fc0f541f3807e07ca0f7c03f03dd07c601f81f0889b0104226444b8082112a228c04108a1113e020844e88a7010422943ad8fea0eb21d7c7f5075d0ec63fa83b087671fd41d951e78fd2479a344c6650d111a36332868c901f1fc4407480d8fe22032404c7f11011201e3f88806a54f014495351cf8082473a416c82d00294ece0688095012f025c38653b1a27644cc3e6911697e30b8c1738bf0a02311bc334842f0f2d3b367668f99031e40429d7c70504b609643cb93ad8ad615b401853aba16a458c3199168a75342d489f841922354e9e39e8694a74b1e143ef53a3812e034a9d0c2b9056e0daa9cfc04d00a20b529cec71d03aa09a29cdcbcb0c0e2f029c3d3872733014c2d653978cd61c140f78294a72b453c20c90e0a21b3dcc152910c9e8b0e1c7a25393870e05141b746858f6247bc3424fff828a3ffa9c8d38d08324e3e82d818b1e154e367f5818920c14e2e2d493898f0e1f8a999c02909724cca9c3c5ad0b5210bc236538582e206e299bc5d7266d4e0e0c481951dc5400e0b381650fc53ffe2ea85ac9e8b0e1403f4f23a01206547914f3da0063cf427a8ffe9e5b3d14753818f1e594e0600f802102fd4dfe0d48bca90031fa4400537da39224da976c243249b0fe49264983a5da260a926c745116b1fa4926483d907a22d29bdc7870b2e1f8a9bcc7a30e321fee3f487faa6ef22bc44bc95f112d4dd687a8ff5064e44fa9b9c4a723a14dc60c78dc8a6df40dc7db818f1dd54db69a589b0a6d7472c20e47fd8fd21ff28f0c24323c14da67e3818f1ded4d9e139870ca6cb3f1c77b818f20894d8e01e803b007e42547e781951df14d862b286110bd549363fd898fa49a263a47bc95f11ed4d7e1fb83f514654d7630888169f4f3e9c7dd818b1d754d6e76c8eed031e40e276cc189032a3b62400c80111694d664c693579076106a95ac7e9256a1fea9aac5950f2d4d3e0ea934ea6a70bfc19553518c96491249ec32b127a257c457534f8f56197c38e82df047a0f343398269127625e444a534b8f664d2a902d2050f014d3630c8658a69700f401f830b07060d42178c06b00de0bc27e4c03d007e04b41f78fc8a69347f446349458352438248dc91b132224b431a48f5928a25e447a534786260daa9a2c95f12792146022897d10a203029a1c7f30fea0b0c20253418e7a1a4a421c9711086018298dd31b00c14c86030932103ad4cfe49d8979130d4cf60b2807ea6770af4106532da65a4cac3f15339921e21964be8864a66f176403f532b82de4caa4b3c98512ce1e0242fc97f10bd172e24085caa66b042409f533388de149a998c04f00a20dca5fdc3cf07a62fea4b4c97912d21e02455c9851155244e4b88912a65f25f4428490d8f8a16344868692909b) (ReplayFast.packedGroup 6 0x1efc2dc86030b19557e13d9216aabb1b6c938555b8fda1fac69b5559a67e19c2aabc7790729555607080df2139554e0b5833f0719554604380c0aa9f03b40718f52a24b121423f9124aa9b21a409e4fcb806a00e401b8fcaaa97084c0ff5549890a3a02aa3c8811081551616180d09a1715942ae8d0aaa874eb42d4543d8f4e50f2aa0c7c125664a2c4af553f8f2a16a2a9ec243056554ee04580d0a513122c944553992562652a9bc1bb03ad54d613f81ec98231c643908c10aa670f3c20e552f849e54bca7751ed8fea47b2a98c16d0271520e0b894830bb954be3c483b2aa0f0c4ca83552d86360ecaa95c413215554a693187fcaa4f03e405c552581e6035aa91c74b2a430824353551f90be219aa8ec74b0e19546e046817e84db073c1365519812605faa8bc0f1017154563db83e3061a202437c83b2aa2704b4196551186260db2a87c21d25ad4f963cd87fc87bf0f7c3d293e4a9c30c4c1ff94e129c5543618983ff075d52ee38d94baaa170bfc1dc8396aa1301cc17c550787fa541612a83b4aa0710bc2b7550189461312a7fc12d0afd53d696b94f48b8f4ce42e354fda58a21caa7dc7bb103553e60ba83b2a9ef048c2b7802902fd53d648a85c6a9e71ebc3ef54f1a75e0eb2a77c72d07ca2022a76c20b06e553ae0fa82b4a9d3046c0a454e78eee1b942f453e187064f82a72c1b303024112a71c3ff1049538638083b4a9bf1cb4404544b8b62512aa62c7b3298953760398132a43b1d1490e54db839e19caa6cc74b08d21a82a6bc49d0db153560ea87ab0ce5534e2af87bb289953461e2896aa99f1d1496153e186164f82a66c7a50ff9522e3db8808a9135224a45880892df1d444b754cb8f5e1f8aa64c7bd12d1531e18a820ca98b0e0c3f154c384960b5aa60c7b90f2d52fe125870ca97b157c2f554bb887a19e2a5cc1e906a552de18693af248552d61d28796a9670f5c85a53eb8f724faaa58c7f924c6206aa57d3af076552b62a194ab8962517e3a5945ea9531c9ca53c7b923e9529637485e8a947022c018418382ee060aa11c7a7284552862db8578a93f07a434352ab8e8e4aaaa4ec6a90d45526e26e870ca9330f743d387fca92f228c4c0549590862152a49c07d00f21792a48c70b052d523e2588620a91b01e40d8548b8de22092a44c789104a1c041d654878ea22092a42c1710bca520e03b81b6a90301cc2ac547f861a0d3aa3ec3a303010a2e145870ca8431574a10547b83d251e6394868ca8ef1c9c22754758dbe1fe2a39c3bb047e0e62a38c7530e1951be12783aca8db0c343cb51d98f761e6c8ec546b906a1fe2a34c7190f461fe2a33c24f248551960479216a8c7157ca26546182de01faa2fc4690a395146a288636a8bb10ac225545b8e92208aa2cc72107aa1fea8ecd1d90bd21b7c37287f928af498c40b54558f5a25a2a26c7a5238647642f489932899514e46888fca8a324bc496883523921fe436d8816a89f47242f4944d8dca205aa25c6a90fbd512635484550d41511e95185eaa88b1aa4a21c5b10f9d510693187faa87f07240f5543d825a0f742bf87fb287724244c5543981ee0b5aa1bc42708d550d64768906a8271e6c3df93f50b6e474422a891f28261a82a19c5f327b150c63a4848f093a1a82a17c749285b1a9c350822b0db150ae86990cb09ea3d6aa14c5772019509e94d85e8a84b115428e542387ba1feaa10c5b70b19507e39287b5100d507624784910fbd506e3ce8670a8331f3ca0bc8ff12e5505624e919ca82724ac35487cea8234364865858920351a16365868488931c9c22491f4a81f0dd41a653db8e4a4f6aa06c43d2681502e04980d0a8131ebc9d3849d0fc5501e41a8974a80b4ffc3ef5403805a11b2a00c1730bc94ffe11b86d2a7fb1e7435687d0a7f707a436953f98b664bee8e192faa7ef210444681f8a7eb15942db91d10b1a242c48f53f3842e210a9f8c16b02694fbe12a83aca7db1ab4987c71b261d4d069a09252a7d707a41a653e993264a6c92953e7a49e1fea9f2c7210ff5470e94d883523854f8e01480d0a7c31ecc1a753df827e4f764328832a7b71ed48fa532b80f217543f3932b0fc54f663958806a7af024c97353d58126034a9e9c11b02f94f462a184b10a394f3e3a88822a3f747ec31b53cd8bee201a9e5c71f0ff14f2692787fca78f03dc06b53c58e5620229e1c5b923754f0608081b0a77f16642f153bd894617a29ddc4550d254ee63a7861d10454ece11681f2a74f1ebc3f05397846a1b4a9b0c4a70bd14d062bc933b920a247a99ac4a713024b148e853338f3e16f43e7532b8f621b4a987c43d0ce14c3611a86d6a6171d3c411530781ea035a955c23d1295147e37f851ea513109c2375277905a20ca92cc5b70f9d494e25191d09f930c747e451f98fde47e2912c7ef261948763f59258a4371fb492952078fd2481a8f4c7e923d1483e02693b2a3e319949cb51e1803e4cca486c66112194776251920ea39b4cc498541838fde060a8e1c7e9261d3b661709276932300ec90e49858fd247724bfc7eb23991a16332868492fb1f14944497980a6470a41bc723106d25de30991f092e319849d3496f8fe64aaa4b6c1971db125ae3f791e092cb011c99a495f8cc24d024aec05126752556119932a92a71fac9b049518fd24c1a4a0c08d243524e607d92248733))) (q (ReplayFast.packedGroup 6 0x592ea2e844b084e169ab24d3451241591e33884c1127f23bc49f51ef88a6125c8f75645892e114ab21c73707ea55f2b20c6c50fc958fe9b092a313161ffab1ed24f0bd558ee9a4841aac731fccad5496191de2582b1bc7370e2a14dc3af5635847e0e52b19c6a905ba1d82b04c7370f761ad4b049270a81f265c4ca9345125619cc3e881cf281d583616e960cac2f585c4cb5631861a47dc1a6816b026558be389962d87ae1ffab15c93512b15596ab28994ac531ad43399627ac461f42b12c6b50ce1588e49a8974a9b74d14a6d562182e24f02b0fd1c924e1587644d8962ac370f2c3ff56198d5619c2b0bc93b0ec158561c19240ac27472440b56118f4e0f143fd560fa4f2205ab06c1cf0525582e0b685dca93f1ca4a4f54b78fea52dab04d2790ebd581e3d287f8ac0b153c2ac80f70a4d580e08e811f2c031f5c3cb55ff805600940a19542abfb045caf2551d88de11ac91d951cabf7047c08e8796abf3022c07892170166560c06895f789621d4c51e55f591ca216aaf9c74d05a557c607981aeabdf042409755ed8de21bfc27355eb8d4e1b4a276c4ed0dee1392af4c4e1099e1c32af3c31904b20ecaaf2c1690265578e1678a3cabc31a440fd488f91ca223aaefc88503f20a7406852d982de03cc96c55dd89361562aedc84d11aa02a4222825f0cda07ca91ac7b90d194306248869d218248d423655d991ca21ba292c577084a10fa28fc51f0a49575e3a4882a84e728dc1398944abab18cc8dd4be792de0be2425c049006e06ec5f381fb110a21ec41986b703b1182636b80790bc509ce425827305c625bc9858b330c122cda139ca3704e614bcaeb896f2ba9575e13984ef1096516c31584712bae155c08180f7225e13e47b555d784e614bc51b81a921a509ce51b884b0c5609cc25d853712de5754aeb90d3226218bc8d695090bb9575e315930b0a9d575603b807d05f2428c898862f093244caae4c1030ab14fde03985e284e728dc425862b04e65724318862f12de4fdcaea807700fa126417c9130abab177403c807305f244dc89895d389b215629fbd133235a3a349fb55c98c56428c07d95c921a618b486c896f05f2573e03e80790bb957266ff896f27ef03ec3f982f305f2091413a807d0e9e4caeadc855884e728dc3158273035a14f48518ef721a603747ad932b26160912139ca372b9209cc0d48ef727ee3d6aa84c0792a114fde04193f6ab9b04f400781f8a7ef0304429884d0152097c43fc96f05e509ce51b87f30c5603d499582f305f208cc43f8f0f1dee35d420a86311e2a3c7c1428273048a14143a7870c90ff03d499582f9044e08b411a820f05e6097c51b81a921c6425484b887f109e02a404080d090ff21fc44481bb2b9d4cae3a882c310554c8e17c8233046a1f9a984c49108e1470637886ff09d128f639794be9097212c51bc62b0365231e463841c90974c249e7930b109628f40d48a3698a71d748e04be7806e1ac43559322946f01e417582e905c6434c913852f0a7608dc1158231146e28ec8559097212a06ecae693f6947b212c98482e3279e4c2ca2d8be70352434c87092270a5e18b451c8a3d21b21274a46807f26561b5a5f3c84b26120b9c17188230dfe1c0437893cf2616516c0d48be6988321944b24be780ee0b7486992270a5e14dc3698be7186202bc27386810529212e98482e705d60b8c41393cf261618ac2a784bb035231042ab80f701fa3d6c77b80830152212c99780be9883438424d848d0932438c2d390d90b5a1e1c3ef835f21561f3462986051881574603e80750aad565e3558440a91b1f7436b5309a79e4c2c315948d048a44e498491330932155c08081a9214552369e7862b03525724acb853d2919565e9e781a92b92574431595970a6e5232428c08710a15746315852f291b52348695597a79e57240d4862b291a434c315948d05e6097c29d95d105f203ec07a8ef72b2e3d6aae8c079041e08cc11a822d044e42ac8719095212e00dc0dd80492b9a20fc419887d110a573e0ec86ab03f957360ab81511f8e406cae5c1130265523607f948d05f157260d4862b0366428aae3c0f927095716a9881330bca1ecc08b55738e2655caae1c47d1085565e041959701814c26315862f2612428a122c1030aae01f417c4241890e1d7415782b5048209140719276ab830c2c1b555bf8e9a082c35155bd8dee1c2c14955bb8e5a1edc40755b98992136c38655b7843600dc023815125ad56d611b849d0fba1b62ad9c1590212162409f55b196760b845904121824202341d28184ab5f55a447e55ad82421e5aad5c30b0f2d56a60e481eeab4f19242ee55a58cfe07baad1c6810db156862c185dcab3f0454099559d86b61e5aacdc3670f2d5666340844eab2f56340545595811a02caac9c09902fd5646442887aab1f109c94486c5089d56364268852ab17109c2255589862e00c2ac3c08301855536aa68854ab0b22340ff5583811603c40694819a39247f440c55819192231c45b91c9103155fe3c9836eaafb1fbcabd894b1176265c40c557b8eea1df4abcd2712aef478c1ca5575845a07baab9d27d0ff155c695c951caadf08bc0f6556d81fe4852ab5c14f2aa2043c42a956990d204fa96cc04125b1559e96b806110d6239409f801108b5559649587d0a3b318448ec55638f521eac3ce8c78aac3) (q (ReplayFast.packedGroup 6 0x54ee078953aae23374c0c58d6498833104419570f807e00ec14c4e2f9c5e390c20b8e2c9c5f105420c8e2eae1b19943359574ae1705b42f2570982660d3ab83c0ef01c2361ab82c34f06da572e0b095ca9b4305a40dc4c978d56325a191d7051b420c8c6cc5705864a0c9c70457039bd637b42098de88cbb1cb43c2865d10115c0626c80b2aa8f199433496f483b7551c0ed56ff807200dc705532183764c82b7ed6fd032e06346ca56fd9b4206246e956fb82d6567ab7cc0e501da35aab7bc02502655bd626f8450ade703d416182f8ade35a946b281951b415a960cb96a4addf0d74a6156ed803e018c0594ce98f22169c37d87030a3a365c6f98df11bea5b146748dfaadbb0d0cb4f56db81160352b5ed58305a95a960cc8d54a5e3123cb5e4e899d1237d46fd862d1be53a267448e790c5e39fa744c6330c623a22682cda90c66369a638c86b027d197632e8d0502e60f9cb4f92f10df61c0c38286650cce19a43c2872d100e50cc31e86492a621144b6e96db2dce5ba41c6806700de5a94059808b0a4611b463856eb9be606246eb56ddad3e199433484510cce175c2e787dd08de31c66d886fb0e0614743328e1b1cd63a8473b8e9d1d0619bc2798c709a0b5b741f3865d25e21e14a1996b52dd61f7c6ff8d051b61364e6d185891b255b460ca8d5c9a0b5b44b7695951a095bb603b96beadd75b746ff83e70cba5ba497896b50f0a50cc6d881951a0a56546ba56e980ea01cc1c656e780f601f41c656098e225822b6ec65d07ce1cb40b791f1035d33a6279858519cd31c6638812d19d1197697887850e5a5b7432e864b100d197672696dd25e20f941f387850e5a201c3208e8d0df6208c3c287e303461972b72c163035d47c603591f08cbb0edcaad865d1d41556e33286670d9d33060b481388cbb199c3e696e50cba1aac6608c971a9e34d417f8177025a0fd41cb819d10ee22f232ed55b0cba19943338cbd1a8232446988d4905fe05dc3d6855f07ea1f049028396adcb19943338d139a1e1aac68956e382a6161cb70c13f26721712b6ecdff2dba36c4b4e82832da15b76b6e8dfeadbf045409b56dd87ce4bc43c29433027204dc0398025022a02cc6f0818b1ae95b6e3328667046e1b5403d838cad3f1994335969eadb31abc35a8d38adaf47f44544def8cde37bab6ac14f027d5b4e46c886aada306546ba56cf8096011c6de56cd8166009409a4d0583123782681c6650cce34143568d02ad971e4433386690b5616a4283846cad930e6c37685eead8f39ac2bb8e8cad8b37bc2bb8df4ad8715942f556c18cca19a422756bf8cca199c9ff93972d395af633386690b3211bab5dc1a91bfd5ae67468e830c6637fab5bc4d109261132b49c6ab1d414bc6b4981a925e15a6601e9698ad6b05ac09c56b387ea2d8a68ac49301fa13542ac4d118cca199c68886ab1a295ac64c988b7072d5abe332866700d2019c36956ad9ade06546d556ab8cca19a4b54c495089d5a9e6fb8e49083238e2ae9c0fd2ba55a960b9807f046608bc14a56a3841a0dba992c78509364c92a0ec78528395a865d68615171d5a7e11781eead3b37fc72684191c7d37167398e890b123712b49c3e516d25a4cb4dc17717715a6608a808d250d5a5e33286672d2b01ec03c86d2a3e301d407f80f923e15a4e1f281811bc1527e49292fd072d4b5625385ec9f1b040c2ab4f5f8f6a203a565c7370f7649c2533c7b9293d171e1c687c70b8e04fa1a4c04706923d0a33ec6f10df20b5a1b3c3552d1a1ca48fa434980923d940258f8306ce0d847b7867d0f661ee452c8f8d14ce12442458f9706923dea533c7b90f6601247b2804b1f0629b47bd92d51f2e0d263e68afd15963d7c2bb83491e7d29660b3859d0d07123c2f0467d80923d941b08f6f06ce012c7c192031e7e19f47c681670b3a123c2f091cf0f621f5c7bd835514ce3e5a33ed2031e7e01247b283611ede0d9c0258f830d0615dc7bd848b0cf91a0e0248f6514b20c9c7af83550cfe1ec47cb87cd159519f69018f3f06ce012c7c191cf084e29b433e86831f2d4b5611592d495fb1f343378afc94db109c227468386ce01247b283611ede1f345658a6d0aee0c9c7bd8f5f0d06113a533cf5f064e19bc5334367ad263d6c0b180491eca012c7c18d911b1e0da41b3836124925a440a4569380923d941b483611ee6103c7b756918b461e5ab47c69d0fbd5a360e281eaad1703ec90b46a5844e08d435255618aca5582b44c68d046247d2b43c72f053158963ce9624ad0b03ec08184e6ad0703cca05561381fe4e12a26c55f0c2651324b9d61312e55a0611781f2acff1ebca77567d8b7a4beaa45c3e3291559eea208816acf3103c3e9497d8cc225f2b3bc163029159d692785eeace71fe492793609237246c9b056718c3e4c2ab37c835293159b6a2c927b251d4eee9dd851cacd71efc2dc96698ff2501c3e7484b843a212ab33c4550a521472b32c74f105523fe47f8980acc711a42d3535d8f864d72b30c729052d50a635a87cea46f199c91b5191a32250a48dd565fa5fa266c938565d8d561cd4947565b81a21482b2cc2f305ce446ab2bd2710dce0e522b9c8ad125625a419685730fa559563e8892b12b5594e1738268a6a70dec9a9528f8e2e4a3ab28c94d112122964a588a4ac9f1874a2d564d86f60bfc4b389750fa1) (ReplayFast.packedGroup 6 0x57fe03695fe8c131274304557b8dc655ea9fcc60327f14d062af9340a81b1ea4a064ed98e763b62ab3c47b2acd5d3e071974e84df039c137575181c65d42ba5c4832e95530633294c0af4f08acbd352d9846e4b62292c47b0a49578610b95e0a91b08dca46558f892e563a9fec7bd27f9614624a85e0b07b03ecc1e584f8a1e4f1ac10c4913041605e1189816b09b126c98657eb87c65faaad2c2312b4946a625a91a8866b08bc19a577b82c25deabaac6432ea9568e11895a2aea7125cba94345892a0d122a8c64f0aa154de1089536a3e31bcc8f856258e225892ae0c3832b8125f639f897caa5f0f94a97558781ba561aa9ac22d2a6955560719554aa9f03bcaa749718f8225c24b2c14d12c9257e3e0895e92bb089c4ae4939846624e2ba3c08b2e8d29b60b4959e869301141a4448b891629b2b6dc0f12db551ee3dc947aa86f122ca1b52478916491a91ec03f2479475e33091d7256561261dc82e330914d661e882e326b25262c25c3ff23c94d4e95185ee947b1e849a944cd947a133414a584987e658ecba15847a3fa0e52c22c1770bd9610eae5836eacbf0fd40bb965f073161062aa881eaaf31b6c3709578b07f12742f252df836a082c96f531184664c42c1ec22d04fe0beac1dc22d03d560e624d9837846a1b62c16c16b30595f2e22597cb089d60d624280ef106560ce07e80b8b06312642f058078772601ac17c48d0a0e11c2c16cebb2ed160ae3a980d0b0531d4ca0555678b0a13cc22d400380961624ab38005000631c2c13c07d00ee0be2c12c04702a6210aa53c1eb294e07b20ecc2170cde06ec0ec58238f621a1a167c257059e025ac10c69d08d9607e07b850f27a9607637b8522b037173c2d658198ea61482c0bc68103dd605631684f70a7d604e07d97dcb02303d4a05580f8e021c2c293580d81fa1364aca57bb82da5eec0995209846a4822c05c09b01321c32c04c4bb2f1d5ec607e97b0b00f0bfcba196d7065951b63fa946cb00b1284260580385ce5164c00d27b0ec95ffe1718760affb1ebca1957fb8b5a4dec2d357f9891a11b2bfbcbb71732183c5e157f582d206baaa6c0df10aa0fdc06253f7aaa2043caa642d980ee4fda168c2d90e020b42bf9c73b05651dce3ba87730ddd5fc636295beafdf31640da8d3cafdb186c30e8b8a9ebf1c947af57eba4861edc37c880eafd3266c96157d7afae138abf3c1df039951dea3b84e889cb1394274872714d95f963889618afc703cc9ea57e18f120db2befc0f92fbb023490b57db8e265842becc79b2cf546a6056919b84a202727c5cf8b235213d48cd57d78e5e485c276490d88b21aac48657d5a5ae24542e4523b8a3e4a24bc7923b0e96148abe9c44b2f1e10a428e57d18d5e2e8aac2d58511c55c9642a9724af9f0c5c09257cd88d65d7423755ad824656b2be5c7270d0d5f2613c870caf8f004c0ec57c5884a5e22be1c48325ad5f060dd81f8af7f56e405957bd807211fc96b57bb804200640b6849900fd5ee6247807eae9f021cba75795806603b40a79794af6f1464ac157b5897614fabd9c46111ca0182bd8c4d501655ebe31581b0af5b19040d95795808e5e52b80c0fd2e015eae32581b08537192c0b885e485230a4437c829aaf2b5e5441956d3abb2117aad9c02d2b31110e2bb84252b665b4c22157a988be2394437813eaf4f1a6c36b57a5804a485abd1c1732ee55e8624b844eaf3f1244237579d81f25e6e26f80b2af3305cc3ee9797893a1782bcac86502795e4e07c80b2af2303e490b54c186165302bc7c4270916112abc6c4950bb95e2e30f9664af1311e422d5787846e01fabc2c17101e606dabc1c08301ba0302bc0d5fb02910d961b28796aeff123c235577d811603c4059577b82260522bbcc3570f2d5dde8f99550aeeb282c503807eaee708dc1c65771811a2642bb7c1152e55570e02595c2aedb0064010807eaed7005c00f807eaec35d840995769822e04cabb3c47909e614fabb2c07300ee1792b9bd5fb2e6d154624c81010aa11136214844caec704d4bb0d0cd022d0d1626f844a866b0cd40f74337826a0cdc1a28796aebf152499b575d8e961a8a9f8c33f27e15d6e19f9230aeb3023c048870caeaf166cba45569821255a2baac49902ce166c2ee57538d021132ba8c4f70181566624b9598ad1b0894b46574f89ea0302ba6c2a5017d5d2e212869108b95d260b394e8ae8f03c490b5745807603e403f45058a0a144438648dd88ee109422d843f11aa2372ba1c3b907e625aaba0c79b0ff55cfe1fa823f103156ee1f395ba85770aec163870cae7b12ec059426f84ca02a2133c2670dc209baad1c4972b455cee32081b0ae7319fc1aa573782ce166c0a457358376012441f884110fa22340eb82df03f15cce44681fcae6301ec09a572f8b42047c0a4572d80520352b95c16d0265480603b9200ae5308dc1178686ae4f14649ea400591be4b5c002845aa413040c9045725810e02fa75dc3452d6925b64b68eb3031a3aeab91c7b70f6a07bab88d711033206346ac572185260a6407d80b2a19343244ae836cae3f024c943556b81be55aa721cdd90c66375a48dc55f12350c8e1918e071c860ca46cf571d81be361ab8dc3832d3d5c666cb81591be934363578d0cae2f0534084813c99c71aac67157158cca199c64786af19215c4e0ae81551b51)))) (q (q (ReplayFast.packedGroup 6 0x1ea432f84a30e2a4d14476894b261e1d5c260595f82ee0e661f98243073165762bb90d4b2b71c74338594786f6651acacc3bd047e63dc1de80a728e610440cf493f927e5402c59d8b31e09655e1de83f304866552136c0a7047e05dcc9e94fd1242049c44b826d06a165560bb993d117e0e62ca9c73f1299654696298dea6ef00bc223987aa4b31e7c92c4a3d847e0ee413493771479653e1f89870b29b4a6c45b994b8bde1bb41cc58b58f3e62d2a50c55d2941649e3cf992691535b2445459498dda0e6a457c93b115d651e17f9512b28b10f4b125943811a0612ca0c20b06d564fe1f98b44b27b05dcc6f58b38172549c05b8073004a023409998b2b277082c1b75875ab7e61d40da56c9a58a47f4b64561d91fa5d9a92cc7bf24b1476eb0e87648d0f1a1c34682352f1e06d48ed562980f6529e03c86d89183225c13544c59fba633476141e78946029c1738717024e04a41a881cf03c2079c13388911132225c44d92c511de23344b198df098a130c0c484350a725ef420f94a711821aa4c6383faa46b0cf4c8992350856530249ec71703aa1ad4b1486730ef224f2a7ed8df29fa0682c9cd119319a3c42461c8c310d964de39c86b50e2210f42959935ac4a64ceb15875eb26344f4b5a8fee9fcf4174b6f8fe6b25f05dc5e1592d831e15fac95c7c512d15276450893b055e1d840fa949cb25307d41ba836aac77090c171963b0729649e33087bd310164963548a66b2471d2435159218b6e15f2c8fc23b129564763a784cc8ae71e7c2b9591b8abe129c2f7590d8c3a5992c75c6f70e160a62266c4b131d510a612584290e5e092c332947b03d21332214c6650e5251ec214990cb2330b9c20f5917807e00ec1485915897a1d92c89d23532161a1a0c3c029030d6446a3d8a672982643e215990ab21b51ec533990b892e112ac84c543096213a2c83c73b251d061e0168186b20b56b40c3590396e20eec59454b98f7252e2c80c73b05c663fe21e98d0b1fb1df44a558fb87c22272c7cd6e9245963de053872304d544763a3911d056613dc88f40b581f602d2c7ac2e3168563ce1e78b5ab1e3093c18683e10765519e1f09466b1df129c2f852cd8e724b32c76c6af0ec163ae2a18522b1d30f4c59458e78e9e4aeac71c4a731c5639635a8d4cb1c708f438b873b2e1163861ff83b50e024aeaa82c4012a09637e2af98d8b1bb5424c5158dba68a23b49db56298e2258a2c6cc4a30bdd5636ac69586b1af5d6405958d5a65e60d2c69c24f30b15c86b90808d0531634638886b52c4a633eb158760885310a438658cd81f602e2c65c6f10dfe138ac3cd879076563263d487110d6a157c21e84a30ce259242f7483787a620dac63c73b0ec1631636286a2913b0ff444e58bfb17e426ac61d87b311a112a94ac029252963060168136a06f40dc0c98eeab17f3bfc0c5904eb17b0184480853eb17701dcc5cc07b035d62de5ef837b16b962d63df85b70fa562ce84f8fdd0312415a5f9c2e717e562c60b68134b15f014c2338030b15b08a410657098d5e5c22c55c0fd2fb962a638886ab2cba58aca6a42d383ea0b4c168875327a94eee35793bab14f059c0a458a58da2628e07f81aeb143082caf9589f846a0beac4ec6af1a89626ead6817eb133157c2f75897af1e47d42489688b12b040c17d4bf385c62fcac49c2d325ce0b6a18cc31930ae0ed292ad85727024952c48c6d70d0d5e9e10282d0ad135a2436b91f4a4ab1c943da987b0082623433287972b5a10c4215870d0ade62441b5968d2f4e4952c48c7b50e4a6234b9481eb071a49540a297a706e56236c3d807d092e6232c47d2a9041962360f58686b1174794380882ab1131ef439a86af0d2a505c3e858878e2e09aac42c4ed09d2010494c5883805215bac40c7ed0abe259ac3fc72904fa1a1c3468497261961f607a82fab0f71a34b4481ea8ddf128c377894b25fa24848ee5427a6ba15943089427132561e6c2b956eb0ef023405b5709a51e25344ab54db8d6a1e74388961715960b744cb94db052555be1869709022a47dcab7834eae130c34b1881ed00f208bcb845875846e124436c587382ca0522c38c20b2b7e0dac35483750fa158ce3a682d32c661a8ac37c6a90ec1490e12a9242b0db0b8cb0b586b8c364f3ac34c6b52ffd073612982050399619e38c87a30ce54b760c5841ea5a30b7c96892dcafff1cecbff586584120732909c54d2425579ec2b95e6b0c71ad4c2fd5651595345e3ce87a31a2d585e39b871115961ad4b0b483d87721c44c2f883d07816186a7187013095617e0ea823f2ca54bde3a695bf04161aa497b584793021b9cc23585d849e4792c2dc49108d54b9617192e4b0b30c4c1d955758e5e5a1caba8296b0af009c015817eb0ab1d1417188cf2585614e3008822873b1fac3a2824307f2252c45d8921073a1dfc2f75655acaa1d82b1ad539159558461ed823d05c2479c9ce889b13195106a209270a9a3584497c94d087830bfc1e096349a1b1ad4686565f877a597aab4c14d2ad14cae07e932aa18308ac86055718cce55c2a57c7f5295d53c63fa94f0a3af1fac8eb433782d60cda002c04b000958fe302963ea7eb1efc9fa53af8fea4eba808c0532021486e251921ab02b1214c0a58038e26600abffc7132ffd5cfe1dd973e888711ec22157d98f765f62bcac10f2f29) (q (ReplayFast.packedGroup 6 0x34b46408caf025a131460982e715e325bca7082f32dbe3f8a52fc96f113e2ee42af8a6314bd227e009889f15e132ae86f900b032a3c9a578caf10e56522c5b44af192de17e465b8cab18ad2bbe395948a913f25bc1c780131772157c44f872b0f6e20241f382f32b6205dc0c0905a913f2bbc578889f18ad004e3cf87f70bf2004c3898bb90ff22604962946f07fe538465a8826a8df1fdc1f583d722d534e6ad89136996b180469c4013a46a1e7c3898cb500261fe41ff94e11302209c0ba92c528dd32d64b787f70bf232bc6278cab87fe0b8ca3382f3226d30be1bd9358802725bc617873b05c61fcc3cf871300261fe4ab989870d521ad4357892b196632d4c5a94c128b6631c2cf8caaae131e7c3fe563db34e0ed2a64d3cf167551be30094bca7430e9c386534199020dec0969930a46b1e7c91a83bf330a2ee4cd78b3aa46b0efc3cf8bb90abe05dc9e787fd0c0258f23e4cb530f922eb28fdc3f316753c36cb1870c9da72e3c30f8bac9a7305d4a5e4cd9a8b21fe438f8c0899af12c42734a9d82762a7262ac49308a530d665b94691965300e2af929b106a637c2f7947519b12a863f98751297e0f945504a63877a22a60bb855f0f3e0bfc454994694bf297c531889f18512b6e1f2985c95434c14ce54a9d86ea4902540c60523f666ea44fc2e3113d28f6c05990491df066c7694899b0922cc2343c38f0bee1a1c1de83e91ebe2a0417380a732711a1e3cf872d077a05dcc9e99573192247c456892b328e321c61487b5279e1804a6485b724b2663c9a044c586260ffc1f2946e84db05dcc9e8921124a225c43c92fd32b1079e18585f72b761edc3f987c703ce0ef426286650e4a3d7ccde923516420b9c11f826d15b6334c05398f7316622641798687274223bc3a8840303c21c3493f9249257233ca136c2e70fe61314a60855b061609b45508a9d02ee227c61a93cf0806180451e836b297a335c0fa8921128e0ac2136c3bd061609b2262c3bd1502131466999011a5113165be823f0e2e1fbc3e384a32e1213141858d3932ae09b4c3a8c54950330246098c1b098b05dcc6441e7861617dcc3c95bb0f6e1fcc3e38c9d150232bc60199b907a6029c17387251ebe62cc91a98cd05e61a1c786834706fa079c262587987c63d7cadd87b707c60c3440786f930f124f61bd893ca94f60fc24e94a6b39710049f758c78e921a82a5fc72d0cba52fa667c2e3318d28f611f82e70e2e0eecadf81b50d525e3c34681cf147a594c6358895061624ac96f9259199d672624a8452b38f14a428f59c5927624c2cdfc7b50e4a1a32b84c6610e6a5c22c9bc2e3337d6406ca286b5326e4d14679897b24b2346cbc584033202313aa64c55f0e2a1fbc3cf8b53175a0bfc1bd98491676092c9e784030c02187c9298b8f1242247c39c893b29924bdc5e359c386f66122ce0d0c70bb566fe39d8764b37b010401f868c927b0f3449e59bb8c0a4dcacdcccaf1966651449b92c524a618049e79901185d50362af940ca8035b9ca0059218aba6482661c6a92b7e330acdbc92b31692306390945905be08f44608988b36b20c40fc59b38cc21cfc253894ab363051c2b68124a9931984a6459af87e665e2458c8b1131966b611e82df31ed64b64c092c531be157c4c38905131223b4c969500a5a308f496859aba3fa6682cd4c5430ca5669e12783eeb1fb63f41cd59a582ee17bacd1c7a50fd21574c9559a18dd61df41ca599f8d52666accec5290ca566663549998ac67572cb0a4207840e58caccdc7b307061f921d8c3b507620c341f7599986ea1f92ccbc66f088166563d8987ab327063c7795805887a6012538c12d14e166463a98522b31f1aa421a91f4b31b541c5a24c2389025f52610cc210d56308acc5c175323523e6159885181c614fc42888f8b313055c2be59878e4e608acc2c9810ff9660e3a3894ab30313cc349596faaa2056ccb7597f82ee646a65dc735197565f63e785712c4965ee11f82e728e64b74c435979a3fa4b14cbbc55f32e305dcca558ed831215f2a75c6a92b7d32ee3579975081a1d82631c05100a61a9a451c70b0529222e0fc888b10d5212639a98ec8f930decc5a46bfb2e2637a331c1c504190ac639a86af0f7a1a52086c3ff28cd042e394868880270dfc1be837b0f4a157c38987f9130e241446c84bb13024b144c4893b11421fa4c3497ff05c61cec08686a90d7e1abc3e687c90eca47442f785790afa180421a810b002632eca548c6284831c9c8fa410d8e76157c37686e90956129c08640138d521d2435181f50e76575c15883f1008a038c12088410cc6004c42488a291b300d401c857e861323f446b844085631d24aeb86a307e253aa086c37b0f4a1c4c3fc8987120a262449d88a113021fa4c3497ff05c61afc3e687c90eca15e42be88a30882043446a88d9061223ec0e1853f01c60ac2cbac6af0f7a1f42cb9c7270d1165c6929860131c305d4c25c31331c15d46127984a913f05dc1de83f304861cec1cc994d117a227c464895925460abca9e841b083e17bc2f5821501be069436f84ad0eca1d84ba8996f890e5252cb6c1a1065e22b443a596b8856566276cc1f51db165a639c8760b2571984c955967881e0672cb2c117026d20c64468830839b0c540e6596384ae094c01859618a566012c67c7a90e2a633c9874757887a) (ReplayFast.packedGroup 6 0x79c35f83e5002617dc4b782f31a711afe34381e70d7e093c53183b70f3e0c4c1ff83b502ea2ee4c6f92a313161ff45e546bf8d0e298c1f783b703ce0f841868bb90f3e300c60e93cb13024b1435f4c0380261e7c601817531be2494951887913163364053937f033d300ea82984b0c02494c49092a3112e262c66c99ad18ad1a1e6048c591806004c2fb8c8d06f6004c3e383cf0d0d3166c3081e698371edc6574c0998061edc6594c0394c6079c00985f51812316460d8c8709461fb41f880130f3e2274a869751311605d4cd798df1806395c49092a312ea262c66c8c8b18ae30741bd8723316a4aac7694c87802617d46048d2d19020f449a04c599a7e32341e8916a9837004c2fa8c1b03cd30d62af87ed130e26044b492c505fa53e4c6f4c1b87fe5d44cd791529813298c60481e7061a0fc41d7817528ce004c3cf8bb931be4a8c4c58cd91795302600985f514c6079c3cf8c09183634fc8b5871f07aa1fe460f898131e24b140ba98de98530f5c60e4c1b802617d40f3950d07fe5d448a9987703663c5c0cc90b69813079c00985f51a5e34b41ff9751324e454a0f3c1e716d1229647693450cbe1c6cc8f93b68f934a5c929439d8bee3d7a0f3c1e70f760fd42b98f0d18120e741db88a50f923202452c39d076e079c7868c0907ea1eec1f388a518261f262af817732aa653437387c8914b0fd411f995517710e760f38f0d181215cc1fa87bb0f3e30d42af84a318b2482c60d88090f6e2fe4643865f0e360e74614824b29b50e763f582430e8a0e74abe83931149306e3968c1b196f2b2c9be994498b3079c7868c351812128c11f83bb0e46590a61ac57307ea32043db920b101234a43968c35182530262b983f50f76004c6358cd30abe31641f38c0902ee08fca39965f117a1b949a94c59802615cc63587b707ea482c4048cd50e5a302461ac2e72c2d298e0098b7c83cf004c61a81e719b634bc65c8a6318b20f9c1368c1e94c7004c66d87c7241634ec21e8a6310121edc646837b077232da531d20b1a761cb460f86b5077645bcb2291588d0f336c7af913d1a765b9c21e845322ad079e5b48c3503ce2ee453180130d0d079e61a801303cd298e0098a6318d548d63db93cc996f44fc8ac96e708a532ce0098caf8bee202a61ac0130f3e669c1db8c3519b634bc65c8d3f0ffa2604962993c986b30d41f54c9d8b6e46e261ac7f300261e7c1f69911246a32dc6578c9d186a32cc38f843d325948d691a8bcab34f669c1eb83bd196d66e622999b7a01646e42bb918eb34f004c2fa916ab2ef184c9b9592787aa304aa52d29b29491e063f58780ae131844a3150d7925661c2617c74524e11f264c9927080271f1c61785db00262eb42db8b5306f604b48a596b5200d004e3e487c7185e176c00981b32e12649c1f1889d33ba188c5d690d70c222ee286bc5b70f76206c8b390d7132a1054cdb5927975a004c92a8b69077a060c5dc47c9985e649c3e48bcb16a659bc4ba59278026649c1f887c7185e176c3cf9255175a2f2ca3385b7164251640d9898721b224ac20798b4b24f649c3e38c2f0bb65c243dd81b3175a16dc8ba90d907fa4dfccbb92710e8a2ceacbbc79f32e3264c41a97eeb24f3c345b455298e6e54a2a99c37b2a65587eb0f8980afdf0f5c3fe5255b34e2da2617c013185e1cacbf7948b179a0c4c3f8879f0f8e2d4cc9383f107ee2b6c59d8b212a0e095449e92551789649e1bd8acb133620ec09683cf0836649c1718b3a92ff0f344bf592787fa541cb6f8ff8afdf30bcb848b6907ea15cc56589971326266c44b929b116e20ecbf78c810abe0ef4cb857ef916e4a6c39587b710120edc1f3997732f6304ab84c0131799534e94586968ae70fd43dd87eb06f60bfc1dc94d30ae622e4b844781a9a61e044b492fd2e132654b2b557ba566649c4c954d38dd655ea617c01329a630ba65dc12d201531665318c8c985f66e45b48cbb185e67745e64c2f97961e7c38999d7191a30bc62c4cbb86260ff4a83889d02ea0edc2fc917717960a743cf87132e1226244c38981127624ac9628cbb2fde1eecc388bc6afdf34bc69e97ef297a11a4cc259b9b3722f2ccd3879f0e2667445e654d380261f1c3cf99cd29a63c345b499db0e26673c1f89467164251644c48987127624ac65d99d933a667761fb8b3ab3b31fd4258875304aa17e40d98e9721be1c342078727229a61d45e359cf8026534cced8f0d16d26734ce799d8b3b74e6c69f59d980261e7c38999d333af1eec39b99d587ae5102ce9c79f18b20b8c39d95730d521abca6c8d3ca9a7004ca6959d18f761cdca2059cd80266732ce7c3fd0bf245dace6d98529a5672e39b97d8b3730efc1dc8c8ab35f66bc64583cd183966be1e883d517f1534e5e68bb929a62f2acd3c3f51799663e3a283f707ae54a6a949270b30b2f345dc8613171d658e8b491590aee3fd2ca9c08301ba02a2ca3c4950bc964e63c385aeb263437c8a68419226d638e33084a732a53c361c785f903022ee471ec177211132d62d485ad0f1a1e442b6856b00a63c32578c7f30ea24b2a52fc7b50d19227e17195728027004c44f8a5f196a2bc4c804c89a2963fac2bb914495e31fb44b78b69098a538c17995b10e921d3c71e8af1025a30a45fc8c8931c631bac80cc8b0bf262ce1bd812d28df4534b5a900a996b))) (q (ReplayFast.packedGroup 6 0x1ee43db8bd2b0831d0c309881692a71844c208952b443129cd1055658f7655949fa4c458e721cec6224d139a1a344ad17c98912765ffa6a3c6af0d56351a18fc31f27e951463d285bd0f7651429e9c09327a568b628e9a2b891e11ba966c2e3259968a6286870cb44f0dec20d5a2583024222bc3c49b2f0d688e1bd87a10fa168863a19426b43f1cdca13521b8e46029c90d5a1d85ce4b32d0dc60b34331f0c9675a1783524362d0ac1a90c6d684e3dd8816b42304b4d07c43d1ff96836354871cb4170b8c20f54498f3e1c4ca249258b4134964a9c935ca643084499055cd90d22224ae64083810602fad03c2833025681607a82f8b4071ebc4035a018fb6165c3cb59ffa2663f8c2bb9128b3fb430c86c85771f8d67ee0b48130b3f310448a1486390c604bacfbc0fb05f567d6987843d127d23ae053872311d567ce1e79512b3e305d4c6459ef804a01cc09a547184aa51c2cf6c5650c1e4d82b45d6f72d1566b6c33933f28d14b560bb860525a9665e49d88bab1c749b4b4686a2a5a31994968586d8fda638a645c7a51915079e3f881e6afdb0f4ccd653778906665a769d7ed1da50c66393937684b3096418c586587ee61b2c0ac0e3302957fe03295fea9771ea4a5d46978f821a5aa6ac7a5279552fe3f894bea61f1ea49874d178f52345aa46c31530c91c7638e94d4a5b3013496c4335893a52320e4c1c9066948a6914807f009a147a2e3c1530b8d503e3ce940eae6b00dcb9a59eb80ea1b62b11c71d0d5a5354b1193fcb3d32f549068b5c9e473c8c86d59e796f62eec9068b1eb3cb1bc44114c698c36208a603cc07183631a2375c91f124a25a497e86eb0735678e3db93d8b3c316f48dc59df8f6e50ca68fc55f0aba347ace9d9d328d1677639299bcb3a71ab4ce959db905a62bacecc7390a5e1d7acebc7350ebd674ea039332b3a310d4ce7c6a927b567363578bd8b3531864cd459c784860e52966c715259966be60c8c1b1909669e2978764b33b14dc38a8764b3071cdc3af597da9b22ebab70c1532dc114ce29984fab02f0714c0b59558dfe13aac9ac7ef0e8a090c4a549198f6e202a441c919110550a63ce9428999714bc29b8ccab24f14dc63356578fe2595a9f4d3e9103d530e3a994c2b24305dcc6c591f871e0fa2c88c4690b5d64063a18613103d63f612582d4850309c4140870cb16b064c77b58af8ec21d7cc1a87cea95b1864a56589188aa671c3b2588f96c26236a6c8b6cb1171f3c3af85b1333959861279660b0970f64cd64393906a229c1c987fcaf1355e4a2046dd8abe1b72b6bc1270695595e3a994be92cf498ca3446e390020e5236ec9670dba1b8ccea56318d6a64d2ac4d8af0d4d55763cf9920aa1b0c341a981152c61525e32f949728d154162328432a9f304b47fc54db808200ec27554b78bca16aaa3ac8db2f1132062538c80a8d7498c942420784a6081aa24d46b12e94fb61218e569a531e7c9f649678fd2259c4b48993130e34a2a22c6af0d254fd63dd92cea76f254c2aa935ca6fb1edc1f194b6a6a71cdc9ae5341878e08fc38b98fca5a3199c3678ea0a5570234bc9529785fe0cba926c2ff047e07541cd96d7065d481609b802d0056630a8ebd88f06dd454e0c49006a27b602c0be431f8d6a1c443dd879f132e265478b9345125619cc18f87d09ebf15f499d85e89e2f1ad432f87bb0fd61e7c4cb8995268a24accbe89689e1b051c0184e95b25265d272bc7470942253269cc4a733051f2e41288270e9e1882374c55f025a1e7c17f817707861f2c2f786ed0dd248141cd4d2f8e020a5a696c20506d534ae4c389050af934a6aae87f8888f111c2194d1ba39247f4b2b4cf3913a57dc1f74cdb8d5a25c266cd4d9288a598a34bc73d0d2d32ce1e4823f0e424932657c6111759229e94d883528ea62623e5c2ff0f3e247c49292a3120a22b497e857d065a0e6c3e586eb114d322e1e587fc990f1efc2db855d121624ac2c6944924b1320622c93f498df1c444a54c6b894e504a62cc1eb311a624262bc0f301a5298e5318c6a989f5b7c805812d16a530d618a958898530dec5a94c1b8f6e1cb41f38808981345a48b787cd227d298e2958c6e92ff5cfc44848a586f61eec4bf46bf86721e5a343c77f0afd0e7601f803d06a5079e3db95aa8027079c531824f0d7e0f9434387bb00260c4cc2e889d07660fc40ba8b7d1836004c34387bb0d7e079c53183e516fa3024c2e83f1113a1cb43f5879f189e32043a2837b24e2265c4ca892b0fa21aa4452839d1a512296c5a8d1b114a4ff42508d2b29b233ca604c5f72b75300e1fb8c2e94c7300c614801314c617dc5a98b21025a029c6044c298d0e079c60195070f762c845a98b3b06f625fa60ec73d23ad306e59d98df0e8a4a8c4cc927098135b7cc3b8ec298071afc0f3801307c6306a35fc6870f76079c3cf8a630d7e300c1db8c0907c2640438f93cb13024b14c6f81752a0e677460e8b3a98132f2c0f38c03076e298c35f86870f3e1c7c9e5898913022634962883b1812637a60ec745288130260ba88972a0e2c84cee92d11675300e35f8a63002617d43438e950f76079c3cf8c03049e30d49e58bca9807004c2fa916b07a630a235fca63002617d40f3879f1a5a4f2c4c4889707ae1afcc598c808d7f45ac1f08c13014e66b47938c4f30ee541a343cbcd0d0e) (q (ReplayFast.packedGroup 6 0x1e249bc967b130e260439e8745125647245b68c87185959e63db8ba6aa731edc5d382630f760434a34898123924bac40b8745348151463dd93f52a7250a24b3da3b021a259cd1f892b3466098c3dd879925d6206c601945134822d8aa28c7bb0b7a59e4a285a419746305459a5a3f821a261ca345a3bb466098c3dd87b716e268ec4ca9a3da5d6300c5ec8c15168568ee13187b7174e16f43dd810d347324aca145a3384c618ac3dd8811021a1ecc3db8799071e68e44ca8993125620d4d1d8ba70b7a4ccc1fa87d30d521ab41ba8bd92b7e10148ba9241346645e2d1dc3bf26f168e613187bb346b0fd440d54cf87ee533aaabc3f52aad498e93192c2b4631c64b035a15830256541278296b25b03ecaca533b887a1c64a80992d0ff6064c0cd98df26765d9acebc4693222517ca9181472571662e3098b94aaaf4b0c40d86e72aad66061218d38a7f306a49fc57c5a7ce4dcabb3c55f087a15fa95ec61323bd24fe21e893f2975098e13192bca8a75f14a299766a89b1aac5eb52bd8f662efa3abc711087a1d5ca6a4263a57a1ecc131944d0c0e2f22a26d98b0f66098c5e4944d257a1cdc8e189932586518c3e0881d07ee1ecc5b78bd7182a2d02131c7b30f6e2f7495e87b30c56043418e8799331651a4b84998104c62e0acc0d9d733024af40869469295a262449d87b30f0a1e0cd0a83f7168257dc5eb965d164d685608694ad0e321ecc3cc92b717ad675e95e998b2e121ecc5d957098f865c22cc5c7b3174917363a587b90f661e1c30c966308d21734a165981a57a04343d987b717ba1c64cb0d29f1729512639b92c2a57b51243d992bd172a2e94a26930b277259c43008bc917662efc8e185b3125e6852ca7c96f16814af63d98bbf0f662e94a269449257a2d043a89853821a1c643cc98532a794af63d98ba5021a1c6495e9469047a090c4c08b2716de4b14cc598f0aa7b157cb3942f784860efc171937905ee0acaa4ac6ab12f951363d987b717b94a0e35591869107040c2a94757a5066582131c987120a262447693450abe1c643f4843d0eae52ec98795010afe15e40de86b90d6e098c0ac81d711061722a24c7b317bd504e987933f0ff54be635599d6a4bf0b8c39d87e90e22197c1df83f304864de44c48981131a228449d894b23fa20ec92f953d326e333c1cc841b083e085c07184f10d6e55440ad9494a57b1fa432f8d39131251a268ed9810ebd33662af86052ce504363dc810d0f662f42658c3bf07324be4ba04c6ba49e5fba1c9c987125626244a387bd0f321e2434a99290fa104363dc8ba118d626048e4810d0f76300c1c99a3c995b1e643c38cd898d731acd184393b4620e4c635c7992fdd30561fe889d06821b721c9cc15021a1eec1c987990f12261c49583fd30e130561c9810d0f761e643c48c150c0231ac4c3898112564724643d94f103531ae08687bb3462305430094630f7232c46459a30982b1ee45b587b934620e4c0868c8b2b7e1aa43a687bb0f321e244c3898112564724c38925907e249c43a19448821b68ec1c9810d28b5304624882310db104366359a3b257a004c30d860107261d24d1887b90f32043468e8cb1190e261c60a410d98d64af40099a3b0c3a186c30083930e9268c43dc87990abe4eec6568ced2ce6043460853bb8f32504c64386df130e1fe2635d2bd002668ec30e861b0c020e4c3a49a310f724eec5c88c6b175d4eeea268d1ca57b4af49dd544d990e261c64552bd8b7a0e4cd1d874934621ee4a2695d7257a4fe454094498f0e68e295ed2bd34621ee4a24839334765134aeb85bd0e921ee43cc878713024b14cdd9a350c0668e65d78b9108d264441b486a6b46b26049628987120a157ca3a544d8abe16f4d1887990c0259f4a26898713022414ca0d2c528eb15f40c494bca89b1ee4d1892bd289353341df8b6aa5f71804d0a52bd872668ec3a492bd0b7a68c4d1d87b90f3206a497d8637125e20d460ad45918294fbec6f924f29a91b763c4994087270e4c36e87bb34621e64cc7498f8e8a090c1fc83cb131e322a36ec6dd34751a5e02580490d2d07de3a087bd0cc2157c3f487130d5e23fc54e87f92ae6512402481f70b8626244c3829f128e24ec69c894b120a24ac349875f09562364a3a98ae990300d401c8580982b043460a46ddb4621ee43cc86dd002616f454e8bce8dbb68c41c987b9179e4ee436e86010c362ebc5c88c8117751b763cc882707fe2dac38986af077e68bc3fd43938f722cf44b787b917aa68f41c983f134621ee43cc83fd114e1b745b648a7b2e24aca1c9da3d34621ee43cc8789114e0e4ca268cb127de0edc3fe8981239268d2a26da310f721b76d1a8993106a322a1c9c7bb34621ee43cc86dd289a0e4c4c99a35a5662f3aa26da310f721e645e78b6b256e519c3908b22914f68d4d1887b9114e1eeca268bba914f229c3dc8b90914f68e40099a3d114e4eee3dc8bba914f1cf43dd9a310f721e643c494630c0268fc12a93ef076a0edc0ba87fd114e26044a192c531be626424f93bb16fd68fe3dc83f516d54eee3a98543277568f63dc8b3cb47368e4d1a5a3b8f722f52d1cda310b7a1e6454e5a3787ea0efc9389263299950663de941912e168d63dc8bceb467166c2ed4a9d8f7a1c4c357966891ff1c4c15888ff0ff1163e3cc890b1256163c54e87d2b463) (ReplayFast.packedGroup 6 0x129c5e14261843209840de81d683fb098c003877719ca31244c3892b24b2262c43b8839120a262449d934513020224086831d0f3206fc0008b0b15b22adc0cf85cd02f1000638c87610ebe03bcc3382190ce210ec01b8967108623f429f85bd00021f520dfc5c333121f520cfc0890f721ecc0258b0b15b22adc23494d90e965054a1640018e321d843af80ef30ce08643388437087600dc4b387e90cbe210c420883f109e23f444084130a7e4a3c20c81d7000218dc0de826f129a067c2f384ae800f339461c810d0e3231243cc8989268a19c421b843b30ce00dc13189871256496449d898112ce1fa4044865f063a1f3c3e8933302f2170c2b88677292e06fc0fe95730ebe03bc00382e50a7e09ac47e8ad91085001ec3381bf0cee00dc003884111024a3c0eb426b8a7e09ac47e94ad1616210a172c7cf0b861fa4504875f01de00dcc578841105a220425481d704c22532135c53f156e4c6a0fec989268a225c4c6883b021a1c6462487990ce210ec6728263130e24ac3e887cf0b861fa42b894970dce07f41ba857702f216c461c9867039e496439d80890f1209ac6938c4d3276082cbbd8fd484d71cec39c873301122e6404487870b9a12c430c8543161a2c2462d851d0a4616a40e68465019e3c320fec10d1892619c0df82630cee0dd401b8719063a1e2402481f503fa221c442887d106654dc1ea82e504d60394994841e99cb1cd43cc810d04c6261c4958c4913124d1438c87bd0ce21f3c2e1843b12761d7c13187bd189226244a38695130e24ac3cc810d268a4ff433b9867063a3394077957299cb5cd4ab94c39821a1c64624879913124d14338843b30ce261c495893b128e259c0448263063a30e467287bd0e6a4a343e787610ebe08442e180ef2e69497e3de99d2a21f1c64aac9468a1af1c64a9e4f1782f2004c38c96071312261c9a289051256619c99987d5039e1ddc1ba96d70af9336e0c083a32a21259e4b3930e85ef1cec92f804505ed32b6307953c989744a433790ea9893098c35a810c987302245c38b7718722dec086871904c6516c3a487990c0254f49dd8b750c3e2de261cc7b7170924d6adf8b6c902b1eec6254089821a098c0448799188d08065b083bf32f1022613188150112312430380130c22184c300810d0f6e1e245cb8a03176a17345ec86ad18720fc41fa83f716e22d0c44e834124820dac0fa8201126930e63dd87990f0e30e2624c7b717821e640868c4704c524d6086881504c6336c4a189351a5220d404486070026184430986010f6e1e643c38c490b6251a45cb89ff170a2ed43a984cd028a169c066846300fd321e1df83f52881312eb1a942898931ab4a0c4c478e321ad4a348a898e6e1eec4c48987130224ec49591c90ec21f442068aca92cf4cfca6a481f92f6622a40ac81501122e743038b9e902b59e41eb8967102a0434b3c871904c602243dd879926f2261c4c0892b2392300c6248611188e32b462592b507e2207a4b3c815021a59e438c82630f761e644b38815021a59e438c82630f761e643a183d71512510240acc872cf22054086871904c61eec3cc8b890e866752643d679102a022430082630f7604343cc8787151a4afc5d186ad187355049598455132a169c4959442951b2e743088b9a902b0fd414e8263011204341f8881516c6690444e86ad076e0e4c9bc4a8987ee2cd24b3cc390e8a0fdccea48479276104c3b046778d7a086cc33458fa58a513a0ffc555308105e62de80128113321c2c7855f03fe05e413187bb021a1edc3cc8677151a2a249fa87110e6e1ad4a288f172aca265c4ca89930b864d1449d892b2536589433994bd0bd210dc10d81bf01120444ced46778cee321c2c7817904c6259c086879913264a6ca5e855f0bd21b9436f865f0f761fac4ca896902224dcc929899712764d1418e86b528a21d7c3b086730b8203bc29f81bf108e23f233bc1ff04c61eec3db9a3c8b1f07fc22bc7b7178107fe0ff8c8704c61eeca31810d0e321e64a3494b1130e0fc440f8bbc83ff321c13187bb28c6043438c879903fe52c4183c3f7167107fe131810d0e321eec3cc87892fde52c44c383f121ad05e613187bb021a0ef4d1982630f76321c3db8967002654e44858811071e163c2028179036a1154a108929021a56fc35487b90916082c347829d12560fd418e87990f1253ec3e887cf13260dd41be929b32762ed42d283070cee656c88781ff2b2254da183c571178268fc2f4417990220e3c2c784053252098c64387870f6e259c009953912561e643dd810d0d5a1f3c2d8926119b64ff410a873d0d26115492c869707ea206c4c9929b053a2ed42d3861913fa2f045cb855f2af6129c22b85f1060e0c140bc99b4b2531edc5ec458f84c654e42c787b717b2207e495926104c604343c48cdb32524ff22c7c2630f761edcd1a8c872a7224acd1d858f103e1b84b2f8bc0903f1edc08682630f76259c643801307ea207c4c9929b132e197c5a18bb5326a2f04d1fd253094e2e14a568b96995b18646565a3b84c61eec3cc878930e168d63db8263190e54e449587bb0f121cf43a187450b1e2ed45a18bd9172e4b7c656553987ea2654a7d458f84c616dc2ae858e990f098c3dd810d2cf2321cd199679077e321eb3c953907ae321ad19d37913024724d1a4c8784c6043438c87bb0f32))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc1719122a4ef437c8d886312379497e86f91b90c6646c2903d13723b347648bb51dbac7a0eba8ecc41121bd46be378981ca33f35d46d881951bfd459667f8f26a2af0fbc44e510f825a3f3a7cac01315813e3e24193dc9e2f0fdc9ac4f0d986a1e5a693c56523b133fe86f81950316402cacf908899cb1e1c38f4cb1a35e3e3c27a919e9903150c28f4c6f9f1213e48cc4a9d8f362a7262dd1b5234a13d47ca4c4d8e9e12c42934c49a53620d49de876f2795311678f907f031e4012544c7433425211e3a48c6288131ebc9ec44078f361c4c39b87bb1512211c20384092ca9211e544879b0e261cdc3dd8acb30be211c4cb4a898e261e6c544974088af1d341058457297d30f61e781a930a930ee1ee9499116322c41974c39906a1ffa616c7af23d91c7e02780530b5d158e0d4819c8ac31e94cc741d18f4e544c45897ee814304b4172898b10ee068405080a5033a261c4828989268a1e9438f843d282652eca1e8581043a12240e885610ac6057493b4c15862a1e5a586c5850b1240ca585c41708224552584c0532f712b6638586f929b52ade5df860717bd2a06396880e94770c4c105950729da4b7c1b5897b82ca53a2373d1571fde15dc8b243c1932622dc15ac3f507810ab615a86e7055925363a284a8916b1eb4cf9489f879e3eea400c981258a63623eac56531dd1f3e25899908f6f1c5439d82e123b663da3d9d2b3251625c2371c48d08dd1b7616e82d08dab15743e187808d7b1d24a9046bb8abe5152356c65f18dd19de3f787fb13122604cd599808c7720041cd45f18ef61db43ba877d240d179eba19997199d173633386650da915063d297ee8a6308fc1e483f5095322d425487712aed12a6938876b116912969518999124a4bf4aab44578d4e1a8c216985a887708c40f64393aeb202c2182c1372dbe54b2172c71f28450ac61f098f1061a52e4b7d93ea84c7023401842018efe1ddc3b783bf07ea55e4bc498470ff507de1de83d7198d0436000803f007a0d42044c6a718221a8a003c2e7162100060868263000202243df85b7000e51a4d1c8986800f098c08686b504c6022400085b70f7e001c08687b70f321f3c4bd893b0e22333c0dfc96f16850006044800704c6043418e879903ee100c100871900020b9435a87391672157ca349853221e55cc4c489870e9210ec17582e9268a251c482892b167e19cc15881bf2e690b96000874704c60b94100411180924c82000c2630112044400981f7000e100c100800127722e2a000c007011231a439993b904c6043418e87990d6a000444f8c3c80031ad42af94692ae626244c3898113160b8c9a2893b120a24ac41c8877147606fc00042018402001c13180890222004c3db8bb50c36516c5ec4201800e07dc20183ff04c602240888013021a1edc35693b908ae2e5c39f8b4316e263d438882430ec261b44ab41f7800e098c04481110026209c30d8bab021a080400382630112044400988270c361804981896f321a1e6486b8c3b03ee33ba100c00704c602240888013104e186c3db8bb4822308043db8bc1021a098c0038089022216f4d18898b10724bec41341118402001c3db83f107fe100c5e0854116ce2ce4086826301121c643cc8cb13462262432f87e90e321d1c121894b094a12a42de8987120a32049a28393131620e44c091fd1256276c1df99c70efe1de408883050afa1f3c3e9882f0d7a055c41f81a90a6218ea2a0c007171a4c2c30f8baa872710ec35d8670840302240038263021a1edc1c986010c0a0804aeb9665172e497c5c94201800e0e4c30086050f6e0fc41ff820126162e5a100c089000e0434a348981261608021c9c089000e098c08687b70f321504a348393130d15062a08b97176a187c13945418b7a18ac9bf8a80872716f42af890528d259f4ca08980811315045cf8b9d021a59e438c87e90112001c131865f0f321e1ca348989130e251c4958b630b9a2e6c2f385f117461ef43e785b10cee187c5c499810e7e2cd420183928cef169c9e7845503fa2cd22f8d679173a04341318799000e17345cd85f12ce22e222f8c0892cf22e74086826328d2261c495879916c6001c4c487190fd2197c3c486052ce666043bb8b35080661c22f3d46913121c643f4865f0d521ab45d194d917126604adf8b348b9b51a44c3890b0e3259acab086a90d5a1154c638ba28b8724ecc344541973a001c4b785408ae30f5cba045418a82098cb3c810d01121e642b88c2d0e8e1ad444f45718e321fa432f83bf2e822624cc08b348a83001c257d3b917110d063bf85f081131edc5d3808904c61cec172c10d0d6a1e6444f4089800e4ab459a4007800e02245d4426b86ea4ff2130c49108d907f63a08692833f1fbc9f6400781121edc5f0810d28d2098c00387790eee339461c810d0e3231243cc8989268a19c421d9867006e261c4959259120a02243dc87b303fa1ccc39c81bf04d6004c0bc8f170faa067c1db83410cee0b945ed826108d25364353822b0db2150424e91ad233a14f4bd942e58e721b9c086871901121e646228cff182a1b7465283f10dc509ae39c808904c22e64a568bda84c302245db41fd84c6262449d8c49021a1c640fe87610ebe03bc9a298670432001c3bb87990ce210ec01b89871256260448287e90112197c18e81bf141221044408261129a) (q (ReplayFast.packedGroup 6 0x40ca1c571d9aba5b746b14d079bb606246d54d038f0a340c3ef8d06ae2b376c0c68e58ae1b121429f931d0b895c0e07580e51ac1388e02580491c45391e0ae815b1c8d5bfe076971c992f5c5435a8c96adef043cb7056b789761142b0cd5eb0f260dca676cced2c3237fab18c237247d58667358d8f2c3257c2a21d4431d41325e3338c972e29504e03181b89cdf1c44b184deb89de1834cc24dbda3e22b4a42cc88d10b133f63328667272d33e607c8dbc99db39ac67e8ced19f2551c6fb4cf99b9202ec37d87030cca19a43c28d5b1a22064cb558df71bda37d4a2a96d71c4237cc2908df12f4237ac3f284f51bfa1f3467c4ced99fa02ec73586fb0e0639bca0996ab28aa5b5c29096ff2d6e5b04ae596f70c5619046788dc519d95bde03b8da0ad8f3a84a218e82ad6f39ac05d94132dae5adcb7f870328aa1bec29096f72f5a39aca2a96ab2e06063c6b68d6b2d8e35c2b81ce6b28aa5aac6d38dad1b525b1e27a96c6adff5b5cb5587912f5a169ab7bcd69031e368ab6bc66509155ade735941328aa375c05d8dd509ea5adcb6056c78b0a18b467656b79baa1c0c73594550df61484b558dd90f2201dc03d97af2e76169c6ee858519d939be7378e6aacfb47cc4b2561980f65b02737c0f931725b026dec171035d33f605d8e6b0df61c0c3338cfd2d6e39bc04697b11b79525e7478e710b16370a737ce6b1cde504ea0996c09cdf02ec73586fb0e06199ca2a8dbd8a46491c6de8dc5acfa39fc27a8e729b7b39acb558667248e1e442d38cef19e233b431586651cd619a4960844e99db39ac675949719d933c66de8dc499db33c41eb8cec9b7b39bc2c285871b7939be737858b1b8133be0b194e899db19943338ced19de33c438c87a30ff626249a29618ad6f33f405d8e6b0df61c0c3c886671bf65adc2918df3248e13dc6f896ab1bea3a242d385850cb233aab5dc04f0236098ab5bd4551bed33f67358dff2d8201dc03d973b1d2d33e6332866719fa1aac67c5693822a5b0403d8132acfb13dc27c8e6c9843123c61056798f22013c02985aaa9470134a51566b852a0fbab23c4d90bfd58f637987851c422022b1ac4d930655896b7b9216a9730134a5c46e38cce19a437156078b8a05e42e442638cd619a401d8262abd7089c15f92a6abaf1c6cb2355c38442570aabfc2c3281555ee07c922caaf31e4c3c29421069e5c32abbc15127ed559614182f2aac3022c05848cf919e4acaaacc0df01d63602aabc04d00a20b6a93dc76124f61ff29f6c6650cce1e149f687e0aa9306a45e6553980f206baa6dc0f32fe952e601e866b0cd2024c08a8030a96352ecc4f535182e24d42a4bc6650cd21e14a198450a6e34dc46f84e8b9d1612242438e789d17552474554558cca19a4b5b53719bce1a446fe51f1a3e23a82734ce690cde38328f8ce2b0d2239da718c2333129388619f96b49c233a84735866f1c35172e2e58dfc95e72bcc71b4e0b81f637bebb592169a9712746a54dbbab962442688cd111a9f06540c58d949a9708d42e64d459c22357425f8e0a9a7f5b1c6d84d3d83da0cf414b4d3b82de628a692c22b041934469b88d9699f7089c9534c8d8c9e588263ec7850fc5308633386690b3a11ba580ce030cde3882488c7930cce19ac1b6895d2afd172e6f78de48a731274af543218cca199ca5883210c562c04367969727fe1f743e383832e3611d424d8491092e5bfca2a8e1b1d1a3a0c73b8e6b009604e46d881590aee172c63e8911122a074c46a92d70a72149260fce6d1cd212fc6b44b039aae36fc25f8dba8b8f16242e34b01a962525c190878516021f7ca6d8ea096030e1437d87030f261e2c33286670f0a2c045818d451d424e942eb85cf266e40446928e770d2211647158cfb254e1524066852095e736742bb8e30864352c4332866706421b3c9ff87dd2976126ca5c94b10cce199419086cf2e364ffc24b96ff092211d41c187c729761f743548d3b15e634f464687110e6a3a3470d8e773152074c60f865d1a7e52644c4893b0ec20bac61092151bfd30860ae84112faa39942c4835f1b8d0c863328667064234ecb498d3c864352c47508d4f070a4e941908c2105ce38fc17d80ff2d750c86333866529b635146a78383192a2c0c580971b1c3616c432e8d4b29321e9c4c3890523e23d142e98d251a221574cd183210af947c68f896baa9b7353cb8d8e1b0cde5aac73554b9a42a5ae2a58c6650cce1e14a5886cf2d2e52e4a5d87e3093a536ca96c1b72d7d53ee70d8e3f04ca35d2726ce1b1c9a0c9c6d854db8cce19a433286cf0f0a1f8c2e7979f29b61bec381969d0c8a1474bfb8e9ca9b7199433386cf0f0a1f8c24e864f2d7d52ee332866727b301dc9ec42618cce19a413054b98cce1994a5886cf0f0a4fb2a58c7850fc2525e9688d4f8cce353aa2ac66517a9308633286671841513e09895069a9f513c35a86ab1a9d513e3328667313a3522a21c75d1c7d508e07c97f49c5f38bcb8154218cca19ac13e822d03d9506672684151bfd505632581b2917364ac45c54138e0619943798669092613a422853ed8fc612749cb53eb82365c7a9eec49d0da54f6603a86d2a1e70c9419390f2a7775d94999c4990aad4ca61ff931aa643173ca79531b8c36209a98ac49926294bee389929ea5bf1e6ccc752b5a12a3bdc13290a2a517) (ReplayFast.packedGroup 6 0x19a4a5140599aea039c0a1839109d6058437180591c6636dc0738e370b1204ec6f480db1b42039c06e8d8101b6114421a8d9d15e6063c0528dcf11ba13bc9ea40599222050c6ba80dd0276036c02c95eb242a35fa02cc91109d633f41c881610dc6050c09d805900ba016c06d84510a3248546fa8de726e237c4212858908be5ea4471800f2e65146648881430276036c90a8db482c31e440b085aa89d7050c6ba80e701d204ec06d8df31c6a485448843918286036c9c2813b1bfd050e6ba813b02860e4432786491bed0e460748e82828735d40748791072216ac2d4861902863a0a1c8cd75027614641c884eb19a232b46da864d1b8533466fa864d1d0d13ae22884350e061bcc275864d1bfd32b631580e701ba04ec02c805d08a21994333882b1afe37a46f88cfd2bd610942c4937108be334469188db087a243c2e2482b8c9a3a5a1c8c5190c5635d406e80e90276114421a86fb0e061bcc2738df31b7e361c73c8e7b0c8239fc28e805d01b60e449ea8dd68a3318ac6ba80dd01d2017422884350e061bcc33386690dc65e7c23984e71b7e361c73c8e810a3239fc2c383911bae52e46d385771a050e462c384510cca043cb708baf087a2de20b0c48d2d9504ee02e845101ca037c656813b2df2354c67e95eb1ae6357c4158d69084a1a440b08d571a6a356408783911a2e117c69ed5d92da9345e4158d690b06162c2c48d711ada190c24c960a872304ec07281611aae0174b7c80df1aa632b4af58d5f19fa35cc4158d690d220e442288425009a036c6aa8d170b1235b424c8b009a6b11444158d69084a52e4c0f8d551ae2162c68bd6d312c90586072813b195a5be467e8d7301be354caf58d5f105635a43488391009a4fac0b0439188a21994333803f1a9a2bda0b0c13b01ca32b406f8d532bd6357cb7c8cfd1ae620ac6b48691009a11443c887050f2619943338d591a2e00f40b08d3d1aca0ecc5b683911ace0b0cbbd984f0b4e4c541168d349a9b19bc6ae4d3d8276039465680df1aa657ac6af96f919fa35cc4158d690d2211443328667284234d66ae866f179d345e072813b1a0b35640c48d54827732b407680db02765bfcab0808b1ca655142058e6290f7577c43d413b81be04ec6c74b01a6222442415c50b028504ee0458cad02764b9a0a1c6670cd25fe209dccad19fa3a843358cad0cca54d467e808b027613bc287850b1a0a57ac02d80db08a210d437d8d172a8a20ac19080d1053a050c5808e692e961a44ac241438a16143c026803b01164a1c3c88665177618443038baf178a169c0a18543262a0bb4a8b4d17ae02370a682ccad2bd6114433286671c52385c7398e9b0cde1a445e74cfd893633f209dccad0116013401d92870cd61994a9a81072e0204ea676c42508b504ee65695eb00b2016c06d8e151c4e06ec09d80d5053a222e445813c827704ec02c805d08a213bc287850b292e39c409f842510d6237c22d4cad81d603b4aac97031c6a022cb808e3895ab083c1108223043a32b4716492788fa4b5a228ce6b2d5639ac33286692f421142425cd6b032a369a228ce6b1d2e199433496f519da212c2288ad5043a249c1078221195a5bc4a1096d11b3132b638286650de619ac7028d3d2d3d212e22889271cd63a5c67686650cd25bd40b5959f195a5b7410e8d5d0316372a228c9271cd63a5ca2a8e8b19da1994334884b1cf21144b7a816b1ada567c6ec97952b963702228c84b1cd63a5c33286691b52114426f971f1ad9212e4258e6b0cca19a468284511cd63a5ca2a8ced0c66137c0ca8d6a9a0b33b44258633124e39ac74b94550cca19a468296f502d65cd40c58d6a909739ac33286692d6e39ac74b945519da345c74b8e6b28aa3a2c4938ad52dae34d4676815d1a9a358c6ba818b1096368cb7d8dd4909751546ca96dd02d65b04b9a959f00ee01f427a8dcb1afa1d746e782fb2bd60be412f8dcd053a212a6cac4ef1b4e365427a875d1af24f5c6ce4d63aa8e39aa6a6ce971cd61994334971f2dea35d269acd3119da05741ba8e6b28aa199433496c108a201ec26f96f91a6a0184480853f1ad6062c0ca97349a6b00d401b80332e3a3552698ce2306c25b3a68bc0db2dfe5be4045979a95ab2b54656cd171ae52b5673595471d2d249e7358e970cca19a46988cad124e5bd46b949279cd63a5c6988cad0f0a1f946768e4728aa3a2c332866908a2122c25d84df1ad235b46b58d6300961f3431980ed179217cc56a95cb1aaa00d4b52892695ab35a40258d6d0f2216ac6ab858915aa5f52698c7050f26199437986670cd6083c69882210446087410b8e2d1c0e38740f694212af2572c8644d319c96087c10d8e3b1c3236ecabc4cad995a345e6768e6b032a062c6d796931bbd32b66768e6b195a06540c58d9f2d263742656ce4319da1e143f28e471cd63a5ca2a8e8b2e3e32b46d496c100f6567c0c58dd8995b33b407280331cd619943e6818b0332122c5e494550cca19a4b60845100f612ec2f99735124e012cb6795cb1b45249e332866700c25f544228901124e14fc3ac8d310d8634d46a68d17195934c66a386ab0f4a34c430797c4ae6b369cacf8dd6ae3f06546764e4399da39ac74b94551c86065468256d7adae39aa721cced1cd63a5ca2a96c100f6567c0c58e42a8731bec38286670cd608a4106923306ba))) (q (ReplayFast.packedGroup 6 0x2b1268bc26b2fb132d639b87132cf52a2e1f892f694bb355401d803f196a297454587f11a2e2b245548a2b04965a1c32e8d0315ca0edc1f395f7150e157c5358ab502ee0fd417f86131acd345e65a8a5d151634a46a98c7b1a2e340c50e8a271aaa01b4035806f00e209ac18f4d17951631ec65a8a5d1a52354c68b837b00de01b41c6803d00e22a0c53d86d90d6a04b47f44d179aaa15cc68b8ac49aa731ec6aa803b007e29945098a5304961cbc14a8d0305ba354c5274d29951631ec52e839d07c60f9c50b8dcb144d2a2e52e8cb51aaa00ec01f8041161e2aac516824b2d0e1cbc14a82dd1a5229bca3d83e115fe2a2c6a9c3f52c2d34a65878acd00da01ac0378071063a0dec1c6826b1aa529764ff8cb51b8234a4037806d14ba0c741c681d5007e0dec8784d2994ba075401e803f221e2b2252ecd5500da01ac037807114ba2b24535839d07c62a1c1fa8ae502ee51cc45e92a304d652f252ecd29073a297444e8a4e94bb35543dd806d00d601bc03883f504d6206c4c988b728e605dc52e4d298f3a35543dd806d00d601bc0388da914a60f8c53a83f504d60c2c40d810d132a0dd449587d127fa34a26d4c06d00d601c46e78dd11b9a36a42f28f95037205e4d0b4da980e201ac0378c7b04be17cc36c82fb1b520b9c89a4dcd9aaa01b4035806f00e209ac6e694509ba3295c1f18a7a9b9f097cc8f8dcb861604341ba8d5507ea372a6e6d9df02f1372e3ce8d550f76618a6e0cc7b196a3554036806b00de01c45628afb154a1e7c3dd8dc114ca0e741db83e3150609ac18583f5021a206c1ba89951326266c49588b710761f4ca39841d083605e40c485f304c9370663d8afb158a01b4037831d06f60e3401e812d1fd536061ce8a529a531aa4adf8aa6996b27fc65a89ca9a2f1e746aa87bb00de01b4035807104d6345c1fa881b132a24ac3e893fd0d52348a65ac06f00da01ac038826b1aaa37046e58c7b007a010465a8a5d15be04b421e8d810db23fea65acd550f7631ec3f58019002e34a453286e9196a2a0a694c06f00da01ac038826b24a6247c4828921268a1e7c21e871b1a5219c4bb386a9025a56fc5344dcb98f62bec5358ae50f5210f42af9253123e2414a7f4dc1873a0f9c1f18019002e06141db8c7b00da01ac03780711b822b845138a830abe128c0bb823f07ea48926e0c43d007a00ec0208ffd1e36063c8394db5a3ce1fec1e48a4e9b531ad45324da3808e4f7a6d0d50706264afc10591cc9b3f1ddc9674d958d5e36526ccc26b25d63656adf8af69b1f56fc5834d818d6a2b7a6b9c37b2ca935ae38987fe9ad318f44114d67a93e17aa6b2c7a50e2654f26b1cfc3332641026afd0bf32ba3f0a547ca8f007a006400b8177030a3eca1ecc3d902ee4932132c03d007600fc76182651f9935763d894789ab31cbc14a4d57887a029c7804d5580da01ac037807112de5dd26a9c06d007a01040388feb228a453c2bb914d229618f42f24d4d87da0e7269aca8318f62a2a691d5bf158d345e1ba837b14ae0c2c0864d0387ca32b267dd5070032005c0bf4b0188da16ba415c03f00821c9ccde86890f621b5a371c52b250509ae1358601279e20ac03f976d2ed6276437197750c26270c5808cb5136d2c064e592bf13de1cf43e09a3713fd09ae30093cf105601fc4ec86e32eea184c4e1882b00fe5db4bb58cb513b2180495f87f1279e5dd44e589ef136e157c58086610f8209ac4d882ff3102264c668c3f5256531ee3da99dc84d70e741db83f518f609aa65ac17f2a0d0e76000830b073932b6125872d2e1d09ae3e092b30f02265417e82ff125626c49a594c1021a27dc13589e898f71e54086934b06ea27dc9598995125665d2580c79f0f5a4db44fb482b8c024f3c415977493d70144027879506e5238e028804d0e161bfc16d482b905621ea443c9d50c2a271a43dc9c70c262772415c053036a0144026804f0c021d4c8ff84b1301e4e7c37b82db05ba0fc441585af19ca51744ee860713ca606cb4489fb2c2e27aa415c9d50c222772371d77513b218444e8469f884a018447295a108b5172e33797c726ed123607b848c8a3308ac248869d0da50e46285839101aa1a7c25a80950e1913ae15f82f8891b12342858552872303dc246850b2e5a11b20a1d53100025da205ec7f10fea0faa02dc27528c9016602c918509ea45fa02cc4f909ee45f200acdc7002a016441581b30029016600a8059017a016c06d922c817b114421a87030de6138cbbe8e7b01c6362a052c3231a7e31d46398c791a4e31ea02dc911002a016401d80db00aa022cba3865d2b0603442fc86fb0e061bcc33386690c96190465a851d317211ba02ad7071b02038c71a401580b204ec3c887930cca19ac1c880a502760e446e4810f028604ec6e480590076036c332866b00ba35fc07080871bd254d467e8de500aa005402986e3091a2c040b040558cd61994a9a8451086a33f42e58dc919f6541c5b5817717750056228813b1be210946fe805500b600e46f393710376005441788e5110e5d2c05e81fa872304ec02c84eb072237ca275c13b01b6038c0778d7f1bd255fcb0c4391b01a37da0a1c13b00b20094b808df6814b37cc07180ef1afe37a4045805d2e8e54d4092825f014a04ec6f295eb1bce06ec02d80db063a21eca9b40a5ad6a244202ec03b0cd6) (q (ReplayFast.packedGroup 6 0x272c4d0439192ce1e6438983c90aea287c1c8894d142d0e462ba89670f321c4c39b89d1095229ec4ec83b7072212c453f873114ed0e464b387990e6e27641db87fd131224ec4db87130aea27442548a8314f61cbc085806b007600fc02084e70a521d7c3b286a90d560b745b682950cce1c2438086a30d4204b41c889ef054e51043bb8779287a19bc61d49ef807a00fc0208f2f0cde3cda4ecc72f0e2600ec01f8041052263ac16e84e70a526004bf749d18aea287c527898f14ad26de2ba8a1f0792259c3cc87130e6e26dc5278a130f020edc4e849b78e2615d425489b693a30104393803f0d121aa401d829105ba55ca254c3c50f010f2638987370216274451983c9047e4d7c25449d192ce1e643898737007e010465982e1143e293c6da961113122a0c49d872730de1a223ccc7990f4a1e8c1698ac49397042c035803b007e01bc397824f137b0be414a49678aea0fdc4b389bd13962b24cb88aca939727444b389ca93a3259c4de87130e6e2aa43dd8acb2882264c1db966f1b01272ea6a898123922b2c4fb49bd8f361e945644967937a4d2c4b38993106a53541728a5692cf49cc95987c313a2272c4f789d92542270ca6c86a90d8a259c4f44a29825a557250fc7130e6e042c9a5839d076e1e0453d8a870f4a4d7c3dd94408f030fe43c04a1d8e2600f401f875f201e43f44ac8329106a1ff24a6d32725d922be3e1860b2cf51e06121894c8e631e9430997c48ce3300c2bac10b13510f06cb892ce856b28b463d8a268217042c9a582b485a700fc02087270d190ad639888af14260f0415a87a91aaa01b4035801700de01c413582fb05a6285c1fa83b905fe512436a8993143e22dc1ca823b0aea28a43a6820b257e034c16a457580de01b4035807104d61cc44578d5505a6285c1fa9449132e4d1450982ff07720ad438883c10f5219b401e868f0f821aac369991f0f0219c42ba8ff285a722bc037806b05f61cc452e8a2d103a0b4c51448af94ba0ad4037806d00d601c4135824b1aaa00ec01f8737143a0dd44ff872d1a0632b44578295149e0edc16e83f514c122be3888d550e6e01bc036806b00e209ac12583c10f5200f401d803f00821cb46818cad052a0edc16e8a61115e205c09689971f9e3ff449d866f1445298698992c2915f35543e087790e6e0f041f883f5150a544c45792f6943b3554037806d00d601c41358a1d12ae4724a2483f513fe340c4db4a1d8e223554037806d00d601c4135824b078200ec01f8a61143a288c16e82950e5e2aac9878937258a494c5734a618496042c6aa803b007e1cb414a93a705ba1aa45114a5d856a51a452e824b130247244c4893b0e323554037806d00d601c413592eb0e6e51241f892f713dd297615a873128d226048e48d5500da01ac037807105f609ac975944914520fd440e8a1694471cdc3b042d39aaa01bc036806b00e209ac9758997128e0ff4a8382550f820ad468182fb05a64a32398c731056a0f040ea803d007e443a40ec25507fa6282398c25f056a042c036806b007600fc037873114de0bec173881d14a65ff453081b903524ad240ec3c1008210f48944731856a0f043d49459131224ec6aa87372cba59b4a758a68856b0f040858d55007e010415a8a6518f61ec43458a5d14de1aa450987a50e6e59b215ac2b513d20f043d6810b1aaa01b4035803f008201bc0388c7b0f621a2c34686c514ba1c3c5148a2d0e6e1f041e88a8a856b042c6aa803f00821cc4560895723920ad463d87b10d161b1458387c110390ad612f8d551582256445b82b514464a6c39883c115fe2acc67d8aa495671cac5594ac1958227a2559c06d00e201bc0358ae10782042cbfe8aed1aaa181c2af87f104be00ec01f99bb0bd22acc24f87530e1a0beca7d4cfb807a00ec09680a71d912b3689484bf1e152b060858d55007e01045604731821600fc02091e7131224ec56687b10d1a1c9c3984acda3ce26048e4898912763554036806b00de01c455f86a91b311cc63fb825f0216355401f80410e622b063d8868b0d522afe39b928e951709acb3d4a5d807e01046ae4a1d8d521aac6c7481d80de01b4035807104d64b3c6aa43c18782042c9a5806f00da01ac038826b1aaa295c566881d143a479c4c48981268a47249758ac72fe256fcd068ac4903b0f04566881d02164d2c52b87a700de01b4035807104d6355412587370e261fecb3d898913021f0449d91c9158e2a2c961481d82164d2c52b83b7078a227453d43c180de01b4035807104d6355401d803f14ba0f0454a871b103a2874125872d1a060a5453d82dd0e6e0fd4961899712761d8435486ab1a45207652e810b2696295c0ea83c1152a00ec01f80a71df10f066aa881d143a1cdc1e0481d99f629ec08597fd15822afc3f8806f00da01ac038826b1aaa197465695f7076e2abc25292d4878333ec53d810b2ffa2b0455f934b14ae35541e0881c94bb31ec5624a238216006c02086f904aa6654541410b8216355452e89f70f3601b4035806f00e251644c091c904d64fd2085cd170216355452e89f70f7601b4035806f00e209aca318a229a2f092c6aa8a5d13ee01b4035806f00e21cdc3898d292e1e0edc68b4d299aaa29744fb879b00de01c439486d9188e355452e89f71b2a101a085c9f714ba355401f8041143a101c35486b50216) (ReplayFast.packedGroup 6 0x312a00ec01b0d52042c035806f05f200fc02084a909fa00745068a2705c6312a00ec01b0d5212a4085806b00de0be401f8041003a287c522401d8e62006e00e801b021601ac03782f9054226c4132806d00e20b8c06a8aab09fa28b49a78aff10561b141c6894d161d13f6085806b00de0be413289cb0ddd0356d1794988037006c1f8810b00d601bc17c89b104ca00f401f82e31fc243a4193935913fd007608582a1136e26c41328a49147228d43d387392cda28344e583eb13b1006e2ba801700d6042c4db80d51362099400e8071260611b400d8a4914721e9c39c8f97143a13d48d3401b803601bc08585752606083403582f9002e26dc06a82e31ed2448415591028543042c035803b008201bc27e82a105f22b32150c9b70542042c1718a3889fb26dc150810b14720b8c035810b00de0be44db806b00e212ec2a991308543042c4d4826513fe1c544d887e90f4e1fe429587150e8e12840358071136e12ec2a98575002e042c06a89b1003601bc4c4898111ee24ec3b2875f0d520a8427e8d8508aa395cc63829f041a3d8a150c52b0e2a00f401f82a705420a9472b8e251cc23694707835d064e39124f0c70b09cd26de2ba89b704ca27fc4d89499131a20ec9dc83d1021601ac03782f900da00f401f81b713c206a47db908f064e10824dec327211d25361bd9116921b14bc22c91988ddf0facc8b46e384ca27fa338d5ed0bed179e0ca81891da915be403872d07d10f6e189837284cb09941b14391807a00ec9b74363821601ac03782f900da06dc4d489e103520b8c851405980b23ddc7bc84f31ee909964f482652ffa1ebc63d82b500d60074037807107222b3c54a93b906c62abc2a98ac708da1b4c29586ab2642465c22c8aba872327a413297fd056a042c035806f07b6292c556856f056a0f6c5748265072259fc5388a8e8adf28bc17a82e10bcd0f6e4f482652ffa1ebc63d810b00320074037807127720d8c36987df264216c42b783db0c021b8c3388a35281a290a371ca91281a2ac2338c06f18f601c413287af06c61b4c03597fd2772154c4f480410e8e19c454d8ae3087a1b8a1b1d3b900320074038874928b64c0c30d856f08d6488c1b186a68ce3157c13289e92ffa1ebc63d8019003a01bc03886d30fbe4c842d8856f07b61804a068a97121a2a9a1edd3a70f5e1fc441188270df65de2169c0012c71099663d8265158a31ec13282b500de01b40358071262e2b7c1698aa50db22bec0858a45007619c417a8a2707b60b840538af70d5e3c22338cc7b021629143fb806b007e01bc17c929332ae34d2169c26518f601bc035810b148a00f42f999df0dde2b1453282f5144e04b41708fdc84cb31ec085806b007a01bc03882d3148e1b643388a350be6677c3778a4114620bd4506812d04ca3f72338c10b1486290435a8711007a0104c6499f5087a063c7fd42d385a600f40208ac90ce20e44535812d0dde683c55446ef8e5a042c035803b007e01bc2f98ad9137919c61698ac900de01c463d86d9021601ac01f804105ea28ac17085e7155217cc89a91270cde439a2f3c03b0082355a169c10b00d601bc17c82d28aeb0ad450342d385c60b4a25ec7ed0ddd0f6e63d801d00e2593c3a4945b0c3611aca1642d398f601bc03886d905a50f26b27945b0c3611aa169c6b522750ad6085806b00de0be41ed8c7b0aea1d141fb82e31466090c15a8391322e0edcac0841f08360b4c1e48a6485a715d4171810b00d601bc17c803f008228cc12183f70e8a0ad4c8b83b71032255c38889ee856b15d451982e30ce2042c035806f05f20b4c01f8041269612f415a8a130e22312c2f344bd8aea28cc121838f05c60f6c63d87450e2e0eecb9f96431122255c24f9887326e12f42948a53129a2a92529c03b00821cac2734a4f8e2219bc6674a338ce24d2c2ba82e307ee042c035806f05f20f6c3a282d3007600fc519872d322e4a4c14a83b7149e34d411d870113a21c445b6949d119a107c1e4841a946726841e9857505c6042c035806f05f228cc88d49e998f627a2519c57505c6042c035806f05f20b4c01e803b149e28cc5298d34949f15d4171810b00d601bc17c803d0076293c529cfe31e164a2c0c783a320b528ce2ba82e3021601ac03782f9007e0104625934e943f0b9c6254671943e042c035806f05f20f6c63d857505a600fcc3286711a6a4a4c51388a514662992338c575143e61941fb87bb0ce2266c41d8993116e265c44b83db18f6670c5328391073a289c1db997a943f01bc03883db18f61b642ba8afb07ee27445828a1f180651243e18ad729b22ad43098ae494670f8c1ce4a1f8aea0b8c1ed8c7b15f6042c035806f05f200fc0208711132e24ec4f7cc4b199d274638883f70e8a4b9493c92b2936f0b8c2ba4967831e416a387c03f008266f4345870f30dd25362ba823d0e8a294c53a939d07f2206444847998f5e20221edc2d313fd0f2601e81a308324d8c1938fe28723042c035806f07ce0be4c8b42d382161cdc4b387990722272c1e48a4105a628c40858a0d07b61fdcb3686a9095229140ea8fc885a7272c0858a0d00024d2c1698a47148a1ad4b3643c987220c4c4b3879907920e7408683b706ea1ff44c683f705c64d5a1e4c9670f321cdc1e482e12ae61cc635489b12c2227a4254c03f008265ca1e4c9670722)))) (q (q (ReplayFast.packedGroup 6 0x293441bc7ad0e2a2bea343c033006a05dc5768875034119d608687af006600dc01a8a1b0e5a306cb3f880914aa29e41db82ff157a05dc576996c821b272408697fd0cea0b9c1e98a992ffa00cc01b803904ce2254494890515ee2a8c3928aeb0f5a2bb4528948b14e519d601980390e4619d4a8088f1113600cc01b82e707a6099a33ac0370cea482c41b8adc8ceb19d41db8037007200d453e88eb07c624144568a5b0f5a1a1c197467584be0e3ca6283e8821b0434bfe8a930e4600cc01b803905ce19d4561920b076e2af413392a52a010436bfe810d339200e41739129006600dc01c90f7307a3c6a086c5b1006600dc01c803524160edc0868907112e0b9c1334aff8e46540233ac6752c56597233ac7110ce92bee01980392a0250d45754af78f525f9208bc11731612bd601b8035078a4a5a33ac03700721aac33a48d98efe0e6a43ac8750abe241446c4aed8ee21dbc019803502ee0684b64887295d7157c46c4ae98ffe493ccf646798e324de499f803700721e8c33c4017802e50e2573c01726292b9600b8b0895c7005c7864ae1802e675a56fc01724512b6600b958895af005c61a4acf802e4df2550c01715412b3600b92129593005c9884ac7802e5d7a562c01724112b0600b95709577005ca574ab9802e550a55ac01729e12ace00b93ac9563005c9d74431802e10c2557c0171e892ab600b93369557005c9964955802e2552554c01725712a9e00b9298954b005c9434a9f802e48ca018c017006101fe00b807e953711dc34f4a97852e0944127817c952b0e8c1f54a91a79217aa547d2630ff92a2e3a8874904192a1eb918808950b005c24c92fe95070fdc61e4a1d8f524cea17bc3f305ed1eae0008a1c8083121402046bb8fda1aea2e5c21d0b950f663d583d894ff1e7c6234111806e044253dc71b300929de3d490d694eb1cdcd0449538f86254a538c7ed330129be3d2953c94d71e94be24a698f4a3362509c711142529963c6814294c31fd4a384a5d902237aa52bc1632e75294e3358c1494971e7ca504a498f525d9a523c71b33e924fe38d893e91ff1e6c47f4a4588ee33b2521c3fd1b41084610897c0948315aca82408381ba020a51cc317336128d6000947e94670004a36434d80020d321a9c00106a50d3e000834e94630004ad24a2f8f061e143c38336945b05ac0b687e694570f1ccbd4a278002503a50fc7ef268128761859704942f0004ab74a138e6a4b92299c7390a652836000950c8dd31fb43744a0b8fda34e249ec7a11279281e38b96528f731ee4c8949ff8f76617a4fbc9f70d3a40424fbc0012e7127be13f981293d30534084858b0c2a31c2020c62d00812766c8183bf07aa2c524e5c37306d6047cc3949c3a98a54541f1976f27c126de1f1889c93631cac91b487b90f627944df806500c606dc29b81a9219d21ee43d8053009a12c4290874b3032282c28f86011362265c97589f29363018c029805100ce24ec4ee89ad13e627342af92eb13264a6c2f486df05f20b8c667912b0d2244024d4c7af00ca014c02780690f0e52da4d0c6f10dee14824a6c7870b551f4e0ae815b0fa521ee312887b12992506032941290f721ec4a089c6929b189457a8aeb157218144a0c053009a32c247ad2532c924c3a460c2bb340922fe0b695c49057146c28a870c8e630fb41f783a506a300041a8470f8e1e05e45e485b317651c3e5cf8b9b0b722e92377c001240505960b2972f2b391b8e00b924925911a4e2778deb330a18145e14689802e5e1a30ac85711be0304006845a8b8712fc1374581806603744194385870a0daa2bdd83301660a1cbac45758236250227ec7bf0e721164357869311ea13ea254c0170fbe4e2411b946088d70dc4a63836c873b1e6c3d28d08872318545d54363806a00cc75a414382da050a178c38300020c4c9f0835107c248f2134c717047a0b8413442df802e1e3c98292ca856b3fd40ca8f1485570aac85d840d21550aae20c99f885431cbc12880ad0529099601b950e838f054c09f410d8b021dbc2bd410b917a4bf4951898d0bde1b7c3ff40d58e5a0a4414b81c703dd01c600b807f262208d43f0406f802e040c90493110fc101b645f98d880d711acbe6846f0d32148a020c1590b0e581c01fd33912c900f61b6895d06dd00ee00b804f2679006e3d293e73131005e08589a90076006c1ce83b726961b8c389803d002e010450b8a8728f65d0454185c3131100ee17183f30dc60efc121801b00021c4c01d93790ff61dc43d299c7117624ec562873b0e1d00f612f8017003609946a6403b803626044c691fd10760e5420d82fd06ea043200cc9890ffd005e15a8a070036000401e803f23ee0f84371871300e20ffc9a5810b05e20edc3f4806b002e03441b1990d003200ec4d489a113ee270c11e879b2e821cec4608989300606542788d9b1295006600d806b00da000401e803f23ee06bc038810b07c20bc400c801700dd01c600d8001007a00fc8fb83e1021626a416f89a0807700f401d8eab032a3cca037c17f072100767998fd105563f6200dc26513fe006c354810b00d601bc17c82a10aea26dc4d8806d007e0104038801d146a2a4417194990e26262449d99370a5e2a7c06a8aa50d161a243d886f118d20e3455485e127610356150801d021628d4171801b00d601bc17c803f0082) (q (ReplayFast.packedGroup 6 0x38164b38f0a8fd31c8411e87e9094e1d1c702894b124226249b0876f28b138163bd876d2ce537ce249855897d30b9c5f44df19bd2265a6f5c5cf269937a638a893b11da1304ce8875e9bcf1eb4a7f4ddf8002199cad54dd9954e49d26ebc3e5250137560b781010d1137461258dcf8cca1ca438642df8f260b7a35fc0010d7d2b9e3a694be91a30454a8d445d809a2b9a192c42511a2235cacb845c825f05440848325025d373608784852dee05e44094dcb8dfa1c1c2904dc18e061bec29040998126026416b4db580a61244b184d3d8b1234f4ab3430988fe0c2429f444d8206126c2a94281838a0b0402884970d0248f41408aa7089936a608496d49b4b57ecb3b4da182e2177252dc3d70b1e260452d493f87e60ee449f4d9b8a56486a6cccfa92076065476d4d95825a07547e64d8fa16e3fdc0c4906a9b0b06248064d81a0fe18c48224d5d8de6201a6abd92f16e5355682f8faf064e41226a9c63320fd353629b921a9a73063c0c58fbc9a6b5a6c5b44cad939232b45e64d2989621d2c2904371809e01441b84d239d9260cc8024d1780a208ac03f4d09a01a06248704d038b2e0dba67dd1eb289129763158a5c99db1ebc4058cd9a78a17da61fc73b0e721cd461f446388d2118ca024cb3833606647e245478a92151c03f4caf8dee1bc402680530a4d32b66578bb8992357548da4c7b8f5219ca638cf131fe206548594c4b8b12204a623c587102530f682d907f0eba4232583c3c7160d272661e89c9178530f63058607175530ee7c480831e3d30d6318862f235930565e68537170d2c3e37c86f12aad2c2636298e28c1b5a84306860b1715297652e860717192c1e11f872309790f6609683d891b322dc94d8177308a17ac37688d8960b1b7c3b785e895f7402ca9891b895eb00041c187e095db0ffc413439585fe0ee41ca49838c72260c3ff4aeb8f5e4f12570d61f0a812b76185838306a12b3e355871c95871e74494892b0ce61f440e7837506991ede11e87b694871cdc11f82e707ea0eecb9f897f2afa255cc8a46d58f5a0bfc36a42db8e9a09541fe820b2a0e290cc49809305b52af603d9480956b40bc25f8ed095473b2425f9004953308c411b835095271c8c9374a91819a0bbcc7e4a7d87ea49c48f1950a94e7558c64887ad1a1d295612697e6949f08cc117829093db03f413c89c3aeb25efa445c0f32e4d204e0a985c92672071a3b9c6f70dfe133cbac97928ed719943d887968ac72884303944683a30c4c3e187c113e62ec40e8856317b21dac1e883b716ae000455d476b8f822ef43e081d12a0e2cfc2b18bd910261dac3e18bb12fde26048e48987120a262449d87bb17ae1de43bb881b178e2e8c3b980010f622d5c5e7812d1876293c2bf47738b9e263441d898912760b8cbff99990835158e3e081d12a0e2cfc3e18bb113e6204c3dd8bd706261ebc55d83e5164a2ef43a287c10ac62e04bfe8bc714aa206a2b1c23d09465fb4391889b0ee507463e087bb17ae0c4c0e883b7079e0f4c44e8b57164a0e0c4458a3503ba078c106984283a305d43e187c113e21eec4f687790ed61ddc4e18bd90ffa26048e48a7316ae1c4c5d187fd131621dc096856303a129ce3e187c11762204c3dd8bd7298a173c5de881b178d270e3e087bb17ae204c4e18b570f5e53bc59289c314e60ff41d1965894e72e8cb6f94f883a31ff44c58877130e24140e8943d025a15f41bc83770342067424080e52fa9204e3dd87c30f822f5c18987790eee0fc4409933114e61ebc5d88acf156a2ac45ab83b7076a05d45de85eb123e24944568879174629e645a812d32cd29ce40987c117b20fdc59f9507113a05d41db8bbd0ed61ddc5484a5b8ffe1ff436d876b25a5206e3038a2110364b0c95194e694ab472c8e348f591ea512ca064a1f9242249497e8a1e94a31ca4c11488b86160d32005c2132b9a215405f80090016222a526c4f7018928fe3628a258f621f82510c607133251221cbc77f072d25fe11f873705ce25fcc43467787e619da50dc4a32cea4f2a50ccbc9142b004c5cf4a118ee21ff233bc3bf0ced198e112866287330efc1cc92fd021626343b787fc9393180c5db496ba3e65e0a49fc41f269225aa418c74b18c64ac423494d9041208ac2d3878d156612e4a2f8527093603dc03f920f2bba3ffc39386d88b4f5364958822b041211a43a58c6315c2169cc88814702ce2aa457385268be30124418821089e317c412187e90e261cec17187ff131226044c688a11276252c8fe883b2fe60abcc9b8ccf0732107c20d80e309e2085ccb748eb816e02e401294dc8d2b1e9c61d410d8946509a00cc10d13ea00644eb432fa1fa43e434890e4803327b447587130e6a00dc01a80190f4e0f44a4c86791312261c5618947127622b43d88331065e2bd41ba82fd0ef229e43f086a9199e1a5451f81f507fa0daa00cc713006600dc49f83d505ce099c44b8018927f23ac52a8a1b11d61c4c019803507ae19e43ff8ac313160ac443b8a7902ee0682475c7a515d650ecbf7487581fa154a41bc4930aa51a1e1df83f524e2264c45b88350ffa1dc48f4467587e658ea086c9ed13fa27d408686752ffa00cc01b86870e5a1c9450c8a25127e2882343d7fd0f5e20241db8875143228843438a1507c620dc50848758f5e2024bfe8c1b2cfe275c1db868714e6) (ReplayFast.packedGroup 6 0x43de2fb9483217143be24c8558a1db1d44a5f40d385c65fca04bc0d7012e034a167c6670cca4f74b6340978ea20b3c04b50e981ea01c2873c2f3255a0fb2872cfe30eba403a71ccfc708323faa6b1ce391ac5369eb758da6a1af434c802818920fd433e85390a2a173402c86f8189211142de61e909d03124012364c6c900fd0ec61d883eca14f3f8c0c4905aa13b489c851508f967614dc5984339867250fa7ded857270205fc5548fbc9dd71e541b74eb79dd6423c75b81991fad3bae84d8eeb03363eda84cc2e7163542460a8800aa11f06540cb8efe93c31be44f04fb1ad56526a7d2d6ab208112d62768029096a51da33ec2d70cfa2782773c4b501393b8e7718f1103164192166cd17059a0412771c18d1dc5353e6a78ee71f61179e7d285e703163ada773c1951dcd3b860c481951dc14106379870309c53cde1d183ec954b1e4c3c88aa486970644820428d869e0d2c3c9828c9c973cdc725852b171d3ace0238eb2a0e74f3cb51505f80fa417a835c07700e61782831c49d0dae417e03c85e0a093609ca8485e09f43125421597ca951707145454ec3a666139a71dc28526cd38e69c18fad03163b0a4b6c167203123be4b68e391c7623bc7d04fa58bce3e8a76bced7032a3e9281dc3bd07ae2dc2763c1a916d1353e0c4818b1d8d34461938e249a0b34446ad8d4f1a093b8e0cc8ee29de73bcc0c99040a05b4bc46e0501f815a02bcbeb501d8352279267bc6f30e0a0a6266ac275050e1c32665cccb19ee332c2958cd4a0331fccbc04fffafae02ca7f6cfed0312418a7a9c6f7292134be3788d2e99bb1ad43578cdc9e633cc47a9428b891e11c213bc27705153bc60c78ef09ff71cbc2744ff7820a5daa7f9cff3081a106485c4ff3a23e103c8504ff1846a61f25f7c2e717dd3fa63a882d49fc32aa42904fd987fe54427e8c2e705c62f8a146c28d2f91228e37b88a2991f1abc35a8c8e999b33345e44fcd85c624fa7e4d9c50ec9351e7e48fbe937b3edc4de90989a87351cc728d429f93429c19390909ec3012c02480451ec13ee613e82f29f531c94c3d4ebf806a00e40198ebe86b30d643cb87051f513abe7578fc89d67012c7594f9d81b63e743b44f539ea63e640a88fb89c973cdc5be4a6394c614bcc9343678d9e0d9a35ccaa90a390d9e1b386b9222a0d9c7254eaf81d63aba7e4ceaf01de039c7784f898a3e123c7c44fbd8126148a7d3cfa717a21abc5e74faf891e4efa7d4c2d7254d3e9e35a944c954b04945524f9d8a1e155a7cdcb5106f62efa7cac2e71641001e17180069f131d3c7c1c5230a3e12dc2374f1381d63c4a7bdc2bb05e53b7e76f8f129e6305547984edf81de3b7a1b3c2210432087c1b390ee9c973dec1b3c20f06ce392a7bdc21b044643a27bccb7f0a6e2f122c0c581265e561a7bbc051044e01fa648d01d097e407a61acc3519213da60ab815922953d9e07480dd1f113d8eb6c8bc89eaf1bec4124f5382ae05540a690169a83390471f87968d731b0435c86b31a813d2641286229e8b3d148db847d23313d162438479234d3d06116823306953cce7b5974f225d3abe75780e501da3c0a757ceeb01d242723b4c7691ea603747754ea79d5e3a9c7994f378a6e14bc5ba4ea781d2038c7534f339de203747ab4eaf81ca03b406f8eae9e63056c0a78f9a9e5f0134078807e9e275554aa78f669d5708b411983508ed3039406f8eaa8ecf1da436d87669e1b1c4c3cd927a9e130b9c1718bec97df0b8c5f74be585c62f92780c1511f3d3b9616e8ee527513be63a68c629dcb105ca954e9b82aa3a6a04bc257012e0b5276fc0e11ead3b7636b884700fd3b6e26a97529d97043cb714eb584322112759c0451e813a9607080e71d4d3a6e0ac814d20313a460a7815d1f39283e17382e3141d249e02589269d170a8c1538f309cff1ec48fa4e7d8e5a5e4c14a4df98c561fc451b8e7d0bf237e273ec7f10c5639fc3f8862b0bf239f2740c48f0b3a059c2f14e7d8c6239f2569c58915a539fe2fc8e909ce705c4bc64e6b90ca5c5a734c7f30c45398e379870309cd398627a974f2bea291272bd203000238b205ac27f0169394e7299111043243b2729c21b043e439a725ce4b1ca6088410991069ca7392c87f82172229392e10a8223043e440a723d1090426445a722c0a7164d158e2af856292db38e40cc896c999b14dc2978ccc9c87029ca804e3b8322064c75a4e39a6b63e9a005c2a5001538b62cb83649c53062c0c48ec89c4f3b2c76f8eb31d4a3b74772847713d313e44f44d819b02422a712c1a916a5326e0968b34986306a45904ab59d563ccc0c78f48954711e427989e88887643c3cb435783665ff49dc87af0fe2326c320864d0c964f3c411882728b61f8c3ef86f10df60dd4916982d101201dc06d80f901e60d5c9ec835f28fa4e1c3cb90110cda5174346833d15da38b46188e291c4a389c55a8aa3097e110c78e4e299c524622716c0591c3a38a68d69005205e110c8cc4c9b83661ebc403880b0de21cb441288230c8a1f8c1c18c9a98cf46c46338f2699370ffc1f44c67897e463a618cc671862612464d4e279ef641cc7fe902d02b24fda712cf21097e4632711cf6b09ea44ba70ecc5b09ee13cc7c14e199d6213d478e4e179e7e13d48004e0f8436087c8754e079e7e400480684f91fd63cfc7d995771f3d))) (q (q (ReplayFast.packedGroup 6 0xa3441186fb030e4c2c3f981e30d020e0c56e86bf08561bfa2a8ced1032a3e7a0f1c187051a4f3c0f18fb915b9078e146882728fa0a3441186fb030e000475285d9203239cca2d86f10e02175c0f183ed06ae4c2cd0191350aa200043f0882315ba0c2c1b782311515078e0008295067a078c0f486d30fc13a960c3828d10461bc491a95cf1ce6061c14688230e021bc4a2d83ed0bfe3b8414a849d27f539ce1468aec8aa31f7485b4187851a4c2c41185511ce6061cc30818111dd289638998010ff9061e146930b030e15444118681092a4f3ca8485dd2ffa2bb41f546ffad52566451241878aa20a3441187010de2061c14b930b1ce64f3c0038eb6830f0a3498588230aa2061c340c6ff0de23c4c27386490d01061e146930b1046154473986f1104e061c2689a03152a42e23b4cea50ed11a069009332830f0a3434088230df6209c3f983a307d61ebc8888187219a5aa2340c28d2616208c2a88e732382125438086f128b653841f583e90be60a542ee90b70d025a52739c6ff0de248949008e731d854896325864f23811546146855124472bb40c052158332065c76451358c92153a866d5ad0ed6620cc82508782aa053c7cf4f85890611f48c04ee1851a4c2c2a791009daf0554703c15b1fd5154670387af0aa217f46b14ecd8a9e421a2a8ce070fae05c4c5185509c4f13e47c24551851a4c2c2a890cd0c964402703cee11de2192432585d7051a208c37d945b26160a2c9e788270fe648546e780db01ea25b4703977926ca51747148e27032a3eca75cced70316062475c4e079e623b047038e1d226a3b3290acee11de2192432590b723eb1f748b2d39126c9373e2ec85d71b9d3bc6844900b031e3c9a770c28d2616153c8b285ff06ae392c760cec11f563b8481e4ec19de23b840c58ec09de33bc47df5165a4024e146555111875206027cec68d272d19fe0d98caa851b19fcbb7828c8cff0a348b28f9d23ea41ac91197dd20c64c0ca3e874920be535c24e85cd242a19fc0c092252b7919fe39487490fe619fc1ff8a3c9f3b45948888f9d0c860a348b28181220248969569048a4470a348fa9165243741acaca52158e5e48e40c05213a29a103c86f51f7a242065488451f59f3a18f43228caaa2cb0a340c0828d22ca02347ce863d0c861fcc8fb87db23ea48267d2989aa3eb47dc3ee91f4a3ef0a34bab8fd8a3eb0a347ce86430c7a45948f9d59501f644028b2cf9d0c8a18f42ec9164a3d705cc2ee51e981be039475850f38f0a5a5c3f050e7a8fa482a84bc1c906e541f60ca8f0a8017428c7ad901b0016425a83bc65d2b593e763e5828d07fe0602552d0d30d173c7c0ca9004851b1a2c14686430c7a2a943f98fa502853d3e7d391be9e5b41f47a784f520ed36863ae9188954b43fc14649ed83124422272c28321cd12d6276872b283e13a4259844e851b1a2c90084b509324ccc2ee8da10e9e12c40b9816d051a1392287c0ad154a408a146c4db09b21fcc74b932b28ca453486f900b13da09ec14690f31c49139625a84990bba05cc2ed92012b9e1a2c28784e52a11143e25a849924024ccc28797551b423e7424c85dd02da480499981730296368427793911d9b3b3479693f72089479e0c4819720d1471e85a904503223f1a811c72f04f61c3280fc14d02ae408a2f3c5e726dd2bae2589818896b25bc25a44e58fe64fb417d95f70c4112d690093852b9e1fcc17c82cf096a5e640a190b6896b573c90082f9059e176c34587f3096a139457587af0e56201c31084cf0e9e5d64aaf870c89cb12d4a9d92012b9e0be42ed868b0c4243942fc874f09621484ac7901f000e44da25ad5cf24020be416785db0d161fcc25a872b274e18843a784b1241e139cac78520896b573c90082f90d16480431090e50bf21d3c258849d09ca12d4b2d50e58bf2440285bd09d187a42dc0c490e4a35b428c20791169f3b3e74752c0eb1d49461602695f901162a928bfc18f03223c528bdc72f052d44d60c4912b832a3ba2893d03520421d74817511f8eba45ea789c6f132a93b7e7898ede97eb0ef41e783d317e9443e070800aa123038484850dd8f5e537a866cda106ae1274843c5f522013c96bbc87e09dc703ec92d806700e1373e038806705f11a2e86e863d0c861874792868b0fe63b8c866905f20d602cc014977f1b9e1bec8434dcf8166024405c82510fe6373ca6b9101318e0a1c7d38e9331ad433679290dd0c7a17643f990b9219a3a5cbb450dd9e4a1a2c3f985db240243742ff87af1012537c37980b9028623ba87bc8210e194376310868b240243bc79287f31dc65df48169087828642e2405c7af10153c9632294829dcb3b949d490a3082a445a779d0df22d606348444ee39dc63bcc8584abd81f601c2345d0f7221e05b455e85db0bc2191431e9431093a125487c813900020d1c3458fa721ba421c0c58f24957b443c0b690f72f2e43dc55e911f0c7a4402890cf0b1e561d7478f511fa1ee176a88ac96f08d5353e9b28fa71a9d443e88790f7222318f42ed5109a2123f8a5f3d06b20be2f9a887d0f70bb6191485c4abd8932190c2f1cabd0bc54426807875d2009441e059828f2eb143de87b910702da18f471085dd281217fa883d0f70fe63a5c0a1510380020cfc3f05101a36244dc3ae91bea1ef43dc87fc6450c7a42e287cc2833199) (ReplayFast.packedGroup 6 0x165c2ce843323291a5e504869713e1486e9cd8be0a413572c65550fba1f60c9c80650e58236546a759ceb309d9045e08b81b3243648a48729209307d48a6a0f94a72201489eab58f96a437045c24c81b30bca48260b9993094bb1fcc71646938d26661452e8b98a3e71e6cab94a8f8e6e2a3a4e5c795139547861139290a28f1fb4cd94a4d81c62932521c7151485447e38999d88723184c1c84a3b87fa28ea12ec09504b9421e0a695eea05b40b48044e918fba5e8a545c1551d211dce3838772888f12cc2234a4182c649120f2c6cd03c908961128a8a896f12dc52046e386e21b8a050c679014101be24c806e9b5350cc2a94d1582da5d8237bd47d2171048688f9172822f04843ee81170dee439208bce991d2e048408b87dd1a2a17549e085830286357486f900b226e46fc818918f210e00d411084831b52219407580471065045e74b81169abb0d6cd0041178baa4f0409087db1d3232ac19f81168def04848a381210fb61024d0186f70de235743f885d323c21e5c19991ed03c547862c985952c09048674b81211d32050a8e3d39522712c063128b009c2b062c6b741219c2a19fc8e3808d23c2565403a82cf2dda248c04691f30242615c5599600a3c3248c20492090fae43928e3c67f19f242e27f9c08d1fe546b632e9876a3373e240c04e49836642e270ac5d5278264c2688ce491bee36ac6888e14a32b013c2cb8ae2a2c31e541b64eb7aeb23ada0f3c59703cd237686588dd2185451e3ee9100a283012c0228f7ea26b0f9cba34239811603c479796db2e8e487caf18238a25705b4a9883e72c49444e84e8c3d031644826aec7851ab944463f88142a1a31bf438385269a571ffc3d28d2aa1630b5c350846a89175aa4245856b0b5d42160808556a0ef1254be9506389ee46c24b5cf2720163e44818896b12c90aae15591ad22450c66362831908d9412607b93329fe71fc41f28ff2a047147c9aa90098e061bec2914ff3a0ee06127c4c7f529693d868518f5b01c2002a7a0cfc71eb6406c87090d31546432a789c7e1274e00041f54da1a32636848944efb854a3bea4f6c9ed18793b863f895ad011a5f741f281849d9b44c4279912e9d6f408c90b4c53a36a314c89c4eb3a83e125425a99c89ce713cc27b8f38859764cc339425d85960972615c3f707ea30aa0f6c289243e01d40f64cdd9fe6444c8a0841121510a3666e828c9c4f560ca9d977d2e8e12c4b2b4e07a4e649e45114dcf8cd2199c38186fb345910568b09147082a43425f5c2e305ce2faa671c2ef05da01fa1a5cce306963f0c0c68fac8697338c0cb834a99c73fbc858818920c931be84290090312436a5f3c7133395138e25889a109c5294625c919a83cb07945284afbac1e1d924b6c7110e2e2c8a43ac02703962642304d0df1e4e062c84445e3a932501c8e9428d99c6337a145c18b1879061ecf2880c823f389c8ca411d89aa20da00cc28d1046006437d87f302850066146930b12de0474824811d00320a340c38c6f2e92178c89a8e72823b178c0c3801902ce0a346378827029200b41a2811d023e0094015974912de5b6c89a945b05161fcc411876b0df6580c4b687db06d23d8485b80fb016254d417c8fcb041e573c315973d1e8a471c5f391e71c0d178e00c85e32e9242e22f1c5e30032061c07d8167035d178e00c8167225660c42f1828d225600640b3882330a2632a2f1c18715f6182424c85e3277221d2304cafb051a182257dc01902ce061c14687f32616208c0a486f10df6680cb018ecd0bae21d48804019851a00649e79049030e00641468dcf15f52f9e78990d695f7061c57d8be7051a4f3ca2d84d92a763e247704ea5893a4c325f3c01917ce0a3400c81871b9e0a3441186f1030e2bec00c90f90f3217fa57dc18700324444d03828d279e03ec63785b105f23d0457d4dcf8bb24f3c07d82f90466373a304cc6f1d490066146930b030e182489a9583051a516c14580190b623acc83185f31d6d418e146945b1dc30a2c9124eb3830e006490d8eb29d6f316c75b4eb3830e182489a801918de0a34739d45b20c642da304c01918de061c146945b1ce6182424c8eb30516142428591e1016664742ed4eb3851a4c2c3048499051a061c00c8c6f1ce6516cac1855320c613547704609803231bc146945b0cae18248804019830e0a3441388230df644ac9859135244e0234ac1945b05163acc1f893cf0f8e48a400c923524662e5c59983d709e20b8c5b083a3223548d63f987af313548ce0c3828d261644ac89a945b0516560c62d5229851a516c985828b2b06489662d9224a26b136489a5227851a4c2c0c3958318de516c14593cf1c3b387459982e3219d387670e90d6a44b09cc5c7512b830e0a34637911110461bec41387f3011a05fca3e95ad0fb63b92888d0b918df33e40c34c5b9c3a31bc62d4dcfa79e175c6e78f77219b1e241b7501987da0fac144835095f7437c57d819722d53c4e70e98bd01da038c7ad4ee1a01646fc86f91371f2240c48de91a11f0a03ac4f44ec381c603bc7b54e7385b203f432b4187830e2f9c7398187051a516c83185db0d02192465545e38932178a75bcb97172a2a745c94ea58cae176a739c18702e241ac0d746ff81ce03a489842b5856a42d2340d1f7213915be9b2842b9c5244ac7d941e38ade0faa0c3c18727c2)) (q (ReplayFast.packedGroup 6 0x574c065400b822e00243eb8325001e135c3ee82312ba2002c4f8892305c20a84c058509013a165c8f68add07d1027611580959dd616ba005c117001e1344ae88009045601d403387d7064a131c26b849d2ba61f742fc87f1012a094c3b48f312722002a04ac59d0b3610cc04a980f0139025628280950865003e00487d70baa127400780c90156002424e800f0da61f5c2ea811701ee013c2cb859b0b3a01fc2fc94ab0fe2079c8f687972b520fa40da80af0542036408240f78156002424e800f0da6045c19287dd0baa03dc2678f2f06221fc419e85991a52189498188470e92433c28795e90a720b24003433da8b652ac34991c6862317e408b40f78012045c065c32523e9003e00487d70622165c8cd80090fae0c44007859d0b36165c118807500ce045c05585f90fe2079cb0191ed0f2e0fa418a82a1154e10cc26f80cb01ed0c4600487d706220cf404682e0867b045c1888009064a1f7411584251e623b7c00585f9214e0cf460d8e25035238e40968b9e884b389c2fc43119d5e045c00487d7064a1f74798822b01560c44005939113e20b84245809b09ce20142fc4311822e00243eb83250622024c1704325a22217e2188d1f500110a6e25893a28197032c28f40f781ee0a2e34990e0819712c428e95ed0ea64f8cbd040c985c2023418840ab8e4e002436687d70baa127408b80c909be3cbc34682891bde02ac170828b0b2e167422380ca851700243eb80c90d9a12742ea8727022e137c34682891bde02ac17084d91e5e3b7c26786c505360c941b185f90fe20a2c7a0833d214d0d8e2c985f90c4a1fc491086bf287d0cf61738c308537045c2fc87f102860a6c00390ce853760642cc87ce81931c9c00486c50d9a1f5c3ee85d5093a045c14d804f0b2e1674007807f088e032422e85450196248c1708e2d3016566c16887548197165c2fc87f103ce47b48ca91a907d103262ea804f00fe04142fc87f1232a032c064429b80121f5c08b849d0d8a0a6c19287dd22ca27c4170802908da17e42d790e722c10cbe302891a864b3454b958a650fe600b4580431185c2024c7fb42e19246626a14dc0090d9a1f742ea849d053611742a28d1700fe5eec798901d1ec10a6e00486cd0fba045c14d85f90fe2050c8b2429b8fae175424e89f112462b7cad68105019605fa145c7d7093a165435f83188193165c716919514a6032404a87550dc503de34980f6801f166c00740f79e52062c845400f94ba209a004c0f70932045cae9800905365c2cbb293bb0ab21344a6c85f927b63e9c00790e284a7144426884b709ae12c42fc87f10a0a483c04a95f714c2094c559803107d20c4409240f781ee09be2fb811681ef03dcae5910904de571c84e8155006a00240b399471d02166c25d85830bca11d450c909d18a637e431895f9226246dc8c491991dbe0884030426f81ee0024ae59765270a1a0207bc11701ee571c004976504de44ac2fc426fa13a17e44018ee113d908e60c78c3c81ef03dc08b91210b260024bb29385051617e40fdc803233503de89380f7022e137c25d80090b06571c50c8c53213a053c0238df90c6257e489891b723123b7c11084830072018496b919910d6123c4b2970b221103de00491212eca4e1450440e7b39a2f72004c1b3001102a64b2861510d500262ea85d3022e160c00485970b361674054909d01ee440c84e95d3097613440738769217a0d8c7e390e32146438486590c31eb6088427c806102522372073d09d08ba083c82484ef06c63bdc7e390a32196430c46e80e7025207ea07bd0ef0a9e03dc86885ff0f5e56749d34061809620fc03088d511ca08e20fdc04b153502a608b80a9001216742cd81fb21de153c07b90d11aba4e9c2ff41fb8ba6045c05495d3220600240089103001e03ac26891031d7e12ec2ce85831f0a08840fd8229009620cc41f88db11aa08e4132cf1b032a3ff211cc4252b2e117a114d001032a3c720fdc59702aa3b5c6d987db2b3902a6004859b0b3a045c88185d50ba6160c2fb8f452212055401a8c5309761a0426f84cf1b4202a48988ecd227644bc0768631064a5872054c4bb18a603ac05491b7234e18c42799452815312ec7a282210eba3a148cc804b0d3e1094419883f09de316c46d88d504723cbc22f9377045e08a41974009822e440c2e985830012427480d95d30bee13441b180471dee3f1c87190a3218605344b2822101ce3e3a004c265022e17dc2e995d322060cf40048011a0fa3f8a004c4d709a239fc2e991030b06574c004800f9e560654807400981d6053c02395d309a23afc25d822108563b247fe8483108220fc419888d109a2354432813f0012003c00880a904de110412f82e11f9e1aac91e81fb1fa910ae0a7804712ca065443597c31e350cf6881855084cb440c8848035224e053c023858312ca21ac432842b245244c489d80ed090e20cc1328217044643ac8829117067a0a24b46442ba24e160c08b9103221225944358035029e10ac07591f7224e011c49391b721fa61dc2ff87af1fe543f626f84e11cfe464cbde821f0432454487e833d05125a02493c2210eba249c96b91990906368426f978e8857045c88185d308564274ae993648857045c88185d3216e574c2155103a20654c2914d12114130a2cbb7868093e3164c2fc87af23350a2e145909c8867) (ReplayFast.packedGroup 6 0x584c16290f9013a14241f281811ac5027600482c521f2034404e96130fe2050c15c85930f5e466c6b142c58012034421582b90fe209bc395845d07263aca15cc0d10fe2027440181430856164c8cd880500124d442cc85f70572142418c828304fa0cf4c63926d1a9d0ae600480d1013a10ac2fb87f11006050c863859323364d442cc85d30baa0ae414183e5058a3c944b7936524d23b1c0d491fa858b03d40a182350fba25bc14191a905f2018c162936501ee103c75c42c5904238ec2598ad68573201440187f105e60ce4956875107d2209419982b9058a4e9c2658f9c867308b419c4433848612f2215c62501390cf62cc8593093a3a9419e874d0d4e132c15b8fb086e36794403433d846a60dc346879704fa0ce204ec0d10012584c04e833d06c7142414183e72a6232aa19ec0d10fe2050c04e80092c26079c87c8caa83cf1024068409d83ce002428480d107ce54c41f282832c2609bc0c08ec1013a286218cd509304e17920f3c0d110061fc4137800903ce4e9c49c8319279e208c4138fb91e4a3e8433843198bee079c57a80d1100600242ea85d303ce0cf4402831906c601c467183e904b247b4a83983b08623e84b42436393d61c7a18cc0d103ce4e9c3f880092c2624e40a182f307ca0c620f3c5f7001208d42ea85d301a21fc40a1961303ce0f8c60d82f31c164f3c18cc18105c31a4c16fd3651b0a422a0f3c0d1100600242ea85d301ea09bc0f393cf1046516cab295ed248e48920f3c0d110061f7400482350baa174c07a87f102862014b09826f0b060cf41b1829d05be4e5c1708adb1c160c6475383130ed6165c0f38f4118b610ac5c742e186c600242ea85d307d20dc467142df8e9a3be467183e904aa0b7c38683b501360b821b1c0d10fe20024b0981431f721a4c870914f21f6389219ec00901a21fc40a1961328fa1a4c161cd09211503d602690e881a30d8c00480d101ea164c28d851509ca17e419e40f581a20d8c004961304de03d4d0389232ede60443a982c30a3a38ec2ca84e4858712c428540f58bf23a64afc860881a30d8c004826f0b0603442c9859b0b3213946e585f90506050c21940d186c60344004961304de147c247859d0b2a11a423284e5050a0a0c13e845f09621f3c27395090916651c8e797cb03ca1f7423540d18012584c1b196710a8a03d416196f3268657e48f080d1080a08cc9588027062617e4904803c8a8b0d8c004961309de09bc2c185450b26166c2cc84e51b9617e4141814312d51516277858328fa147c2fc859d1f2240c4844956b21bd14e623280308a233d8c29b828c858f0b1c983450b8bfe32aa272c3ef14660fb222ec7512aca47021b1c5f90012584c13783630c4a13943f981430a1620948e0845c8a1717e4a3e8d6286c717e400483630fe613940a1867e8a131b44bb292f30bc913ae9099176858b0b1415e86a6884b3e9c212445f8bfe3c9c655816d19fd11762ff87f3028632aa219cf91234246c427a896a813b02749b2442b8c6240340ca8f2886c71a4c8de43259c2e065470c42c98e2649f46b542a18e264b1a137c009093257247c684b104de1fc439582a10a2238ec7bd42a1801212647c695c9096209bc15087f1064a143471d989500ce0b22192c00909323e34ae484b104de0a8408183250593126416484470bc90c96033805323fe0be215cc2b9058a1c32150c6d12cae5422137c2a1001212647c681030a520edc1b1978b064a18041374325801212647c68363054257242588103076e0c94026850b0a2264e421984471d4a17943688e3b30fe3e9c751432589323e34bc596212b9212c421581030a520c92137c2dd0b6209bc5018be117962b2467d83f52a222dc2223c5d500dd10ce95886a509d50c9608b82dd0b620c941888a0324362b24870840f229d10ae234874b0a4d0d8e00484991f1a040c8f092b10a520b742d88362884b40d4871922721190d8eb3883f1076e0c9219ece991c750c9608b831124362f8467d8bca86231c4cc008d6a8543002424c8103009e059c5648ac505424e9c2f242c98f5e1792150c2a1001212640b3804f02063ddc5628ac90bca4d1c78942a18b3a166c00484992b923e342588a41054259c420287f51cae17e437b42a1858647fa137c7130ffe26244c5893b10721d9431a87371799045e39b873517b5018624c87850baa005c3f04009822e002413796c709320a84ae984510072160c6468061002a3a846e38db11bfe2b542418047029e3102150d1032e150186004826f2d8e045c64684992ba6114401c96ab0df61c0c2c1859b1842572cb0284bb1c7e3a846ff8db11cee03ac56a8f8502aa0182137c009093a5a5ca5d952c84a7443415182a71ec9079e8028c3b2cfa40ba004c1b3001102ae0559052820b48ac1f440f79ff23c640c7906e81b338147f140ab9e06063c7ed400b900617e2004c0ab0012002cc1f816702e6336a065c6f50e0e139a055c1170bee0024005849d307e01e436b811701565c2c21295d3294e5d9426f84e1099e0c443f888031d6e1a3434c874d0e960a241b18e1c819311a469440ab80121274005970b307e05cc8b2409d8c6236146c04095a1863984865400f99223b3a005c26f00121f5c3ee849d022e02ac00784d700161b4c04e89f112460b84c05869b0d3202542cb919a813b003c004849d022e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb60c4832c805f00bc23742e590020b92684c3ef05e62fcc88d4a1b82ea286a35cc5470d71341e39c86af1a3933fe1eb93e499f758cc56e4ce387ee4b6a63ac7a518e90b5e3a682d6871304b41c44cdd81d262f266dc3cf344d19c63e186110ce1332e11f98f711224b148fe91dc99670fa49404b0789462c1c1e385f080db29f4a85877700d9250e4a1929b33d932469518c7f93322a22635d6512fd92a6e49292fd10f2247c45683c3153512963a184a483c71ebc0f14a71a82e65d2252c177094e184c25241df83be0732374c7bb0dd1296eccb99368be31db42f846b18d6221424c2c7c30c224fa24bed0b51e2a062c834490b8002242a3e2cf2722d6066c80541fd8f8a07f2069c24307e6034a485c2c50fc51df6a8481388ef71f0c308856514b51d6633084328e7f07d4ae046eb834e0694c5e44a5877a0d06252834114c908061e5817704020fd40858985249e0e5a2f8c77b0eea1df437585ee8b2322ec18c458d877a657a299c7b10fbd14b620699748a034844caf424988b21cfc3e286610aca183c25385f11242247c47b89471216140427d853312fa16342c887590a5a1accc128a71228e215412480be92eb45748ad8587204922aea62814327c1067e8fe83f33342067a3eac20b2b8117c630787d48ad314ac76045678f425952195c6af0f7a19843f787a106f60bfcd118c6b311225d42b38569116e22ac1cd832b0492091c2f84c6b8f42593231dcc6b0c750e5e1cb994a8c7705dc31d86df0bd918ee3fd8981258a05dc2f685eb0dda1dfc31d44f187e613c263cc48710a131ced0e896124fd1aee4ca8993294a1aea638d8ad06e5310635a871c945745a4815858722d9224e4ac8963116e224c41d8a2a8dd71fbc37547d582ee1f520f1c1e3101530ee3578f0c986b1e6c3898737190d30c60bb93b698431ec4b204c1582da3eba585ce2926d12c166838df696035bf46f64af99fea42d40c4906895bf04b46954ad5a71e428a54fc0250166182254dc2ff14f2542a540c3e5150129961fa96b1258529766fd8dad032a35c2187cd991a723bbc0c48ebc83bb0fac1f6830f03ba0d42529c3a319b928f651e8c7094830044851467b8cf645aa51eccb31dea065c7624581808a1602513d0591e0e063c7ef41218242448a504ca09220e02e2504c4e11d6d08e68848239224127c65458e9b1f8127b610a821f220927ae8f480dd1eb525ce22884351cc516f603d80730aad16e6c4a8e31046b08d43f245b38b7216f42d98c7e8b7331cc2dc8c788687293c1488343071918b6316897292ef354c822462d986a18b24b9cc3521b1021604280871d61249e822862f2115246e718938891cb095c77348dd8a3a60a428f48d9a19a1f8a316d0e10c5a434a446cb0b2236102c8914841a2da105c89c481b8d6a289a3e8c7e70fc61ec4b2244d389a668a23b4c07929d11bde0a986f68deb03f437a98328def057c80b46f5a8ca56e2371d1b9206216248d046cd8b1202a235fd0df03323c9a33dd0df032e402a0f0c67b03c2475a34fc7531ba11a3607e95948d0301dccf5467f800256aa16ac6f905a919d63dd89730fa119c639b87c88c2b128cd0f459587ea0ef40c145938e6e4eda2a8cb6516f2290c58e453196c62dac21e8b5e87171c4c39b8530858b0e2c16245458f0e1f7a28dd0df237218bc8de4515894e2474c204511894e2474c804091ae8e02dcc1980910a45142e8068f29032a4382272c0cb2bda28f225ed08b1e52063c80644b987ee4dac60144b7896e12e415182a71d5112e677d8eac896f12dc0c784b905460a9c7a344b99e960a9482544b79d163f4c1528f3489173cfc1528fd487b70c4c1ed836c82e705cc97043db82e65ba4b738a9f07b511968bc840d229d117e0b6994688bb114424184771ce9111e0d98d1088574bf4bf44393809a014c28f43898abe3d7a1b1c4032c290cf61fa83f7165d0ce61fb8b4286671ffc58287fc86330fccce342c5871201fa15cd29d0ffa26049628285a39225da038c8d907ea01c2137c2ff0d7501c64c9881a80c3549c7934009801201c4b09806101a3199433392d101a237fa030c06100e2114421a8009284209bc9f689391cc509be33286671d0609bc28892d084df3a0c22884350cca199c3c285d30baa03d49cb902d1c22332a0f3c35107dd018600480712842323467e8451086a19943338ea11c2237fc03080d183523d8a030ccfd0cca199c3c28061088e014c04ed1f115f101c604e967101a20024b09807106c60274038800901a209bc2e985d50f5e079c2cc80f50f5e268440341e783ce03443d785d50ba602743f8826f00120a143a99077096e03d43a990230a3e148c3ca805309722b8a142c00901a21ebc03882f3050a201a0f3c1e700e3027406887f1001201c428483192bee17da038c0d110060024b09809d0fe209bc2e985d5028603d4038859913e217dc5758ee305e60f94202936501ee55241fa8ec680e300242ea85d301a2200c07a87f102862014b09809d04de0edc15c90230a3e3b8c7dc82f305fa11a423283e500e2112c3469397274e0dd45528c151ef2423c4e8867516d901c606885d30baa200c004826f01ea027428f805300e201d43f8880505720bcc1f2846508d216747dc8ee30962139cbe587dd080a11aa15cc5f709620aec3e7409d857203443f880090286) (q (ReplayFast.packedGroup 6 0x189c0d98f31073e016c1f7828f0a061892313c05b07465d5c1ed4517873e5654b749a0700b60e8c0d982aa875f046c0bf439f8a2e0e7c0d98d751bfe062c6f0439f873e145c02d831323b60ebc1f2950705e606cc0038ad4873f06cc28b8ee300b6145c72481b30c120e7c4018f5e873f016c28b8e492d6a541c3be805b0a2e541ca7081b307de18241d0839f1c921fd47af8627005604da7afc7f532c9189ea9892030f0e04e41b785ff00f601e4039820d0e5e48dc3134f038f764b7a6f6ced1202a063c7cf47418e8262fa4f3ce7513ce4244826818b1df9145e0d980d10a2d31c6b788d5b1bda066c6cb45178a2e06cc77345179e06615c02d83a507463d7c40185170c4a18849819221255a1684520cc7106d9145e02d8f5f07ca3c0c4018805074a0e9c0d987f51056140c7538f6309625b7c5458a610e9e145c17986231482431cad88f650b423e227b2c1a901513d8e2fb8f028a07140c2868a8a9ebf17e478146bf8d7e45aa7aed25f17cd3d5e0988caa9e0706cc2124ecdad5a37da75dc4d7098e2a2a6e9d48f0a413356a748fd897cf2f245e58be717991096b6f8caa80b7016c21283e9030216f60d98e3915f1109602d83e91eb9016e0c081b30b7a016c32e8c651ba637b40d48d3480b73c0c7ab872d1d9a480c2de81b3101a537cc6095311d7604e403d842519aa18844a6846d0e92016c772497792ee420a66ac1b30b7a3d5c7818ecd29be3aec2128cd51dc910967ab8f030b7a537c3c38ecd2a62482c7139203084a18927aec1b303023b8a7abc1810b7a06cc2fc8ef29e0706042de81b31dc53b362de818103662be22dec3eb0cba02f42de880332ca3b32212c4ef030206cc31185831e0610927a5c025026d3c360bb8b6e9d9b16f41f5872d0cba02f40c081b31d9a0a0c144827b1e1a3d2c26f95e914be3d743a48f569ebb06cc31292371eaf1b3c85b4f4b8bee16f2786c4d91e95333675180a9a82202a2531ca6319993b360c08e49836615ba2dec3eb0cba02f40c081b3283e3924a98813900f658a43048f0d04f616f492f8d35187916f6995850d0b7939260c08e489d6706ccb6f867a95f32be47668eb31f8d3d2e07e8f450a1a635a7a3d0bb1ff206248374f4589b2153a7a0c50d21093cd601381ea93cf3d440c58eb08cf3279c33c89fc8c4f189c2ab85ab0d3a444a798d25f14313cae03a80792d993c1e7838b6e99ab1d3c30f8cd49e4b145c4a64f1380120062788cf2b21c6062c8464f0d850638e2771cee312f939167228b829e0f05dc5df4f059eae4882756d0451eb65ddc75644258d9e109266ac28701f639a4c6b948f19a93c0e23485aa9e03143437a4eff95620ed275ccaa517fa3c8475c90d8815343147e38f5b203650ac05490ca9df7200c40284e50bed035690580d490eb21d41064ed787d63b5a441c5f30e56642203ed89500fa220a77cd01f1e01099613290c294c70dec5314ef58b9e532a777c7af0f3200243f14ee7adbe3b12771cee3316a4112771c18d03323ba2770d0ab20c2062c7874ed798ca2be276ad38d21553b3ec068ec49c9b4b447268c969d9b479c0c890449d8b0ad475ed2151dee066c7e34eb9832a401a759c18d1f653ab680d89651f8d3aa68059089032245aa6d1c1511b453a9631696350a353a8e31991532105025682280951eb536ce6d98de303123802731ce631c013a6e3c3878d0f226592745d3890b553a062e7938a9cff00249c54e75a02a062c7684e639bc6062c6bb4e6188f612048c04e57a106062c790405b8fe2197407d805b31ad38fe34e8d249c7304e409b80732f49270e07e89c2957716a470e8795157538c627b93f695171fd49d044e592e63e2427249f1951627c2716c27b051e1c3229cc3930a72147a55cc5ad00a62ae270ec7870b5136b67888dad20c9386639b92b30f82534a2dec5bd027108d61418939046a67da57ec72d0e5661da08fcafd023d382e01a80371f692bf627984f71efd27c674d89f102a63e62241ce2d1c3a46ac24191828097012c0228e0b1efa3d747ba8afd1f01385e70b8e189c5b121471646f782ba1bda33ed5ed0cf938b623f8487231538a623d848122f938762408489230d2ff6242853f263a1722418c66710612fe63628e7e8d932ff45fc860717ed1b1e36386c897f70f5c5fd4e199fda42b26e8d7111bd921d60e288749b9b19746e848e58c663732126c24d1565081610288e51565385e70b818d032e3eaa70bd03d03223efa632c3cf18c9382e02580451ed9381609c81372a6257fa2e4c4850b9137e62ed90d89bdf06a4a594dd1849e1cb46978f530e19372e8b385892051016e07d805b2bd136b60c78fee9b433fac830818f1e1d36667eb8eff031e413a6c2c1692ec531961de83d718c9346e648997680e30ef403844b986f61eec25c48c78f760dec17f83f51a36231a361c2e70e2e1b0a6aec3f719c6472c61742858a5e18e4497892d25360a126a9c3f334151b0e7e486388857063c84143f987f210acce3466f8cde1b0a6a7c60127e90f063dd879b078134e62fb880c88671cec2194d1d99823bc2224c7b10d9611222c2c5850b16409a165c711059534561bd946e9a2304e4b5a90f332c931ae05b99ef0171200684f905703163c123a0d037031a066476a446588ca44e2391c7230cc208f43a08c6a88df0fdc617924b24b9) (ReplayFast.packedGroup 6 0x189c32485fd21f2173403a82ce86b3000c32c41ed8f261994335843b03cd06563c287e32af6000c32c84eb01fa13642e685fc800710ac0f680030c7a11ac0fd40038f0a1f8c001816b032a531409841958f0a1f8c38480038f0a1f7c0f683c7085618ac22884350df61e443798c711d9a34141d1863f104a13942fe865d29621bcc7668d050f0a114421a8c710f2213942fe87df0cd6199432e843b0fc608dc3e386671d5e5a5c9ff8475283a34c4001897b06c2046c2c1817f010237fc425971306b236740ca8d6086b3114401c85bd1086308c4278d6d0b86384a001cd311d5e1bec3798ecd1a0a1e14228843518e21e4427285fd29160e8c01c87930f1627c41b985ab06b218a4a8c84ef020e14940018d971bea3794b628eb48a4b114421a8db71c6e38cc57985c68007212c22884350a4a307c6a284bf160608640018d6c83db0f1c228843503da20ac31e86432a625dbc8208820905707b422f87850fc607b4384c3c70e0a1e4c71083b283db07b431e8e9683db1e143ef8709085607b427583c70bfa143e3c287e30fbe1c143c983b3076a5abca6286fb0e061e2c1f7835f0a1d07b60f697fd235907b621584eb0f0a1f8c3ef83c70bfa07b44158237113a496a415c42b09d617f40f6808d0f0a1f7c3f1971b0a2d07b625d842b09d60234b8096bb13e21e143f187df078e18ac3e386fb0f221994333866b0746681c0f6882527fe5abc23a941d04c634c42d581070c5213bc29280151b6e38dc7198e350b122ff2292c01508a200e42928e131cf20864c5e4525802a114401c882b0a7e62f45fe88fd0432364c46b85251c1920ae6df8c4b1cd92086c7888ea878f1e1474b863d0fc60f1ca6296b48efb40ec72a8db91896394228bc705297626421e3c1810856189c3c28e970c7a1f7c1e385170e1352ec2e6462796025bf46e481911b2d1736bfe865d017116f610c82131c05145e74b863d0a0753141f544eb8cca199c3c287df0cb61f8c24d93fe878f10ac0c081fb0c7a0f1a271d7111ba2356c0c98dc8878f34143c287e32dba1bcc7108799078e37420fdc1fb1bed11ae766845f8f0a5dbcb7d87e2885719141d7d3a50f0a0ebc3f143c799ee27621d7c16f297606ba19dc3c719950b6603480630ab10ade01080650265016e0d9805a84bb3aaccfb405b81a2016a12dc06900ce1732102cdff1b6206240ca8de1340e35d20fdce151bb5025e790842b200d016e0d9805a812b30ac61b83f31945016e02d80950fe24c6204ac02704ba025489a820503f6016c000825b0e5615bc19d99c101921c3c30f976900e61b4404b4095804e0974102800104b6678c39582b7099e025416c85a105a50b66310874f1d6e01ccbc0409584b6009c12e99e3056e133c26f805b040a1cac0fd800105b2025419f833b068e5da49178a5f00f601e4039942f1412208488a40959432009c000809485b328642ed870f342d0ade01381fb000215bc19f833b068e572cce08ee1019228643878583245e06a486590451dee406c84a847b13d6043cadb886b038d097610281fb00b653841f6420583f6016c013800105b20f8c311825b0e56189415b833f0676572c9178205105609741b74205b3c60dbc33f924100a21014575963504090ade0138623056e168433f42b785b2009c12d805b03f6188ccf1800114320256185809484b717dc0fd805b056d025691785830ade5d1cb1a84df21ae096c0768094873f168451942d98bf2016c0fd83b72172182416c82b7856e42e20fdc02703f60f8c0c041fb8bf2016c79b802703f60cfc275431baa3e421a0fdc1fb004e06041f185f883f7009c000839f0636016c013800107da0c346559a072fba62ac4b791372b6207ec92f431b804e000418d839f900e2bf4655431b80b60fb465598ab004e0c340008623218e3cc216cd7470c0218947808be724be117c60a84e2856f23ac304425ba1ae48bc8638ccc83f7431c16c41cb890a38a2064ce5721b102de3848227056e072c6ef820c80b706cc02d8027016e0a0c1f080c9067e64c2064c181217102de02d81b3016d016e02d8026816f009c1f081810c11016e1f385f8807b114421a987731564102013c02703660342013c027007a0e7c2de805b007a634c013c1fb00b603241f2839f1c72032402d81b307ca00f41cf87f52bf20c6c40288032c6a435c01384cf0c4618942778a6105e63b7c86795b10b061fd418991ed218e16847518eac804f0e7c02d80c907ca0c6cb1a81b3007a1fd486b88052dda43e405c80b700ee01d4b748027004a096c76a8a6315821b5c85b431b836600f485c428f93da391a0fdc03d29c2016a064c5f9019200f40d98ef28193016c01e94e1007a0fbc02d80c903660edc300862521724abc28698cb08be3d72064c39f007a0fbc14181b321723cacaa99930807b0e7c02d828f0a0607ec01e8afd291234e4267846a807b016c1cf828f0a0607eca8d811b0636615cc068afd03661fd4afc86250c4634e440480c9099e298401e98132fba5ba4772403d815e49d41d79401292600f443a836e83f7546c09181fa8a070e7c147805b1d6606cc1d19a0707ca5f74b7482aa88d71fd41d590f6851f17e414743af8c4a3c94311428f9d6606cc3138f3100b60e8c3be9303073e0fbc28b80af051e0e9c04687f52b72140cae887510aae5b9c1d7846a8efb))) (q (ReplayFast.packedGroup 6 0x1e141028808802b0b1401e81e7002900f602e801501f21bec320882306421e442d4803d2d32000c22884350f2648b41a782372af2029201ec0150c82508c01e405d802a03e432081252dca01720f3c1632431049607c81692c4a0a0c11b405d807a681c11b403d8f2216a437d882306421e4c3338669024a0174804847319e20f1c22884351a7e339a00ac015058900ee6ff81991ae900560f380152d32005e6ff8e5d031a378200ac1e7002a5aec313401583ce0b3c00a80170076000c38287930cca1bcc333866b046e54d4c09835304be0bb411883232192325c01e8dfd032e36ba118c2330f261994335953506a608c2176c0032ab50b3e31381e783ce0b12131c2332aa5044619f811083cf079c7108261ab96244411b41e78f2608dca1082831272079a11bc0030cca199c36796c6813b114421a86650cce384404e4231a4b6227437987851012114421a86651cba36c470d8e1118c20ca464941fb9bfe1e143c887931cba105c6a041edab9e0bea0cac5cf00110586710969c82231c14379969f2cd5015670d81111c5500f670481111c3d00ee228847f090239e200bd7132e31000e01d801703da07ec0b081fb03da00f400b8003032a5dbc02a41fb802e07b40b6803d0932000c00485dc83db00f40f68c710c4e603472c8df7032e36aa0f6c017000600f424c800903da47ac76680fd0f262c149da8351088d07b60f681fb14ba005c00180090df6208c65641fb83da3414a3e80170006002437d8f4883db000c0ca803c82c35dbc271410782da03ec1419624807b041c01e8af503d9041e00b80030f221c143338669020e058400485d30baa31c431396bb0b5e11b4816953b01e25d1c79782ed2ee208bc7174161820e005c00186fb104607ec1904107802e000c379810700121e642fc867a820f000c37d816118e2041c68241618f0a00f43f08161002e000c0c086210c464ab4a9d902c82c3189c1678da6807b005c00187dd093a00f40b685dd002e000c3798eef0012117c2fc8054807b005c37d816110460c84001803d18e229740048dcf0c1907ee6e7860d1d3905860b0801702da12743ee80030f26199433381ed0bba00241a6823127b907b6a98801682c3005c00186fb007a31c46828009020f51f47a4403d802e1f7400186f3007a3bbc08385f91f49041e00b80032efa40b4a5d95951c96369a01ec0170006199433395cf27b9005e01d87850fc6005c01e8383246100f663e8017007a3884271403d802e00f47108055ae2a37da01ec01702d61e143ef80f500aa00f207ac4d901fa5bb434440558de61e1432e8e39067e202201ed6b90f0a1f7c11b80172dba05ac3e387050f26572c15b8e2102660ecc01281070a2e03ec6da923f08ea1df200bc0170077000c0d94017800611443c88017007a00ec7668e872d7616a46d58e8f1bee370c2bb862f0b0e340201dc0f5002e015452e86fb0f0a208c3ef87e3264a08dc0f68161297600ea0f6c003195903d602a800308a210d438186f309ce17da02ac03d002e000c3c886670cd20654b5d85a900aa5e7c9d240558f225aec2d48e8908a210d437d87030cca33a428e8cf12b0634845688d0119d610dc1318dc5020e361c6c68d831af634f46c4403d802e000c3c28d05160a06542fc8e890cba5d1c3ef900901ea09846e28b8e802f015400b8ecd160a114421a808d0e063ffc3c294bb0fbd005e33286670f0a00f400b4195ac8e1974b1a40f59afa35fc0c48d78802f000c22884350f221bcc3c287df002e17e432e88091df652ecbee40178f0a1f7c3f1801701ea000c3c88793032a098431285ab06be3c120cac7850fbe1f8c00b80f51a0a1974ba3866508c6370207acd050cba5d1c00186670cd25e7c6e08620802f000c2ff86271a0a143c281400388a21bec3158003002e07b40ca85cf0bb25dbc099802501ea192c32788231b9e0c8462b8d6f1d1e39ec6ed83911b1611fc25f885081eb1e1400181ed032a5dbc2eb85d90b9e005c37d81fb09c60ebc3248d691c42373c190969d072203d41ac861117190ebe6fd8ddd031635c21acc6690cce402423983c7171507b674b8017032a192c3248c7103da065400b864b18e21f74102969c858b114421a87030de6139c2fe41ed840a5b1a0cac3af06b2015633286670f0a00f63ef87e3264a4ffa00bc451086a1c0c0ca85d9002e04cc012803d00aa03e43278ffe80ab00f40ca85d9002e04cc012878500060adca9886670cd2173cd1585d700aa3e9407e806f058a5a9a02ace8f2b961bec381977d0166149c07e811f292e2e2a01ec7850006065400b86670cd2173cd1586fb0c9235a46e78321007a50ccac183c717162e245cb9709171900f6475865d0bf9005e0f6819500aa2c1401e825f0cce19a42e79a2b2d765b3c00a80030bae17643e3845100721e1432b868d270212ec566820f2d7e1f8422e8e93002e08bc70d842b129220fc33781a526e110ae43e88d50b950156381800303da199c33481950b9e68ac2eb85d908a210d43c280f90c9e41047ff96ed2efa009455e8d8b1cf636ac7478e71314e015423f89e91b8507b60ca85d70bb21e14325864903da4e0455e96bf2d8d07b60ca86490c961e143138da703da1f84167c939288507b60ca8785059e50cc32586270fba07b21e3cdc5072236320f6d69d050607b2167c1950c96) (q (ReplayFast.packedGroup 6 0x17fecfe8411144911bebfb846e8bbf4bec5c545dd82ea0cfa2e9c94712761ef468345018c26346a17ec73d346d07fe30981ff26e506fe0df8bc1037e140417e89d713b62d9c4b785c780ba2ce2280c4e305f906fe17e850109c62e9c5b8865902ee1804a5e892525fa06fa280c2fd09c640ec4b786590c0214049dc87a50e2629ac2e3450196c62cd40bb850089c70ffc27145c796c2170e1e5863a89c7096418983ff265225bca709303239a29043b4820c860f25bca7194e107fe0c4c3a49857239a62b42e142fd860e2f042e3830709c60bf42e986588bab2f742e6c5cd172e4a8c3098c7e8ba7180430c8bdd0b9a32445cb45c7860e2f0418384e305fa17f42e385d3172e12945b845d38ba6264c94d88b720762dc40bb83f5072d174ea568b7119a22f622e3c2fd060e138c2e38993253637ac2e6cba732ee2e5a2e3c2fd060e171c27145cb85b62d0a2e3c6591bd618045cb92eb23be2f641fb8a3b1685170e69287e68b7b05fc1a6c14715710c1e17e84e3060e0d322dad03b057214961008b608a1f4bec5ca434d8cb21804287834c8a2f2e742b08b388a1f180430c850f132620d48e18cff1749143e38993f532c1140e4c091c91312251cccf84ea89e300041868efe89d74acc4b883f10e7d0c1e17e8deb060e531419195cb027204dcb5a8e8b11b228b40169820860f196430084e3298a0c4c12e8d6b13024b148e492eb09d62ef4a2482db060d13ae2ef817528920fc48ed44e397c2138c17e8659178618643008bdf17522e6499a8cfe89cf3a5447f44e39786196430082fd1bd611be5d48d6517310bf617e846e895352a4699446f8cb212a42378bc108de18045ee8ba7058a2ed42af85b70f3e163c86c890331da164a237c60108de0d32254c60117c22f0c21dc4170e2658b44c38981120a4b1421d8bb717524364685947488df0b14a318b9b1a4e2e9220bc79b0f4a3462159c737174e2ed420b842b0abe68843e1859326a6509c2c78175132e1bb436f89571142541c5a198f507ee64dc6678c79056510de21b87130e6e58bc5ce8bab13020f5c3d287c32392663c643928516722d9c5c6846f09c910de3e384bb0e261cdc94f962f131226044c6893b239220ec9a9843717362e2c2af83d708de2d3c272812d166e34ac1fb82e3326e4d6420f815b01da2ff2237c0030fea19fcccd94f70d5263c4a83800705910bf62fe862b0cb2180417e846f17c2105c5e0446f895211cca62846e88e711cc21b44a983ee06046ab94c507d641a217ed4c509c62f043008be10e6e18a427784bb174e2ed45ad855f26a6509c3e18593025a1eb44cb89950d761bb436f8175114224ec48282fd23b615f41f883fd0b6a2d0cc7a84a889cb000c3fa8cf289c7180425d84e3178611be2378981239268645d544e38c02138c150831302ea476c12e83f124ae5122271c62909de18041eb87131ad626244c389810626228449d8905258a2d745db8ba9025a1eb42b294bd23a215f40ba86ed0dca16d48ed833f07e20b8c254c8f9326d11ce39b970918622d8a237d7ef293231d2235d8f11655118e0bb8b0688bf029c57f445d8e2a288a0dfc58d037d11461eb98e8888f15845a0443b97be2ea42db8bb6886f2d941008baa88572ed43088bc0882f2ed42ca8b7088172be4635897c87f34bac1fb83f3977a0b6c59c43c797122e4458c920d16950f069758bbc875f29c41ac43658e6e498c6b543598f7a0c821a9d50716810d465c18bdf0c2a2eca1a6cbbf07822f0a19fd4e133190ca61fa8b668647060476b43218e6a5112176c737058a515cb1742cf95f243e42b742cd97062d645a0984b164d0b163dd87c317650af63d29528851b000c1b24263800647b2130c7890fc509761eb98f284b70a1cc6642378f4a54a445387c3176108c61dc88c6840b3a0473f41fb8c164f0a0b9c74507f105863a2846e8277191c7a041259dea3bba088c3751df1005639d8014820f0eec4bf40d1879e29e2052c2bd059902763858e7c80bb0efc2784055892227da01ec787095100ee24c8da8802b0fcc92840039d2e0054032803b00c65eac00a96790006096c0298051009e199c7468dc723e22b4c73b403b807a000c00a825b00a6014402787910cce00ec38f80550c9233c46de4055802a00ec3c8871f00ca01a400185e10cb100ee001801504b6014c02886650cd618fcb638055013a3974a9a803a80ab18fc001801504b65b1c02980512842027200bc42b107d005600b8015007b000c06840178366005600a803d19fa192400b864d014a1bcc3c288090006114433286670cd637fc7468e5d1d4204ec240815d283201746a196dd12ba0f441ea8054814b005c01e8003014900f600a80170c9a07ec326803d020e58f4b4e410782225a7201ec1fb2e0200949f8969c802f0054324803c802b000c22886650cce005400b8973020e05846a581251d410586325816103f504967418d75097e0a32083c017002a192c8cf4017802a192c08381252ede005a092c015020e0494332866b2a6a1e4c1a9800302e63932092c107002a192c0fd4107802a192c0928e21020e5a72092c793046e43e414185f304ba0fba01ec00308a210d469f803d25a101762058e64807b000c33286671a25005600a805d007902961318dba80bb1974c528236807b005401e963d04c100f600a82370de6) (ReplayFast.packedGroup 6 0x7c45c187bb06f62294b2a8b310d5e0b6c5c041f18be607c458b840b16920b9c5bb812d10061fc431587c71a2220fc11a8fc71fc61f7c04f80e5031606942dc82cf1fe21a2c2c98eb90cb253dc2cf832483e3102c2f995e7241607c45a48b7f0d8e2c5a205c3e32bce1f3219fc12d113d08f619f80030be61fc411e840b07c6200c1f28b9d16a22c7c38a8737025a1eb405382e7046a2efc3dd837b114a59542a6c6af07e508d66888ec9046a3f8a205d5e711aa1f34166840b30ee3b9a166c3cf07a62fda11ec33f00060b3440283e310060f9437c889b0abe128c2f987150e6e08f430086590a5215343ba85550987029c549896109851556593855516451dd62518de9124217bc9028b0a847b1cdc38a84a30fd61f2492987750f760744490894b164e0b6c11e8b4091372e945a68b1b0e2a1cdc3dd87a106f622941738b352caa0b6cbe846f980060f9440183e30df217cc3f8873711361c1445a86010cb214a42a68c5516160994c6f843d12422c8c49d8a92916b157c9de87c9123e1de445687e311ea0dd445a8b5491371cdc2af84a30be61fc444d86010cb214a42a68de9124217bc6888b0a91371cdc2af93bd0f9224843e0893b0fbe1aa43628abf16491be625185f316361cdc05382e718e6509c5c48b9b107e37ac48d854d1e150b362f995e724161be446a87cd03e2226c46c86590c020b3246cc54b2dbe1612166c73724a61f2449087bb112e227416648d5abce1cb4127952f2e422a1c03a822d34291f3690587cc8df31e64a6286f9060a2be457e8ec491372e845a68b1b0d8f07541e790f4867f000c19f8bc28bbb3bb4c66909a867f17cc36386590a5217745d48bdf11360edc1f183e516ba2cac09680a70f6e348cb6f833e9137482c2c299f117a9177629484a32cfe2ea42af8b2b0e2a029c26188e911e24b1444d85ef2fda1772363c6010d8e2ea42af9253123e241446a83e307ca2d745ef8b2b1452366c5db8619173123569298921268a482c5ef994517a91f3650b95148d8f1c54b3f8ba924a6248447688970d8e0edc1f18b2b16ba0b9c053920d1c86099c5ea8759886a1cc60e799be8d8f59fc5d4920b298a67a459545859dc62be4c19970118363d2a2aac43d1cdd1536c06952f3065152e7678af889af1cdc3dd93f50aaa128c3e485ed095305dc5b1446b982e306c641439d85c61abc8f9424192ea16146e540038482000c0df846b073a18fca2d84d70a96134426c8aed09522f722a5c63f28b62bb44b78bc1170a2d0c5b88bd9207630fc38a875889af18fc91144c785c6310a235c241037e18fc001945b073a11ac0c085fd09a2136481d84a9172a2efc5d28b6f0e26129c0bb801a89530b7c0648ee31dc20fac1f687cd28f61b3c788439d837e18fc001945b0fe611ac0c094c507d617f42a584d9073a23ba235c1bf0c7e2bb4001439d9a2204e43d880790da628b2120d3b9000709040018bc085bf15bc7108ee285670e445c64241837e18fc00182410bfa131c26b84d90566134429482df1c0a15bc75e8ec506462a5445f846b17390b7e1ce85430a520b7c1ce87132fde262449d99830d5252a45ce8bbf14fe2eea16fccf51a6e1c4c39c97ef131224ec3af86a90d6a12a2159c54d0a96242c7028543155e5fec3f38e81028a1b1c23692950add090600181bf0bfa150c5e18b8d175651acb174003837e18fc12085fd0a86000c0c088c717c20b048454003837e17f42a5854d0a86090431f862b05662f8416085d509b253145578e050fce1f8c00182de8583184c5cb42b389760acc5f040038626136426b98572dbe28c451e87310746000c1d3836b05820a52463c17716e1000e0018eba873f000c1cf48c18006270a45fc003151522ae001935490fb000c716484f80063612425c0031155134e00184d28deb000c37a467f800619fa41fc003185920ae001913c9043000c75b47978006466a3c9c0032f011e4600198d68f17000c71d4277800609da3c3c0031bb1110e00184428f0b000c6d2428180060a023b9c0030ee5059600181648efb000c460457b800615ea3b4c00314c11cfe001959c8e3f000c45f41438006050a386c00315c51c2600192ae8e0b000ccb247038006602a37dc00315e11bce00195f68ddf000cc1646bb800628ca282c0030a090aee00182ba8d13000cb9b466f800656b2335c0032ed10cde00183368cd3000cb484667800657e2332c0032bf91976001951c85a7000c169463b800657a2313c0032181185600195b88c1b000c90745ff800649222dac003245d143e00190c688df000c386443b80061e5a21bda21172d09060df85fd0a8610ec2da843b037e17f42a5854d0a8618fc31584d10a5210dc28787bb0f36349c2ef92fb1712090439b83d71c3a1bbc2ff8ae084832e242038a7f0d5209045c84437800613642688529086e242c7028ebd0ade3b1415c8ebb28fa2e24235c7330c1a49aa21dc1bf0bfa13642a5854d0a8618fc21d81f70302355c23584170ffa25f4822856f1302388496291fd1dc2103c1cb8b7288d7355c0c081f7298a0fac83388ef1c0a5fda21dc4d90a5211bc21d962f08d626049628e0517522e64585991a88d7105cb178981258a2ea45cc87393236600c0ba846a88775fdc21d446f80061364268852908de242c1eb8e050ade3b1475d947d0e6649ac5d4860d8f4a)))) (q (q (ReplayFast.packedGroup 6 0x562a097c4851d86445c810832721d604bc735885c825f421c097831d2236487c1448f34864f0424adb832710c51f362c3970c8f732e7c5e58b5317722f1438c83d100351eae0bb96c280b3184c02c479382ee2db23bac35b0b5106fe0df865a80b3016479e85771f151db6555806531451d8e33f830b1a051d6630d86c685db00d401b89fd05da26ba398d6710c3a006436346f98b9e0062363c0f50ca91a1635786ab19791a0e801879286ff1f4c1bf841c8cef0f94940823486370c6c4b246538dde4e2a001c6410c7a000a2f8c04f27311766975895f0c0250921a7c143069d175e1c194c51046006437881248b230654a624585877e090c33b876d0ee2282c2c845798e221f043558e072c1a31ea28bc7351875133e1738b1687770eec08382e725ba51ca239c6a90d5e24d21fdc79b0f7654a21e2c0f50ca501c63038070863322dc41a8a1106310cbe297832e875714dc2978cc8864700b43dc42ed8f4e0f14bed82ff11610b1615281f910b2020a14dc79b2cd105b60b6801901e905b607a86490c7a029414d906b20be05b416282f922720bb416fc2e316890b16176829d03c20e3ca8383fd2ede5d248bc900d20660fec461971683c306046ab908a82db16c4159962f130e2604482892b239205b40f082c5151a145c6019709166d07865d48bb717be49643df8a29149650a43548b5d086a52a45ea416da0d61d4c3e793d114b21a0c0b682df03024a540f042df8ade36cc8c2429b8fee17f211bc63d01e907de640982b27a107a60c082c283c30a6ca0593d505b616120a4c611169d032e17980072235029607a85cf0c92029406587f5028605243ee87db04c653dc85b82df12722be20a4c5cf0bb218f42eb864903d21fd40a1814915da1fdc2fe83d703c2342457c8ec522da093c3979295099e02bc159865d11b907a62e785d90c7a175c32487f50286052457687f70bfa078457c8ec529d21384a8883f10756097411b8365246e0aca0f0c7f502860524576831307de15e412782c30ade18ec159953b05061d2c28f90b70fae40420a4c7f507060782065c0f50fee06040fb87f701ea17f405285d90bae173c324863d064611cc3f984050f56585467d83ed02920a240f4802d089e032a239c14308e515e6a7482f1952a54420f0c31300022bd41788add0f2628fc0f0447380020c2c57a855510961e4c54c840503ba516c83940a581ea17642eb85cf0c9202941fe889d2a0e53a42f88390814b1fdc0c080a503ef0e0c0fb40a583021fdc2fe8473014a07de1f5953115f102964b787f703ee16c418580a50e262ea43d28d1f0ff6261c48285790afa10d409380cb20324f82239c68508e62e72342c7a50d0a0c8ea9887f706451a163fb8af50d52029439b95731c02106472740a5828602922f8c7db2a210296000830b15ea15544258793203202922c2da2b11b908de1b282371519155600087932c290296052836e85e30c4c000838305e21e4c1b74391a9ee1e5a159d7f705665fdc1c886111715152602e804501a514c63078a6e89af48ac9c3403180622ae40898a3889831d2ca2f966308d254842b68aa889434afc5c0445f8d522e44cbe8fa6886705943f143878d521abcc46435185ce2f92133c2e317d103d600180f506a2067e13385f316f6099c5b38b9d0e2a0ef49dc896f171a2ce439c84a10a560b8c0cf88e912ae130453d8763086a673c5dd4267830217cc1338b5f16ee05dc1c38b49153665fc9dc8b74870f05dc60d8b1705ce21fc82d42678866099c0bb9957327a24844928a9b112e21e497e9959070e306c4b78b2c870f25bc58842678866157c25181810be61fc41338b1518362d1c09687ad079e4ee44b78b61165e1ce429582e308be0e1c3da8705059e3f8a22fc7ad025a1c543d787df0fc61aa41ba876312b624a448288ad261e379c198875916d5099e25183d305ce099c49092530c021964a2d852916da1cd42614267814e23b444b845f04ce10d439885308867128c5b1871502ee0ef42f8896f08662cd219dc2e706750e1e5b78b610a622dac29586b52bad0d4627180f483e34a54c2b98c281eb000c0f88555030217cc3f880f516f62d9c5ce8a4307ea0ef458f8c1b16a215cc09686d5177e2eac3d78ef51a220b7c1678f471f8e5df4867835f06ba069479f8f9f221e3f5207ac5f30aaa03d41c3855f030217cc26b83f5077a05dc252906f329a10144c98acb25660d445ca92bf17ad135e39b81810be61fc45af8b6f0946135c280860116c2196429485850a92201440184c3162a306c342833d0ea61e44382856e8d0b1cdc65b8acb1be22daa261c71509850e1e5d28b7716c61cdc3dd8a4302ee29f458d8c1b169903d62aa86c70abe1ebc0c087f10d0a0fd41de8177329a264ca2494c50c0234443f187df0cb215bc1c380f48d0b1cdc0c085f30fe22d7c3388b6526423bd435486ef05be2be4167809f100a433c52382e716d62c5434286c505122db4cdf87c12c9618043e446c7830217cc3f88b7716c61cdc251871507ea0ef40bb8953094a41bcb21906917362e24202823b100a3bd46f5875311820b7a2aac5f30aa91a2e1de90388aab2e1c5e18ba916e6355c136993d16562a6c192cc1b16b908f69898aca83e3000c11e85f3046a2e1c0f88b7a846b0f9446a41f18be6102c5bb8b49162e1eb439b82e70e2e) (q (ReplayFast.packedGroup 6 0x1fd427798e7179a107c39b8bad17721dec0868bcb16fa26c4184441f84ae639c5e684ef01462c840a78309978e07445dc840307e20ff41848b3b079e27445a982b11789100e5cf8313049e2b6ca3383b50bf2313a184cb9f0abe1cd4189824f25662b844cb89951326266c5e593451276241494d883b0e5a0f942bc889d07662f1459d817505620b8c2f798d916a6107c36f84ab1bce069c184993684af2da41de8257179a49545cf8bb91a6a157c2ca84a5175a2e3cca689932566053c5e3425796d2095c5d693cf16762e7c3f780a31642278c4ef855d00ba2f2c60d8b5328b60bfcba187ad11722f1a12bd3cf1676278c4ef8a1517922e7c12b8b530bae01745e5425781462c84ba187ad025a4bf4c03898d06ea095c396812484af2f2c6458b9e8147100c12b8b69047e0f4c38b82e704be278c4ef8bcd24aa10fc39b8a43020e224cac08bc701462afc3b281910836107c35482230a52121c45d81a52b7e2284c5e8b3b05e6101488e443f8e6a2da411f83d3179a4954ac092b323c6064212bc2e704be081c12b82db178d095e2018bcd0e6e1fd41e982e704be095c5e58c3b00222f24368889d07fa0fbc2c8855484af2f3412b8bc90f5e1f044f2826307fa541c4db855b04b205d45a98bb9086262a45e287250ed22e3ccc2851484af1f0439b871705ce1abc4db82568807532412f829d07770bcc155c2e70021095e5a98c290acd081e179801083230fd41dd414fa57e20c2091c4030fa902e697b820b036a1d34103825708ce2b6456b814729d90126334837280832fc4008403785f2004200bc04927e5004600881912145004600b905b008244ccbb781230021005e0209133029e068c05c8e4102ea0aac0c68ad5214e199ca98911b2e560d241a38e210e3e0094875911700ee11d424a849d0166485c01b821b225244ec25d825f002d0aae0209133017203b407291311e161264ae9913683335dec90181978b2e19fa0aad7012ba60094b984041808216c40d180b9226e05547858ad5087e066488d805b2712002a0aad137008216c405c812320b6429c0c695cb2236408402d8197226223942c18589225e055408c9502832f5c04ae9802509364fc43f341559c82572c81086671ed6010405c8633090a239469a85830b12188c310912f09de1d3c28986bb10a221f425d8c6a824744dc05c951b11a2048c7f181972236002e00587968083068c89c80410b06161c810977b1fc6433c008819712f6446c2ba82aa808302e489c862f175a16c47208155204201043298a18808344dc0d180b91fc6433c008980d008244c20aad137034602e40aa95cb1ed63f8c8678011032e046cc069943223644c41d191230c5e057427b84852c0e243c48988e72a9a185a017c4911c7e1a74017443f9e16428c0088ad503325d6c88d442d8fc6473cbfd4191817206ca0adc1132bc9036624d8d16817344dc006c00d204202e4899864b2b96428c86790e5002102e60069021009e16c407a864d0c8203642c195cb001a4084677905b2262121489c862b1c823f8c0c88f0b01f2199c1a48f6b1d8613dcaa8885110aa12ec0ad80b8832300348108cef12cd03660069021009e16c407a864d2262121432091390c56390406c80f90cce0d247b58ec309ee439482d808710a2030425d88552f2602e401295e502b73f8cabd803502b2445c0c8911b0512383c42140d9801a408402785b101ea058caf8800d2042013c2d880f51e16193437f80330c8244e4898862b06923dac27b815b01b233bcbc18fe302b244e424285b110aa216c4898843120217242e2981533fe12ec360964b092e44ea0adc15b001b003489b842d226218fc32491392266161c07a85f113a910b621f842d001a44dc15b80f4887f10b47208142885b003485180111fc60034851842d2266062482d800d226e18f489c843f0b1644bc24780530b06428c7208197223606041d3816d088a61dc14483e125262d6c0968ba6888b138494a865c887f003489b863d2272428c3158e4112ca21ac4378857118a065c88d86671ed613dc526861707ee51f4891442d9fc6003485180ed226e39042d884850cce03d47b580530d99003631587d32262003482d810f226e190432591392266161c24296e1038e21ac42b842d1fc667fc0c78f0b2f3a137c045978f1e6510b6720820f82d204e40e9c0010cc904be014842d1ffd003689b8a6d1fc6003489487d3226218ac320864b227244cc2c38485025e3dac76189e912ca44bc435978f11c212ecc0a412fa27229b47f191311c8203cc33396832fc63c2c3a984ef0dfe04bc25d98b92fa504be242858702120534ad7853e801b10d4536800d33fe192c89b400d94da3f8c0a687d32262141c3158e410fba00343338f0b0dfe44dc320864b22721f34899400d8fa644c45368fe3029a1f74283847f0072011c3158ec30a7e62f447e88fb041e218446b9087088a10fc18e81d3001a43acaed812e8fbb13bcbf18f6b09ee44e43209136825f3c2c09792188a0f12ec25f92ab1e150d6e283943682b7572c81041559c82572c3338010829f39040ae815b029e0554899911720423f8c089977b06b628bc2cb843a825f04bc89887d38c9a44da097c07b00f2058c8108171226605a47f1816f029603e47b58ec3090a04bc366d12f1c461b32097d1331fc604bccff913709be) (ReplayFast.packedGroup 6 0x5c04324863f02fe0322021c06500c6008400f81b100860aae0bf86cc80870b6403180690aae12c4028872b05561da44d689d500ca019c13d97750196182c02197eb150626ca155c9d500ca019c031806904f65dd40659a1b13264a6c4dd851513b909ee4ee8043104e275402187cb0c02211c4f980510a52018c034861d0aa6271cbfe84a709fa27ea028c27b133a0aac20089d500a2211c30e825393e6271c4ee82490c0626ea028c27b0556100417d89ad00860144026825305e91006501871300ca018c03380690c361864bba89dd253e271a17dc2ab140609ec032806300ce01a44ee82fb0c361864bba92fb138d0bee00f80210086013402882d105ba05fc4ee827b0556190c31f89d505ea1bec200817713750aae501806500ce018c03482ab2eea1cdc13d801f009a013c4ee92fb138e150c05989bf021a0adc2fe896a85eb0194033806300d25dd44ea87c30e6e280c389827b0a521d943608959110e20d42a189bf29aa2732155c043104d09ee03180690aae09ec15580430a520194028804d00ce280cbba89bb0e261cdc1e5878106221b744d642ab8ace187c0658a03137627744ea87130a2a493cb0d427b80c6010c028804d00ce0aaca3382fb05a209ea155c06300d2155c15587f505b20fbc37980368557010c03280630042019c4a0826b026a519c92182f504f7283c008426b8a9619ea021d38100ca018c0d78053003e013c021970104d618fc32485ad13aa032606486412822161c73a426b803e010cb8087330556018c0288021009a013c03380690aae0b642b78e631dc65cac1f6931f01921bcc77086f705f23d844f38ad480870adc00f8d632f62018c2f3921f1f9602c4155873307da09ec1db8051008601341358fe91376280c02e89ac84d70fc4032806300ce01a450184052eea09ac1b247338e661de2366c01f2e021b32399c06500421e5c09987328f2f018c00f80672b76485c17d89a505ce20023bcc065004204d485c8733803e5c042b745e791de0d2c26c96ec855714a403280630042019c155813513661ccc2f3952f05f5179ea9785e68e67280ca4c8713131224ecc9b95071359179e031801f242e269417385e68557018c03398f1134a0bec1554037806e26b238bc31306dd1bfe130876a8df7014c027908120ea162480946cd856e15ba361c3e507651b0639b8afa8d731c4497c46698c0e2772320c053009e46ec58691a48c2f2104870403b8caa018c3348617100e32bc01d44018802190230bc06500d2190c30b466980c601a4d0197fd195e154a332c053009e1b8a1c9c6190725197630f89c68ca7014c027861b3035180e1ff86028c83238c58786fa8c6718741c9461799ca1782301c313266117be029804d1ba618822eec6a92ffd175e029804d23463e4c27a91b289f3014c026919709f23e1a01bc06300ce0a7417180368ba31ce4cd345a796a62d445ae87f31366169c59686f315422d2c5a3852f25aa1814962892d1c4a18e22d3cb5116ba169c2628b468b4f169c46488b70b19169e71283bd1aa516465d28b3530ca2e822bccb39177e61945dd411f823e32c22a3d4d9256208ac3a58c632a46169c0a7856d0ba21ae2260d4d9256208ac2f881450a8e13022bac2f317e60042128c4b104a1159e02680530726313416c42518e5e11ba126c72f08de0944126455d97de081a2aad4d900321f9228ac6030f55144e38a853714b65d0a283c52f0e721b0a270c641046d130e3038921132e367c2f44475897e3372006cb2b16ba0b9c24a800d17aa075423a81b32a9200449d99094892b2cac1738b5d17be0dec24a81b32a92428c97190aa801b00343998b09022d00365ae83cf16560b9c00681b32a92032c27083e90e4a1ed438b84c3173214bc3b289631076646421083f106ea0c4ca88836b2b965a349548d47312a26f2270cb5d21362ea4368812d02723eea261cb2b05ce003406581b32a92130c258872507d21da410344c38e4a2cac1738b5d079e2e1c29b80a70f6e31cc2ee8b4517320fa43a987691612127c08b84c2801b1c943da87f12ffa507c0068d1103e2125e36898a3059d1256595847517aa1ed4a198b2b08ea2f541738b5d170e029c5d4920b002204b436890f902723b2223acb5d127a2f7cbfe8b87241a2ea2233d7fd0be61174196c3bd07ea2efc3dd9273132a264c4cd88ad116e20ec0c88b1f2b763e6c5a8841d05fe1e84196950a88bb05dc2528b950f761cdcb2f8a7d047e2d2cadd8b18888b4f3c59c443f843e088c3b0441f8352032a201c2df168a2d7449f8b72868322fc415430999a6029c609425787ba0fdc54740cb84ae032c69a8b691772028c300896f1676163445e92a3297a2e7a12bcbcd0e6e032c69a8b691772028c30083bd0682299437687792cbd032e051860104ae2f34312862309de032c1f883fd28922cec4cb82e31276004417983090e96536438486a908ba2df2065c40330ba227459083d30195100e12c80a304ae188c31283130fea279402d8009298a100c7ca83ef00221ebc41f82f3123616d43ef856d0ea63fc47f0425786261fd45dc80a312de0ffca70986129c64c0c3e5825902ea016c789874f148253145c785a1094e20fc3b587b88147107c5c78bb9094e095c0518b21173e10fc5e583d70e2629bc00d98e1330910feb3f8a18883f028c5908257049e))) (q (ReplayFast.packedGroup 6 0xef408f41e1ab96050c09c81370b5601eca01411f940a2f0c5ef8b5d16e60cac5ed40d99aae060406c8b72815f1cb43f883e5049e22743aa95e729de00043da95750c762032056c095015a02bc349862505de06cc76381811aae410a057c0ad1bae2dca056c325012a0c74c97838f030202bc0f085f32866507c3c480ad0c5203640da98750b4a64ea06cc38f080a64fc83740ad863a02bc0f094330f1217cca0f9281071e06040fd82b31c0a28e4201840501b202b4b74922d327e363a056ca3906da0dac0a282030412047c0218ffb220202b405840d98d0258a4bb981af06d6036432b4403849606d4adf8ae71822523402141fbb25e0e3c0c0831d03f6115c0da95bf30ea38146088d5483f70e3c202993f20d907861c780270d260782057d7fd036655241c786930c4a0604c979042812b02540fd87f10de602bc0d9954905de100c5b981811aae0f9c34542efaa9206cc1f28c1b216a0f3c5ae41fb812a02bc3f886f303f60f941278adb06260ecc1f881752cfe286490585910ac615e20fdc095015e1fc43798405067a06cc20f90ba815f4a043f888830e5a12c405788210e9602b405885430be65ff4a0f86cf2201025660d823503f60dd439687f1012a199c1778b4911322d7a177c7530f220bbcb778546812b07ecb5a80950ea60604182856e8a8f1d4c548430582de48b4c5180f32dde63f204ac405012a060407b41fb83f61ebc182862b0e5a4f320fdc3050c56306c5c3872d1a720f945c18027036606042a38b79195a07eca9882c28a8f18ac00485f70a350c16065830518362d22182c31d0a8e0f94127967f060a2ddc09683cf1fca0dec5c14547879e2e1c2a38b5f07ea2e0c5bb8ef50daa2de22a3cb5f0ae62dda29ccc8f16b11456026965689fb327c2b98c6c89f3058c9e0420784ce081a278c52f25aa1814980446796ee1cac2338b9f09e200044048b9d0c0e06a402d893289e32e745cf860709c3009c0d4893288cf2e945bb85f3283e677c23384c1969a24f45d0446796ee119c6eb8b1a88cf2ddccef8b4d174a2ddcb5987f11596266c41d8cdb05c60b9c58d8b63166a1bcc23344738c2611cc33a44698b9e0ada21fc61b10461bc42e7835701ea680a0b0c7c302c10efe25185371bd10c661df831888633c24103440188d218641e284c10b590f1e8bb840d22990f1630c83b988d2151a1cbc3c716e906c60b381b082e70bfc1dc8172872714a48e48d4f0ca10cbe17385d086430b8c008424d82ba53d200fc01f04990bee00f84e08173007c05c4237803e08da17ac01f0d8d0b6600f8730856f007c1e24003803e000a155c01f0eb100c600f803082db007c0b640f5803e03d2052c01f01490a7e00f84f084f7007c6ea4253803e2aea0e0c01f310906e600f8786807b007c01e41b1803e2a12037c01f00dd061600f870c826b007c550411f803e2b32064c01f159101fe00f974480d3007c5634067803e2b12032c01f1565018e00f8ab080a7007c2184051803e2ab2027c01f12a9013600f8aa88087007c553403b803e01fa01bc5bb035618da011c79b0e261fe44c3892b131224ec4a386610e6a1abc47f8a9d0f7a2124cba8023087e1d7c0af849f306a252c442829f038207e2011c7350d5e0c84b33875e804305dc389962d13024b148fe8396803f0134029803b003e147c4e3801f0076014c0268c5a803f00dc0118623006e032c42389f3003e01444e3401f804600dc065806500c606c401d8019008639a40298021003e01344d0874f0bde05fc69c80b3137e016c29b94cb0dde3b02021c0370196013c42389f300a2271c3a7804280a3008c4ea803b00a62432027c023006e188a021c043006e008c01d85ef0bf5010e011803713aa00ec43d80190cc900de011803b00ca018c0338069006e26744ea9775108e18cc1294037806e271c4e689dd0e6e008c4ea8043021a26fa021c02313aa00ec4ee97091406014c02697fd1a5227ec4f986af14e900de011881109de18a2011c03b00ca018c0298021003e013c0338069004600dcbba8043138e01442d68601080205fc4ee82b7139a65dc951899927ea27ecbfe80b3137e06bc2b44051a702008c15b8043138e00ec029804d21fe316a021c02300760e4a01bc0230076019403180530042007c026806700d2211c30d86531dba18cc4f985f102fe27ec4e386af056e3cb42eb84f9023e39cc27b84f30c9606247aa40238046180c4ee80cb007601940318053009a019c034887b2eea17dc334901d050a271c575803680470194031806700d2008cbba89bb019601c44ee40238042007c0c2884710220adc4a0803b019627cc4ee89bb139a1cd40bb855f0046180432e93610a5e129c50f8e171f5641ec4d2812d0bf217dc1f385a6804700ec010801f0046013429c85f1138e16c4197403b80ca018c01d81b900a200ec16c872b00c601a42ab84b10fe2008400f80430a1a05fc15b85e70d9a20846b1404380a200ec16c872b008626a4010801f0be20024155880e8077010c02880c9026a00ec32485f0826b010c028806300a6013c03486430c3225346d440c98086191c32785f08087019403181af019201440328021003e05fc02187970269010e032806700c601a413d977513aa2774308801f004205fc06480431ac631bcb7685430c51032602189d500a6008400f804f0c9a) (q (ReplayFast.packedGroup 6 0x160c15d806f22d211ec0ad90b502ba03ac0dd916d0c5e581c48788db08c2116c2118a4522b2245447080ed000a14fc35984bb321645ba081c0e509223c52037ce5f0b2e03ac0b3815b216a06ec8b6848d0c62458c24c85e5057e44fc0cc859d22be19fc03787d722de106488d81b102063ddc352822d22164dd43488b5680df059c0ad90b500de0a1a246c0cb01d712347fa81bb02b603ac32c85970b3a0aec72f8ec50cce19fc28f84db969604b45c4448d81d606ec0ad86590457397c0a140eb82b606ec17a864922d5022e07580e501be08ac88d8f151ee2150c04542bbab96056c135848d0576056c0dd916d22c61964279859d22bd123615d84ef02b606ec8b682f5314e123401691632efe13cc8af448dab96056c13542bbab96056c85a81bb22da032c318826b22c508ae72f80eb01ca037c88d8f151ee25df4b6d84c909b60aea0adc15b091a458c0dd916d09f23dc427b822a89f33fd472f866709f214168bf906884570eec8b48ff502b212348b1848502c606bcc5180f301f200447b88f150a0a45541538581043e084c115913e8a0b00441af836922160a3c152858089f35a0c44e93d2891b13e4326916a889b658c2688df2877706cc325916a857f1f6c39f41bb857e06ec536811b2f5a546c3e242bf8376572c7fa90691d5245fc07c8a56850f1064008421b84be0eea10ad13f0436085487a41bbab9606ea0ecc21b227d06ee57c90e51d8903c6ae58af8816b19343e2408baa2e097c04580f11cbe02d413a828721ea1414b6d844d053a0afc8b78837091a442c8ac915f03760764ac895e08923397c07680eb01be458c88d8f712efa5d1c39784c904ea141415d96da850318c48b5980d22c5085689f8e5f042a087c111910b223645bcad9828084570d84885420d88f612048af842722b101560e2822b041a1e540f7968d09220154217846d0ada013434f45638932569a219c7af0865154e3548ed88a975634ca944e986ae134e37c80f4898703d432d400581da13cc00244c1821e311a24ac74f0e1111ce388881a88cf193407a445d992a507c64c44579a92507c6a8432f997e507c663412b825616fc2be41bdabce07ba07fd531198206fa006cba916ba003422b832f037a03fc0068be081ff1c442af83d12932262449d812d1a562d1416f85b1326e0044991852901fe06fa22bc00d0bf206ccaa490de87b306f42ba432f837a2d740068be12932262449d8bdf30d22d12006c3bf012a00320dec1bd07b20cbc44e83e509290cbe1df83d9037a1ebcbfe872b03ae1fc45ae8ba9025a1a4c312954903661c147e241bd9aae06f41df83d90e561fc45ae8095180a0cbc65284b10ea611bc11d81d5079a281c44a8929159e330c38e432f837a0efc5d48b5d07b20254602832f1242646a197c711268a24ec6208cc52ffa0cbc65c43d9837a2dcc5d483d917c21c645cc84a70037541c44e8175076e006a1ecc4e5077d0f0e3799156837b2ea41df817716ba0bfc1e183d9037a2cac4c09379012a2f820ded2c523fa65240de43bf975205865c3843d0abe2d740b08de71aae6544481416182c22e1c251855f16ba093c21e871b1bce50f44838be107ca1cb4c6d4391895612b441642078abe379a0dec55f334905865ae8b87175248345954145835e01ec0a29386815f05841f29751015e19dc0b040af82c21cb41f2880d015e17da0b0c1bd08160e440b083bf0e4a1ed4103843f8626541c1fe82db30ae3164954972906d50efe68784c116450e460b08ba10722541c10343918e4a1ebc2058391087e2e7a1c8cb9d17520efc5bb840b0c0e5b7c31587250f5e1fc422b92a31332288497583f10cde615c0d9959302fe61ec021808d012647941d2839108ba3c8c27484d30c4911763f884d10a1616d43128d291745115e5ce8ba902ea181c3d785eb0ab6098a1dfc73709460efc261443faffa07c20b0c161175225bc103432d887e1be418341bda55a081a0b0cb9d037a0cb435586a90e22115c4cb893b08ba2ddc3958b1b05ce17445c48ba309625d74a6c876903ea2e6c0b08b3488bb1cdc29b92ef1635115e3038456865b181c388832d12ae47249758457a99e100e59a82db17450cb639b96370ec267645bb872b04ce0b9c60681d789621da20dec7370e222e745cf832d174a1eec3ce86b521326344b2a8a2312b625644ab892912564724339942926a612040af85c5122e2204201821b0e6e1c44336865f0fda119c1bd84a3129e06f426081d688070f8c1868ac2865b1fc43d797fd08161c1484c80110da26334c518cab05f603d428585cf15190cae0a48b50864b1e7c3d0879d18ed0bbea988cc101e9082630380ca84073bac2d441fb83520f4cc8c40ad879e0ef45a34095815e375c25d8095015e07ec30085f32ffa02b41018bbf08ba2dba101c4bb27ea080c4c9929b08ce1174cbb8b6083f702bc94083e503f602bc2f98c1b0412060470290b8841302bc2f984bb012a0acc8de41fb815e4a041f280af183606041db81a30be65ff425d80ad0e6e02540fd820304121e8425c837b04622d842398b2e841311745a34203865a2d9a0fdcbbf1e1a662c84540d987ea2dba057c4bb012a189425d80950d2606cc4a280ca815b025405680af0302355c06c869303661894aa49042823f04b47d940d998365ff404a80ad015e355c06c829d16e6) (ReplayFast.packedGroup 6 0x315426a81811de109d627e8cde84d70efc6704237aa4e62ec1f78bfb1b5a1b9c94a844a84572de43088b7a842b2f0c0b08bd484270094015834c841f05b432b420d96562c7c3088b1c83b71aac70341d98f8615942c789810ffe1b6c36f942683771fdc1f581b187ae00120ccc7c71bf105ae1c692e1045e0a4a020c2f30081029e5df8a89171901d603a860900ea05546eb80a680eb1cac4068dd702aa507c3f883a3074e05ac3339a072fba62ac03b807500e65ba434081db0cae17842cc9757252a113cc6590b082d70554212414d815e2e742549a2480c30554a0f87f109760184396880d34060f940cc81b10cce0a0c14481bb02d64aac07c98bb31f233e40d7845302c62e742548f4d20ae411c8388fad20ba420480980e1090205320b5c16b21bd06ee030872d101a06c414482830fe20554333819902d6680c12f84bb283e06ec7e18f59213e382c8498129025a0114070821903b242fc62a99c903b7196c0be41d9887a10e40ed41bb8362066425d941f317633e4cdc41b180c21cb440683e503023bc40ccc4bb02aa33040cc416b897605540d1816b03335b7c09c813700e62a7a0beca19004e146a0b5c0610e5a20341f28181034642e2030c4bb02aa01840d1816b00c2068c6558061034618240aa96de82d761dc053ce3921710186030809f21be029c0aa8d1c814f437c03080a702aa67ec58d8cbb1625018625d806121bd059e0aa813882b7060471e415592320f8ccf195bb0302055417380c92111055600886d121f2628c30441519cc2463423b919c82571eb40954021879600820a6c151064d04fe10982c482771cd41ce40d59836035200fc78d003d04be3fa8dcc822b0c9453941138c92119a084c3170056046c52041038c260a12078c16b068503ae287902281430f7405040e9801a2f5206ec2b3097903160628e990ccd032658a8177163d031677894db0c1102d60ca87e28117127468b406f918e2f0202fc0752a7100fe42798f8800b00fc00281032169001601f80db1cbe017c7b880e301ba03848b18f1522360014323806f258204ea037c6f50af609d430a4005807e017c7b880e12236037478a80e322c6036c04580052056028c7fa8a2b22d658d4326827f2ada11349ba831a80bf397c333803f1e2a03a48b180a3016a06ca01fc08b007e017c51b93aa80bf028c1358a37007f022c8b480a3000a40ac72f803f145616248af806f00be044c0518ff52f6e222c282406f811645a4002902b0b12457c5158583090a1204062405f81463fd4002902b029a00fc0378f710b06022c51580c900be44fc19390f522d216248af8035008e397c06582fb0c8e3aa43e280f925565f7c4f7872f04f200444bc9237043e4244a1b8845221604bcc65862718110326051867b046e032a02fc08b000a00fc51580a32af65eb43e2403f811645a4002902b01463fd4084805f2dc203ac01f805f019223f40459169000a40ac0518ff50212658c8b5881302f203d417d864d22da458c08a80f11ee10456045916901463fd4002902b13d26054c04915e81e34b648b78d3b04420042075c05f011645a4002902b01463fd4084814d006a011c4198865038d00fe02f80052056028c7fa8109006a44fc6d1808b22d2001481580a31fea053410a9963007e171202fc08b22d2001481580a31fea04240a6805f090a1204244820d22c645648b7826b04f644fc09f886d10ce22cc42f80eb26ea421c2e0838081d75d4c76d84d10f890326002902b014655a47fa40c581d6458a037c08b22d20014815858922be160c05199630b6e03140378bc8818b022c0028a2b05f645aa045c08b0192457a045c0f10776028c33d82fb22da09ac8b182b5018a017c85a808b0c5600148158ff502120534279858b154604fc7b8886b2efa2384bda40c981460eec57c82b5018a123c08a89ef01f603240ec90f4822b03141dd90b500222234772821306ba442a062c0f1077642d4045862b000a40ac0518ff5029a00d402381151ee209ac15a867b15f2458c17d815522da210c27b8855317a031425d82e3325a446a0aac47908fe457c8ac84270776028c15a83450cf504561dd80a31cbe044e33382b481e306cc0899069216a028c15a867b01e245b414080ca81e303c42fc80010f5e009a089d0b5014606247fa40a38146397c10740eb86b64562051c0a3216a03ac08a96df2df644fc08982370d7e02340be8a0d13de0a1a089c0eb2dbe00048b580f199b217e2075c0eb1dc645ac07a80f12c8e58d460d815481e345ac07a93ab019503ae05190b522d618f420f40a3a16a397c8b680a30c5618c4317916322d2126438f40a384560bd40514005800a5dec07580f102b606ec1358659019503c6002815b216a06ec8b686310c5e458c8b5916902ce158a045c0ed0116458a075c00502b65d24078406fa86e4a248e7958f2d1e5d72009d4c5240500160ad90b5037645b472f80eb00de45a4317800522be168c0cc81b10026658c9018bc90226000419b87e2836306ec8b6815b216a01bc8b4862f01d62e7a0ccc1bb22da056c85a806f22d218bc0758583057606c425d82bf0332458a15fc15d01da5c340098bfc83630014bc7915e800b056c85a806f22d205740dd916d0c5e03ac2c182bb08f6581c48788db148a116c8ac8423000a458c249844b0333135426886be800b))))) (q (q (q (ReplayFast.packedGroup 6 0x6e201fc05f317606bc08098a3003a516c36b807f027208e4044947d104d00760d798bb00be01fc0d9800f003a0d5c09c803f282a19144138ef1152a1f1201fc1b30fc61f9c3d8803f05f6186c7788307030100fea2d93d880632fec0288c64803b06bc08080f33176017c03f81b3001e628c00e87f10f5e5ff477a884f0fc61e14a0a86451016078c030951107fa59fc1a883a3037a289a00ec139035e62ec02f807f001e628c00e80310bfa06cc00798bb00be01fc00e803f0b9e5d243e282f1030100fe00798a304c2007449193890ed6017cc2b81ef035e62ec03f80310366394c0c087d11d7e04043f381750f8e03cc06d862b007e46e41488a9506da0daca7485190b0645040e597d502be05647f3403f87de08dc5fd889d04ce4462018c1010062248c3d887270cde00fca0a87e2807f615c0e040318202017cc5d819b30ae07bc6ac83ef038900763e381af020203cc06d98bb00be01fc0d9862b001e628c77882fb282a17f400e8ebf2bda13340188f511e7e063c7584031808a00446d08c45097a025c10f82b302be12142c197d4803b10b491d80dc801f628cc5d805f035e0e3403f801d021200fca0a96b5001e06ccc5d896f104e538441193b906ae516c1af86f10e020fac632938708e20a5c6cc824117d5003e0078010805f64fc5b9400f81b603cc080800f036600bc2f9820e805f03cc08080db001e083ca0a80f3020200bc03180db001e12f451c81b331761fc43d793210062110c02c805480c71e543ba40558f5e1fc421d8055009212dc28f82df1666184c59c4055a6421ebc3f8836130361464b478055337d01663d782d104165e9c1b0938727b214547d440318f5e03ccc5d835f06ba1014018880907d2151c26b40318de20b52007c4bd005e160c0d994150c561fd4a83831300621ebcbfe967f264202bc0318443076a0d7c0038ab5015644940078fa320aa15dc828400f89ee55444288855001e21a40878140806300bc0d983132a0e1fd425e94150f8e18acc5d91db0bfa0d7c1ae82530b520fbc1d085450ad646a46ac872f0d52016401881cf19ae29546228097090a01ac27b828080d73d0c2608f50805f12f4c5d837503460acc11c851f0d521f6404e87f52a0e0c4c1318785005e404421783730d8a01ac1f8870b07660edc10d841d041a2334464967f11464d1441a827b039e619ca4c8286813b08e43ec82b3235e083c40483e914a202743a9840500220b8c59780f707ea0b7a04ec7d90fe21e140d997fd0a3e62ec2918f83060a0274362869d080a425a107c3eb041d00fe084801d035e040407998bb00be01fcc51827f007e38143f887f50dfa1c1c3f980bd18ca148c1598e5a84ff06cc3288e91047106f61ab880b340619448d781950565042600e98bb00be01fc09c810883730fac6328dac821306cc17d8ef0803b06cc02f838d035e0404c5d807f33f606f40c0929530ae09fc00e82fb021213b4149410985f6248c225844f096a47043d883ef0cde06e200ec05f071a06f413f81af020262ec03f98a3003a4a540d98181074a0e9c49198bb00b31944225844f0be613743d8876b07de0a54cb587de803b615c0de81b300be0e340c083a3074e67ecc5181af020203ccc5d807f03460ad4a0a801d0be619f4af683ef03721cbc6ac810917f207ba00ec3a3104e615c1d383b7124605d42fe87af046a20fc0578fa9100a1f7c029846f27b21d2c3a6869b0d32007402c82bf10e64b14c6f82bb186d0afe0ce812d17c6471461242bbb2ee0e5a02ccbed1866309c9068c50803b0aec02c8f09003a04b45a8405980b20e5a15dcbf3003a04b464a83d919090ad6328827f832a1f6c13f429398ce08becdb8b76837b06f40c0420f98ca00120ded8a300be62ec03f889d037a07260038010837b0a44b3081bc838b2fec002419b93c24a54227412f97ea0012044d1092242066c0024069849e6164ba8824f00a24aacc2e80f9035e05c4abd805f0e5e5b941d4836f113a1fd4bb8808d10ea071491b8ab905660ad2028c29301125d44127917b1ea634bcb3082910392083c15d8069191a148c15a80f3149e0142034c08905260aec107824f052259848bd9751039204bc32b8069045e0ad2097c24f22f604bc2fe42bb841e093c148966122f65d44044829303923d4c69782bb0c2d083e12782912cc204bc8bd975101120a4c0e48f531a5e083c2fa86bf05773234bc28522841f173c13d80a3339202941078c8d18cd083e2e7820f1dca293c03440a58c9602920e4c1c90d26173c15941c983920ad600280110826453a0e4c7f5039256d43ed83b30876314c2a785cf29ed0a4e1498089025e0e0c07841bd80be06f2149c089025e4e2435d80f0850f58bc64942818022131ccd68b9081e3097400240a384562e1a044c0f10522598404480a306aa480c38b40a3811203c4127917b025e0044c78830d0fea028c1a782810bf6104c8a6428194da0bd2044c0f1025e34bcb308291146a0d5404486cf0502350c143853885030a04002428787a20012142c0051e1e066c7f540f1acc20a4469780f1049e07241d6835d011103c60789751049e598414881c907660eb47a98d2f0d9e0a1444e9683050e0d7cc5d922d0202148c9c382b318a50a1e0d9864b0f890a160788ec485030044209915084ff0604a7b826284f710ac5f04279a83e) (q (ReplayFast.packedGroup 6 0xf4c00280cd9792016c055d0e104e62ada04fc0ab16b2059c18687f501022f7c39b816117ba00041eb800507c22c9c2ae82e7002262945df877b05722ecc5ca83110c3214a417a809f01d622ac2fe80cd019e07da0b3cb6f01022f7c39b80ab16b205845ee8201177d058660d99df164e2e0c2058bbf08c62dba055c31d01022f7c0238bbe81032efc0408bdd0e2605845ac83dd01562bb430d818e81572f745ac83dd015505865df808117ba059c0cd8b6f03023c1c1e590890216000c0b0419b87c206c20c7cbb30c3a2ba45ca408181022d6460d816681030c740b3867703023c1c040416792de15720b0c989114227d44b78aed168215245b7415f89860cd4884415799de29020a5d8bb00be1b5a0a0c31d08d504fe33b840a817b276405e410b8ffa1ffc3b787710dc2042c1cd413982aa078a08cc96f165d02ce1778139026e01cc08c80252dbe54c432d813d0fe2182490b80b30de613248768ae703c218a209ed53105de330432a412984660be2090d20d175d0446752856e821358d431641078ba2570ccec41058d6a1cdc3d08c4103aa24dc1c982ca81ef2dcc5e18b2b04da2ea2079c6a90d0a24d2078c1611a9103768bb82a71f21036ec518010819318b406540bd87da0012055c3eb0009027e93b865701950226ae590b8810b02144088089013b02546594089810a1cac04481d7008e17cc441809f013a0f3c1bd8811012a001c179823d07ee38e464d8fdc813b1cac40880951626041c5a381d70435022602380850be61eec0a681ff31662d2a042c047010a1734042825d008e08049f292fb1e061e6c4c38b4b16c22ccc495837b32ea0b6c5c94085808e021404482010ef63c0c5b284e5166d02260238bb50b2a2dc43fa80f101120fbc3a5824f04a1021612e8047295a0214044cb5b0f420dec07899cd017a0fbc4ff86f306710216a5684b10a86011c9f28f03131226044a391c9010a2d5c59687530d5e1762042c98d1076261c49586190a861eec8e985b1056e068c00e98f92a66058c1f88050808f2d6403f804717ba1e9c10097ef25f61dec5b78981172a2ecc3fa91c9010a52b40e88c0307862d02042c07f008e2f745c18ba50ef62ecc97d8b9504022dbc9f781752a0e10040e88446808f2d641e7807f0fda02242f98ba517061eb409684a3010a08d45938e4529fa05d402380f50b620e24308998b013a2eca023c01d2a4e011a04ec3c517ae1c8c1a9408996b20f3c03f8ba50abe04b4044809d03023c1c5b780d91f5a0bfc0c18d672a6233045d999a93315027603f8677011201fc04e8b27174a2d64a0f807517a2017c0f98d94813b330403a408980c22e0a042cf0716de020e54d98de81032d6484482ef023e2e9203fc20909c2032a03dcb6b16aa2f443748ba080f333b4013406b801615ba02cd6272835015638984a70e72181488f852f0ba267b427f84fb0c6a18e411080e108fa0932025c3130301003e0b7800e808f058c76881711e4206cc79382fb1e5206cc793864d1e3e043c2c381c710d6237c02381b30c563c9c008807902d2052c2428ecb1d9215dc0258d771e36137402a84cb0efa3ac2023c059008e05c4790404781de3c9c0b1816f02d2052c24281b305f63b447648f0f1e52011c0878035043e161c9ef40599e3e3c9c32681b280ab038c718404b80f63b242bb8f1b2f1e112c78e84232acd00fe17380c880630c54696401d801e628cc5d81b300be06bc03f80db01e6040400e803f027200c402c82fb282a17cc03580551006201402586d704162074082404b853a314c11c9121221251f40c09857252a0e9c031803315b6499c16b80af03d6112c3a9846d06ce04a409684830566012c419853904c601949978f97010202fa035d20b0d02022202cc101283e1a048804055806204e401f801d3176017c03f81b3001e628ca0a85f300aa0164c5b4063a8fa060456d81f080b3004400383e5080a060419e80f680ab36840c09295015e112c6444031827200740d798bb00be01fc00798a3020203cc0d9801100aa00c48a68feb050a45247b78f0f05f650547b483ef152a453c8a5825f228613dc24282a70a96160425f828f044208648a29151302e43c2018c055002206cc02c806305f600c454a846480c71f1454a840d22ed016607980630022180401883eb152a0e9c02c840d1ee50166300803107de00440808059081a45ca02cc011043e03cc1a48101036618ac27b840d1ff2055c02c9177090a50548ba4059806611d4090805922e1018e008806b00c600c6018800480d706cc17d87c500c72a542068f1880ab004408080f301b6311402a8da080b31a04ad187290529015610f834904ba015400283eb07de0c4ca83825f23b601641b481111bda01ac7d980632e2d01ae1a4810f027a018e4329835012e50547784059843e0d2402c885510a64cbc444884d00c601ac7588ec91dfa055c152954b306a2d0454e8b4280d7063c79f8fd5091604fc1088b2d1686070c34a4063843e0d247d98f511dd2055cca985351085016602c8f511dd24134152808280b3021402c818f1e7e122c05f40599d625d3477e405593ea0dec4d74051aa7e0db2022d2e9080900fec5d81af0202017c03f81b3007e0bec02284b50c8a059ca0f845300c208ba022c1b3007e186c17d98bb00be01fc0078139008a33540c04045a9c2) (ReplayFast.packedGroup 6 0x2ffc0cd8ca0812f2ddc5d4809718be32a4653893d1801025e1fa8a43164658246074083affa1ebc022802900c61fc4382809704d62ddc02297fd169204b480582fb02264034041822a812f011403187f10f5e1c14bfe802900c20bec08980970106130cce480e9013a05243088a8d34222eba04ec0292ffa011403187f10f5e1c1403082fb012e044c04184c30b6203a404e80ad0cee07a2056cb23281a2c6a04ec09d029218440908a8c813b097c28598770585025e00e864b0219020e04184688117000418588aa80b308a48654051887a1ea439b87bb0d6a32dcc7f840d00b10116cef8c1b005204fc022805116560cec5c3405181ee328a022c029027e0604cef8c1b00c61fc402283bd07ea060c2a8817707ea0ef4252906f080a19fc2ad994d13264acc0e184a116e9011658a8b6b16be2d8c17387370ce231ccc678b650d521aacc474029808a0144014813300c62f0c09f8329173a677c18e808b1646050465b8c0681171cdc09f832905ce0044c5284c30b62058440a8bba808b01440148063173a0b3400283e9008a17cc0c74045808a2e72028d7fd005201442058b1f16ce2f0c5218b7a80a300a45ce97fd00c60116cf38b50805300a43969a030266306c3d797fd05f60bbc3cc8b9d0cee1fc40c08b5116ce2f0c0e28b7a805319dc01485f3013900a633b8181183604cc031816f05de06f412580511c4e025c01480f5216e1b3cb14868101161d3402295f28053306c17782fb173a018c3259793317600743b9802908a6058c573965708da46442d682b2812f0a0c039c0ad0009014617d84bd0ade192c00798bb00be007404b86d900e6058c11c8ded0b0e2eac10191e100a106f660d82ef173a19dc0c0825f080a075409699af036a06f20eac40503023ecc6ab83291ff104ce089813302df19dc04e4133822604cc0b7864702260554204928100ea0fa20b7c113173a02740b58113013a19dc0aa813d173a05bc0c7c18f00e905be0aa9833031e32aa04ec155013a04ce0308b7a821b05bc3f14063821a018c60d82e724161c94a45941f0be600443688181314a0b3c099834706450436086806318362c7a086c06318362cac03187252916306c0868b1483972cbc0e3c2f3064104360318c1b283e17cc58b8177021a157c90583b70387648408fd2a31332249497e873723f104360318c1b16361c94031948b16c6507c2f98b7706762e72041c00f1de9018ea0f82ef0be61ed4905872503860f94031811f021a2dcc5d48bc316ba355c041410da83e17cc17781c324160f943da872500c6047c08982fb0fe21cdc0368b6716c62d1c086812d16ca403451c861316c2071c202833d1ff1071e0ef851480db1cdc1fa81c7173a2d34254806c838f0fd439b83b7038a2d442af898502ee655c2528b4f329a2cb45a592bf13264acc5ab41c587ea0edc09686d50ae63fe47d99005013e05dc29580b317562e34102800f1bd5047e5bb8b5f16922dec0bb811e8387507c2f987250f6a482c1f4806300d607060089507000d06f617d91791e8e0cac325800f003a058c02841b99622227458a41b587ea2d1a0d8c6a90d5e56fc5ab41af8abe2472024c30b1bbe06d410580491395066e3dd87370d6a310418f8929268a18044ad881e831f00740b88cc13176059c33b941f336e113c01492952f223bc20b5c16702aa1ebc3fa870502aa0184b3f941f2ffa2c5c5a48b7f05ce04b46ca93b31fb9059e065816b031e1ebcc3c841f03662a040b3855f025a066c3008b131a9a0b9c2838b49213e2d2c39581d705e5066e3d790db04120dc45ae418f82d6059c0968a1930f206a401381b321b608243028b5d31ce2d2a0b5c16b143206a4c3c802703663f0c09b953121aa084c387416bb0f21ebc3fa8d11083e06cc7e14167825a61e45a840b386be1a0c9bd828c80d70f94c5283e5319a0f8c3f882f30da205ac401806b0166059c08982fb05de4ab405798cd0ade142c17982150c260e5c3a9866f1f7902ce1f183e5319a1b442fb816a80d70f8c1f298cd0da205ac40282f3289e15bcc2b80b3083e4bd477b90d306120eac3b4805300d502ce0b380b3177505ae65581310c1102ce1f298a501665ff42f9807481670f8c1f298a505e602cc5ce866d319a32ac07a99c904ca10f45bd41678e4a507c90587b529160bbc2f9806307ca125a075cbc105822f8202ad9bb00a903360668bdd013e2f2407581b3083e37bc02d8ab721c103ae04f8bc901d62e5429780cd04e618045ee871307ae107c4c140eb81d6027c5e480cd04e61fcc5ee874f02ce1bcc59383d500b600120b3c0cd17ba27d44fc8b410aba01743848b6e81d7027c5e48b830a6e03345ee82730c022efc624892f083e18e2066c0eb164e0b9c04f8bc9019a2e0c29b80110da24bd4922841f21a503ae0758166826b1c3c85740eb81d62dbc04f8bc9026a2f7c0388bbe826b03ac5b7809f179203345c18513329d03ae1f28c1b16b2033e1e78004819b027c06781b3083e03ac5a0813505c6033484d83cf02cf306c5ac413581d62d0404f80cf083e0b7409a83e707ca2d6449f8b6e826b03aca8480cf012a027c20f81b3177e1cac5e48135092a093c60d8b95048a05ac013852f0c0a105209acb6f03023c1c34540eb819e025404f841f177e1fc45e481350de62dbc2788b94819f027c59381b3083e))) (q (ReplayFast.packedGroup 6 0x9c0128827261638140d980cb28fa0024013817d0ade3d14316402b801a306c0d9802501964374015967f03c606542b685f7005a167c0358749003e1af4021406b9836009400680cb2cfe59c43f887af0e0a1cb409290dd032a00ac0d9802d0b3e168403594f303c617dc0c0856f0512137ca3c93fe80d753cc022800d036601dc24d896f304e035c76f80a8805b53ccb3887af0fe2209ca2d862d0166126c9c3402580d615b4012802b8fe20202012cc1b001a01ac2b68025005600b43f880270426051c0c28e050b5e524ca00976515ca5f3cb9197e103024a4ca3e889d2a1101ae60d81370e5a003403d807f012a17dc0419a03001a17dc0d9806b1b1d020e04a807b00fe306c09b8405001a17dc0d9872d101a020c28a81cd0512358a041c00d036618943498c6e81031ebc21d407f849e1b0a03ec625051501ee396818130ae564c0bf83e5011a2a5c14c822d150d005eaa8801710a901d690081ec80e70bcc7e8801080db0034065402f867a00ba035c06b036a2d72035c00f01b22f7a030c7c103b500c6958855329b1001e00383d30009001e0038bd300622ebc3bd8bba8063097c00383ef076e0b9c39b858317764bec164845f0d520654ccd4007800e003420f80cb1722040c5dd4007800e2c8c1f2800d01962dac0388bba800f00341db87370196001c5b5823f07ea56040fd4007801a107c06582e704be06cc1db87f107c62d5400780cd0f5e098c189800703f6338c21083f1167a0dd42ff836b06da541c3a980312d1a480c0298341137a1cac035400796aa003c06687af04c6003406581b30e6e233449d999d16fe1cac74d81d7015e003412f82f3083e04b40038fb6808f25bc10d4029801a33b2007c7c7001a286400787a10f8e0c7400687f1004e06cc1bd841f00525b9cb7493cf008e500431685570ab21d3cb32872b096218341f8846f0a4e54cc11d84551196232449588b723aa0e545b2814f075e2db2014c00d083e06cc0144047801a06cc01396e72dd25004c7385570c5900a61bd90aa801f00340d9800f0f8e0c74c5b80452156003c02287c7063a00a2007c7c7008e01141188061114a0dec3e383cd04be0c740368b39001e1c943da843e80db00340d9831d07d242945b196b5067d018602282310f8e01840238b6680c301143e383cf0972011c58f83e5113a2ce2023c31d001a01fa022c00d083d00a600681b32d6a50045d4812d02f23f02007c00f16ce00a41f280ce80532efc0068029059a2eec20f84b906f62c7cb1183f2805300a46998d37127a30641f2809511a900a62628046801f2efc007800d1786107c118400f801a107c7e6802708890036006896f00da1cb4007880d283e00340308c1b0302011401480730c36006403a865b003a6374b14910080eb191c304828306422ce2039c00f283e0034030806d183606040148b9d008a516c09e86cf21720074c6e8171220209e4cdb400f801a01840368c1b030200a45ce804505f6044c177945b12de2d440968fb3001e0dec783400f9fd65ba4007812902bd01b6030804500520034218986b03020064031815505f6044c0cf945b00d9018600680290cee011e4b7843080530034014806105f601cc33b80af1052102c17982ef0022011c806407380c20bec0148073030212a48454073801a018417d945b0be601140148181211605dc03e8c1b12de072a030c045005200340308181029a46f4844861b02ee3c3400c8c9d16c901860aa941f008a00a433b806100ea0074c5291bd2c52191c8804061805205340068061008a46f430d801916f246e42db8080808b0034022832d027100a6006860128b600a4bfe94330be61ed43678f4e8053003430093cf005101b6c52814b002200fc61e40298052306c028c2f3039100a60288029008a078a014c60100a201b4039872d001a060409e802928b601f48448113100601ea03ec1770f263c345af896f165e2d1c39a87bd0d5e1e7c38a82e31ae501ee7d9907f025a01ec61e908d30fe14e203dc6cf312e41e4279814b05b22d2a036c05100c70fa409740518c022bb40064047825a3f42014c0af0c0200a4006814d01020116274800c805300340c08029283e044c5bb84a920fe14ac25740298f8e00340c0945b0d9e3434254908c801b0114014808300fa02140068045000a0f4c1e7804711aa2c4a023c00d008a01ca006c07d001a01143f88097008e2ddc0a6818105f60bbc401806d16c5011e014809d008a025c03e808300c6011c03d871b00a1027604b807d010601140148047008a2d2403e85730159025e04b83e500d6133c0084097805202bc1f2807d01060114031804700d600444b682e700a22c8a03ec0450052018c074400d8106011401487f7022601f40578097001a1174c598456812f00a403e80af0226020c0228097025a345402340978052044c0308045010602145a4407d8226020c02280290fee01f4396880d076e025c04e8061015b01140418029010a2d7a04ec0290226056a04bc00d17520cbc22e88a908ad01f602280630052020c0898cb318aa025c03e918e812f14a404b826b04ea25b404e80ad0c9e328462e810517fd01f62948097087a2c8c173821b00224b8c03e9839312a45343a991bf044e1a8c29c80f306f6290c078409d822a09ac13a809d015b0fd413a960916b220f4605409d98ba) (q (ReplayFast.packedGroup 6 0x241f5406b801217f2032c00901620a0c04783b080834ca402096710c36516c032865102020512032c0410c3661acb38952518d21c04378945b0fe60194c5d98dd004a4e1c0f3829680cb002410995e528fa62ec01285fd07d64e1c8d4867f06be077403240418b9e05c4c51804080c7418c7c84041813e010400882e312de2cd2020c0090022010402b806b00c62ed2035c00900ae61acc7a8063a8b61e7c171871300c659c4c358b3f16662ce453797ef0ba62622031c96f166d015e004862b0c02186c7698bab1aca2ed2020c009002201044b798f480830104a2d87bf0b6e00443f98a9d05c60b9c38985e3167e2c9414d8b570ea210a47d340418b6e160c17d8019237100d601a93290012000c01a986b0302422c0378713008205dc022ca6f16c50106004806f13b6275c2e38b66806b002400180350302422c0378d570e8601045b383cb0e260d946b5878107e226244c08b391276472405c83c08083002497d806e806b00242778045006a01045d4800917c24dcc5378a7725461c845ea898b165652641588b5c80834bec2ea40358b9e1f1c02287f50006160c31582f5237a46ec08991b50082121480681590b92243c43289652066058c06d80ef0eb600d497d8a6f175100d60048159006a280417497d4808b2f0c3a1800917821c4c5ce83d70f4a0d94b3d83f70f820fca021c00907dd00fe9e395250cb500a6bf180c48007002400181810c3618040148bc1178600be5ce87130f4a1fe44c091c907f25122014c003030205d4014861b0c3218041508b99094e17b4951898b29322544a348b5d16560ac45ea4003801200bc30d86190006160c3159089018a3e448188349021e00fc0228645008646e402b89d7140a2704b7b8501102501160048583000600bc818803f2112043c0628f91010e3a6430d860121be42e4779818d01be55acb6a886710d621c442b80bf053a1d1c0a181bf00520114202838f02f60ae43f48b2b05060b7c00840458a5247641884043a112043c2c1862b0c8e191407c91b12372038c242815310264f7c916837d2299010600481d301fd00fe00480032112043c06283490c123bc479386470c8a05a401981931ece46c48dc98a3000a12140a9801127be087c710914c805f0024001808902c6572c90c8ef0805300245e08619172e186c5f08601174e65dc951899925d62f6425294cf0b962dc2013c7a704ad009600480bc801f0024020400d801200343bd8436801b00242ef8bb48013003c004800d015e17dc0b3400f801e2bbc004c02f0302009c004800f000220249e2825b1dc50026036802700120034014802500b6142408840258052009c012856e8053009c00486d1001e00043f8866a804f0044004800d007e107ca72400f8012003402281b3001e009c014804317ea0fa481c803f0e81010e014802700120702014c00905e6010c013c027030200249568050804f00a400680270f5e1fc4311866f2a3205fc3128181001e06cc0228079074a02d40ca85b52462059403587030a1a3a9c05440298302003c00681b3008a00a487096df1d8a32ac1d183a5100601cc8558a192802018a039c00d195a06cc022837504c60db42cb8a1900c702bc86c8179156d00a60c0800d036601140048029026248c470286d1195a4284854841314a642ca014c00d036601148708029001a33b43f88cad0d2606543a9806b0e0600aa014c00900a1003e00681b3008a0024007802500522fd41f48181213600fc81c4029801a018c014862307fe1f2a014c00f001238e400681b3008a00a41f48195015e01acd0185f709be67f2035c009001a0fa405787af03660114392872b100a47bc6af40298052003a012c7af0012633407d989f0e564f1449c87e7024a0092031c06d0012018c9e7805080c7003c004800d0366011403190e1005227240578195021205aa007c00d03660114013800f01562f22007c00d004e0024007806b00c5003e007800d004e0024ba381b3008a1fc487086930d92086c3a986f50f9e0242035c00f001220a4039404b8a5e13fc27d81072e49010ea838062804b00240068074801300340d98045004a00340048623195a4382012c02518360034004804b2cfe078c2fb8019004a306c00680090c4259fc0f18357008613640644043804a1ebc60d967f03021fc4688804280970094b3f8c1b03021fc43d781e31a2243743a7800d00124c2c2fb948f10fa010e1ab856e805f00340d9402d8e9e0942012c009001a306c0128b59079e06cc022802d0bb604d2016cc1b008a00340d980251792009c00483e503023c1c2ed8927207d009660d800f008a00340d98009143216cc0cc4009804a012c012878929be306c012878900ee00340d9856f001a009460d80450f1201dc01680cb0e5a201c0d98e2705120a0c705802f1eb60d2484a80110432021c0709671001a1fc47a290d304e60024171852f004e10cc86c80c313e26352017d671001a032c0d98f451b0225dc0ca8026805b0f9400681b3005a0a0c03e802d1c4e00340d9806b298600bc7a3402d801a06cc016806b061e010c01740778fe21c12035c4050087595c18a8317009900b6006862505c100aec2b85bc804b0094015800d1836009c0d980cb26164f3c0168187008618b4ae88f45048a0352021c00d29265004bb282f91dc900b60068c1b0056) (ReplayFast.packedGroup 6 0xbc05383d7040235ac4c091c9009e100400192b316da2f3c0e880de8007013c0538003005e00342e7821304020fc41fb801d16d6001c59e87f5062602b412c80dd113a1d4c015804d0f16026200ec3f707e2029c2008003005e00342e7821304021e8c00e8b6d01ce2cfc18980ad0a861d4c7de401d805e0f5c053800d1ad608042e785030f821e8c4c4893b128e000c35c928d00b214a40fa831308d24e4c00e404f805e0f5c053800d1ad6263441d89812392262449d88ed268a173c05992fb00060804315873716c22e245c883130e3228745ba80cf07e20fdc0568b3300560b6c049808d009e1ae457b86ab0a5210d43b082dd0cf9033e38c89c507ae4acc02782db16660b8cbff99373416106c11186b70dd500be05383d7005e03643008b67173a0ca43d280892fde263c4c4898116724d1449d87370e260e2c4538819163e2ef411d8401019e082cadf874d171a2eec354875732d231ec5bd82dd039e1cbcb5e8294819f5fc40678b3881b30f5c5ce83290f4a2a3a017c02f0c02029c31583d70b06276c4eb8b9d0f4a00342a087c70b9e261c4c0898b019e241445691c910ee1cdc3898b3907e6541c959850302ea2d44068812d0efe0684695819d0afe03940ae8411081e308cab9821d0661033e1fb874507ae1ff41fd82e3131a2efc512883b0b9e14a40709a0a814f021406c40638fea22743798042809f2ef494f8b9280674f3c05580830df20bd4985809100c60254a2d807b08b2183c01980730a661ec436593090fc6013c896403392865252011cb3705b62ec2006c3d70fd603343cd87bb01121ff47818989130e260449d91c9125600cc00680a70ef6273c4e98b37173609543a994630c021c4c39b83fb00460fc497b8bb0814f2e745d5854d24b10036408800d0566029a019c0cd0f360f5c04487fd130e24ac4c091c91e06033c50c80030626038c1f8803301de0ae427383f281df0c4c3cd87fd130e24ac59982db09ce2e4a019c313015a1e6c3fe8987125626244a388110fd6100434b80ef01d6044c2a1868d1e4e00cc078802307e503c63cd802301cd03be3cd875309ce2cfa056c29f015903ae7de856d0236084c35d83da81cf100c59f8b810abe286ca8340e38f764acc93883f308061b6c372874300362cfc2008b32819f0f5c31581a9019e021486f8b9d290a6782067c62b0c0e001404280ce811300941eb808907ea08041fd8bbe81132d9c5b7877b25f62d940448b60804b0604408806f211201ac042802507ea01f2012c06f030200946f1906f080a1bcc004908b000618a2070c1a3056d012e0258b1a80a306b429e8638809701445958b1f00962c74389853116324ee49fc80ca80971c4c0288b2b0096032cc3581c71621012e06e8b1f1346267c1eb87ff1312261c4c0898b131a23dc49d892b258a20e441d80e11632129c302963f0e7214bc2e880550bda1dbc3bb993705d60dfc02540e180a22cac3a7861f00a22cac4d1899f279e4aec588805d1629037638983f100a22cac58f978b163200f40658a691635014658f92fb0ef62c6458e80dd257e014206ec3d7163e080458a80dd0ef62c7458d94cd1302472459281d125d6158410481b90b9e140c02140df8f4654a206ecb1f0ef62c7497d8b1904020f5c59393e51e06261c4958b110f362c5418992bf07fa139c59240db807a032a06cc1b3083e437a06bc61f0a450356927810a811718440ec4063807a173c0314089870e101a02fc7bb1869015e94d8835066500f64b7803c807f08941c281ee807b4c6c00c8057007e0bd407a803d0c1100fea7098dd0022643498d8019007e4c0c02f80dd05f6209a02fcb2f166e2cfc59c89a704922cca02bc0d50116060201ed31b0032015c26180f905f64c0c3f998dd245a440402f98bb029600f437f86d280af4c6c00c864701aa4c6c981982f01fa643408e81510c8e0bec31580892372422481886e300ae5bda06ad31b0032035407a867b1956681c90340d5a636006407a93032ef623440c082590d7e03261d28a4081174c0c98d82590626055ca70403f807e549407a406380820aaa02cc4ef130247244c4893b128e4d142c187370e264b3c939860101922db435597e512be25c4c338761148a0a8c4478210806b01b40024029806a00a45e140358b9e2f7c30c80d48053035c2e78b990052192c31e803517322ea42af807f082e16c402c857d12062414962898732360f7ca4c81751aae2cacc788b5c80b32e645d48127025a2d74000806309ee13cc04595831d8a15bc02c8181074a248c455408b98b63644045406380023a1486b8aa50302560c18688ab18b500a65cc80d7000600d432b802900c5035e3218bc301ae2e6432786490b9e01fc20b8ba90b62157cbf790df130e260448292c50afa0624c8d40d78b9e2f7c06ac07f0b620ee454e8bda819f016c8de40c98802053a004c00901d5030e004827a817f0024228406f801201ba05ec00905d902e600485d4816b002412e40b3801219e2058c00901cd02be004903a815b00248ed40ab801263d2054c0092735027e004937e813b00245004097801227f204ac009176902460048b96811f00245a1408780122f72042c0090bf1020e0048bc0810300245d3407f80122f8203ec00916e101ee0048bd880f300245ad407780122e1203ac009165101ce0048bd280db)))) (q (q (ReplayFast.packedGroup 6 0x1f04959899500761aa43f0838300f209bc040403b808a0164379878f0e5e075c03e8017257e01ec3a984b1053a014401b80330f6655040fa854727260124039844903ca00ea024c45500664acc4cb893b0e6e1fac04e809700921ae435682e905d614a423c82470a3a07e430c8885019606dc41981ab1c01016602280070066020c0288057a57a264c94d997701010146397808300660fd41fb807d011e0b6c0e881d7010207fc0034045806e00cc39b8015010601d402283f507ee014403e808f00120b6c0e89507102e02040ba81ae808b01d400b80830066003c02b8007257a265c4c9899b127622dc41d8abf03221aa403e95bf03a2541c04081750abe011201bc0170106129c003803700ea0144007805785ce00cc95f807b00924acc039899313361c9c45b883b03ae064403e405180660fd41fb807d011e0b6c0eb807b0e4e01ccb2e98a90d56256c4ab807924c2472427540378106129c00380330e5e00dc1fa83f700fa075c0474037806e00cc065872f0106129c003805103ae01c403e405180661cdc05492c3132e24ec45080830196288448484ad094e1b7c376809d012e023c05582af199e64dcbf982170d5214f429d80c115ea215404080791086157c09540378e5e020c25380070dda00cc39b80170a8652b430c846900f6068c3e0965f00fa075c04780ab31ba0fdc03483b7119d005e00a80830066025406187c30aca68842c7800712ae015c02c86ed0dbe1b94251935d276e01dc4cb81750e5e228400b862b00de1fd4189824f2a0e0ed491b808f01560fc403d8ccf326e1ac4bf94017802a020c04a856500661f0c061858f12ae24b4d108007012e032c311803700a23a7c379808f01560fdc6679937243a5fcc243801680b302540419a1f0065015e03a8015010602542b280330f86030c2c78891343e164c17386ed02ea02fc03798872a0e062c6ae808e80a711cc039404f8172020a026c04f009a000c047404f80162ce45a28611166d01365a2800b809a0ffc005404d89c6618402d8aec80931c4403040458c261442021da0700c900fe0008048807b1cdc95989971276228415786e1055a02ecc488e18807300e461140138b8605dc3b780d50bd5002e005803d0f95002e4088033104a1d3c413800b002618043898007008a2d9a009c013290e204401989d713b6171a009c7c7290e209c30088250e9e002c06d8013102200cc00380af017a1c4c02b87ff0b0a23cc4978959130226ac962805480275854413800b030200f4042859b002600fc0d9834a807f1fcc025806d0017209c412874f0e021bc4a43803d009a166c1cf85a123ca098c18994e10366010c00587b101960964872803f24be091414a404da90e4c0c12c804d01925382026c8250e024792025c0012c2a53140cb8682808330e44ac4035808200f2019c01500fd00be0258074805b000c014401592de02ac01a804d0f62005437c8033001e004429982fb03ca5424c13876d00ce196a00ac035009a1ec44b780ab005e24ec047873b0fe6032ccce80770e4e013c00a80070a5e1d9c354982314ce01e4040809f03663444096833f04fa3eda00ac04f12de02ac017893b011e1ceccce8077009a00d44a388a10fe61d3c2588495005a01f400a80d303ea02ecc62807b00a61aa43b385290a42035c22a81fd0129014e393982304e209dc057911a809f01344b780ab005e24ec047873b333a01dc3938035112e01d4c8386a93046073c05f8268809b01cc4b7808f005e2284055893b0e761c443b086a91426013403d403592de00bc450808f006a1aa4058804db2461d240fa801529c601f201ac035005e24ec4b780ab0ece0044c138087128e1d3c3a482c7000e01ec986835909ea3e5a01ad4e312de02ac00898dd011e00bc49d8ccf0e2a01dcc13800f11421fcc03e80af030201bc00a8005211a41140fa878b261a027c25983c90d4d00be01780cb09c625bc45d808f00fa1634041402f805e18ac466807d12de023c04f80af1aa500be017853700ee14bc003896f092a003a017c02f0c02020c302930b000d00be49886390c56027a00ed3b9000d003655f8074800f029c04883d70e26001c2718b990e6e00341fb8b3305b607445c480030f4a0accb3d400d800e138c5cc809107ae000c006400781221c4c4e08b61000e2e6401e896f04360fc4599804b05ee534418c8b91169625642ee8a66800f001c5c6400d97161f0c15e8b88800f149404840038006001c0018035014e13bc01782010099000e01783d7003a000c15c8b92800700bc053800d0b9e4bec00186c51842666c1ba8b4b1e2e5fc4599404d96da10045b04035814e00bc1eb8201000e2d8ca6680890b9e140c01a4007814e10040e883130fea000c30c802f07ae00342e787b10ed6084c6b5855b13024b148e48c03000e0fc4056825902ea00ac02998d9012601343a9869f1f7a16e404c404d880218645988a410b46320200ec3d7005e0ae4001866d0f82198434780a70fd627044e28b89009a1e942af94cd28c61fd41898987130218044828969258a47249598c03003a0fc4a83817501de62649f78b95095612b45ba85cf08921dac281938716965b7c2d1830106060e4441788d310a6031c01584db040e024c79c8477088101361eb82b916c22e245c987c105f9007660198411665001e0e892728007) (q (ReplayFast.packedGroup 5 0x2dcc023896f005e2cbcc348017199d0076006800f002a2d940048b632e122d9a00bd92516d50056001800880274bacd0c8022801f004c00483d7000a0f8401782e7001e004436880150c125a2c85c4015b026567c6554013810a005400680090026005c0018b72802f0bec0068009279e516c01a8b2f16da134c09d80cc8027004c00a800901ea002c01640138026002200ac085001a00545b28b67001a00241eb808b16e62d8ca668981258a67b400e4015801205b4009c3d7000a0f84017800f85ce6294008400d80120f5c006800f0026180441383f10041003e006896f1672276c4eb805d00110036006800907ae00141c7806d040200241eb800500be1cdc0668687298a1f0c0ca8baa801b2f0c00483d7000a0e3c0c0806d1aae0e640858de3168a261c495802107e2012c01f80cd17b61e6c29685168013003c00b801f004a003401980870f76300c04780090ea60b6ca83802b24e20fc440b860101d6044c05891bf029661349034009801a00cc00780870f7600ac40b80150011007e019802b001e021c3dd800d0152205a006c03700fa265c49d800f006600c416d80b1003e0032018c033011e0fdc0478997127600cc007803900ea00c40274039811e00dc03e899b107600cc007808705c6619403982b119b601e2018c017001e641c01880b0806f0e3c012c025006500ae00b80330e8a1d0c39e808f000e4afc03d401f862626544958033001e021c3dd80b1344601e415883e100a5003e00b808300661cdc00f8077005601d4521807d0102003c16d9507113a07440ba819503fe1f24c6f80070c0224843a9893b25de084c2948fbc801f003c015c01f002e00dc03e808100ee0054041803300d600e448f92a3120a266401d808f05b663eca83889d00f601e40ca92eb025a18040048a4900561d4c039809b24c900ee9518999124224ec38a803307ee333c9668c2f0d52001ca6c81d08073020c040855f049e0c4c38a84a3002a00cc9de98df0c0202a400481750802541cc7883b5018a01ec04780ab00f238141f88c1d007a04b41548f3a806f007c03b808300660e3c057806f023e637c040401f8066020c0228051003e015c003401f807602ac047804500a21cbc01b80170b06020c3e3809d0066007c03e87f5049e48dc040807b0abe27449598073132a264c4cd82b1120a4a6c41d80790f5a02d40968de70bd2682c20d857d0c0e069c0d283770071007e25880ab011e1cbc00a808300660e3c202804900f610043a592b10152007c0b980111cce01e405b92368093090c01987370f82597a01dc04500a21cbc00b80830066016495f81d70de601ec03e87830cc2) (ReplayFast.packedGroup 4 0x7c00b862b0f8e002438983d70f4e5264a9492b7131226343bb87c3127620ec4e989cf004664dc78b9a0b090e0de41bb80ed2faa2b7c5cd401f8d52005400b800d07ee01340049499131621dc4c388ad1312251c007800b00020acc18995bf2a0e1a5c03180a3003b05d43fa8009151a53dc068876b0efe0b940508bba80331e945a6401780020024001832a801f1cdc00680090e2600041eb80cd07f6101c3dd97d907e20fdc026800f0362002438980cd0ae2263441d8987125618041eb800106f6474c2d882f5034610843ae98f92292044c1e3400f80120f5c3898737019a5f6400683fb07ee101c357820907e5003600481bb00030034007801d16e6005c5b782d30706000406586f927110006004871307ae0104006800f002e2dbc1c1801d16e61fcc00487130002007c5b58021053a1cec1718ccf0ba26674354800716be666ccc385550032198c3b14021801a003c00e811916e5007e006800f003a2dcc169801716de1fcc000866d003e2cbc1b193cf02461a24b9796953335007e00483d726f20034007801716de1c4c6678a130d52666c000800d001e00745b9801716de2db43a486a10d46007c065898b107226049628989127623dc4da89b900120064c47805516cd007e37c968e802f00243898571131224ec006800f003a))) (q (q (ReplayFast.packedGroup 3 0x68c20f950900860ed401480f51ead000e006800b00121c4c00083d70e6e003c0658003002a1ff44578981169e47246568009004e004a00ac0010029003e000800f002b005c004400f801a002400180150e260f5c3fe8989130224ec8e48ccf00260054004871307ae1ff44c4893b199e003439b966d005e262c43b8987115a251c189800f0006002c3fa8001009a0cac15982db2a0e1bcc34b81d101460074a944015801a00241eb801500320fdc00f87a7196a1f0c3e080030045007e00c83f7002a0034004871300022cb416d8b5725d6264c41a962c80330054000800907ae2a3c00bc7a700310056007800d002a) (ReplayFast.packedGroup 2 0x161c8c8400580060004006800b178603a400483d7175200145ae9499131224ec3d387f50e26003c0ca87b10fbe1aa43628ccf022e2d14b36801b005e127c253869f000d003e00483d7000a003418980010016000c5ae9499131a20ec4c3892b0f4e2f7cc5b997517b60b6c16f857508361084008824f07e2)) (q (ReplayFast.packedGroup 1 0x2edc51480cd0f621a0c0018001001a002c07487b1175200242af8b5d2932261c48287f50e260f5c38293f9040e04b406584351a56402c7cf82fb014a) (ReplayFast.packedGroup 0 0x900020034005800316ba52644c389050fea2ea45e180e9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40102 : (runProg 6 (evenMask 217) (s40102,get4 s40102 0) p40102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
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
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h56 h64 h78 h79 h91 h96 h106 h109 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40102 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3183 u46 46),(R (R Z7157 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u91 Z948 91),(R (R Z4115 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1594,(R Z5105 u106 106),Z1594,Z1594⟩,⟨Z2401,(R (R Z6348 u64 64) u128 128),Z2401,Z2401⟩⟩,⟨⟨Z175,Z3495,(R Z7388 u46 46),Z175⟩,⟨Z1115,Z4395,Z1115,Z1115⟩,⟨(R u4 Z1833 4),(R Z5390 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,Z6666,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z378 68),Z3696,(R Z7574 u46 46),(R u68 Z378 68)⟩,⟨(R u57 Z1244 57),Z4690,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2003,(R Z5754 u106 106),Z2003,Z2003⟩,⟨(R u117 Z2745 117),Z6821,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z3873,(R (R Z7802 u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1418 u27 27),(R (R Z4997 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2162 u46 46),Z6054,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2929 57),Z7020,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3257,(R (R Z7237 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z4157 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5182,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6418,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩⟩,⟨⟨(R u14 Z237 14),Z3540,Z7431,(R u14 Z237 14)⟩,⟨Z1132,Z4487,Z1132,Z1132⟩,⟨(R u53 Z1874 53),Z5529,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2660 u123 123),(R (R Z6710 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z3738,Z7658,(R u65 Z430 65)⟩,⟨Z1296,(R (R Z4914 u15 15) u79 79),Z1296,Z1296⟩,⟨Z2026,Z5796,Z2026,Z2026⟩,⟨(R u53 Z2762 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z4050 u15 15) u79 79),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R u14 Z677 14) u46 46)⟩,⟨Z1475,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1475,Z1475⟩,⟨Z2228,Z6130,Z2228,Z2228⟩,⟨(R u57 Z2950 57),Z7053,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3352,(R Z7303 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4214 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1735,Z5265,Z1735,Z1735⟩,⟨Z2484,(R (R Z6492 u64 64) u128 128),Z2484,Z2484⟩⟩,⟨⟨(R Z303 u15 15),Z3610,Z7466,(R Z303 u15 15)⟩,⟨Z1162,(R Z4562 u106 106),Z1162,Z1162⟩,⟨(R Z1945 u46 46),Z5578,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2684 56),Z6742,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3784,Z7702,(R (R Z519 u15 15) u27 27)⟩,⟨Z1327,(R (R Z4934 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2057,Z5854,Z2057,Z2057⟩,⟨(R u53 Z2819 53),Z6910,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4077 u15 15) u79 79),(R (R Z7852 u64 64) u128 128),(R u1 Z823 1)⟩,⟨Z1505,(R (R (R Z5034 u15 15) u79 79) u109 109),Z1505,Z1505⟩,⟨Z2256,Z6214,Z2256,Z2256⟩,⟨(R u57 Z3010 57),Z7077,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3415,(R (R Z7352 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1077,Z4286,Z1077,Z1077⟩,⟨Z1790,Z5334,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6577,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z3647,(R (R Z7487 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u56 Z1186 56),(R Z4628 u109 109),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1970,Z5697,Z1970,Z1970⟩,⟨(R u53 Z2725 53),Z6773,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3831,Z7756,(R u68 Z574 68)⟩,⟨(R u91 Z1375 91),(R (R Z4968 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 Z2091 57),Z5982,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u56 Z2881 56) u64 64),Z6964,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z899,(R (R Z4094 u15 15) u79 79),Z899,Z899⟩,⟨Z1531,(R (R Z5056 u15 15) u79 79),Z1531,Z1531⟩,⟨(R Z2292 u106 106),(R (R Z6290 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3100 u123 123) u128 128),Z7116,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3206 u128 128),(R Z7167 u46 46),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R (R Z4119 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u32 Z1608 32),Z5131,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2406,Z6362,Z2406,Z2406⟩⟩,⟨⟨(R u1 Z193 1),Z3501,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1119,Z4413,Z1119,Z1119⟩,⟨(R u4 Z1838 4),Z5398,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2609,Z6678,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z389 1),Z3713,(R (R Z7587 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1256 u27 27),Z4706,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2009,(R (R Z5765 u106 106) u109 109),Z2009,Z2009⟩,⟨(R u117 Z2750 117),Z6827,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z653 14),Z3877,(R (R Z7807 u64 64) u128 128),(R u14 Z653 14)⟩,⟨Z1435,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1435,Z1435⟩,⟨Z2198,Z6082,Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3261 u128 128),Z7254,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4170,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1692 65),Z5201,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6438,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩⟩,⟨⟨Z251,Z3563,Z7441,Z251⟩,⟨Z1141,Z4502,Z1141,Z1141⟩,⟨(R u53 Z1887 53),(R Z5548 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2666,Z6718,Z2666,Z2666⟩⟩,⟨⟨(R u14 Z453 14),Z3756,(R (R Z7666 u64 64) u128 128),(R u14 Z453 14)⟩,⟨Z1305,(R (R Z4919 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2030,(R Z5817 u109 109),Z2030,Z2030⟩,⟨(R u117 Z2786 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z4054 u15 15) u79 79),Z7834,(R u32 (R u14 Z774 14) 32)⟩,⟨Z1485,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1485,Z1485⟩,⟨(R Z2238 u123 123),Z6150,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2954 57),Z7059,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3359,Z7317,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z4246,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1750,(R (R Z5269 u106 106) u109 109),Z1750,Z1750⟩,⟨Z2491,(R Z6518 u46 46),Z2491,Z2491⟩⟩,⟨⟨Z310,Z3615,Z7472,Z310⟩,⟨Z1166,(R Z4578 u106 106),Z1166,Z1166⟩,⟨Z1954,(R Z5655 u109 109),Z1954,Z1954⟩,⟨Z2701,(R (R Z6747 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R Z541 u79 79),Z3794,(R (R Z7722 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1334,(R (R Z4940 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2065,Z5861,Z2065,Z2065⟩,⟨(R u117 Z2843 117),Z6920,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1509,(R (R Z5039 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2267,Z6234,Z2267,Z2267⟩,⟨Z3061,Z7085,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3425,(R (R Z7361 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1098,Z4294,Z1098,Z1098⟩,⟨Z1808,(R Z5355 u109 109),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3671,Z7510,(R u4 Z347 4)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z4646 u109 109),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z1974,(R Z5711 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2731 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3837,(R (R Z7762 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u91 Z1384 91),(R (R Z4972 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2102 57),Z6002,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u56 Z2885 56) u64 64),Z6980,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨Z908,(R (R Z4098 u15 15) u79 79),Z908,Z908⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5063 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2316 u46 46),Z6302,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7126,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3211,Z7173,(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z4125,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1614 32),Z5159,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2413,Z6378,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z208 65),Z3527,Z7405,(R u65 Z208 65)⟩,⟨Z1123,Z4470,Z1123,Z1123⟩,⟨(R u68 Z1854 68),Z5405,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,(R Z6692 u46 46),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z404 1),Z3726,(R Z7639 u46 46),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),(R (R Z4904 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2013,(R Z5778 u106 106),Z2013,Z2013⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6844 u46 46),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u14 Z658 14),Z3881,(R (R Z7816 u64 64) u128 128),(R u14 Z658 14)⟩,⟨Z1450,(R (R Z5006 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2215,(R (R Z6100 u64 64) u128 128),Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z4190,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1703 65),Z5247,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6462,Z2463,Z2463⟩⟩,⟨⟨(R Z275 u78 78),Z3570,(R Z7449 u46 46),(R Z275 u78 78)⟩,⟨Z1152,(R Z4522 u109 109),Z1152,Z1152⟩,⟨(R u117 Z1900 117),(R Z5560 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2672 56),(R (R Z6730 u64 64) u128 128),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R Z487 u78 78),Z3761,(R (R Z7677 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1314,(R (R Z4925 u15 15) u79 79),Z1314,Z1314⟩,⟨Z2039,(R Z5825 u109 109),Z2039,Z2039⟩,⟨(R Z2805 u120 120),Z6888,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4058 u15 15) u79 79),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1497,(R (R Z5024 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2242,(R (R Z6166 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 Z2974 121),Z7066,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3382,Z7335,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4265,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1763 u106 106),(R Z5286 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2501 u128 128),Z6542,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),Z3620,Z7476,(R Z328 u79 79)⟩,⟨Z1176,Z4596,Z1176,Z1176⟩,⟨Z1961,Z5675,Z1961,Z1961⟩,⟨(R Z2714 u120 120),(R (R Z6763 u64 64) u128 128),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3806,(R (R Z7732 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1338,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1338,Z1338⟩,⟨Z2078,Z5872,Z2078,Z2078⟩,⟨(R u117 Z2847 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z873,(R (R Z4086 u15 15) u79 79),Z873,Z873⟩,⟨(R u32 Z1513 32),(R (R Z5044 u15 15) u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2275,Z6250,Z2275,Z2275⟩,⟨(R Z3074 u64 64),Z7095,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3443,(R Z7373 u46 46),(R u68 Z167 68)⟩,⟨Z1103,Z4310,Z1103,Z1103⟩,⟨Z1816,Z5367,Z1816,Z1816⟩,⟨Z2581,(R Z6638 u46 46),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z361 68),Z3679,(R (R Z7521 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),Z4667,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1981,Z5723,Z1981,Z1981⟩,⟨(R u117 Z2737 117),Z6787,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3854,(R (R Z7775 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z4977 u15 15) u79 79),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2138,Z6018,Z2138,Z2138⟩,⟨(R u57 Z2918 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z915,(R (R Z4103 u15 15) u79 79),Z915,Z915⟩,⟨Z1553,Z5071,Z1553,Z1553⟩,⟨Z2321,Z6322,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7134,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3233 u64 64),Z7197,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z4141,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1623 32),(R Z5171 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2432,Z6394,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z218 65),Z3533,Z7423,(R u65 Z218 65)⟩,⟨Z1127,(R Z4481 u109 109),Z1127,Z1127⟩,⟨(R u68 Z1862 68),Z5417,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2645,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),Z3732,(R Z7648 u46 46),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R Z4910 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2021,(R Z5787 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2758 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z666 14),Z3885,(R (R Z7822 u64 64) u128 128),(R u14 Z666 14)⟩,⟨Z1471,(R (R Z5011 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2220,Z6114,Z2220,Z2220⟩,⟨Z2946,Z7038,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3337,Z7297,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,Z4210,Z1018,Z1018⟩,⟨Z1723,(R Z5258 u106 106),Z1723,Z1723⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6478 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3593,Z7458,(R Z280 u78 78)⟩,⟨Z1157,Z4552,Z1157,Z1157⟩,⟨(R u117 Z1913 117),Z5571,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u56 Z2679 56),Z6737,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3776,(R (R Z7686 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1319,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1319,Z1319⟩,⟨(R u56 Z2046 56),Z5838,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6894,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4067 u15 15) u79 79),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1501 32),(R (R (R Z5029 u15 15) u79 79) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2248,Z6194,Z2248,Z2248⟩,⟨(R u121 Z2981 121),Z7071,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3388,Z7340,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z4275 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1782,Z5297,Z1782,Z1782⟩,⟨(R Z2505 u128 128),(R Z6554 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),Z3637,(R (R Z7482 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1180,Z4619,Z1180,Z1180⟩,⟨Z1965,Z5691,Z1965,Z1965⟩,⟨(R Z2718 u120 120),Z6769,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z561 4),Z3827,(R (R Z7747 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u91 Z1369 91),(R (R Z4949 u15 15) u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2082 u120 120),Z5966,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 Z2871 56),(R Z6942 u46 46),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z887,(R (R (R Z4090 u15 15) u79 79) u109 109),Z887,Z887⟩,⟨(R u14 Z1517 14),(R (R Z5049 u15 15) u79 79),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2287,Z6274,Z2287,Z2287⟩,⟨Z3093,Z7109,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3458,(R (R Z7382 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1108,(R Z4381 u106 106),Z1108,Z1108⟩,⟨(R u4 Z1825 4),(R Z5379 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,Z6654,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z371 68),Z3689,(R (R Z7551 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z4676,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1995,Z5740,Z1995,Z1995⟩,⟨(R u117 Z2741 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z619,Z3861,(R (R Z7795 u64 64) u128 128),Z619⟩,⟨(R u32 Z1406 32),(R (R Z4993 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2157 u46 46),Z6030,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2922 57),Z7013,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4111 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1568,Z5081,Z1568,Z1568⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z6336 u46 46),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7144 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3203,Z7160,(R u1 Z5 1)⟩,⟨(R u91 Z952 91),(R (R Z4116 u15 15) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u91 Z1597 91),Z5108,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2402,Z6350,Z2402,Z2402⟩⟩,⟨⟨(R u1 Z176 1),Z3496,(R (R Z7391 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1116,Z4398,Z1116,Z1116⟩,⟨(R u4 Z1834 4),(R Z5394 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2606,(R (R Z6670 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z379 68),Z3707,Z7576,(R u68 Z379 68)⟩,⟨(R u57 Z1245 57),Z4692,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2005,(R Z5755 u106 106),Z2005,Z2005⟩,⟨(R u117 Z2747 117),Z6823,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z3874,Z7803,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1424 91),(R (R Z4999 u15 15) u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3258 u123 123) u128 128),(R (R Z7247 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z4158 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1659,Z5186,Z1659,Z1659⟩,⟨(R (R Z2450 u79 79) u109 109),Z6422,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩⟩,⟨⟨(R u14 Z242 14),Z3557,(R (R Z7433 u64 64) u128 128),(R u14 Z242 14)⟩,⟨Z1134,Z4489,Z1134,Z1134⟩,⟨(R u53 Z1879 53),Z5531,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2661 u123 123),(R (R Z6712 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),Z3739,(R (R Z7659 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1299,(R (R Z4915 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2027,Z5802,Z2027,Z2027⟩,⟨(R u53 Z2763 53),(R Z6878 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z758,(R (R Z4051 u15 15) u79 79),Z7830,Z758⟩,⟨Z1476,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1476,Z1476⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨(R u57 Z2951 57),Z7056,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨Z88,Z3353,Z7304,Z88⟩,⟨(R u53 Z1038 53),(R Z4222 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1736,Z5266,Z1736,Z1736⟩,⟨Z2485,Z6494,Z2485,Z2485⟩⟩,⟨⟨Z304,Z3611,(R (R Z7467 u64 64) u128 128),Z304⟩,⟨Z1163,(R Z4565 u106 106),Z1163,Z1163⟩,⟨(R Z1948 u46 46),Z5580,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2690,(R Z6744 u46 46),Z2690,Z2690⟩⟩,⟨⟨Z523,Z3786,(R (R Z7704 u64 64) u128 128),Z523⟩,⟨Z1328,(R (R Z4935 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2058,Z5855,Z2058,Z2058⟩,⟨(R u53 Z2820 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4078 u15 15) u79 79),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u14 Z1506 14),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2258,(R Z6218 u46 46),Z2258,Z2258⟩,⟨(R u57 Z3011 57),(R Z7078 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3417,Z7356,(R u68 Z160 68)⟩,⟨Z1082,Z4287,Z1082,Z1082⟩,⟨Z1796,Z5335,Z1796,Z1796⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6578,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3649,(R (R Z7488 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z4630 u109 109),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1971,Z5699,Z1971,Z1971⟩,⟨(R u53 Z2726 53),(R Z6775 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3832,(R (R Z7758 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u91 Z1378 91),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2093 57),Z5986,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u56 Z2882 56),Z6965,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z901,(R (R Z4095 u15 15) u79 79),Z901,Z901⟩,⟨Z1533,Z5057,Z1533,Z1533⟩,⟨Z2293,(R (R Z6292 u64 64) u128 128),Z2293,Z2293⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R Z7117 u64 64) u128 128),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3207 u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R (R Z4120 u15 15) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u32 Z1609 32),Z5135,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2407,Z6370,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z202 65),Z3503,(R (R Z7396 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1120,Z4414,Z1120,Z1120⟩,⟨(R u68 Z1848 68),Z5401,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2610,Z6682,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z392 1),Z3719,(R (R Z7596 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4707,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2010,(R (R Z5767 u106 106) u109 109),Z2010,Z2010⟩,⟨(R u117 Z2751 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z654 14),Z3878,Z7810,(R u14 Z654 14)⟩,⟨Z1436,(R (R Z5003 u15 15) u79 79),Z1436,Z1436⟩,⟨Z2207,(R Z6086 u46 46),Z2207,Z2207⟩,⟨(R u121 Z2939 121),Z7028,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3263 u123 123),(R (R Z7256 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z4178,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1694 65),Z5223,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R (R Z6446 u64 64) u128 128),Z2454,Z2454⟩⟩,⟨⟨Z258,Z3564,(R (R Z7443 u64 64) u128 128),Z258⟩,⟨Z1146,Z4506,Z1146,Z1146⟩,⟨(R u53 Z1888 53),Z5552,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u56 Z2667 56),Z6719,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z456,Z3757,(R Z7669 u46 46),Z456⟩,⟨Z1310,(R (R Z4920 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u56 Z2033 56),(R Z5818 u109 109),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2787 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4055 u15 15) u79 79),Z7835,(R u32 Z777 32)⟩,⟨Z1487,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1487,Z1487⟩,⟨(R Z2239 u123 123),(R Z6154 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2955 57),Z7062,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3372,Z7323,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z4250,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1760 u106 106),(R Z5272 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2493,Z6526,Z2493,Z2493⟩⟩,⟨⟨Z311,Z3616,(R (R Z7473 u64 64) u128 128),Z311⟩,⟨Z1167,(R Z4579 u106 106),Z1167,Z1167⟩,⟨Z1955,Z5657,Z1955,Z1955⟩,⟨Z2706,Z6748,Z2706,Z2706⟩⟩,⟨⟨Z546,Z3800,(R (R Z7726 u64 64) u128 128),Z546⟩,⟨Z1335,(R (R Z4941 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2067,Z5862,Z2067,Z2067⟩,⟨(R u117 Z2844 117),Z6923,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u14 Z1510 14),(R (R Z5040 u15 15) u79 79),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2268,Z6238,Z2268,Z2268⟩,⟨Z3062,Z7087,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3427,(R Z7366 u46 46),(R u68 Z164 68)⟩,⟨Z1100,Z4302,Z1100,Z1100⟩,⟨Z1813,Z5356,Z1813,Z1813⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6626 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3674,(R (R Z7511 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z4648 u109 109),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1975,Z5718,Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z6781,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3839,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z4973 u15 15) u79 79),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u121 Z2123 121),Z6006,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z911,(R (R Z4100 u15 15) u79 79),Z911,Z911⟩,⟨(R (R Z1549 u78 78) u96 96),Z5064,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2318 u46 46),Z6306,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7127 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3230,(R Z7184 u46 46),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z4126,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1617 32),(R Z5165 u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2415,Z6382,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z212 65),Z3528,(R Z7407 u46 46),(R u65 Z212 65)⟩,⟨Z1124,(R Z4473 u106 106),Z1124,Z1124⟩,⟨(R u68 Z1857 68),Z5406,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,(R Z6694 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3727,Z7640,(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4905 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2014,(R Z5780 u106 106),Z2014,Z2014⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6845,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u14 Z660 14),Z3882,(R (R Z7817 u64 64) u128 128),(R u14 Z660 14)⟩,⟨Z1453,(R (R Z5007 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2216,Z6102,Z2216,Z2216⟩,⟨(R u121 Z2943 121),Z7034,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3327,(R (R Z7291 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4198,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1706,(R Z5250 u109 109),Z1706,Z1706⟩,⟨Z2472,Z6466,Z2472,Z2472⟩⟩,⟨⟨(R Z276 u78 78),Z3586,Z7450,(R Z276 u78 78)⟩,⟨Z1153,Z4530,Z1153,Z1153⟩,⟨(R u117 Z1903 117),Z5566,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2673 56),Z6732,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3762,(R (R Z7681 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1315,(R (R Z4926 u15 15) u79 79),Z1315,Z1315⟩,⟨(R u56 Z2040 56),(R Z5827 u109 109),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2806,Z6889,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4060 u15 15) u79 79),Z7840,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1498,(R (R Z5026 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2243,(R (R Z6168 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u121 Z2976 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3384,Z7337,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4266,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1764 u106 106),(R Z5289 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2502,Z6546,Z2502,Z2502⟩⟩,⟨⟨(R Z329 u79 79),Z3632,(R (R Z7478 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1177,Z4604,Z1177,Z1177⟩,⟨Z1962,(R Z5680 u109 109),Z1962,Z1962⟩,⟨(R Z2715 u120 120),Z6764,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z555 4),Z3809,(R Z7737 u46 46),(R u4 Z555 4)⟩,⟨Z1339,(R (R Z4945 u15 15) u79 79),Z1339,Z1339⟩,⟨(R Z2079 u120 120),Z5954,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2848 117),Z6934,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z879,(R (R Z4087 u15 15) u79 79),Z879,Z879⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z5045 u15 15) u79 79),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2276,Z6254,Z2276,Z2276⟩,⟨(R Z3075 u64 64),Z7098,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3451,(R (R Z7376 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1104,Z4373,Z1104,Z1104⟩,⟨Z1817,(R Z5373 u106 106),Z1817,Z1817⟩,⟨Z2582,Z6642,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z365 68),Z3682,(R Z7527 u46 46),(R u68 Z365 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z4671,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1982,(R Z5725 u109 109),Z1982,Z1982⟩,⟨(R u117 Z2738 117),(R Z6789 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3858,(R (R Z7786 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z4978 u15 15) u79 79),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2140,Z6022,Z2140,Z2140⟩,⟨(R u57 Z2919 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z916,(R (R Z4104 u15 15) u79 79),Z916,Z916⟩,⟨(R u32 Z1555 32),Z5072,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2388,Z6326,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7135,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3234 u64 64),(R (R Z7201 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z4149 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5172,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2433,(R (R Z6398 u64 64) u128 128),Z2433,Z2433⟩⟩,⟨⟨(R u65 Z219 65),Z3534,Z7424,(R u65 Z219 65)⟩,⟨Z1128,(R Z4482 u109 109),Z1128,Z1128⟩,⟨(R u68 Z1863 68),Z5521,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2646,Z6702,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),Z3733,(R (R Z7651 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2023,(R Z5789 u109 109),Z2023,Z2023⟩,⟨(R u53 Z2759 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z669 14),Z3886,Z7824,(R u14 Z669 14)⟩,⟨Z1472,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1472,Z1472⟩,⟨Z2222,Z6121,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7042,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3339,Z7298,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4211,Z1023,Z1023⟩,⟨Z1726,Z5259,Z1726,Z1726⟩,⟨(R (R Z2480 u46 46) u64 64),Z6486,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z281,Z3594,(R (R Z7460 u64 64) u128 128),Z281⟩,⟨Z1158,(R Z4554 u106 106),Z1158,Z1158⟩,⟨Z1924,Z5572,Z1924,Z1924⟩,⟨Z2680,Z6738,Z2680,Z2680⟩⟩,⟨⟨Z493,Z3778,(R (R Z7687 u64 64) u128 128),Z493⟩,⟨Z1320,(R (R Z4930 u15 15) u79 79),Z1320,Z1320⟩,⟨(R u56 Z2047 56),Z5842,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z6897 u46 46),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4068 u15 15) u79 79),(R (R Z7847 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u32 Z1502 32),(R (R (R Z5030 u15 15) u79 79) u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2249,Z6202,Z2249,Z2249⟩,⟨(R u57 Z3000 57),Z7072,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3390,(R (R Z7342 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z4281 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1787,Z5306,Z1787,Z1787⟩,⟨(R Z2506 u128 128),Z6560,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z334,Z3642,(R Z7483 u46 46),Z334⟩,⟨Z1181,(R Z4624 u109 109),Z1181,Z1181⟩,⟨Z1966,Z5692,Z1966,Z1966⟩,⟨(R u53 Z2721 53),Z6770,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3828,Z7749,(R u4 Z563 4)⟩,⟨(R u91 Z1370 91),(R (R Z4950 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2083,Z5970,Z2083,Z2083⟩,⟨(R u56 Z2875 56),(R (R Z6945 u64 64) u128 128),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z890,(R (R (R Z4091 u15 15) u79 79) u109 109),Z890,Z890⟩,⟨Z1518,(R (R Z5050 u15 15) u79 79),Z1518,Z1518⟩,⟨(R Z2289 u106 106),(R Z6278 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3094,Z7112,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3488,(R Z7384 u46 46),(R u68 Z172 68)⟩,⟨Z1110,(R Z4382 u106 106),Z1110,Z1110⟩,⟨(R u4 Z1827 4),(R Z5380 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2599,(R Z6658 u46 46),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z372 68),Z3690,(R (R Z7565 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z4682,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1998,Z5742,Z1998,Z1998⟩,⟨(R u117 Z2742 117),Z6809,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z625 u15 15),Z3862,(R (R Z7796 u64 64) u128 128),(R Z625 u15 15)⟩,⟨(R u32 Z1407 32),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2158 u46 46),Z6034,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2926 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z940,(R (R Z4112 u15 15) u79 79),Z940,Z940⟩,⟨(R (R Z1579 u15 15) u27 27),Z5086,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6338,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3180 u64 64),Z7150,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3204,(R (R Z7162 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u91 Z954 91),(R (R Z4117 u15 15) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5114,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2403,Z6354,Z2403,Z2403⟩⟩,⟨⟨(R u1 Z180 1),Z3498,(R Z7392 u46 46),(R u1 Z180 1)⟩,⟨Z1117,Z4402,Z1117,Z1117⟩,⟨(R u4 Z1836 4),(R Z5396 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2607,(R (R Z6672 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨Z384,Z3710,(R (R Z7577 u64 64) u128 128),Z384⟩,⟨(R u57 Z1253 57),Z4698,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2007,(R Z5756 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2748 117),(R Z6825 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z3875,Z7805,(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1429 91),(R (R Z5000 u15 15) u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2194,Z6077,Z2194,Z2194⟩,⟨(R u121 Z2932 121),(R Z7023 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3259 u123 123) u128 128),Z7250,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4165,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1663 1),Z5196,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6425,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩⟩,⟨⟨(R u14 Z243 14),Z3559,Z7434,(R u14 Z243 14)⟩,⟨Z1135,Z4490,Z1135,Z1135⟩,⟨(R u53 Z1883 53),Z5541,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2663 u123 123),Z6715,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z436,Z3741,Z7662,Z436⟩,⟨Z1300,(R (R Z4916 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2028,Z5806,Z2028,Z2028⟩,⟨(R u117 Z2784 117),(R Z6879 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R Z4052 u15 15) u79 79),(R (R Z7831 u64 64) u128 128),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1479,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1479,Z1479⟩,⟨Z2233,Z6145,Z2233,Z2233⟩,⟨(R u57 Z2952 57),Z7057,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3355,(R (R Z7306 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1039 53),Z4230,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1738,Z5267,Z1738,Z1738⟩,⟨Z2487,Z6509,Z2487,Z2487⟩⟩,⟨⟨(R Z306 u15 15),Z3613,Z7468,(R Z306 u15 15)⟩,⟨Z1164,(R Z4566 u106 106),Z1164,Z1164⟩,⟨(R Z1949 u46 46),Z5585,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2694,Z6745,Z2694,Z2694⟩⟩,⟨⟨(R u91 Z529 91),Z3787,(R (R Z7711 u64 64) u128 128),(R u91 Z529 91)⟩,⟨Z1330,(R (R Z4936 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2060,Z5856,Z2060,Z2060⟩,⟨(R u53 Z2821 53),Z6917,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4079 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1507,(R (R Z5036 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2264,Z6222,Z2264,Z2264⟩,⟨(R u57 Z3013 57),Z7079,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3422,(R Z7358 u46 46),(R u68 Z161 68)⟩,⟨Z1088,Z4290,Z1088,Z1088⟩,⟨Z1802,Z5338,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6598 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3651,(R (R Z7500 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u32 Z1196 32),(R Z4638 u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1972,Z5701,Z1972,Z1972⟩,⟨(R u53 Z2728 53),Z6776,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3833,(R Z7759 u46 46),(R u68 Z580 68)⟩,⟨(R u91 Z1379 91),(R (R Z4970 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2095 57),Z5990,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z6970 u64 64) u128 128),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z903,(R (R Z4096 u15 15) u79 79),Z903,Z903⟩,⟨Z1535,Z5061,Z1535,Z1535⟩,⟨(R Z2294 u106 106),Z6294,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3102 u123 123),Z7118,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3208 u128 128),(R (R Z7171 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z966,Z4122,Z966,Z966⟩,⟨(R u32 Z1611 32),(R Z5138 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2409,Z6374,Z2409,Z2409⟩⟩,⟨⟨(R u65 Z206 65),Z3505,(R (R Z7397 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1121,Z4415,Z1121,Z1121⟩,⟨(R u68 Z1851 68),Z5402,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2611,(R (R Z6686 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z395 1),Z3721,(R (R Z7604 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u121 Z1268 121),Z4708,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2011,(R Z5774 u106 106),Z2011,Z2011⟩,⟨(R u117 Z2752 117),(R Z6835 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z655 14),Z3879,(R (R Z7811 u64 64) u128 128),(R u14 Z655 14)⟩,⟨(R Z1446 u96 96),(R (R (R Z5004 u15 15) u79 79) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2210,Z6090,Z2210,Z2210⟩,⟨(R u121 Z2940 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R (R Z7271 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z4182,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1698 65),(R Z5225 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6450,Z2459,Z2459⟩⟩,⟨⟨Z264,Z3566,Z7447,Z264⟩,⟨Z1150,Z4510,Z1150,Z1150⟩,⟨(R u53 Z1891 53),Z5553,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2668,Z6722,Z2668,Z2668⟩⟩,⟨⟨(R u14 Z459 14),Z3758,Z7670,(R u14 Z459 14)⟩,⟨Z1311,(R (R Z4921 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u56 Z2036 56),(R Z5821 u109 109),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2788 117),Z6886,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4056 u15 15) u79 79),(R (R Z7836 u64 64) u128 128),(R u32 Z778 32)⟩,⟨Z1495,(R (R Z5022 u15 15) u79 79),Z1495,Z1495⟩,⟨(R Z2240 u123 123),Z6158,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z2956 57),(R Z7064 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3373,(R (R Z7331 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4257,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1761,Z5284,Z1761,Z1761⟩,⟨Z2495,(R (R Z6530 u64 64) u128 128),Z2495,Z2495⟩⟩,⟨⟨Z317,Z3617,Z7474,Z317⟩,⟨Z1172,(R Z4582 u106 106),Z1172,Z1172⟩,⟨Z1957,Z5660,Z1957,Z1957⟩,⟨Z2707,Z6749,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z548 4),Z3801,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1336,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1336,Z1336⟩,⟨Z2071,Z5866,Z2071,Z2071⟩,⟨(R u117 Z2845 117),(R Z6928 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z859,(R (R (R Z4084 u15 15) u79 79) u106 106),Z859,Z859⟩,⟨(R u32 Z1511 32),(R (R Z5041 u15 15) u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2273,Z6242,Z2273,Z2273⟩,⟨Z3072,(R Z7091 u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3428,Z7367,(R u68 Z165 68)⟩,⟨Z1101,Z4303,Z1101,Z1101⟩,⟨Z1814,Z5357,Z1814,Z1814⟩,⟨Z2560,Z6630,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z352 4),Z3675,(R Z7518 u46 46),(R u4 Z352 4)⟩,⟨Z1209,Z4650,Z1209,Z1209⟩,⟨Z1976,Z5719,Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z6783,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3840,(R (R Z7767 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z4974 u15 15) u79 79),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u121 Z2125 121),Z6010,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),Z6985,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z913,(R (R Z4101 u15 15) u79 79),Z913,Z913⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5065 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2319 u46 46),Z6310,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7131,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3231,(R (R Z7187 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z4133,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1618 32),(R Z5166 u109 109),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2418,(R Z6386 u46 46),Z2418,Z2418⟩⟩,⟨⟨(R u65 Z213 65),Z3530,(R (R Z7410 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1125,(R Z4474 u106 106),Z1125,Z1125⟩,⟨(R u68 Z1859 68),Z5407,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z3729,Z7641,(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4907 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2018,(R Z5782 u106 106),Z2018,Z2018⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z6847 u64 64) u128 128),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u14 Z663 14),Z3883,(R Z7819 u46 46),(R u14 Z663 14)⟩,⟨Z1469,(R (R Z5009 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R (R Z7035 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3331,(R (R Z7292 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4206,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1712,Z5251,Z1712,Z1712⟩,⟨(R (R Z2475 u46 46) u64 64),Z6470,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z277,Z3589,(R (R Z7452 u64 64) u128 128),Z277⟩,⟨Z1154,Z4542,Z1154,Z1154⟩,⟨(R u117 Z1907 117),Z5567,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 Z2677 56),Z6733,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R Z490 u106 106),Z3763,(R Z7683 u46 46),(R Z490 u106 106)⟩,⟨Z1316,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1316,Z1316⟩,⟨(R u56 Z2042 56),(R Z5829 u109 109),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6892,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4065 u15 15) u79 79),(R (R Z7841 u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1499,(R (R Z5027 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2244,Z6174,Z2244,Z2244⟩,⟨(R u121 Z2977 121),Z7068,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3385,Z7338,(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),(R Z4273 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1765,Z5292,Z1765,Z1765⟩,⟨(R Z2503 u128 128),Z6550,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z330,Z3633,(R Z7479 u46 46),Z330⟩,⟨Z1178,Z4609,Z1178,Z1178⟩,⟨Z1963,Z5687,Z1963,Z1963⟩,⟨Z2716,Z6767,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z557 4),Z3823,(R (R Z7740 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1340,(R (R Z4946 u15 15) u79 79),Z1340,Z1340⟩,⟨(R Z2080 u120 120),Z5958,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2857 u120 120),Z6939,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z882,(R (R Z4088 u15 15) u79 79),Z882,Z882⟩,⟨(R u32 Z1515 32),(R (R Z5046 u15 15) u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2278,Z6266,Z2278,Z2278⟩,⟨(R Z3078 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3454,(R Z7379 u46 46),(R u68 Z169 68)⟩,⟨Z1105,Z4374,Z1105,Z1105⟩,⟨Z1818,(R (R Z5374 u106 106) u109 109),Z1818,Z1818⟩,⟨Z2583,Z6646,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z366 68),Z3683,(R (R Z7530 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R Z1231 u120 120),Z4672,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1984,(R Z5731 u109 109),Z1984,Z1984⟩,⟨(R u117 Z2739 117),Z6790,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z599,Z3859,(R (R Z7790 u64 64) u128 128),Z599⟩,⟨Z1394,(R (R Z4991 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2145,(R (R Z6026 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u57 Z2920 57),Z7009,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z917,(R (R Z4109 u15 15) u79 79),Z917,Z917⟩,⟨(R u32 Z1557 32),Z5074,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6330,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7136 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3235 u64 64),Z7230,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z4150 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5176,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2435,Z6406,Z2435,Z2435⟩⟩,⟨⟨Z225,Z3536,Z7428,Z225⟩,⟨Z1129,Z4485,Z1129,Z1129⟩,⟨(R u68 Z1864 68),Z5525,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,(R (R Z6706 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3735,Z7654,(R u65 Z427 65)⟩,⟨Z1288,(R (R Z4912 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2024,(R Z5790 u109 109),Z2024,Z2024⟩,⟨(R u53 Z2760 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R (R Z3898 u15 15) u79 79),(R (R Z7826 u64 64) u128 128),(R (R u14 Z675 14) u46 46)⟩,⟨Z1473,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),Z1473,Z1473⟩,⟨Z2224,Z6122,Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z7048,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3341,Z7301,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4212,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1729,(R Z5260 u109 109),Z1729,Z1729⟩,⟨Z2481,(R (R Z6489 u64 64) u128 128),Z2481,Z2481⟩⟩,⟨⟨Z291,Z3595,Z7461,Z291⟩,⟨Z1160,(R (R Z4557 u106 106) u109 109),Z1160,Z1160⟩,⟨Z1928,Z5574,Z1928,Z1928⟩,⟨Z2681,Z6739,Z2681,Z2681⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3780,(R Z7693 u46 46),(R (R Z514 u15 15) u27 27)⟩,⟨Z1325,(R (R Z4931 u15 15) u79 79),Z1325,Z1325⟩,⟨(R u56 Z2050 56),Z5846,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u53 Z2817 53),Z6898,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4074 u15 15) u79 79),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u1 Z817 1)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R (R Z5031 u15 15) u79 79) u109 109),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2254,Z6206,Z2254,Z2254⟩,⟨(R u57 Z3001 57),Z7073,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3412,(R Z7349 u46 46),(R u4 Z154 4)⟩,⟨Z1070,(R Z4282 u109 109),Z1070,Z1070⟩,⟨Z1788,Z5328,Z1788,Z1788⟩,⟨Z2507,(R (R Z6566 u64 64) u128 128),Z2507,Z2507⟩⟩,⟨⟨(R u4 Z335 4),Z3644,(R Z7484 u46 46),(R u4 Z335 4)⟩,⟨Z1182,(R Z4625 u109 109),Z1182,Z1182⟩,⟨Z1967,Z5693,Z1967,Z1967⟩,⟨(R u53 Z2722 53),Z6771,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3829,Z7751,(R u4 Z564 4)⟩,⟨(R u91 Z1372 91),(R (R Z4951 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2086 57),Z5974,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u56 Z2878 56),Z6952,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z895,(R (R (R Z4092 u15 15) u79 79) u109 109),Z895,Z895⟩,⟨(R u14 Z1519 14),(R (R Z5054 u15 15) u79 79),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2290 u106 106),Z6282,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3098,(R Z7114 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3489,Z7386,(R u68 Z173 68)⟩,⟨Z1113,(R Z4389 u109 109),Z1113,Z1113⟩,⟨(R u4 Z1828 4),(R Z5381 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2600,(R Z6660 u46 46),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z373 68),Z3691,(R (R Z7566 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1235,Z4683,Z1235,Z1235⟩,⟨Z2000,Z5744,Z2000,Z2000⟩,⟨(R u117 Z2743 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3866,Z7797,(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1412 32),(R (R Z4995 u15 15) u79 79),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2159 u46 46),Z6038,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2927 57),Z7017,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4113 u15 15) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u91 Z1590 91),Z5087,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6342,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3205 u128 128),(R (R Z7166 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z956,(R (R Z4118 u15 15) u79 79),Z956,Z956⟩,⟨(R u32 Z1607 32),(R Z5130 u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2404,Z6358,Z2404,Z2404⟩⟩,⟨⟨(R u1 Z186 1),Z3500,(R Z7393 u46 46),(R u1 Z186 1)⟩,⟨Z1118,Z4410,Z1118,Z1118⟩,⟨(R u4 Z1837 4),Z5397,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2608,(R Z6674 u46 46),Z2608,Z2608⟩⟩,⟨⟨Z387,Z3712,Z7586,Z387⟩,⟨(R u57 Z1254 57),Z4702,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2008,(R Z5758 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2749 117),Z6826,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z3876,Z7806,(R (R Z651 u79 79) u109 109)⟩,⟨(R u91 Z1430 91),(R (R Z5001 u15 15) u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2196,Z6078,Z2196,Z2196⟩,⟨(R u121 Z2933 121),Z7025,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3260 u123 123) u128 128),Z7252,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4166,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1689 65),(R Z5200 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u79 79),(R Z6434 u46 46),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u14 Z248 14),Z3560,Z7438,(R u14 Z248 14)⟩,⟨Z1137,Z4494,Z1137,Z1137⟩,⟨(R u53 Z1885 53),(R Z5545 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2665 u123 123),Z6716,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z440,Z3750,(R Z7663 u46 46),Z440⟩,⟨Z1302,(R (R Z4918 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2029,Z5810,Z2029,Z2029⟩,⟨(R u117 Z2785 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R (R Z4053 u15 15) u79 79),(R (R Z7832 u64 64) u128 128),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1481,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1481,Z1481⟩,⟨(R Z2236 u123 123),Z6146,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2953 57),Z7058,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3357,(R Z7316 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4242,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1744,(R Z5268 u106 106),Z1744,Z1744⟩,⟨Z2489,Z6514,Z2489,Z2489⟩⟩,⟨⟨(R Z307 u15 15),Z3614,Z7469,(R Z307 u15 15)⟩,⟨Z1165,(R Z4570 u106 106),Z1165,Z1165⟩,⟨Z1952,Z5586,Z1952,Z1952⟩,⟨Z2700,Z6746,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z535 91),Z3789,Z7720,(R u91 Z535 91)⟩,⟨Z1331,(R (R Z4938 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2061,Z5860,Z2061,Z2061⟩,⟨(R u53 Z2822 53),Z6919,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4080 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u14 Z1508 14),(R (R Z5037 u15 15) u79 79),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2266,(R (R Z6230 u64 64) u128 128),Z2266,Z2266⟩,⟨Z3052,(R (R Z7081 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3424,Z7359,(R u68 Z162 68)⟩,⟨Z1097,Z4291,Z1097,Z1097⟩,⟨Z1805,Z5352,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6600 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3663,(R Z7508 u46 46),(R u4 Z346 4)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z4642 u109 109),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1973,(R Z5708 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2729 53),Z6777,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3835,Z7760,(R u68 Z581 68)⟩,⟨(R u91 Z1381 91),(R (R (R Z4971 u15 15) u79 79) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2100 57),Z5994,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u56 Z2884 56) u64 64),Z6976,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨Z905,(R (R Z4097 u15 15) u79 79),Z905,Z905⟩,⟨Z1544,Z5062,Z1544,Z1544⟩,⟨Z2310,Z6298,Z2310,Z2310⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z7124 u46 46),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3209,(R (R Z7172 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z970,Z4124,Z970,Z970⟩,⟨(R u32 Z1612 32),(R Z5154 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2412,Z6377,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z207 65),Z3506,Z7399,(R u65 Z207 65)⟩,⟨Z1122,Z4418,Z1122,Z1122⟩,⟨(R u68 Z1853 68),Z5403,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,(R Z6690 u46 46),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z398 1),Z3725,Z7609,(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z4722,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2012,(R Z5776 u106 106),Z2012,Z2012⟩,⟨Z2753,(R (R Z6838 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u14 Z657 14),Z3880,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u14 Z657 14)⟩,⟨Z1447,(R (R Z5005 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2212,(R (R Z6098 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z2941 121),(R Z7031 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,(R (R Z7282 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z4186,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1700 65),Z5228,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6454,Z2461,Z2461⟩⟩,⟨⟨Z270,Z3568,Z7448,Z270⟩,⟨Z1151,(R Z4514 u106 106),Z1151,Z1151⟩,⟨Z1893,(R Z5559 u109 109),Z1893,Z1893⟩,⟨(R u56 Z2671 56),Z6725,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z464,Z3759,(R (R Z7672 u64 64) u128 128),Z464⟩,⟨Z1313,(R (R Z4923 u15 15) u79 79),Z1313,Z1313⟩,⟨(R u56 Z2038 56),(R Z5822 u109 109),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2789 117),Z6887,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4057 u15 15) u79 79),(R Z7837 u46 46),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1496,(R (R Z5023 u15 15) u79 79),Z1496,Z1496⟩,⟨(R Z2241 u123 123),Z6162,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 Z2973 121),Z7065,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3375,Z7333,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4258,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1762 u106 106),(R Z5285 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2498,(R (R Z6532 u64 64) u128 128),Z2498,Z2498⟩⟩,⟨⟨Z323,Z3619,(R Z7475 u46 46),Z323⟩,⟨Z1174,(R Z4586 u106 106),Z1174,Z1174⟩,⟨Z1959,Z5673,Z1959,Z1959⟩,⟨(R Z2713 u120 120),Z6752,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3803,(R (R Z7731 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1337,(R (R Z4943 u15 15) u79 79),Z1337,Z1337⟩,⟨(R Z2077 u120 120),Z5867,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2846 117),Z6930,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z864,(R (R Z4085 u15 15) u79 79),Z864,Z864⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z5042 u15 15) u79 79),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2274,Z6246,Z2274,Z2274⟩,⟨(R Z3073 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3430,(R (R Z7369 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1102,Z4306,Z1102,Z1102⟩,⟨Z1815,Z5366,Z1815,Z1815⟩,⟨Z2576,Z6634,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z353 4),Z3677,Z7520,(R u4 Z353 4)⟩,⟨Z1211,Z4665,Z1211,Z1211⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨(R u53 Z2736 53),Z6784,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3841,(R (R Z7768 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z4976 u15 15) u79 79),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6014 u46 46),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2917 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z914,(R (R Z4102 u15 15) u79 79),Z914,Z914⟩,⟨(R (R Z1552 u78 78) u96 96),Z5070,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2320 u46 46),Z6318,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7133 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3232 u64 64),Z7191,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),Z4134,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1620 32),(R Z5169 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2426 u15 15),Z6390,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨(R u65 Z214 65),Z3531,(R (R Z7422 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1126,Z4478,Z1126,Z1126⟩,⟨(R u68 Z1860 68),Z5409,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2639,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3730,(R (R Z7642 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4909 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2020,(R Z5786 u106 106),Z2020,Z2020⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6852 u46 46),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u14 Z664 14),Z3884,Z7821,(R u14 Z664 14)⟩,⟨Z1470,(R (R Z5010 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2219,Z6110,Z2219,Z2219⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7036 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3333,Z7295,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4209,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1720,Z5257,Z1720,Z1720⟩,⟨(R (R Z2477 u46 46) u64 64),Z6474,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3591,(R Z7457 u46 46),(R Z279 u78 78)⟩,⟨Z1156,Z4551,Z1156,Z1156⟩,⟨(R u117 Z1909 117),Z5570,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 Z2678 56),Z6736,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3775,(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1317,(R (R Z4928 u15 15) u79 79),Z1317,Z1317⟩,⟨(R u56 Z2044 56),(R Z5836 u109 109),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6893,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4066 u15 15) u79 79),(R (R Z7842 u64 64) u128 128),(R (R Z809 u79 79) u96 96)⟩,⟨Z1500,(R (R Z5028 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2245,Z6186,Z2245,Z2245⟩,⟨(R u121 Z2979 121),Z7070,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3386,(R Z7339 u46 46),(R u4 Z151 4)⟩,⟨(R u117 Z1065 117),(R Z4274 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1777,Z5296,Z1777,Z1777⟩,⟨(R Z2504 u128 128),(R Z6553 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z332 u79 79),Z3635,Z7480,(R Z332 u79 79)⟩,⟨Z1179,Z4610,Z1179,Z1179⟩,⟨Z1964,Z5688,Z1964,Z1964⟩,⟨(R Z2717 u120 120),Z6768,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3826,(R Z7744 u46 46),(R u4 Z560 4)⟩,⟨(R u91 Z1368 91),(R (R Z4947 u15 15) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2081 u120 120),Z5962,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u56 Z2865 56),Z6940,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z885,(R (R (R Z4089 u15 15) u79 79) u109 109),Z885,Z885⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5048 u15 15) u79 79),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2285,Z6270,Z2285,Z2285⟩,⟨Z3092,Z7108,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3456,Z7381,(R u68 Z170 68)⟩,⟨Z1107,Z4378,Z1107,Z1107⟩,⟨(R u4 Z1822 4),(R Z5376 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2584,(R (R Z6650 u64 64) u128 128),Z2584,Z2584⟩⟩,⟨⟨(R u68 Z367 68),Z3684,(R (R Z7545 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R (R Z1232 u96 96) u120 120),Z4674,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1986,Z5732,Z1986,Z1986⟩,⟨(R u117 Z2740 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z609 14),Z3860,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u14 Z609 14)⟩,⟨(R u32 Z1405 32),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2151,(R (R Z6028 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u57 Z2921 57),Z7010,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z924,(R (R Z4110 u15 15) u79 79),Z924,Z924⟩,⟨(R u32 Z1562 32),(R Z5080 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6334 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3158,(R Z7141 u46 46),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,Z7232,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z4154,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5177,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2444,Z6410,Z2444,Z2444⟩⟩,⟨⟨Z228,Z3538,(R Z7430 u46 46),Z228⟩,⟨Z1130,Z4486,Z1130,Z1130⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨Z2658,(R (R Z6708 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z428 65),Z3737,Z7657,(R u65 Z428 65)⟩,⟨Z1290,(R (R (R Z4913 u15 15) u79 79) u109 109),Z1290,Z1290⟩,⟨Z2025,(R Z5795 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2761 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z4049 u15 15) u79 79),(R Z7827 u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1474,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1474,Z1474⟩,⟨Z2226,Z6126,Z2226,Z2226⟩,⟨(R u57 Z2949 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3351,Z7302,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4213 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1734,Z5263,Z1734,Z1734⟩,⟨Z2482,(R (R Z6490 u64 64) u128 128),Z2482,Z2482⟩⟩,⟨⟨(R Z302 u15 15),Z3596,(R Z7464 u46 46),(R Z302 u15 15)⟩,⟨Z1161,(R (R Z4558 u106 106) u109 109),Z1161,Z1161⟩,⟨Z1937,Z5576,Z1937,Z1937⟩,⟨(R u56 Z2683 56),Z6740,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z515 u15 15),Z3782,(R (R Z7696 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1326,(R (R Z4932 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2052,Z5852,Z2052,Z2052⟩,⟨(R u53 Z2818 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4076 u15 15) u79 79),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R u32 Z1504 32),(R (R (R Z5033 u15 15) u79 79) u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2255,Z6210,Z2255,Z2255⟩,⟨(R u57 Z3002 57),Z7076,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3413,Z7350,(R u4 Z157 4)⟩,⟨Z1076,Z4285,Z1076,Z1076⟩,⟨Z1789,(R Z5330 u106 106),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6568 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3645,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),(R Z4626 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1968,Z5695,Z1968,Z1968⟩,⟨(R u53 Z2724 53),Z6772,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3830,(R (R Z7753 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u91 Z1373 91),(R (R Z4967 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2089 57),Z5978,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R Z6958 u64 64) u128 128),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z897,(R (R Z4093 u15 15) u79 79),Z897,Z897⟩,⟨(R u14 Z1520 14),(R (R Z5055 u15 15) u79 79),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2291 u106 106),Z6286,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3099 u123 123) u128 128),Z7115,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3491,(R (R Z7387 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1114,(R Z4390 u109 109),Z1114,Z1114⟩,⟨(R u4 Z1831 4),Z5387,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2601,Z6662,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z377 68),Z3692,Z7567,(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z4686,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2001,Z5746,Z2001,Z2001⟩,⟨(R u117 Z2744 117),Z6819,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z3868,Z7800,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1413 32),(R (R Z4996 u15 15) u79 79),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2161 u46 46),Z6042,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2928 57),(R Z7018 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4114 u15 15) u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u91 Z1592 91),Z5103,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6346 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7155,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40102 ok40102)
