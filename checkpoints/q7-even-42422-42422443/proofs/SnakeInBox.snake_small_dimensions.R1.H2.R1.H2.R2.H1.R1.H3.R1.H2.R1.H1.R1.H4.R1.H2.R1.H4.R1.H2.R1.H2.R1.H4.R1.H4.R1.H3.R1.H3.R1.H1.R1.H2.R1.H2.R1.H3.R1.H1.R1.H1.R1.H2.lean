import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s28745 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 786437) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 13825441870) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 1022435873004388378) (lf 15638143177) (lf 15638143177)) (node (lf 8121147447) (lf 90170020102166) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 8926314550) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 810743598760230958) (lf 131404458746023) (lf 131404458746023)) (node (lf 65427317923927) (lf 15235334214) (lf 65427317923927) (lf 65427317923927)) (node (lf 3227913) (lf 846764696245076000) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 13825064988) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 1144013269855338548) (lf 31339772698647) (lf 31339772698647)) (node (lf 843875) (lf 792710505600253964) (lf 843875) (lf 843875)) (node (lf 3277113) (lf 127554489745446) (lf 3277113) (lf 3277113))) (node (node (lf 33537050976269) (lf 131952938975276) (lf 33537050976269) (lf 33537050976269)) (node (lf 1432179320012849198) (lf 131949717749860) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7315497005) (lf 103363622961166) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 891820483728162884) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 1015815) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 16107044964) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1022420480512458788) (lf 1695823) (lf 1695823)) (node (lf 13872496543863466164280) (lf 828744800177422358) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 24740957888523) (lf 8926314572) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702673) (lf 95664223125550) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068439) (lf 6493893502061884063756) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195157) (lf 122056528871456) (lf 3195157) (lf 3195157))) (node (node (lf 47832447000599) (lf 927837185984806940) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511308765289616048152) (lf 131949717749814) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731273498697) (lf 972854491232206860) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342661) (lf 891809488611885104) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 139649654702126) (lf 11476983971) (lf 11476983971)) (node (lf 855787295642878112) (lf 1022418279878557708) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16175194287) (lf 7305586274501646270484) (lf 16175194287) (lf 16175194287)) (node (lf 3416479) (lf 1044953867785797712) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1351813) (lf 95661135872005) (lf 1351813) (lf 1351813)) (node (lf 130304812916909) (lf 7896017206044386557996) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071978770998050958) (lf 1044959919260631078) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1040507) (lf 122055857782806) (lf 1040507) (lf 1040507))) (node (node (lf 927820697673220230) (lf 1117010364392734806) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170899) (lf 95665833951278) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 8559955859918876213260) (lf 16711885015) (lf 16711885015)) (node (lf 3260709) (lf 855774094523088932) (lf 3260709) (lf 3260709))) (node (node (lf 3825410069) (lf 1144016568389681180) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 102262903701562) (lf 105016045559963) (lf 105016045559963)) (node (lf 909421) (lf 7969669057857863204878) (lf 909421) (lf 909421)) (node (lf 3178841) (lf 891813886658396216) (lf 3178841) (lf 3178841))) (node (node (lf 810742502202318980) (lf 786486) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 11953832472922519257092) (lf 78071970005006) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132507124990128) (lf 7010510426915794632724) (lf 132507124990128) (lf 132507124990128)) (lf 1105948))) (node (node (node (lf 1106053) (lf 837768495663366196) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 963864886579478572) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151171) (lf 15235219512) (lf 5839151171) (lf 5839151171)) (node (lf 140204310257855) (lf 118757591285786) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805715087) (lf 136347495743495) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995733) (lf 8855364995867386429492) (lf 103915996995733) (lf 103915996995733)) (node (lf 1576312652513853518) (lf 6493974566855176880140) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3522863) (lf 8560118003799113007142) (lf 3522863) (lf 3522863))) (node (node (lf 1269787) (lf 136347495743516) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 1144027563506270286) (lf 68723570860061) (lf 68723570860061)) (node (lf 1958091) (lf 91268994875406) (lf 1958091) (lf 1958091)) (node (lf 3457381) (lf 7969885255928744820796) (lf 3457381) (lf 3457381))) (node (node (lf 3825541157) (lf 139650460008506) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1022401787874983958) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 118757188632596) (lf 1859763) (lf 1859763)) (lf 11543830572)))) (node (node (node (node (lf 155659) (lf 819205) (lf 155659) (lf 155659)) (node (lf 3154468875) (lf 14362132566) (lf 3154468875) (lf 3154468875)) (node (lf 13893198019) (lf 1022408385615937568) (lf 13893198019) (lf 13893198019)) (node (lf 7986798679) (lf 7305658333195195957270) (lf 7986798679) (lf 7986798679))) (node (node (lf 80396297311661228071944203) (lf 139646432886789) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959783715651726) (lf 963865983540707374) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232641470535) (lf 127558583386192) (lf 52232641470535) (lf 52232641470535)) (node (lf 3490059) (lf 8191210140623480274976) (lf 3490059) (lf 3490059))) (node (node (lf 1220629) (lf 835612) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 1144016568389681206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1859747) (lf 828739302619283468) (lf 1859747) (lf 1859747)) (node (lf 3440955) (lf 8560118009296671146032) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777241) (lf 98967723868206) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866543) (lf 131949717749862) (lf 140200551866543) (lf 140200551866543)) (node (lf 7584211047) (lf 7305793436785970806798) (lf 7584211047) (lf 7584211047)) (node (lf 3473779) (lf 999906875724660804) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597579) (lf 17046757502) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 16107044966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 1022435873675477028) (lf 52232238784527) (lf 52232238784527)) (node (lf 136905775325369) (lf 7010609507207108591638) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81000834017446539126980612) (lf 139646903238732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833321) (lf 927837189072076846) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568621101206) (lf 639588118269378572) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3162391) (lf 747687703466000420) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546404981246148614) (lf 98959670804508) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614280873) (lf 927843783054819386) (lf 136901614280873) (lf 136901614280873)) (node (lf 66528037642341) (lf 122055186694156) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342663) (lf 1044931877553176624) (lf 3342663) (lf 3342663))) (node (node (lf 55528357437477) (lf 117659824472116) (lf 55528357437477) (lf 55528357437477)) (node (lf 104465954111648) (lf 1022435872064864268) (lf 104465954111648) (lf 104465954111648)) (node (lf 1974385) (lf 6936669407425293664276) (lf 1974385) (lf 1974385)) (node (lf 3539325) (lf 122060286967896) (lf 3539325) (lf 3539325)))) (node (node (node (lf 319495) (lf 963865986695086126) (lf 319495) (lf 319495)) (node (lf 130304812884109) (lf 9371756731943835041836) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412365) (lf 1022425978875985968) (lf 53331750412365) (lf 53331750412365)) (node (lf 1711436586065756220) (lf 87971265249306) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1187857) (lf 8322285575) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1144009971320455214) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 6936651388628737638412) (lf 16711885001) (lf 16711885001)) (node (lf 3227943) (lf 127554355527716) (lf 3227943) (lf 3227943))) (node (node (lf 5973155865) (lf 131948912148508) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 1116994970491748410) (lf 105015911211163) (lf 105015911211163)) (node (lf 909411) (lf 720654011073822734) (lf 909411) (lf 909411)) (node (lf 3293529) (lf 12348686392) (lf 3293529) (lf 3293529))) (node (node (lf 88859811084653856798556166) (lf 16643981366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1022399588717477908) (lf 1630279) (lf 1630279)) (node (lf 958563) (lf 6936804515414115024916) (lf 958563) (lf 958563)) (lf 98964972404764))) (node (node (node (lf 1646727) (lf 98964972814388) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 1080958476085919788) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777813) (lf 124807186874428) (lf 1777813) (lf 1777813)) (node (lf 140204243140798) (lf 738678305187987488) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 11879587985) (lf 139647037456486) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 98964368785460) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699579599) (lf 6125057699778824273932) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260721) (lf 7305757421183091310630) (lf 3260721) (lf 3260721))) (node (node (lf 12550627475) (lf 131949717749788) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 117656066506838) (lf 68723570745373) (lf 68723570745373)) (node (lf 1663147) (lf 7969786151448175050766) (lf 1663147) (lf 1663147)) (node (lf 3457383) (lf 122058407919676) (lf 3457383) (lf 3457383))) (node (node (lf 7046897705) (lf 819276) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1022425977131155478) (lf 7047028807) (lf 7047028807)) (node (lf 8121131109) (lf 7010456384819777716246) (lf 8121131109) (lf 8121131109)) (lf 12080701492)))) (node (node (node (node (lf 548883) (lf 835591) (lf 548883) (lf 548883)) (node (lf 11745452195) (lf 139652339056726) (lf 11745452195) (lf 11745452195)) (node (lf 1663115) (lf 124805307826208) (lf 1663115) (lf 1663115)) (node (lf 16712130775) (lf 91269531746326) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624254603) (lf 102263507484730) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672361) (lf 1116988373153005614) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 1044959922616074328) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293453) (lf 107762877497376) (lf 3293453) (lf 3293453))) (node (node (lf 10182728842672787832836) (lf 17046683676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 117654589980726) (lf 66524279136309) (lf 66524279136309)) (node (lf 107598678076771388835266596) (lf 7305757406889440149516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178813) (lf 8191201142220318539824) (lf 3178813) (lf 3178813))) (node (node (lf 10625756950164750401552) (lf 113261375242286) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819341473) (lf 1144046255204171888) (lf 12819341473) (lf 12819341473)) (node (lf 8523735143) (lf 891790796914212878) (lf 8523735143) (lf 8523735143)) (node (lf 3408249) (lf 122058944790596) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 837764097616855084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 136355548954736) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439695047) (lf 1022418281623388198) (lf 122609439695047) (lf 122609439695047)) (node (lf 136904835801273) (lf 855766397941694486) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 94567664820356) (lf 1080977169192976462) (lf 94567664820356) (lf 94567664820356)) (node (lf 16174686353) (lf 1144009971320225838) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348809) (lf 5903624713299868942348) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293463) (lf 8560081973902582349860) (lf 3293463) (lf 3293463))) (node (node (lf 117657945956486) (lf 1144013269854748700) (lf 117657945956486) (lf 117657945956486)) (node (lf 1116994424494424216) (lf 927843784262795322) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136905372803273) (lf 8559955861018387841038) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440975) (lf 127555160834096) (lf 3440975) (lf 3440975))) (node (node (lf 88255274378863047984037892) (lf 131953475846196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5570601027) (lf 1022398488803180558) (lf 5570601027) (lf 5570601027)) (node (lf 13577312605488510992432) (lf 6789122476433113088020) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3441023))) (node (node (node (lf 1368199) (lf 1080959575597105157) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 837764093791649836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 15235153968) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826975096895) (lf 96767358402586) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5435957263) (lf 136347495727109) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 7600896326860307644468) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826971) (lf 82472767504396) (lf 1826971) (lf 1826971)) (node (lf 3440941) (lf 792724799251415078) (lf 3440941) (lf 3440941))) (node (node (lf 14563877015) (lf 6711672860) (lf 14563877015) (lf 14563877015)) (node (lf 846779546229620890) (lf 1144027563506122828) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 811051) (lf 90169483231246) (lf 811051) (lf 811051)) (node (lf 3375457) (lf 127555697705016) (lf 3375457) (lf 3375457))) (node (node (lf 95668787273862) (lf 113262180548666) (lf 95668787273862) (lf 95668787273862)) (node (lf 98531217821732469624815622) (lf 1022408384810631188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811091) (lf 846758099175309332) (lf 811091) (lf 811091)) (lf 9060483100))) (node (node (node (lf 1646725) (lf 98964972994612) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 9372026947921477763116) (lf 97318524510351) (lf 97318524510351)) (node (lf 2007189) (lf 15235252284) (lf 2007189) (lf 2007189)) (node (lf 3195139) (lf 91270202834976) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 1144050653720461432) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1116991671688265780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332689952801) (lf 90169349013516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 7231979452087373643814) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236557) (lf 98967589650476) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399665325) (lf 131948912361568) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389533805) (lf 6936804512115580141582) (lf 8389533805) (lf 8389533805)) (node (lf 3359083) (lf 972881979022901310) (lf 3359083) (lf 3359083))) (node (node (lf 15637749927) (lf 1015884) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 1044959918186889238) (lf 5973352521) (lf 5973352521)) (node (lf 7852564533) (lf 6789122477532624715798) (lf 7852564533) (lf 7852564533)) (lf 12483338298)))) (node (node (node (node (lf 1204357) (lf 16644087928) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 16643981408) (lf 12550758539) (lf 12550758539)) (node (lf 12248998395249496195084) (lf 15235022880) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528440295481) (lf 8191147084731138834454) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11476885643) (lf 1116994971095728186) (lf 11476885643) (lf 11476885643)) (node (lf 11879702701) (lf 837765196524503086) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 15571116136) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 972865486348484640) (lf 3260687) (lf 3260687))) (node (node (lf 12147925139) (lf 94564442800156) (lf 12147925139) (lf 12147925139)) (node (lf 11511025036863824265240) (lf 139646433263670) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 108203214782563297027211302) (lf 8560172032700990390284) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 882802289357127728) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 11677777966) (lf 2886000675) (lf 2886000675)) (node (lf 12685090993) (lf 1022401787203895308) (lf 12685090993) (lf 12685090993)) (node (lf 8523735087) (lf 122055320911886) (lf 8523735087) (lf 8523735087)) (node (lf 3187075) (lf 8560262136579375169606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 303109) (lf 1116987274514333740) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 139654620758136) (lf 103915728511141) (lf 103915728511141)) (node (lf 131406606491791) (lf 91266109538342) (lf 131406606491791) (lf 131406606491791)) (node (lf 9187586568371679461560) (lf 108861718052886) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9961593105863934074886) (lf 117656804655190) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959857203) (lf 95665833934894) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 6936642381429482881036) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211553) (lf 8560118002699601379364) (lf 3211553) (lf 3211553))) (node (node (lf 2214797335) (lf 136347495350300) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 963872583160873018) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131957033337000) (lf 6493929531958414721038) (lf 131957033337000) (lf 131957033337000)) (node (lf 3244369) (lf 846777890384609336) (lf 3244369) (lf 3244369))) (node (node (lf 6641602578041397330052) (lf 12482723894) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1017924579749298371) (lf 1022413881966198798) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 132507057856689) (lf 6125057704176870785044) (lf 132507057856689) (lf 132507057856689)) (lf 95666437472263))) (node (node (node (lf 335897) (lf 95666572329006) (lf 335897) (lf 335897)) (node (lf 26941189349415) (lf 837764097012875308) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192777) (lf 1022425979412856888) (lf 62128917192777) (lf 62128917192777)) (node (lf 14093884496544902398014) (lf 846761397710192666) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288604689) (lf 139646903238756) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447603) (lf 927840484519936052) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332690001999) (lf 6936669403027247153164) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359023) (lf 6936804525309719674918) (lf 3359023) (lf 3359023))) (node (node (lf 12416458905) (lf 6845923356) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 131948912361548) (lf 33539064504349) (lf 33539064504349)) (node (lf 1941731) (lf 7305658328797149446158) (lf 1941731) (lf 1941731)) (node (lf 3514795) (lf 8560145037491505184828) (lf 3514795) (lf 3514795))) (node (node (lf 3288670247) (lf 12483084346) (lf 3288670247) (lf 3288670247)) (node (lf 927851487757353094) (lf 124804502519828) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007267) (lf 8560172037099036901396) (lf 2007267) (lf 2007267)) (lf 136347495137287))) (node (node (node (lf 1384601) (lf 8926101558) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 6862999539014284247086) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775721043) (lf 124807857963078) (lf 52232775721043) (lf 52232775721043)) (node (lf 3547567) (lf 6936804522011184791584) (lf 3547567) (lf 3547567))) (node (node (lf 5570256915) (lf 12080021532) (lf 5570256915) (lf 5570256915)) (node (lf 9002857885867424645268) (lf 1144013269855158324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401457315872) (lf 8560036924712169029644) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473719) (lf 108862791794726) (lf 3473719) (lf 3473719))) (node (node (lf 33537051025421) (lf 117659287601196) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576148527) (lf 139646433460320) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315693645) (lf 101164599672846) (lf 7315693645) (lf 7315693645)) (node (lf 3375473) (lf 8191327250706466537534) (lf 3375473) (lf 3375473))) (node (node (lf 12416589993) (lf 13825245262) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1022418280818081818) (lf 14564270279) (lf 14564270279)) (node (lf 2023543) (lf 87970996813846) (lf 2023543) (lf 2023543)) (lf 13825515598))))) (node (node (node (node (node (lf 155655) (lf 1089632) (lf 155655) (lf 155655)) (node (lf 3959791659) (lf 139651802185806) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1044959918455324698) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 6789149499130388987926) (lf 8523800679) (lf 8523800679))) (node (node (lf 1006739467) (lf 131950321729590) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 9371756733043346669614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 124809065988176) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 103364830920736) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 14362001436) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 102259682132022) (lf 34638307581975) (lf 34638307581975)) (node (lf 811075) (lf 96766418878476) (lf 811075) (lf 811075)) (node (lf 3309881) (lf 6936804530807277813808) (lf 3309881) (lf 3309881))) (node (node (lf 10478020867438799962124) (lf 136350985551916) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819325103) (lf 1144046255204073572) (lf 12819325103) (lf 12819325103)) (node (lf 16175177901) (lf 8191210130727875624974) (lf 16175177901) (lf 16175177901)) (node (lf 3359091) (lf 8191246189211708604484) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 1106044) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 16643981412) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535523139599) (lf 1022421580024102948) (lf 44535523139599) (lf 44535523139599)) (node (lf 13872496543863466033208) (lf 7969822184643240591382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 42334217805837) (lf 131950321729612) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 927837187193028654) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 6789041407241773760524) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227925) (lf 127554087092256) (lf 3227925) (lf 3227925))) (node (node (lf 47832446984211) (lf 95663954444316) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416622761) (lf 1144046255204073526) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642343) (lf 999876089399083020) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 7969885249331675054128) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 12080037940) (lf 12013854883) (lf 12013854883)) (node (lf 104466222612656) (lf 1022420478901846028) (lf 104466222612656) (lf 104466222612656)) (node (lf 17114718415) (lf 82473304375316) (lf 17114718415) (lf 17114718415)) (node (lf 3441021) (lf 14496235600) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1613957) (lf 95666437537838) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 810742497369554988) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998018190) (lf 15235072038) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1007675) (lf 127553416003606) (lf 1007675) (lf 1007675))) (node (node (lf 7600842263877932630150) (lf 8926298208) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 1144009971320274990) (lf 12550824099) (lf 12550824099)) (node (lf 14564384921) (lf 81373255860236) (lf 14564384921) (lf 14564384921)) (node (lf 3309861) (lf 104464611000356) (lf 3309861) (lf 3309861))) (node (node (lf 5972893717) (lf 113254932774940) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 1144016568390025274) (lf 103916399648923) (lf 103916399648923)) (node (lf 893027) (lf 82472901722126) (lf 893027) (lf 893027)) (node (lf 3211609) (lf 7969885253729721565240) (lf 3211609) (lf 3211609))) (node (node (lf 1368103) (lf 819254) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 124804099866638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507124957360) (lf 7231871355800711905300) (lf 132507124957360) (lf 132507124957360)) (lf 94566925828124))) (node (node (node (lf 1187975) (lf 98964972601396) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 1080958476085887020) (lf 34637904994319) (lf 34637904994319)) (node (lf 1522263958621798418) (lf 1022421581634715708) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 140203773386943) (lf 122056126218266) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879456911) (lf 8926494822) (lf 11879456911) (lf 11879456911)) (node (lf 99517816152213) (lf 927840487606960180) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038159) (lf 6936696424625011425292) (lf 14967038159) (lf 14967038159)) (node (lf 3178801) (lf 101166210285606) (lf 3178801) (lf 3178801))) (node (node (lf 32437539397651) (lf 8322334748) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661785629) (lf 1080977167783608398) (lf 33538661785629) (lf 33538661785629)) (node (lf 1958059) (lf 6789194530728616263694) (lf 1958059) (lf 1958059)) (node (lf 3359079) (lf 108864268189756) (lf 3359079) (lf 3359079))) (node (node (lf 7046766629) (lf 13825065036) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 1022405086409916438) (lf 4899528773) (lf 4899528773)) (node (lf 135256306630834) (lf 122055723565076) (lf 135256306630834) (lf 135256306630834)) (lf 11678031918)))) (node (node (node (node (lf 286731) (lf 1089636) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 131955757547606) (lf 11745468587) (lf 11745468587)) (node (lf 1695947) (lf 1022418281220735008) (lf 1695947) (lf 1695947)) (node (lf 7986798647) (lf 747680006884605974) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 139646903238710) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 95664222945326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641470487) (lf 811088) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195149) (lf 104464342564896) (lf 3195149) (lf 3195149))) (node (node (lf 29139004465171) (lf 16107044892) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 113256409186358) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 8191183108030599725068) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 101166881374256) (lf 3473723) (lf 3473723))) (node (node (lf 53328528777233) (lf 11677384750) (lf 53328528777233) (lf 53328528777233)) (node (lf 139650796044462) (lf 1144046255204073574) (lf 139650796044462) (lf 139650796044462)) (node (lf 8523751535) (lf 882783597659455502) (lf 8523751535) (lf 8523751535)) (node (lf 3539315) (lf 1044942872669454404) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1335443) (lf 783720902088310828) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 16643981414) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 1044959919126413348) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641238745) (lf 7305757412386998288406) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 774698310208405636) (lf 113256409186309) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 95664223289390) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270018969750) (lf 7969633027961332547596) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211543) (lf 8560036937906308562980) (lf 3211543) (lf 3211543))) (node (node (lf 10256777044238889312262) (lf 98962489376796) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 136901614280857) (lf 102261024456762) (lf 136901614280857) (lf 136901614280857)) (node (lf 62129454227529) (lf 127552744914956) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457357) (lf 11811815472) (lf 3457357) (lf 3457357))) (node (node (lf 55528894308389) (lf 12080382004) (lf 55528894308389) (lf 55528894308389)) (node (lf 103366442483872) (lf 1044959917515800588) (lf 103366442483872) (lf 103366442483872)) (node (lf 62129856716849) (lf 693635711844433940) (lf 62129856716849) (lf 62129856716849)) (node (lf 3359103) (lf 127557845188696) (lf 3359103) (lf 3359103)))) (node (node (node (lf 581639) (lf 95666437881902) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 837764092583657516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434573) (lf 124806381568048) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711436586065690684) (lf 90170288537626) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1140973581) (lf 139646903238752) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 837768490630168628) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711884953) (lf 7010438364923710062604) (lf 16711884953) (lf 16711884953)) (node (lf 3260711) (lf 6789194543922755797030) (lf 3260711) (lf 3260711))) (node (node (lf 10268893333) (lf 8322121756) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221098) (lf 9372062984415078187066) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 909387) (lf 7969714093854136991758) (lf 909387) (lf 909387)) (node (lf 3342681) (lf 8191327247407931654200) (lf 3342681) (lf 3342681))) (node (node (lf 783718705347707014) (lf 1015862) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687883331) (lf 1022401787740766228) (lf 56630687883331) (lf 56630687883331)) (node (lf 958515) (lf 7010591491709087449108) (lf 958515) (lf 958515)) (lf 98965106622492))) (node (node (node (lf 1187973) (lf 1080962875541815348) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122137102) (lf 1144008871808630828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443449541) (lf 1022435875286089788) (lf 16443449541) (lf 16443449541)) (node (lf 140203706269886) (lf 90170691190816) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 792721505079378060) (lf 131950321827952) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 134702591025317) (lf 1144013269855109172) (lf 134702591025317) (lf 134702591025317)) (node (lf 139652943757518) (lf 6789140486433576091660) (lf 139652943757518) (lf 139652943757518)) (node (lf 3309873) (lf 846767994779959334) (lf 3309873) (lf 3309873))) (node (node (lf 12550627467) (lf 1144046255204073500) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734476825231388) (lf 6845923424) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1071986468854513834) (lf 8191147080333092323342) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3506535) (lf 127555966140476) (lf 3506535) (lf 3506535))) (node (node (lf 11342766245) (lf 835660) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 124804636737558) (lf 5436416069) (lf 5436416069)) (node (lf 8121131061) (lf 7305604289999667413014) (lf 8121131061) (lf 8121131061)) (lf 442373)))) (node (node (node (node (lf 548899) (lf 1106022) (lf 548899) (lf 548899)) (node (lf 12550791339) (lf 819296) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 1022435873407041568) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783959) (lf 6789194535126662774806) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403045515) (lf 102263507681338) (lf 10403045515) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 95665833558062) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 15235481688) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162383) (lf 891800692518862880) (lf 3162383) (lf 3162383))) (node (node (lf 10182836929063844724740) (lf 783720896249823260) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136297) (lf 131948912312374) (lf 66524279136297) (lf 66524279136297)) (node (lf 57731273252903) (lf 103363488743436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162431) (lf 103365904662576) (lf 3162431) (lf 3162431))) (node (node (lf 10805772432) (lf 117659421818926) (lf 10805772432) (lf 10805772432)) (node (lf 12819308721) (lf 1022395190134030348) (lf 12819308721) (lf 12819308721)) (node (lf 7449927759) (lf 108861181181966) (lf 7449927759) (lf 7449927759)) (node (lf 3424633) (lf 127556503011396) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 94566926090284) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 16107143280) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439694991) (lf 1022420480646676518) (lf 122609439694991) (lf 122609439694991)) (node (lf 1121531563521933528) (lf 104463671476246) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1171471) (lf 1080977169327194190) (lf 1171471) (lf 1171471)) (node (lf 8855234388183685070992) (lf 95664357539886) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769431) (lf 6051198665889813790732) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 96768029491236) (lf 3277083) (lf 3277083))) (node (node (lf 117657878806662) (lf 102258474139676) (lf 117657878806662) (lf 117657878806662)) (node (lf 1531963) (lf 927843784531230778) (lf 1531963) (lf 1531963)) (node (lf 136905372803241) (lf 81373390077966) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457359) (lf 7010609525898806263864) (lf 3457359) (lf 3457359))) (node (node (lf 88255274414891845003001860) (lf 136351522422836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570617411) (lf 1022399588314824718) (lf 5570617411) (lf 5570617411)) (node (lf 111225344864161882050265136) (lf 6936696429023057936404) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3473791))) (node (node (node (lf 1630343) (lf 1080959577006932014) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 837764095133827116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 11812167728) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438225983) (lf 6936804518712649908250) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214731789) (lf 136348368306276) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 8855274923874838855732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1663131) (lf 5903651734897633214476) (lf 1663131) (lf 1663131)) (node (lf 3457325) (lf 8191147093527231856678) (lf 3457325) (lf 3457325))) (node (node (lf 10805780629) (lf 6845890588) (lf 10805780629) (lf 10805780629)) (node (lf 855786745484361882) (lf 8322285644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 614443) (lf 6494001589552452780046) (lf 614443) (lf 614443)) (node (lf 3408225) (lf 7231979464182001549372) (lf 3408225) (lf 3408225))) (node (node (lf 95668720124038) (lf 117660227125306) (lf 95668720124038) (lf 95668720124038)) (node (lf 118210990497987) (lf 1022418280415428628) (lf 118210990497987) (lf 118210990497987)) (node (lf 811059) (lf 103364025614356) (lf 811059) (lf 811059)) (lf 8926298140))) (node (node (node (lf 1253521) (lf 1144013269854748677) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 1116987273910353964) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443285653) (lf 1044959920871243838) (lf 16443285653) (lf 16443285653)) (node (lf 3416479) (lf 792721500716531744) (lf 3416479) (lf 3416479))) (node (node (lf 1812127763) (lf 139646903238780) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 1144013269855141940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287299617) (lf 6936723446222775697420) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 855775194034716710) (lf 3522869) (lf 3522869))) (node (node (lf 33537319477275) (lf 11543167020) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685058221) (lf 139646433280096) (lf 12685058221) (lf 12685058221)) (node (lf 7584194637) (lf 7305739393590442262542) (lf 7584194637) (lf 7584194637)) (node (lf 3391851) (lf 999903577189777470) (lf 3391851) (lf 3391851))) (node (node (lf 11879653541) (lf 17046683724) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 15234940950) (lf 7047094345) (lf 7047094345)) (node (lf 2040053) (lf 7010483406417541988374) (lf 2040053) (lf 2040053)) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 16644104312) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1015904) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386380) (lf 1022408385884373028) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528306077785) (lf 96767089967126) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624369291) (lf 102263507877946) (lf 13624369291) (lf 13624369291)) (node (lf 97318524526737) (lf 9371783754641110941742) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804250415255) (lf 5534662810227242549260) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 999887084515360800) (lf 3293455) (lf 3293455))) (node (node (lf 12147957909) (lf 1080958476085461020) (lf 12147957909) (lf 12147957909)) (node (lf 11511308765289750364200) (lf 131948912361526) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1908841) (lf 891789697402585100) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 7969876242132420296752) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 131953073193006) (lf 11208532131) (lf 11208532131)) (node (lf 12685090977) (lf 1022405085738827788) (lf 12685090977) (lf 12685090977)) (node (lf 7449731119) (lf 127552879132686) (lf 7449731119) (lf 7449731119)) (node (lf 3219847) (lf 118760544075846) (lf 3219847) (lf 3219847)))) (node (node (node (lf 565253) (lf 94566926483500) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 17046683772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 124805710479398) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1121531562716496056) (lf 972859988790345750) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 113811198713999) (lf 117656804687958) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959873587) (lf 1144009971320258606) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297584074776) (lf 7231790286609372577804) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244321) (lf 101166076067876) (lf 3244321) (lf 3244321))) (node (node (lf 3825410071) (lf 8321941532) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 1080966172667281466) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136355079848104) (lf 6789077437138304417806) (lf 136355079848104) (lf 136355079848104)) (node (lf 3342673) (lf 103366441533496) (lf 3342673) (lf 3342673))) (node (node (lf 774711505958748292) (lf 622646) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 1022418280012775438) (lf 1613893) (lf 1613893)) (node (lf 132507124990184) (lf 7010501419716539875348) (lf 132507124990184) (lf 132507124990184)) (lf 131950321729543))) (node (node (node (lf 598041) (lf 1144009971790233646) (lf 598041) (lf 598041)) (node (lf 34637904994347) (lf 9371783753541599313964) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553310987325458780586000) (lf 124806918438968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 14093884496544365527102) (lf 103364428267546) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5436088337) (lf 139647037456484) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 98962489573428) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825498701911) (lf 693631313797922828) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408175) (lf 7010591501604692099110) (lf 3408175) (lf 3408175))) (node (node (lf 14563942553) (lf 131948912345116) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 131949717749836) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941707) (lf 747675608838094862) (lf 1941707) (lf 1941707)) (node (lf 3375461) (lf 104466221613116) (lf 3375461) (lf 3375461))) (node (node (lf 3825541159) (lf 131953878499386) (lf 3825541159) (lf 3825541159)) (node (lf 963880284776317062) (lf 1022435872601735188) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2007219) (lf 108861583835156) (lf 2007219) (lf 2007219)) (lf 8926494748))) (node (node (node (lf 1646745) (lf 117656670355510) (lf 1646745) (lf 1646745)) (node (lf 105015105904807) (lf 7600869301964008489006) (lf 105015105904807) (lf 105015105904807)) (node (lf 48934106587207) (lf 1022435875957178438) (lf 48934106587207) (lf 48934106587207)) (node (lf 3383707) (lf 828750297735561248) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 442396) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 9150666023434607001652) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585320401457250336) (lf 91268860657676) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522871) (lf 11140726822) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 11543511084) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 136347495743588) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693613) (lf 846754800640425998) (lf 7315693613) (lf 7315693613)) (node (lf 3408241) (lf 118760007204926) (lf 3408241) (lf 3408241))) (node (node (lf 15637815465) (lf 13825261646) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 1022420479841370138) (lf 15638012103) (lf 15638012103)) (node (lf 8523817079) (lf 6125057705276382412822) (lf 8523817079) (lf 8523817079)) (lf 13825531982))))) (node (node (node (node (node (lf 286727) (lf 786439) (lf 286727) (lf 286727)) (node (lf 3154468899) (lf 14362083414) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 15234973722) (lf 5302231115) (lf 5302231115)) (node (lf 8523800663) (lf 6936723451720333836310) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812045835) (lf 136348368306230) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 95662612332590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254343) (lf 122052435230800) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293449) (lf 855771895499833376) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 786460) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1116994970222805046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 811043) (lf 6936804511016068513804) (lf 811043) (lf 811043)) (node (lf 3359035) (lf 7305739412282139934768) (lf 3359035) (lf 3359035))) (node (node (lf 10478020865789331144716) (lf 11543740460) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325179) (lf 1144050653250650212) (lf 17114325179) (lf 17114325179)) (node (lf 16108069036) (lf 8560145012202737745934) (lf 16108069036) (lf 16108069036)) (node (lf 3391859) (lf 108864805060676) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1204363) (lf 17046741118) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 1015908) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 1022424878559035428) (lf 52232238784583) (lf 52232238784583)) (node (lf 136905775456473) (lf 8191183113528157863958) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 80999653353768227677749252) (lf 8322121733) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849681) (lf 927837187461464110) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108007568621101254) (lf 6936615359831718608908) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3277077) (lf 6936723459416915230756) (lf 3277077) (lf 3277077))) (node (node (lf 10256632912558071889926) (lf 95665833492508) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622745) (lf 1144050653250650166) (lf 12416622745) (lf 12416622745)) (node (lf 62129454243913) (lf 9395896332) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260743) (lf 108863462883376) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 104466222612640) (lf 1022425976460066828) (lf 104466222612640) (lf 104466222612640)) (node (lf 17114718383) (lf 5903651739295679725588) (lf 17114718383) (lf 17114718383)) (node (lf 3473789) (lf 14898937936) (lf 3473789) (lf 3473789)))) (node (node (node (lf 122887) (lf 837765197128482862) (lf 122887) (lf 122887)) (node (lf 103915460010125) (lf 8855247897879028072492) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 1022418282294476848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1711436586065756268) (lf 6936696432321592819738) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 927837190414786694) (lf 131950321729632) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550824083) (lf 9372026949020989390894) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 5682272791614206427148) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326245) (lf 11006509092) (lf 3326245) (lf 3326245))) (node (node (lf 3825475609) (lf 6443073564) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 1080966173472718906) (lf 103916399583387) (lf 103916399583387)) (node (lf 893003) (lf 84671925010446) (lf 893003) (lf 893003)) (node (lf 3227993) (lf 8191246182614638837816) (lf 3227993) (lf 3227993))) (node (node (lf 56628540203047) (lf 835638) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 1022435872199081998) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506990739632) (lf 91269397528596) (lf 132506990739632) (lf 132506990739632)) (lf 95666437472284))) (node (node (node (lf 1253511) (lf 927840488210939956) (lf 1253511) (lf 1253511)) (node (lf 34637770743823) (lf 94566322274348) (lf 34637770743823) (lf 34637770743823)) (node (lf 1777861) (lf 1022424880169648188) (lf 1777861) (lf 1777861)) (node (lf 140204243271902) (lf 127553684439066) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805715085) (lf 9060712550) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 963869284625989684) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114587351) (lf 720652911562194956) (lf 17114587351) (lf 17114587351)) (node (lf 3211569) (lf 7010609516003201613862) (lf 3211569) (lf 3211569))) (node (node (lf 1270030489893355530) (lf 139646433280028) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 68723570810925) (lf 113258019995726) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859787) (lf 7305703364793423233038) (lf 1859787) (lf 1859787)) (node (lf 3408231) (lf 12617121852) (lf 3408231) (lf 3408231))) (node (node (lf 3825606697) (lf 14362001484) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 1022418280549646358) (lf 5436416071) (lf 5436416071)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157)) (lf 11678048302)))) (node (node (node (node (lf 548875) (lf 1106020) (lf 548875) (lf 548875)) (node (lf 12550774955) (lf 136353804124246) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 1022420480244023328) (lf 13893197963) (lf 13893197963)) (node (lf 7986667575) (lf 7969741119849947774998) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 139646432886791) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 95664357163054) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 1859664) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 882793493264105504) (lf 3244301) (lf 3244301))) (node (node (lf 29139004497941) (lf 16643981340) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813353) (lf 1080977167783411766) (lf 31339772813353) (lf 31339772813353)) (node (lf 107598678076773038304280644) (lf 101164465455116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 7010609521500759752752) (lf 3506491) (lf 3506491))) (node (node (lf 1297054836503805968) (lf 102266258800686) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819341497) (lf 1144050653250650214) (lf 12819341497) (lf 12819341497)) (node (lf 7584211023) (lf 8191237152325639897102) (lf 7584211023) (lf 7584211023)) (node (lf 3252619) (lf 13153992772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 810742499852582956) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 1015910) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104501263) (lf 15235055652) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905641238713) (lf 846759198686937110) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 79174300680324) (lf 113258623959118) (lf 79174300680324) (lf 79174300680324)) (node (lf 16174686381) (lf 95664357507118) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553853078) (lf 78074720927756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227927) (lf 91270471270436) (lf 3227927) (lf 3227927))) (node (node (lf 83573018345606) (lf 98962757812252) (lf 83573018345606) (lf 83573018345606)) (node (lf 16711622825) (lf 102261292892218) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642313) (lf 6124985643284297842702) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490125) (lf 118759067680816) (lf 3490125) (lf 3490125))) (node (node (lf 55528894341157) (lf 12080414772) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 9396051980) (lf 1597507) (lf 1597507)) (node (lf 62129454063665) (lf 8559982885914686996500) (lf 62129454063665) (lf 62129454063665)) (lf 3383707))) (node (node (node (lf 1171591) (lf 95666437914670) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 94566321930284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 1044959919931719728) (lf 62128917192783) (lf 62128917192783)) (node (lf 14020088513050675347516) (lf 7010510430214329516058) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214731791) (lf 8926314596) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 98962892046388) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117012018962432152) (lf 675616915288408076) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3309863) (lf 7010555472807673069606) (lf 3309863) (lf 3309863))) (node (node (lf 10805780631) (lf 113256140750876) (lf 10805780631) (lf 10805780631)) (node (lf 855787295844221082) (lf 1144016568390221882) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 909355) (lf 87970459942926) (lf 909355) (lf 909355)) (node (lf 3162463) (lf 118759604551736) (lf 3162463) (lf 3162463))) (node (node (lf 783718705347707014) (lf 17046683702) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687948871) (lf 1022405086275698708) (lf 56630687948871) (lf 56630687948871)) (node (lf 974947) (lf 101165002326036) (lf 974947) (lf 974947)) (lf 102263507337244))) (node (node (node (lf 1253509) (lf 1116991672560844852) (lf 1253509) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 1144008871808647212) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443449493) (lf 1044959920737026108) (lf 16443449493) (lf 16443449493)) (node (lf 1148553160883421374) (lf 7010510433512864399392) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1204243) (lf 1144046255673950320) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 98962892423220) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690018385) (lf 7231862344203410636812) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 8191201136722760400934) (lf 3375413) (lf 3375413))) (node (node (lf 102264984453258) (lf 139646433460252) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107381) (lf 131948912345184) (lf 12685107381) (lf 12685107381)) (node (lf 1941613) (lf 8560081961807954444302) (lf 1941613) (lf 1941613)) (node (lf 3539303) (lf 882809985938522174) (lf 3539303) (lf 3539303))) (node (node (lf 11879653543) (lf 16107044940) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 1022435872735952918) (lf 5973286981) (lf 5973286981)) (node (lf 8389566565) (lf 84672461881366) (lf 8389566565) (lf 8389566565)) (lf 1089590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107217008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 835680) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1022439171941974048) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654621749462) (lf 7305703369191469744150) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 11476787339) (lf 102263507697722) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 1144009971319881774) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 1044959923018727518) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 7969885240535582031904) (lf 3211535) (lf 3211535))) (node (node (lf 10182836931263069331460) (lf 810742494416699420) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279136281) (lf 8322285622) (lf 66524279136281) (lf 66524279136281)) (node (lf 108203214782563847118798918) (lf 104463000387596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309887) (lf 8191210149419573297200) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 11677728814) (lf 1335331) (lf 1335331)) (node (lf 12819308705) (lf 1022398488668962828) (lf 12819308705) (lf 12819308705)) (node (lf 7449927727) (lf 9530114062) (lf 7449927727) (lf 7449927727)) (node (lf 3449251) (lf 13288210502) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106501) (lf 94566926286892) (lf 106501) (lf 106501)) (node (lf 103915460059301) (lf 139654083887216) (lf 103915460059301) (lf 103915460059301)) (node (lf 131406606491847) (lf 1022421580158320678) (lf 131406606491847) (lf 131406606491847)) (node (lf 1121531563521933496) (lf 891795194960723990) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9961448974183116652550) (lf 1144027563976278094) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 1080959575597547566) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 6124985642184786214924) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 6936804524210208047140) (lf 3490077) (lf 3490077))) (node (node (lf 1253401) (lf 6845546524) (lf 1253401) (lf 1253401)) (node (lf 34638710399003) (lf 8855364999165921312826) (lf 34638710399003) (lf 34638710399003)) (node (lf 136355549880520) (lf 6051207674188580175886) (lf 136355549880520) (lf 136355549880520)) (node (lf 3490127) (lf 7231970454783723536440) (lf 3490127) (lf 3490127))) (node (node (lf 99517413499043) (lf 12080611380) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1022407284896333838) (lf 13356277955) (lf 13356277955)) (node (lf 13577312605488510795824) (lf 720657309608706068) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506559))) (node (node (node (lf 335889) (lf 1116988374025961518) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 8855274919476792344620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395921) (lf 846777891659677752) (lf 53331750395921) (lf 53331750395921)) (node (lf 14093884496544902529118) (lf 101165404979226) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288473613) (lf 136347495727111) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 837768495059386420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14899822746) (lf 6493947545257412608012) (lf 14899822746) (lf 14899822746)) (node (lf 3506477) (lf 8560081975002093977638) (lf 3506477) (lf 3506477))) (node (node (lf 12416393365) (lf 131948912312348) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 139646433230924) (lf 1548349) (lf 1548349)) (node (lf 109412288176133264657432618) (lf 6789149494732342476814) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473761) (lf 855787288662622268) (lf 3473761) (lf 3473761))) (node (node (lf 1384489) (lf 12483035194) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 1022420479438716948) (lf 118211393151171) (lf 118211393151171)) (node (lf 111830139851395718072385586) (lf 104463537258516) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060532252))) (node (node (node (lf 1384593) (lf 1144013270325116980) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 1144008871808827436) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154915709076) (lf 15235268670) (lf 134154915709076) (lf 134154915709076)) (node (lf 3482023) (lf 7969786161343779700768) (lf 3482023) (lf 3482023))) (node (node (lf 3422740499) (lf 11543085084) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 1080962874132447284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1585320401457315920) (lf 7010510422517748121612) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 8191210143922015158310) (lf 3408183) (lf 3408183))) (node (node (lf 15944730714125) (lf 102266124582956) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332548268) (lf 131949717749856) (lf 103916332548268) (lf 103916332548268)) (node (lf 7584194605) (lf 7969822180245194080270) (lf 7584194605) (lf 7584194605)) (node (lf 3457387) (lf 1044939574134571070) (lf 3457387) (lf 3457387))) (node (node (lf 12416524453) (lf 117661569302606) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 1022405086678351898) (lf 7047159881) (lf 7047159881)) (node (lf 16712114357) (lf 7305631311597431685142) (lf 16712114357) (lf 16712114357)) (lf 1089612)))) (node (node (node (node (lf 1597573) (lf 1015813) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 17046683744) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 1022413883442593828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66527500640313) (lf 6936804516513626652694) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7453250302387237781643) (lf 1144016568860000314) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849709) (lf 927837185985052718) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068487) (lf 5903597691702104670220) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326223) (lf 10738073632) (lf 3326223) (lf 3326223))) (node (node (lf 810731505810817156) (lf 1144008871808172060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289750364184) (lf 8322334774) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 62129454243941) (lf 7969885229540465754124) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 8560172052492199690288) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 136351119769646) (lf 11476967587) (lf 11476967587)) (node (lf 12685025441) (lf 1022407284762116108) (lf 12685025441) (lf 12685025441)) (node (lf 17114734831) (lf 5903633724897170210836) (lf 17114734831) (lf 17114734831)) (node (lf 3375485) (lf 122059079008326) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1155205) (lf 1144008872278605868) (lf 1155205) (lf 1155205)) (node (lf 130304007577765) (lf 6862999537914772619308) (lf 130304007577765) (lf 130304007577765)) (node (lf 999912930287337614) (lf 91267720151078) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1121530463204868280) (lf 10066984982) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 113811198697611) (lf 117656804704342) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550840499) (lf 1080959575597563950) (lf 12550840499) (lf 12550840499)) (node (lf 12691900407449987383320) (lf 666609716033650700) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3277089) (lf 7010609514903689986084) (lf 3277089) (lf 3277089))) (node (node (lf 5972893719) (lf 102261024309276) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 102262903668794) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117024664621220008) (lf 6936651389728249266190) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162451) (lf 855785089639366712) (lf 3162451) (lf 3162451))) (node (node (lf 810740302977712260) (lf 13825065014) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55530505150531) (lf 1022420479036063758) (lf 55530505150531) (lf 55530505150531)) (node (lf 1085498367919587504) (lf 7231862348601457147924) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8926494727))) (node (node (node (lf 598057) (lf 1144009971924451374) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 94566322110508) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461298454544) (lf 1022435875017654328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 115457101795695841518534718) (lf 104463939911706) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5436219409) (lf 131950321729638) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740181) (lf 1080962874132234292) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701903) (lf 8559982881516640485388) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440943) (lf 7305739406784581795878) (lf 3440943) (lf 3440943))) (node (node (lf 14564139161) (lf 136347495727132) (lf 14564139161) (lf 14564139161)) (node (lf 33539064438813) (lf 1144046255204073548) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941675) (lf 8191102044336818536462) (lf 1941675) (lf 1941675)) (node (lf 3391845) (lf 107764756545596) (lf 3391845) (lf 3391845))) (node (node (lf 7046766631) (lf 136351925076026) (lf 7046766631) (lf 7046766631)) (node (lf 963883583378350214) (lf 1044959918052671508) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2023651) (lf 999880487445594132) (lf 2023651) (lf 2023651)) (lf 139646903238684))) (node (node (node (lf 1646761) (lf 8926265398) (lf 1646761) (lf 1646761)) (node (lf 105015105904783) (lf 810743597283835950) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106587159) (lf 1022439174492110918) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178761) (lf 7969822190140798730272) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 12482723868) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 1080962874937835572) (lf 34638441930791) (lf 34638441930791)) (node (lf 1585320401054597152) (lf 7231916387398939181068) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211577) (lf 118758396592166) (lf 3211577) (lf 3211577))) (node (node (lf 33537319477269) (lf 11543543852) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216705583) (lf 8322334820) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389501005) (lf 8191201123528620867598) (lf 8389501005) (lf 8389501005)) (node (lf 3441009) (lf 122058542137406) (lf 3441009) (lf 3441009))) (node (node (lf 15637881001) (lf 131955220676686) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 1022425977399590938) (lf 14564270277) (lf 14564270277)) (node (lf 8121147495) (lf 6936714444521079078934) (lf 8121147495) (lf 8121147495)) (lf 14362386518))))) (node (node (node (node (node (lf 548871) (lf 1106016) (lf 548871) (lf 548871)) (node (lf 3959808043) (lf 14362116182) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 1022407286104293408) (lf 5167996995) (lf 5167996995)) (node (lf 8523800631) (lf 7231871356900223533078) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812062219) (lf 8926494774) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 927837185984872494) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 124809468690512) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 7969849211738563002400) (lf 3326217) (lf 3326217))) (node (node (lf 801725406134829203) (lf 819228) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 93696104730989123407855638) (lf 102262903357494) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1859779) (lf 7305739392490930634764) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 828759093828583472) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 139649520484396) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 139646433460324) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 104463134605326) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 972885277557784644) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335435) (lf 17046683655) (lf 1335435) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 17046683748) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 124805576261668) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905775456441) (lf 101165136543766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81000833945388945089052676) (lf 8926494796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686313) (lf 927837187595681838) (lf 11879686313) (lf 11879686313)) (node (lf 999917878962077846) (lf 7305550241306580729868) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3293461) (lf 7010510435711887654948) (lf 3293461) (lf 3293461))) (node (node (lf 10256777027746147745798) (lf 1144009971319816220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 139646433460278) (lf 16711622837) (lf 16711622837)) (node (lf 62129454243881) (lf 118756651761676) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293511) (lf 972874282441506864) (lf 3293511) (lf 3293511))) (node (node (lf 29140078338083) (lf 113261777895476) (lf 29140078338083) (lf 29140078338083)) (node (lf 104466222547104) (lf 124803965648908) (lf 104466222547104) (lf 104466222547104)) (node (lf 16040714415) (lf 6789095454835348815892) (lf 16040714415) (lf 16040714415)) (node (lf 3506557) (lf 15570108496) (lf 3506557) (lf 3506557)))) (node (node (node (lf 188423) (lf 95666437718062) (lf 188423) (lf 188423)) (node (lf 130304812884133) (lf 810742499248603180) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 1022420481317765168) (lf 44535523156041) (lf 44535523156041)) (node (lf 14020088513050675347516) (lf 720660608143589402) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 927837190347636870) (lf 8322285573) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 837768498751226002) (lf 9372062977818008420398) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043033) (lf 6124994649384040972300) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162407) (lf 122056797306916) (lf 3162407) (lf 3162407))) (node (node (lf 5972959257) (lf 6711509020) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276699) (lf 9372026955618059157562) (lf 105015911276699) (lf 105015911276699)) (node (lf 892971) (lf 6493974567954688507918) (lf 892971) (lf 892971)) (node (lf 3277145) (lf 972878680488017976) (lf 3277145) (lf 3277145))) (node (node (lf 88858040197222780681601030) (lf 16107044918) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 109964384813188) (lf 15234875406) (lf 109964384813188) (lf 109964384813188)) (node (lf 974965) (lf 96766955749396) (lf 974965) (lf 974965)) (lf 95666571690012))) (node (node (node (lf 1384583) (lf 98964972798004) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 1144008871808598060) (lf 34637770711055) (lf 34637770711055)) (node (lf 2007257) (lf 1022425979681292348) (lf 2007257) (lf 2007257)) (node (lf 140204243271870) (lf 6125057710773940551712) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11879456909) (lf 139646903238758) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 1080962874132398132) (lf 103916265447573) (lf 103916265447573)) (node (lf 17114587343) (lf 87970325725196) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 7231970444888118886438) (lf 3244337) (lf 3244337))) (node (node (lf 1270046982567772170) (lf 1117024657037197340) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 68723570810909) (lf 9372026966613175435342) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859755) (lf 792711605111881742) (lf 1859755) (lf 1859755)) (node (lf 3424615) (lf 118759872987196) (lf 3424615) (lf 3424615))) (node (node (lf 7046832169) (lf 786508) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1022420479572934678) (lf 5973286983) (lf 5973286983)) (node (lf 8389599349) (lf 6125012669280108625942) (lf 8389599349) (lf 8389599349)) (lf 12080685108)))) (node (node (node (node (lf 286739) (lf 1089638) (lf 286739) (lf 286739)) (node (lf 11611234443) (lf 14362312790) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 1022425977802244128) (lf 1663171) (lf 1663171)) (node (lf 17114800375) (lf 8560036930209727168534) (lf 17114800375) (lf 17114800375))) (node (node (lf 11476770955) (lf 139647037456438) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 1080959575597170734) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641372183) (lf 1022439175700070488) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 7969876233336327274528) (lf 3260685) (lf 3260685))) (node (node (lf 83417800140907063963435012) (lf 1015836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 113258019799094) (lf 31339772813337) (lf 31339772813337)) (node (lf 107598678076773038304280612) (lf 7010609501709550452748) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 846773492338098224) (lf 3522875) (lf 3522875))) (node (node (lf 1297089471455625232) (lf 11677564974) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819341489) (lf 139646433460326) (lf 12819341489) (lf 12819341489)) (node (lf 7584210991) (lf 107761669537806) (lf 7584210991) (lf 7584210991)) (node (lf 3375481) (lf 8560262135479863541828) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 94566925910060) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 17046683750) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465414) (lf 1022413883576811558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641107641) (lf 103364159832086) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 94567463469188) (lf 113258623975502) (lf 94567463469188) (lf 94567463469188)) (node (lf 16174686377) (lf 1080959575597514798) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 5682263784414951669772) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 6789194542823244169252) (lf 3277079) (lf 3277079))) (node (node (lf 963853893275631750) (lf 1080962874132037660) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622809) (lf 1080966172667117626) (lf 16711622809) (lf 16711622809)) (node (lf 108807751456828358694338600) (lf 7010429358823966933006) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408207) (lf 122057602613296) (lf 3408207) (lf 3408207))) (node (node (lf 88253503491431971867082756) (lf 12080431156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 15234859020) (lf 4765294659) (lf 4765294659)) (node (lf 13577312605488510992464) (lf 84672327663636) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408255))) (node (node (node (lf 1237127) (lf 95666437931054) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1144008871808253996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 11811971120) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089087) (lf 91269800181786) (lf 2089087) (lf 2089087))) (node (node (lf 3288473615) (lf 131950321729636) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 1144013269854765108) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 7969669056758351577100) (lf 1827019) (lf 1827019)) (node (lf 3375405) (lf 7305703377987562766374) (lf 3375405) (lf 3375405))) (node (node (lf 12416393367) (lf 1080977167783411740) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844155546) (lf 1117005965339246668) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 811083) (lf 8560027918612425900046) (lf 811083) (lf 811083)) (node (lf 3318163) (lf 122058139484216) (lf 3318163) (lf 3318163))) (node (node (lf 92370185240710) (lf 12482871354) (lf 92370185240710) (lf 92370185240710)) (node (lf 98530627489893313900199942) (lf 1022407285298987028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 7010609506107596963860) (lf 974899) (lf 974899)) (lf 6442680327))) (node (node (node (lf 1384581) (lf 1116991671687872519) (lf 1384581) (lf 1384581)) (node (lf 97318524510375) (lf 1080958476891324460) (lf 97318524510375) (lf 97318524510375)) (node (lf 1613973) (lf 12617277500) (lf 1613973) (lf 1613973)) (node (lf 3162371) (lf 7969741125347505913888) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 136348368339064) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1080962874132430900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690018337) (lf 8191093036038052151308) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 103365233573926) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 95669054717996) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 139646433263712) (lf 12685107373) (lf 12685107373)) (node (lf 7584194661) (lf 96766553096206) (lf 7584194661) (lf 7584194661)) (node (lf 3342697) (lf 108864402407486) (lf 3342697) (lf 3342697))) (node (node (lf 12416524455) (lf 16643981388) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1022439171270885398) (lf 7047028805) (lf 7047028805)) (node (lf 8389566517) (lf 6125039690877872898070) (lf 8389566517) (lf 8389566517)) (lf 1105974)))) (node (node (node (node (lf 1138821) (lf 16107233392) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 16107044960) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 1044959918857977888) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2039929) (lf 792716003158392854) (lf 2039929) (lf 2039929))) (node (node (lf 13624270987) (lf 1080966174076698682) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 9150422825756193669166) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415303) (lf 15235530846) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 108862389141536) (lf 3244303) (lf 3244303))) (node (node (lf 10268876947) (lf 94561624227868) (lf 10268876947) (lf 10268876947)) (node (lf 66524279119897) (lf 139646433230902) (lf 66524279119897) (lf 66524279119897)) (node (lf 108203214782563847118798886) (lf 882782498147827724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 104465416306736) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 11677761582) (lf 2617548835) (lf 2617548835)) (node (lf 12819243169) (lf 1022399588180606988) (lf 12819243169) (lf 12819243169)) (node (lf 8523735119) (lf 118756785979406) (lf 8523735119) (lf 8523735119)) (node (lf 3473785) (lf 8191327255104513048646) (lf 3473785) (lf 3473785)))) (node (node (node (lf 172037) (lf 94566926303276) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 16644014200) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439662223) (lf 1022425978204897318) (lf 122609439662223) (lf 122609439662223)) (node (lf 1121531563521802424) (lf 8191246163922941165590) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9961593089371192508422) (lf 117656670437462) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 1116988373153382446) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438467608) (lf 6789068428839538032652) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178785) (lf 7010591500505180471332) (lf 3178785) (lf 3178785))) (node (node (lf 1677910037) (lf 131948911968284) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 927843786141843514) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136355549880488) (lf 6124994650483552600078) (lf 136355549880488) (lf 136355549880488)) (node (lf 3178833) (lf 7305757431078695960632) (lf 3178833) (lf 3178833))) (node (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 1022408384407977998) (lf 13624729795) (lf 13624729795)) (node (lf 132507192074417) (lf 87970862596116) (lf 132507192074417) (lf 132507192074417)) (lf 3539327))) (node (node (node (lf 598033) (lf 95666438111278) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 9150422824656682041388) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 1022420481854636088) (lf 62127843418129) (lf 62127843418129)) (node (lf 14093884496544902529086) (lf 7010609509406131847194) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5435957261) (lf 8926494820) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 9371783757939645825076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826911) (lf 6789095450437302304780) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 96768163708966) (lf 3522861) (lf 3522861))) (node (node (lf 14563877013) (lf 8322285596) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 8322318412) (lf 33539064504365) (lf 33539064504365)) (node (lf 1958125) (lf 6936723447322287325198) (lf 1958125) (lf 1958125)) (node (lf 3490145) (lf 7969849227131725791292) (lf 3490145) (lf 3490145))) (node (node (lf 2751782949) (lf 12483067962) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 1022425976996937748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023669) (lf 7305793440084505690132) (lf 2023669) (lf 2023669)) (lf 131950321729564))) (node (node (node (lf 1646737) (lf 102263507337270) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 810743594062610478) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 15235317828) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 96767761055776) (lf 3514795) (lf 3514795))) (node (node (lf 5570224147) (lf 11677319196) (lf 5570224147) (lf 5570224147)) (node (lf 9002857884217955877012) (lf 1116991671688282164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12986944728738332016672) (lf 7305658327697637818380) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424567) (lf 104464745218086) (lf 3424567) (lf 3424567))) (node (node (lf 33537051025429) (lf 113261241024556) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 1144046255204073568) (lf 1564735) (lf 1564735)) (node (lf 8389501029) (lf 8560117990604973473806) (lf 8389501029) (lf 8389501029)) (node (lf 3285391) (lf 12751339582) (lf 3285391) (lf 3285391))) (node (node (lf 15637749925) (lf 13825212494) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1022407285701640218) (lf 13490512069) (lf 13490512069)) (node (lf 2007221) (lf 7969714098252183502870) (lf 2007221) (lf 2007221)) (lf 1105996)))) (node (node (node (node (lf 1138823) (lf 1089660) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 835684) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 1022418281489170468) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13872496543863466164312) (lf 7305739397988488773654) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1155085) (lf 8926298188) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 95663954690094) (lf 11879702697) (lf 11879702697)) (node (lf 122609976533143) (lf 6124958620587021942796) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178773) (lf 118757993938976) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 95662612267036) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750265880) (lf 139646433280054) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66527500755045) (lf 108861046964236) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293509) (lf 107763951239216) (lf 3293509) (lf 3293509))) (node (node (lf 12013838499) (lf 11677958190) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 1022408384273760268) (lf 12416589985) (lf 12416589985)) (node (lf 16175194319) (lf 6789077440436839301140) (lf 16175194319) (lf 16175194319)) (node (lf 3391869) (lf 127556637229126) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1220741) (lf 810743599364210734) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 7600869300864496861228) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071970524325265550) (lf 1022435873809694758) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1024123) (lf 118757322850326) (lf 1024123) (lf 1024123))) (node (node (lf 783705509597364358) (lf 1080981567239487574) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170915) (lf 1116988373153398830) (lf 12148170915) (lf 12148170915)) (node (lf 14564384969) (lf 8191020978444014092300) (lf 14564384969) (lf 14564384969)) (node (lf 3195173) (lf 103365099356196) (lf 3195173) (lf 3195173))) (node (node (lf 2214797333) (lf 1080966172666970140) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559987) (lf 1144016568389992506) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117024664621220008) (lf 7305586271203111387150) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195219) (lf 104465953177656) (lf 3195219) (lf 3195219))) (node (node (lf 810742502000967812) (lf 14362001462) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55530505183301) (lf 1022425976594284558) (lf 55530505183301) (lf 55530505183301)) (node (lf 1085498367919587504) (lf 90169885884436) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1089564))) (node (node (node (lf 79791760605869320014184452) (lf 98964972421172) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 927836089560449068) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461164236816) (lf 1044959920468590648) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140204310388959) (lf 10335420442) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 9731956877) (lf 136347495743493) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995749) (lf 927840485727911988) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825364418639) (lf 84671790792716) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457327) (lf 828753596270444582) (lf 3457327) (lf 3457327))) (node (node (lf 7969822190145161576596) (lf 131948912361500) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860077) (lf 113258019946574) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958115) (lf 8560036925811680657422) (lf 1958115) (lf 1958115)) (node (lf 3424613) (lf 891816085681651772) (lf 3424613) (lf 3424613))) (node (node (lf 3288670245) (lf 12483264570) (lf 3288670245) (lf 3288670245)) (node (lf 963883583311200390) (lf 15234924564) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023603) (lf 9932767252) (lf 2023603) (lf 2023603)) (lf 11543814188))) (node (node (node (lf 7379454317793767374980) (lf 8926298166) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 8855247898978539700270) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721031) (lf 1044959921408114758) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 101165807632416) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 622620) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 9372026952319524274228) (lf 34638441930775) (lf 34638441930775)) (node (lf 827491) (lf 7305703363693911605260) (lf 827491) (lf 827491)) (node (lf 3227961) (lf 122056931524646) (lf 3227961) (lf 3227961))) (node (node (lf 33537319477261) (lf 11543560236) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216672815) (lf 139646433280100) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389500973) (lf 8560136005003482988558) (lf 8389500973) (lf 8389500973)) (node (lf 3457393) (lf 127556100358206) (lf 3457393) (lf 3457393))) (node (node (lf 1400875) (lf 136353267253326) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 124804905173018) (lf 15638012101) (lf 15638012101)) (node (lf 8121147479) (lf 8191093041535610290198) (lf 8121147479) (lf 8121147479)) (lf 14362402902))))))
set_option maxRecDepth 524288 in
private def p28745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f02674c0411d851bde020803d21ea1fb437b87df06ca1f9a37bc80b00de006c0308041007a43d40e587df0fce06b437b46ed89fe1d6c376850f05a6146c18586348def00fc01e80410fc6203c0e28ea51b7233a41c88e6702f61efa28cc2b709fe1e943d187810f2a1da437b85190a2e0c141e4851b0a160b3c6e150f78bda15dc323c63f0c8d43d6156820d049d43ce3078dd6a1e3146c14685bc9bfb3ad46fe83011d491bc637886d38f021b4a877cebf1ba60b3c79d50ed82ea2fd2875c03f008217d47e550e98b3e110a324c63f0c913ee61038fb8a1cf0a3413450179b6e339c0ba8e489ea706b475f45cf8c8e405c2e74e459c8a3d62399c7810e6539162858f5299c7336467181751c8933660b7817b19b143962bb85ef0c7e227442d90e3840e0ae4870c33721bf419438250c5807e010486250dd858e178a86dc643040e0de419b50d985a61d863b087810de1435e01e8041053a082c12750d5838a3ab2869c517214e0cda868c5630b81433e80a870aa19b06b46104dd983ae31026ebc59d0ccd370e01f80431b86375c2898dd8a19700f402085bd0ac6093a864c1ad1d49431e01f804308ea12bc27a47678b420a8c2de47318ece1e5439850c5864e0bd2861c4c1094943063c08760816f011405b50bf8b221452340c78d0d02017a39cc45d0e72017a35fc05f0d7e06ba85ec75f0f2a1e8a855c14f00fd12ee0c790ab0975428685190a10c6d42ee3a086a98f321aa2850c15921411e163d087850ba942a685486ac8d431e6c35050b994920d6c52d47458e8a1e3485bc6bb032142d614a80b50d371bac3a7869aa16703bc09350b18dfe1b9a857c7950ded1e1e3ca87870ba942b63c687448d271e6434950ab8e8a42a63c686baa14f4074385468b8f361a2a852c3012025428e0ad90a181d201fa549c37b06fa2a4a84fc35f06b620b235fc6bf0cfd1bd67de86f48e8f12f4341c05f0d061d1a39cc7390d0142763a287398f1a1ce284dc3990b79236e46c88db00fd42660ae807ea12f0ac4157807ea12b168414450938b4a410283dc64306f61d5a3b9d07b0ccd15562c6844b0aaa1dcc21747358eb21cd2848c7190e1d423e14c8284a11b0a64144501f8df240763c087688f57155480f870a8caf190c1bd901c8b9f1eac38286410cae173c19b508b9fb61e72844d0350ad51d4e3d08752a043140481050878c06164432a508581c60302841c3cd0a2942062c080a31fa91af635e907f8d06017a37fc78d0dfd1dce3b987a10e5d1d263a487038e9e1c0a83ec3890cd519ee33d86cea0f7177c1a550798b16195283bc159066141d62d085c08eeb1dd42aa50738b3a1992838c5830816412a837c5a1050941b63098664a0d70f347ce503985860b1481c84d4a0d30fc480946738ce61e7a833c44b0b69419633d879d0c8d418e1098383069d4186109856aa0bf084c1c485a5069641762ef866ca0b705ac20884d48cb7190432d505980ee01ec0c950578b2e196a82ac59d0cd540062cf90008eaf181c32c46778cee1d5a829c101026541462c586070ca9413e77f83011c81410e2bf90430ca941362cc86410c0e0dfc32b504b8b3e15aa824c6410c8a19d4823c6410c06164432b50458a021462821c6750c9541061c48666a07f14240e647718cf61dc42aa503d8c9a1cb62aa879d0f5a1dc236ac72d0eb21b5281dc4112073103c0185037a04e1ec281ac5070a1200c2395c7810e5540ce2ba844b080a028c20d50318b6240be3cf87a10ef5408e7d687788db315d481185b10db21eb43bc502d8b1640ae32086568e0f3a2c6ea817b1a291b860d181d28db70a3c2da4675a02e1eaa215c5010e0e1c2c33986750db61d943ba826d0a3210ac2aa46798cf21b82814c6dd204f1e543b35025840e09a2811c201051e09a27d8cfb10aa940861e68518a03f1e043ba501d85760cda80dc20705760cf280cc151025919563208654a02f1eb43ce50158f021b7a809c31f00be1c04341c7770d0540461da83d885f301040f5819b03790bbe17785db05f109ce02881ed04e6072a055c03d047e02aa807c6a10f361ae2806c0ff0bc5402e15e834aa013177c2524e958926178a749ce931d2a0f9474c4e9387ce0fc47495007807e055403f500587f63fda801c19b037510c60f681eb04990ede21883b6a00308342b54ff780a23fda7ffc0fd02393ff60f283189ff703f40aa811c9ff301dc03a80631fef073c01783da9feb12742f14ff380a60fec03f4ff19d4616b474e4fef848a3faa7f6c0fd05d204727f5c03d01553fa61ca839f1e2d1afe3cd86be9fcf07ac028819b039d3f961398fe380a207b40e84fe18c1e3f7e2d283870ccd3f76196832f00fd150e2a1864d0f3a19ec3828783066e15442ea45438a86151c2ea83370f0e1e543844fdb8f5a1c127ecc6410576181c19e8fbf0cad3f5e7e284f49fab11247e9c40508353f462b484d49f9f0f540184fcd841a0dbc1a74fbb8b023eea7dbc4ff0be215ec7db4fcb857a0bda7e4c6ad0f1a1a5a7e3c32705e53f167d687509f87138c7da4fc18bde15fc1b286469f7f1ebc7dec7a10e0d3eee051822c9f730ae419b4fb7835a144239bc6930f321cda7dac40b09a93ece32085990402195c2aa87af1f631e843b94faf85760cea7d6c7ad0f550ede1db83de8a6f136420283cd085d14d629a807d0a6d) (ReplayFast.packedGroup 6 0xf4602583d0879f012c1e746598c82196228bc5010a2d1d663d0875c8d0f1eb434347258f5a1d8a365c7770d951b063bb86c08d1f1ddc34746e98eee1ba234cc7770d311c763bb87248e331e3438e46c98f1a1b22356c78d0d591a8e3c686a28df71c6437d46d78e321b5a044c75901111ad63ac86b48ebf1e043ba474f8f021dfa3a6c7950f251bbe3ca86ee8e431e543af47178e2e1c823a5c7170edd1cfe38b874a8e771c5c39d47298e2e1ca238ac74f0e291bae3a786ea8d9b1d3c36646c38e9e1b0a342c79b0d0900563cd80148e371e6c38d44638f32118a337c7990cdd1cf63cc874c8e271e6438946c78f321b1a2eac78b0ba91a263c485d48d0f1e0c2ea44638e7a118a342c73f08c50226344808880bf1a1c02f467f8d0a017a33ec67f00bd19c633e805e802b19c400a470f8e1e1c643db865ca0af190482b43378c860cda19ec64306790ce632183388677190c19d46458c7e1912325c63f0c951976320865c8a1f13fc287451189fe1442871c04d21c50ff628383fca033013c80c50c58bea4312842c04d210941f62d2907c8dc3014437040ab81ce02aa808c0532021414e0279052876f014c1db500383d6400a7fdc03f1ff540160f890049fff00fc7ff41cd80a207320e7c051039d074e02881d287b7014c1ed43df80a60f7a1ecc05307b10f5e02983d687bb014c1ee41d180a207420ddc041037502be01e80ae815b00f405643b98a0e0ee208ec03f0239030e02680c2818f0134063412f809e04ba099c04f026504c60278130818b013406240bf809a02fa060c04d018102c601e80b0825b013c09641b9808206e20e0c041038106f602081bc837f01040df43c780860f1a7e0c63f1f8121960208864a1af160c86b503f80a240fa885c221043a33c2884c40b0ad519be3378014a20f183c882c5f30c69025e05f8095012e15aa881ced722033c042d68efaa1ff3cc4796861d1e1543f62b385e2a1f73a0c7b284f31ecd43e62b38565013a40d2878c5910a2d43962ec85dd0c65438e04b80c0a1c301340288286a1bf280426f8a0ea1ab15ec0d68228a1a7014c25350cb8a12159c0de824ea0eb13fc2808b7ca0cb17cc2658636a053361c1308ef69de339440b88d029ccf37340b78e549b7318442f98ce9898218da46cc5990b222b0231ec611095118ee31d85d70c790ff61fc83fd077122560a8814f0c6d21d62f985e290cb019c01181bc90c317cc26486328f3f0c9c177406180c21b7e15190748c9b18fc86f45199f5a1d6a030c81f007e010428c80610bea0c9c86282ef056a177c1aa83730c6a146c326837721e61c1436f876910860dec42d476986fa0de44454705905e20ac1bc88308c9b18fc0e5857f0dbe080c19b87050e161eb43c0879d0ed21e7c326884c8f3f1e7c43f88cd0ea714043a9479f8c7e19362f6864c8ea716543058ef08dbf15fc31f8893108a21dc44a84ff0bda07142ca860b0a2e41943b141cb906e20bc41588310a02165430581c5040e434a030c81f0a323b6c03090f3039620fc433886110ea15dc2f682070ded072e03090f3103e146476d85ef039615fc36f884d1126236410086f786fa399a36fc81f0a323b6c03081cb21e606b436f86f7108a216c1bd8ce88def1bdc3a946df903e146476d80610396210c87986df0ea701040d68ec2839743cc28c863f03962134449883511b20ab4865837d0b32146c7dc88cd0e16140430187810ed2145c0e2887e839717bc8798519007a01042bb81cb0ea620ac422885b109e0ab4127837b0b2207fc2e747538a3240a437bc37906fe22720e5c1cb10851bce3a9879e839743cc28c81cb0dbf21dc1be888a839715dc2f790f30a3200f402086f30dee1664156824f03fe173c28c887680c3207c28c8edb0c7e0ddc6dc8061107e219c430886909fe15dc10382bb066e071430585950e1610ac3c081cb10c9018640f85191db636e41bb863f21ca15fc030884d112623341008fb90a02071430585950e1610ac3c088ad03971b7c3b4859f04d243c428b4061903e146476d8db921ca15fc15b85ef06ee18fc030884504064382030c81f0a323b6c6dc90e5003615fc2f7806100de072c1bb863f21c606b402090d5112943961bb90298a3200f402086f7055a43441274ef1838a145a76dc03d00820d54766909f10c20d944184ecd855a0952733c5990b9f18fc2e74dc38282404a33dc67b0e0936e628c8db88def17bc31f882b10621bdc41a4db990be0ddc31f85ef10ee21fc42186f79f7215dc86f46f3a1ca236228cc5190bea0af4862451980c201bc00d81cb008200f487a86f721e636e428c86f306ca20fc43a886906fe0714753822519e91bce01f8041105620f4416883706fe071475382d11b811466030806f0036072c01e80410086146441286070de620fc43388690b3208041bf84ff038a3bc47538cf50a16087c28b902904d11bce030806f0036072c01f803d00821bcc42688cd06fe07147538ee519ea370410f82cf1d9a0e6476d46f38afe06b415b85ef00c201bc00d81cb008233a437982d305fa3ab2379c63f0de61c643d4864c8a3318fc020882b107a20b441a88370b320dfc30385ef0aee071475385190c9936e6020803d21ea21fc42f8843105e15dc0d6820106ca36e4114884300c201bc00d81cb008233a412f8eac9b7318fc36b87190f52)) (q (ReplayFast.packedGroup 6 0x95412881b5041e00c2935c3610c9549a63a785b0954315c432285ed1541499e2b88644a4cb17bc1ad8646a4c7408c32a52618bde191292fd0230b5d49763b686fb0611496e31586250bc506be16781aea4b304bc92bc1030bc5495604580df0159494e394869ca45b0544916525181de044a927c2c3042e0d42926c7030d4d492e0a781ef066149260698035008e03bc33e86a1248f05ec08852458d1602a410d81c0a48703c40b781108e8b1d1425b444387fe0f1a21ec43d088549062798fa8a47f14f491ec079099948ee4c884d9132548e603984cc801f049400781c6a46f0fec1ee523582b613321e1c51d078540c6318853c8f37040480c426b8ae240c2104c3e90d0108161f985ad04d209ac102820901a21e6a919c1e10072011c09d907e88d711ac2f14689a03a1a22918c1050bc51a46077811080bb067c0de405b83d6073202bc05b00ae01740d786c30d4e1a44917c10f00120292916c499025d48ae0788175022148a604680aca44f020c05b80a7244b1a2c34a5223821e47bc0935221932a264426e89a0a43f022c06f80c0a43b17342e9921ba05648667df8336a42f07cc0de5031a062191290ac74d0c41484e2fb8474a423033c0668e72a41f021c05b520d81b603446a34f1b87e20fac78d4dbd806e00ec01c8dbca4170fc464452098c06411c81b877e9d9b0fdc76652078e9a1ec2902c23b0375480e5ee82d11855480632d8fc59f8a13ea8ffc3690afe192a8fec20d069d47ee33a864aa3f30b141a851f781ca02c28fac14d026147ce07080c4a3e3043c8f7c6a10d5547b606f80b0a3d7166432e51e98dde0b52849c2b723690e261c482132126177c1a951e78bce19228f2c34d069e177c2b18666a3c71a3c35251938712464a59ac101025d2cbe59a8449165d47862b18352a3bf17ec8e451dd8bee178a8edc1a50a1d47660d685f10a1d475e1ad8782a3ab0dbc8bd51d38bfa1e1a8e8c0e90325473e2a38646a39b082c1444ae1835a0b4a534c5770afe29a256ecadd08922b8287ec2bd21fa402a8e5c3430bc51bfe37386ff0641472632286750cb14656334866b0bbe46528a0cdb9098245248a051c78c1e19a28e2c08b006146162d29184a3870e141b6866b0ac6402a8d6c3832359470630885f4a2b317bc8ac51bf856e17bc8da51bd8c1e17d62fa83270c6d46ee2b1916ca373052c09651b7a06e1d4a80fc60b038a1d4c80f8304a36b14043058786a3670af41a6514980e245227d7c59b1f5d46c610c834ea35f118c33851ad842645b28d5c3670bde19228d4c13320a6040c1a646878d0e1e7235ec6bd0319469e1da8474a34b179c88a4fc78bea3f1a8d1c56904a1468615d8338a33f0544098519da33a2bf41ac8b44a33b0d9c1b08ad2a33707bc0e8519980ea01e40c951978bae176c33391958ac60d2a8c9c5a504261dca8c8c1592113064c03a8330869305ac0b483492111463e03b83c6a31b42c414b518b857a0bca8c4c2470ad5461e0a6812ca30b0e1c33651838d4219f28c0c38522e545fe2d3856aa2fb3f1427c517b841a0d2a8bcc2bd0bc545de3d786730c8945d62bb85ed0c8945ce106916ca2e3023c7f5516f8f4e1ad40c1516d86da402a899c383226545ae1938634a2d319142a08654a2cf146c31951658cea191a8b1c3b507ad443e88a8449221e1e9a8b0c64721160ce28afce9d1d2e109c6a6515d83e20732806d00d05ba04728adc3c9087545661b38646a2af0f0438b805ea2ab025c21f51538f26454630f878f8e4a1e3a8a7ce9f1d2e121c6fc51498c22131403e807b00ee17cc4308ff307fe45228a6c093017d452e2f984c90c6d452623a84ab01f604b28a3c6730f2140f6202903ca28b04048a1c14f02594506308863d029e04b4252802d07b144fe09684a8a27b07f429c513b8bd2147c310513983fa14f2108c289051608440e751378dd619fa89ac155023944ce109834aa2630b1c013816ca25f024c063512da01a0472895cea31d3e187473f51298cfe1bac14a51279c66121c7bd412982521aa4338512580f2131c29c863aa247024c0605121820205b288fc5a5223b183c332511b85420a7c03f51198b4a41b288bc3870b4a19aa88ac57d0c89444e3098fde8a6f112429b51118b4641b2887c67709e940f631f820706c240f2886c1e5202543d60fd8538a1e30aac153807ea17f12a485ac101025942ce33f86eb052d420e2be9048a08712cc30f501b840e0cf27f6c1fb0a793f663078fb98b4619927d8c0e301893ebe100875e887b158421e4ecd876a0f6a66ccfb10ec91eb62d184e70cc91e8628f861e8f3719bc33846ed8be21bb20e5c705039510ae2cd842a8f33033c85a4555880a15523cac63f2085150e31f8542812f013404b46d9851e1b623c9c60921051e361bd8fd88a6f164c29b478b8a0243c23c4c17d19b11e0e3218fb88f03011c859477f8a0242fa3bbc5831d991dd62c190f48edf0de480d47578c821d5a3b1c1551fd9143627f850c821f00dc08745158a0214520d8c039036106ce01c81b2835f00e40d743c380760f0a1e0c03b07810f1601d83c4815300d405440a5806a0292053c035014d04a60238128824f011c093412b808e04aa092c0470249044e01b8112816b011405a40b9808a02e20e4c0490391071e02481c6822b00dc08a4111806e04423aec6431f5d) (ReplayFast.packedGroup 6 0xc2437a8336a717184c6eb538984e24e1e0718096a70b101420b5383a05e16d29b2d159056e1a1a969c0cd25a548e690780f326c90a2e03b923885070a2c2b18282a3431ebc7de91a0a7030af41b68fc6a6ff0d7c49e537da06a17cc1da85e3058600c29bdc14d21694de60709122a12b0a8c84a537781ca4dd60468feaa6e715c493253718bce4ada3c6c2070f194c0607793008d2304dc348536f893e04ba9b6c21b037d4dae98e8124a6d30fe403f533d810e4cf29b3c04b216d0956042935c8497092c2ae8254a6cb3f24092522f82f606460c8922f0d714d8e1fd83daa5cf4b9c0c6536181ca02b29afd00f03194d7606b8415014d4d6e30984e90cd94d6609d81e9024a0c7e18f931d8e061ac2980c137263a4c029abc083019602da9aac3f907ad4d4e7e4920e905320a4412807ea6a3168c335420980960822175c017003e01fa16dc2eb05b6178a917c68b245d49369268114a69f1e143b29044a69b18441ed534b80960ebc8ab534985b606f29a3c1fd0a754d161739134a48704fc921534385ce3fea9a0c08f012215aa001c03703221ae435d86a10d02000c088533f885202da966c267016907ae0f592cca67b109c05b533b84c202d2987c037261d4ce6041841501514cde0a88b34a66b00f4072807ea6671acc34780a68cdb168c33653318bce191a888c4e9222109c613882790ad54cbe2438126a65b03c4167810ea657087c0545329805e0732117c07900f614f2113c2270a8e08ba993c67f0e060c62992c3dd07be01dc01480c2a64710dc1eb532189824c7e2f98474a63b47bc08852d581b24b52657c08701691e263c48caf02e632e2985d30b02fe05cc5cc4bf1890e2fc264acc9109de325298dc09320694c6660084f317fd4c5e5ea8c1f18ae0b445e94bc3819a2f0a98ac2cd0282043a989c137260303bc0924af195da2bc42918aee9bb34c046ec8c2aa623051c09f8bdaa61f41fc3528110a61b037c04580bea6172fec0b88ba2a613315c0bf8ba095f7159c2f085090bb20944126896115f54c1e83f861d0e020c82982cc6702e62ff290bc509242d4c0e06e80cf17852bee17981bc95ef2bec57b4bd5a6062f541658bcea6070b341678c20a603078c0ee8c1aa5ff00ec01c8c248d7f065c35f52fda5fa05f40b98bcaa5fb2f540b78bfaa5f7034c06d8ba6a5f31a0433e868d245f1a8491752f7803e018c05652f585d231f2979cc8909e632425dbc049008a2eda218c431039d354694685b0985f30bc62681d9188130be0f381dd185d323e1fc8d50982b321c6098c1509da3042643cc8f190613bc6434c8f89e613c464752f197b613cc5ec52ef982205bc5ff4bc997ae121c5e452ed92ba326292fc56f24bd4b8609390bb096d25764ae92e10a4614a44ac4afb8a3a2bea975caef0a3e2bd296bc14b25ad4ba634980b4a5cf1adc354812498fb142463e4b71a5ce2dac2948b70a5cf147c2918b6c8f3301241308798a5cb04e409352e3804a0472649cc991926187463052e192be147c4ad52df8a12073a96ec50903ee06f26a8c50709220f6a3e4c7c90f9601fa4b3cc93191a13cc60c4961807e35424aec95d12ce14744b052db839e0a1296ac68125a548b689b82929fef0be41424d9789be27da63ec1f503792fbe63e8c8f090e2fba6a8c0fd011a40d2699c07b00f214e2437c58b0bf640aa239c04708e6350a341c683096d1d2618f87490971128e2ab855d051111ce0248d610096364c5e392db039e00ac0d1847325aa3fdc09744738096364c0248d6125b6073c015922d1b2e3f9c6a884a30be6492c6bc84731b360fec29d44738be64b7430e8d8f10de11cc1678d32a5b701246b08fe71aa2012c6c9807d00f24b7c6cb849925b54b7e0248d6103de35e40f88d9b00f2128c257861d0c7621bc1678d3325af03ec08e44a38096364c5e392d70bee128c92b812d009235845e3804b1b2617dc96b92d5034601e40e752d7809235840258d931fee4b5c02592db1b254b5e03e807b0bee4b5a96ec61d0a16235296dc12f005a0f6a96cc40b08814b5e0248d610096364c5e381cf0056068c09792d58946178a969c6bb031d3fde03d80791fed4b460f781cea59f03ec0a5812ea59b066c0dc52cb81ce3faa664ccf306063322964c2c3042e0d2a963c15302392a76229844d15394b160ab8ffea4e717a493952998c1e4a62961c0e122994b061c29054a57f181c81551798bee45e28e0c4c123814af601581bca5771a6435952b98b3a4a6295bd1650ca9171684b85c38b8a155c2e147938a021e4a95ac14d025d4ace32292b1a28e187a957c6130cd14ab628a861f079212bc25252ab805607328a9c58d0a02148c8a952a9829e04c2953c7250f394a963d2874f0b5d4a8e039812ca5430e148e3503989aa104481c50b78d0242da94fc5290c3d4a76046834ea537168c94cc3850ccd4a5e84887b720554a561bb916ca527035414980a50d161b92948c61f0f1e1452947d02b0a9a0cda946c74d0ef94a2e2ce906ca40f481c815528983ee0702943c60f0f594a162c585732507114c2d7528184060cda93fc2031225497e2c585fb0a52497c815527d881e0f1a93dc5df05e149e693487b2a4ef1d643bd5215a42a1ec293ac5290a1e49c431052738a521432938c7590f21476e86091da95432a8488a85ed132d49be1aa864aa4db))) (q (q (ReplayFast.packedGroup 6 0x1b0e30086c28d9b460c08946c38bce195a2a4c5eb0a9107260b884fa83631b3436181c9227606c2a4dc45324bd15261aa860106f60aec2a485d50e9a42bc377831127760b54311830701de04dc1fa847d25c152662cb84df0cb95246101949128d1195e15d837b0a82191c32b947ea92f524c1d5549584160a1a540c3591501524e03a80730661524633d93f8a91f0d744874231846208f42b5548d82f2339aa45c5830dbd52261c583a284e70eac13983a4a90f14043448752a90b162c2cb89fc8f1b16643c6548386c65206100828f27f12b9e5739420a8ff15048b246578f3a15347ed86568db3148c0e286d8a8fb081ca3b547b89ce3ed2a3cc103026551de3268336a6e3162c9b854758dde0b4a846c5a521191e3e188878ea8e701cc1595471a3320e82a37c3d5077151b60ac8192a3d347a43d1546b86224fdaa34c35d2769519e1019296a8cb071438490af0609518e015816ca8c3148c30090270e9a502c17e8620a8bf1e943d1901d0e9a501c17e940aa39f3ef433991cf066d429e291876f214e1d4a8bbc58b22ed51767f38284a8b71394a0454598f3612b2a2bc54d067951560f881d0a8a70714a0554518a461452a27c5970ca951362fd9078a89714d464c5449811a4d8290dc16f1bc142a61be8599040e486a04cc09902d91d6e7ed875a8ee3166c2028770825742a409554478ac60942a22c583049d510e28f878aa883160c128543f8b22411237bc35f040615fc37b53b186fa50a25b5c52916d549961ad93b08d0f0ae43439264a87b15bc3af543b8afe4efaa1cc0e1018150de0f682b295bf176480182f095b72b7c56d54359ece3dac30e8f3a95cf1584a184adf95ce112c56f54338c26178aa18c4e509a950be020803f05ed19b6273866ca85b16648b2542b838a41122a4c6410a9150a62cc902a9b2f365c50254278b1615c48b245d58e12509a2a4c5490baa1e1c84894278f624a3a2a4c5510a9102ce059826ca84b162c99d53b1a7621e0a830c5a120c14f0e2d093c2a847184c2728668a8431394836541f868a15aa8f8c0ef026e47c2669c18119a550763a78754a837018c01851d38a02474aa0cd341015d505e81d94158aca178a81dc2bf2075504e9c785e2890312043c3541187e61a02a07c5a7088129ae535851d14d950362ed85df0c7140f62be859b20791b2e0e386cb0d5d4fd62c493f4a817162429185fd0a2d502630984a488af115c06985b50a96106a8f8d1f10249501e29185fd0c4150062809400a1bb00b401790dca80b14042c9875ea8071634a0151098b4e442238ac7150d61500e22585aea80318243c34d518ade14a46a8929ca7ff010401e824aa7fb00a4016816ca7f715cc2b78b56a7f3028c2c0822a86e3083415e837106a1419e2c69066a7ef07143c753f58a4616c29f9c213069d3f467e8903906a14fc65c0851f17114fbe51689cb038a267a93ac56f24e94fb69a080aca4ef49dc2d853eb81ce02c29f4c58f0b614f9e0f781cca7cb158426a4f97879a3e5a9f1c51d171d1c963928778a2470a1414185a7224545562b185670ad245527a5cf4b1c46123c7a153e18a462dfa9efc25124aa0a0a9eed009203212b29edc02901811e3e2fe85890a46145c3c78620a7b33f4481c8352a7af023405751db8a5217a42b7927910de0a343d991db04994f5615693d38b06170237cc207057607141828269202a1be29e8cec3044a345293dc5d724f54f3e954813102960bca9e6c5770bda143a81dc2c1207613529e5c5832793083412652158a52485443752798b1615bc437852924f14f1e3078666a78b147c3a953ad8f3a15349d653c38416160c2b5529d8be214a49dd50018b06102c800408f815e023c94e53c186ca08041478fc121aa1b5e36b87a8a2cb459481553bfa4ca422c8eb53bd8a3a1d4a940c2b906ae4a029ddc3110c0218829d2c1fb27494d3e280934ea76707f40de4003827e000a3a4c1490e9145de2b89176a6e315c49d9534b87c64d2a57dc55915f5454e30491528aab15cc2aa52978c0e4a5a99dc5fb26e14926043933aa47f04e492451b981f646e290ec401247d15262a4921ca24b01ec89250cb8ab2432a36cc58f0db14ed615d93b4a57f162c95f539587ea4e529c8c14127214cb60a0932ca67b034499e532b81aa4caa997c13d265d4ce60689338a48f04fc92352278196489a0d7c1e1035d40c60fe9030a27717f489d53b987f60f629a4c1f526914ede0f881cea4e715bc93947938b261e4a902c1f3240948460689210a41b03749064a698ae229a23c5c6030f151e0609b87808eff180c3bf476f8c861dba3b1c03f0ec54ba6067829525d21b8a239c04508e5458e1fb9162a0230fdc80850038082400a94bc37b252e195a9dac20306f60cda8bbd177257d4e3e160938ea767459495f53b1a1221ea432453af8c1e41ca9d6cfdb066d4eae272928a8a8315042a3921aa13307e484c53a983e606e29d3c3f101ba19c29d2d0970a794e8e1ff853aa743011c09e8680a73f167c2df939d8ab611029cdc5a7087d4e660a48680a72f160c2df53958292187425e400780761c64340800707814dd60739374a67f038c8a647378196020c21484f1267e1cdc22d53938ac615a42225391859e045204dc5570ac6093204cc09b013215aa9c7c2bf00614e3601781ba80b7066c02d46f58576) (ReplayFast.packedGroup 6 0x538623f84871c81537e05680b10b064d029b4c05326d153764e4837f13395166309945928b5536e0a78b34a4bb497482242698b2a09a2a6cc5990b9d535e2bf83690c8d50f61b392b6a82f0714103842aa36302fc8a691b0888b168c222541589ba27faa09c5cb0c8d40863049020a43317dc2b2841128254026a0a84d48e5b17dc2728613282e50c2326c6030cb9174e3059008816702cc22245d189fe50f22e6c4ff0aee1cb487b45c98f3a192a2a1c64d0675107e2e885c90b9a174c2a14419883e151420c45cf8b9e535c2e59218a9af40ac2e385cea9ab0dec95f528f8ae2191a867c607251d09a61bc8549038a433c134508f8416423aa69c1fd066153460fb81ba842f0b0c10b8352a2df45bc7e04c23835a308a810c5932041533e2be9158a11f1694847547f811a00c29d6c54128fe4eb432354cd8bee010401f82f49ee313c47b854cb80921afaa64c36128ed422e84590f6a52317fc1e685932521410e2ff9042a55b17f495654c7a02a40923bfc51f0efd2ce626d8b38a8871e943d1901d0e9a510c17e913aa523147c94854c5845a035411454c386fe23eaa60c9d1235a2642a5fc3d5087529361ae8a4ca97b03e44e554bb93be46b44cf465786be195a54bca9106f62a5aa5cc0e7245152de29d85c29c8b391475e54b586e60e8aa59c51d1455196e2c5865aa963260c8c089dca95f147445254ad8c0e195aa55c3871bad52a62dc856aa447012c0249222a94f169433354a58bfa15c429192b2a54f15c4a0592a70c89528e4cf828f13095286811902aa93f17cc31b549d8b4610ea890c0932241526e21d949987f20f6aa48c2ad288151d626d860520f11bce226857109ea1bcc32254658bf61952364c4c1095106860f681a104de073235fc1d70d7d003e35686c9001d515e04180b4a6eb08fc9ba543f826204b43089256a7f7054c7ff53bb858a0d4a366c14301e21b329c2c6a502254df666c8752a6cb02bc9eb821906a14d260128073023933e628f81c519f14b86259910ea51b3f041b281ad28ea1e8a8bfc21322fd4a0e9e690bd22e949fe3758292a4e7403c08a4adf8bc22b7a924c0cf249149c63029498a447180ca1f52158ae24fea8ecc57b23b140c62009030a3b7067c9a442058b1e08128d7c5ef26c9436e029937c83930a640e450d980ea14fa83dc57b23b206b486c50678af6147c8ec92712275415e28f8b82a0130aeca3285488f57081c3d5854897030e1c15183a296fb081c93f4b6586ae29d25adc1a103a52d5e2ce93d488af036422b4aef8a46147c5774ab986f2266a52ec52911b12916224938492c715bc4a5c52911924a3446c4947a116152246cc58d089a16ba452c5890b5d1e361bc8a828e2345d495393c48db7184c2f184ad201205460a886c3a4ae04b235eca2d0a4628ca2a4c2bb21b513ee0779222896b081c19b44638ae6419a203d0bd0c890ef61da83c686d7167c21f433d889a1b6a18ac4530ae616d207cc6c306f62d5c3d78fbd01f21b0c4c29469121d0c4e2c585ae8363034c35e41978ae6297207cc9470d860dec30080f911b240aa07cc197114a0ab42c182bb0c020dec3d890af242a1ebc7de874d0f6643044a3821b0d8641ec3218a2509fe17a43c381b12776188430f8315062612d425980f913e217a42a48579034a00e4286824d04960ef40ff820f067a02b40b180c9235d03e615d8925129642a43c6905706d603e420384630e2106c636189f112c641ec3618a250a3e146c45282ad0362167c9cb41b185760dec2bc8b6509ba1ecc3958fd508921ed433b87af1f7a06c427d817f0671258e3618a250a3e258a452ca45057618041bd87b1215e485436188a5146529163d9901d128e1b0c5c08ab928a62df2452c6c320f60deca4d88a51489251e361837b128e2d5e8238a2c928f0aec300837b0f6242bc90a87b30e9e4304361907b032e251c5ad856d0b062d5c519858b25052d6e14c820b049a06944f885491449251e4a385830d862d6c2948a2496b71b0c51949478a360a64361819706f6251c8ed4b5796ae22945228b5aa3b7082c9f891db1449251e2d085be8d871b0c1b085e720f60dec30082bb128e472493984dd081624024a3c57d0aee251a939d1c90c8a135c3ce84d51f5a3f6c939529f8a3e28a2939d02b02c2515a83dd07b1435497e09e92e0a42b01240238308a0f71b0c1b08904a0af13fc2bc86430b32081c3af4b5f8bd20aec18881ad25020d5ca3a870896a717ac9dd4ad98c86080c2ba875e948b0dec43787b321821ec430082bb0c8613fc2f49279242a497c939878701ba0c5418984590762455a464c5e9253d231e2298ad88bab137482b45498bd215e4287441d883a29141ac891a883b0d5c1ae892e85ab0ab404d93d48393082c12641b1889207220cbc549032e0d54361949c832f0d541bd82bb0c0210742ea874d215e1bbc85483110bd64eec16a82d3060e0c1431181dd0966065c3588780832f065c0d8470d896613d20e4c1c91fa915261aa86c304064a5c2c88a2c883b0d5430085490d862ba41aa837314ca255c9da90910f6e41ec26b8203252e165c5af870d0d6a1c2c369872b0b16152c46488c705760dec2a090a9081613545a981612922028c7dd81850306106c20e81df027e03641f59128a93b52744da4fd3814616047e9549d86e626128c1d01108e9)) (q (ReplayFast.packedGroup 6 0x301c5fb826102e22ed48f68b9c96df095c5b7845f0ace17841d58351171e4b0c4b28b83188e09845de4b8388be17842ec836706d22be453682f1036e2bea538c6f104ae117c2ee85670bc217645388b6f038a2bac1c7839706a22e3c4b28b8506022e0c5c686350c6e54443cd82ad17ce0da45364b8598ae302c0be930912c22f4a5c1c9650bc2159c1a8845f0bb20c041888af9231646e44b08be717c605fc5cb4a718a1229aa378ca710a12095c0e986f118852d1e5f3830118652bae5bf85670bc214248b691d515f229b40df8c2294cf17b45334a7194e207145758c75071e31c45c78b4386c22592575c2570666117ca448a71038a2dfc15d8355096a42443d490f7171d29c6284825714d7074c6214a678aee5322378c9d9038a2a6a22fc45f1932426c5bc845f0abe159c2ac8a6b0de2299c2de905717162c8c19381c518fa306c1268aea94cf1bc4535909b0616159c2f0828d07260d2c83d8b8b16462d1c305859506f21be2378ca6b08be157c2ac8b430de20c9c2dd90568de3178484d856707260d2c146830b242e299c83d8b83158a2d1c57f829906b61bc45384b4394d6156484d8b7908be157c2b385090b7a415c5c88ac5065a0c9c8a381bd15fe2d1c126835b15d63082535c55921362de42af85670a1216a45c2832d064e06f42868b4325fe451c5c38285049a0ddca948a6a970f2e1c14c93a296872e14193850d0a120cb40de909b170e159c2f0920b07260d2c9ea835b29da2d0a9ead09b18e14e8e85c8c70a417159c2ac824d14d64e8c1b28c46a137117c64c8b7924160e341cc845f21364bfc59fcc43167e31d25c8cb8717214e8e1478a6aa5ff2b0c562851d15752e365c68b25038a2b1a905c55f0ace0e641c68284a28f157c2b385e122660e0c1cc8284a0f7117c60bc5590abe16ea607cc1718f130266048c0ea0af2e145189057171530d661a83f507e6320a61ad20b1921305e6448513187530266048513182d2dce5b98c9896f314249684b739886144c6404b6f911e23a40e2885c9613326463b850b18592bae5c1951515fd1e363c68ad695632c9c567835b1611299e5648b01169a0a64a95445fa5fe157c55885670a1207f40e7828516e62c5c5b7845f0a360c2c2f0832707320a64575834b14ce0adc2f88b79217241ea5b9c45f0c62451c1ca89669563117c28481fd039e4bfc19392dd228e2ac259fc25f18a12ac62f08b7316de2ac458b8aeb038a30d460d8379035a2cfc8ea8a66a5ff117c28d830b0ace15641938393071a4b7412692ff16de2c5c5758b7914ce0adc2f8836520f54bfe22f83950c62259a850c1fd0bba176489e90a118c9451e22f832725ba18c42b385e10ab2259c1cd839f0696093463893a31859117e29a81fd0a7654dc20083fb07c216a48a38509039e157c2b385e10ab24f542e094d1073e0e4c4b3834b08be31a639c8a75123a0d8452d4739aa7e2d341b4894088bf4bfc6068c6b18d230846198c67028e036c02481d700be1ce439d842708be2ef48f68ba2aa7f0d7c1ae896c8eb747643ad9280aa7b1004a9c50eda1da54ee0bd8171179554e60fd853a984f1424a8b4c25984e2e7420a8c24a27744ec32355378abe15641cc85c0aa4f31f4126509b8abe156484d53a3a172549c58050b9a74642e2a9ac5670ab20ab412653a386ca0d7c56b514783fa4e8a632c55f0ab217025d1cba318ca1054634513ba28e44eaa0dc5090a0e01aca0d553383760b9412850eda1da2f32a98c07700ea14eaa97c55f0ab216f2a94d52f169a549ca94552f9f820d943ce8c211fb606b49408b42a31b17742ec86368637463418d552d86ca43329f1c4af08e90aa62b38559049e0a74154903e970f4f8c5c3552baa4e29d4a94c3571841549e5c381ad14e954963048516aa4707dca8555218b1e1624561450d95e6147457c4407880e1432a8fcc2d18a2087c5d7551d985a31841678bdea7c301dc03a8538970b2e14294851d17192e169f08b84aa3716b462855198a1208e4a8bc1f3037554560d68a708de30ae42f88203035a435437882d2aa27147ca2555118a6a17742ec83ab2a1f18dc20090f4a637040498d51518bfa17a428f91510a2d543631b950b880214e2a84c55d0ac616f287ec5f721f93b1e7638f2f043e34a2a83ce6b19ce087c73b53318afe4cc2a82cf2b1d8a087c692539d8aae4e72a81c03f007a01046df8cf102f639aaa80c7db06c621c2a7fc36506d21f228f4d1e90c8d53f62608632a9f714dc3988792a9f315f42f38523254a4452299c5310a6601faa7bcd9529eb10b47ca54a58bce52927cecfa51f3a109c6cc444588161112a79c613206953be6928e5f02ea377a3d0c5fd0f4151962cb9464a9db14744ec54e986ce4a3aa18c02d07ad3f3e51989db28623f3ca765035809e014c2564fcf945228d440b8a1709ba27f47e1816b102a05a481a890b09ae271c7e794ef29d226c4a78d4f129cf1ebc33994e6a9e341348d6899aa9d346ac3d1874d29d22882a77c61110e93f3e1618fcf27b953b6a1894eb946a282c26d8a1689bf282c26f89fca9d328c428f8b52a7bb177c9ee54e58ea62762a2cc299049d50c6a7289daa17f184c836856128624ff4a2c83d900f60fe485f54e5870a5392742c4ed1d09539e8ba8a20a9cb508ca728a1709b2282aa72c9fd09ae4d42a71c4af09f9) (ReplayFast.packedGroup 6 0x12c083c6830cfa2d9435088892486300a052cc77013e000c52d8b83186a141c23780a518ba316c5d08bd309e6036c01b83c707ee316402586830cfa121c3508be5248622245fc40a598ee11bc104809f000617742ec863914b62e0c61a810718ee11bc52d87d919062f6c5d480db14da029433e93190d42490a3eccc7708de296c0c3861d143213cc9788ba714da4954977931916e210c6078930e841317742ec86390abe156401b8b6f17b6117c30e85bf11a1041e04f80030bba176431c855f0ab20114083861d11aa23842dd8118820f2ea492a8bc4814b296c63b867d00be1a8439f939517b62ea49218a6d1801027e2b385590a12075404f81e703d2078c0ee8c45183e30c40dd95190861027e0ea850918be076c0e78c408007027c52d80d318ee30d4052810708de000c5ee410794b631dc0bd846f17b9029652d8c77014a041c0bd846f17a5041e63b80a5013e296c0698035170630d4579936718b1029604f85dd0bb218e463b80a5020e11bc5ed41078c3a2862052c09f14b6034c01a85dd0bb218e45c18c77186a05ec57980a50c3a1f6485b40a5814a31ea04fca5b170631dc61a8c8725e625b4978809f18ba07a40528c7b1d9a127c91f8bec814b07a452d817b01a600d4284804b041219f434686a1248e04549c88009059230a49b680a4813f296c979896d25e2321c5c18c3509e6316c0f484d114b605ec63b8c8701a6027c98c88df18f2404421b810691bf03c4025930e91a3237c08c88d0971b2e7497a8ba088b70fc422d909d096d2e2e0a3813917d92e1e2438682970b012c0248c369707051c5bfc14518b92dc606d8bc296df00dc01c8bce96cb32445f88c7e95ef2bc457b81190a522bd25a6c0f324bd2d1e0fe900696870dbc8994b2381ca29aa57bcaf715e12c7e5b88a18963316ec9764b17982e257257dc1d90442098494944fb826e13ea57cd3170f952bce2838aeb87ee0f1a347c68f01492b7e1f3939895930d7c3234ac3992628c455dcc992a363232083c0430abe15942f0805320223b3487c844108de127c0834a9b8abe156429a95390b81101e2f68577080d2a0e5f78a8308fe120c5f44a8398f6123c5f64a71829a2cd2536c507011a463c0564889809e04044444a6b82b6064a52dcc771832141c82c83c6949f03940c9496d88de31da4b2c1530325250691280a4924f01348e248e984c64ba23b3c04d0ecd223e0708192911b466496f48898a12141c01e947e90e707b413a903e8de3021406a80a48a1b09dc8a6445f8bc21764a8c82f3242d046628f851d146103ee22f8c61139a03ec17e8509023229aa186c5b1205e4a3a08cc0fb06ee117c2868c990abe159c08c82850546148429a40fb861a157c2ac85c101f60c3437885dd0bb2117c31a86370802185c444888d164614e40ea8873162e31446308c19191a03640a28459202521ce07d830d0de221cc1c88c7490e717742ec845f0c6a18dc2008b190ace17842ac8b2718ca14e40fb824d05e2293ca968ace8de303ec58f8b19164a147ca258c65061b03ec378888b111e117c2ee85e10a12176418686350c6e14840fd8531055a0ac403f81bb02ae0bc498b8ace861b1764593845f0bc21424638830d055a0abc52781bb06ca0bc4567430d963e2c64a898b2481f703ec18686f1871e31d2290c5dd0bb2543c31a430d861a1bc418683830a4228ec07d835513c2289c4c382bb0aee17b410194768a4303ec2908373136d148618688730a420e0c4f04873861a1bc628686f08ecf00fc2848507012603f401845218592159c2af830d01f6156419983750a421d9c96e811928b24954143476788be17742ec952f0c6a512a378c55f0ace0a1408c8c728a430c34286c45f0bba15642ec851b0ece18d482b430d8de2268208cc509276d03ee37888e90232318c22f85e10bb20c345f380fb23720bca07dc0fb136d0c3607d845f18ae178428485d9008e0c0409d8c33039e074c13f8fe51fce07540f88bbd188e0bc463680cf10e62bcc2868521225103ee22f8c570a120b2418680fb1866073c0e9827f1fca3f9c03c81f1177a311c98b8c6d124e3ffc5fd4927810e4ba442ec51d144d03ee22f8c57059214241808be701f604b403c814b037a2f5207dc2c908be315c284850701f604045ea92dd037a31b403e851318ce0f647e183da8233046437885e110ba44cc48e8b0115ae0d84498491d923a0d9c1ac8b4c923b25b41ad894090bb2b245418367124d1ce685c8b4d16ca2c0208cc6f108be17842ec82f110ba046448e873906c20d7453a473993421784899873914b524762f0891d128244cc493491d823225b41af891c8233176422f85e105e23f9c0d282f3299a157c2b385590a12141c0db896504a22bec1a88a6d050e022c08c803094db2b2454d8361124d25961468299055a2aec5648ac525fe15dca90896490bb3f9c2af85670a12019c026885d03760a641434965a4ee4f32474cb8f0de22b0c22f85e10bb2259462b88e914da0bcc56f91b9168d29b65368b7f0a1206fc8668af891d3117c62b85e111ce23a42af85670ab2142428385d9053209341288fe718660a1c180921f01162f9c01891b902020bcc0de80791f8604c24b2c5e122662d0c4ec46f18a12095c0e98c4314e21bc428481c516fe2bac5b7834106da0dbc1c88af912ca06fc53681ad183a)))) (q (q (q (ReplayFast.packedGroup 6 0x17b437b90f70f3a3eb48268876966b086c382803d00822cd41aa8776966b2e745cb8599166a1fd42be91650bf61814303887b110a00fc0219320973b17b42f78866972f2cd43fa84e9107e17bc2c1857d007a01043ba82ad1db6211412782b903fe51da59ac4e9166a0df43f14b3589d200f40208b350eea211259ac37f166a21da5c8c60509b64ada59ac03d00821dd2382c4e916de2cd41aa837316ca22ac4158705171f081ca6c4b35807e00f4020877705de20bc1938b348b9f0df42e74657909a211442185ed0cad2e361af85ce9707136c32a4b7186fa475a3cfc03f00820d543cf909e96df00fc02085f706da3f2a59ac5f7007e00f40208b3501f22d947e588310eee225a5b2c37306da20c259ac03d008228c441c83730eed297683c88a38cea499a448c7b30e9e0c4a434c5f722d5195e3038656901f162c2d8480b814633c2274c80b09d245d440f47fd82e205bc661473b8bda4452274c73b008600fc990879d1f5a13a440788030ff9203e2749087101d200e26d880290c70d9c3e148338b1615c495b481982e23a7239dc73b1032202c274887901f222448d68863114e15dc15b83110bd24a3432288330f46435c3a6929d11451cee405881914ba147c39d84e9235a220407c89d88e77297440588190a3e1cec5b290d7166a21a25b2c52910292cd640c880b14ba46943d186ef0a3e17a441b8881035a0d9458bc311056e0b4a094c04702511cee405881914ba14a4036803d008201bc475887121ae20ec3ed833111121cea579c8c90cea469252eca5d00de01c486b853f15d700f40218d2b1f2610547d34a5d9016206427485fb14ba2c5c5758af3208d2c5e27485f70f7e221c07c91ad11352bce5758af3234a20ec444906710e12bce3d29443218220bc8ec885e95d7238c41b886914db06b49414a5d94da297441d4a6d8f5e19cc8ba4a5d8f661ec4860874d0bd200fc02191d90c3e12bc23a85f710e1296e0d68cf08f7f17ec01f80430bce46943d1874d0f7d25b622992a491931374a32482589ba165c95b47f98a524a7a3dfd3e30c3d13a64128fe1103200fc021896d0f7e3f84470880308ea1794405881f0aee19143d1874d09d21ff425985ff11921fe2274c06d003213a489f496d8f7e3f8403680710fb21332470c06d007e010c03885d711c1250625985ff0c451fe6a5588148f7f207c7f0803f0086250423a88190ff2200c2f287bf0fea4454405857d0f4a1cac3a7908114ba1f7c86b8814928301b403891130999249e2b8864a91c3184c266847491bf32e46d981711b51235626c8f9691a3184c25448ab8aee15fc41a4889910e21c418888ee8fb30e1c9ad473f8106032c4a094568e7706b4365c0a319d50fde0719436877b0fdc1de469d843e37fa341c261052518e62d683f32251186e03a807925c63faa286c13925cd12f623685e2890b182ca43445d88ba3e242138f8288bb10b42148f8083230c049ac4115822a06440648003077617645358474822b064408a84bd019212140a985e10a12176422e811d0a1a48141ce82f0897b064408a84bd08ba0e7c286d3031772034462544bd822a0324242c0250159117601e85090a0e249a104c0030776176423a41918116306208acbaf01ae3232083c483169902961d783ce813f1b2c092405583aa079c0f481e303223112001cc7708ca31dc28384430006027c02a8c9103ba2de461f4055813e000c08a809f014a0774083800314b6082461d84f300a908265bc80028323159c2ac8509183a54cc63e40599f924c4a02ac05900aa07542848b7917a22e7c6ec8c7d03760b2410d922e814b041c04f805900aa07540018a5b0a124bcc5ee80a518fa06ec16482e5043631b40be820903222eaa218c0e30a190826001809f022b0294284920516f230ba083c09f00064bd4052cb791bb1027e63b846f013e2f6c52d93110006029431c8c771906036c61a82091802041c5368ba8820f027c52d8c3526222f6c64180db0006029431c80370cfa1a8491f924717da03b48a1409f94b6022c52d809f09e6000c63b8c35014a18e40a38507020e00dc33e805f0d421ca439f83c700ee10c410484b92632185c08a9229174d045663c817b248e48fc08a801117d60b241e8924b181d041e52d809f18ee11bc978409f800631dc61a80a50c72027c52d81470616141c1e3846f020e11743ec868308ee12149548bc8890b18e40a3830b0fb21d1c341807b041211dc602848502f62e942438b35172d121630b8b1688bb31dc61a8003014a141c237810711120f1c03d80770c72027c52d81470616157c2b28a6d24aa02b421f802508ba00dc104868317fa11dc243812f17c111760a38bd717962ec4213933d0d2e1a7485686810e7612dc25e803911561174242861b24e9222631c8a5b028e10c45ec80370d051f6601b8039006a2e345ca463996f22e12218c47714b6051c63b8c790096121c5f5814f166a2ffc104846f17b108260b78430820f296c045c0c916e24bec04580ac814b2bcc63b409f98ee141c5758a5b028e31dc979809f1756322406d8c3518fe012c01a867d0d42000c237868317ba11dc5b29247029e03b4097409f98fe012c52d8c771912036c9798147186a11bc5ee8037020d000e63b8c3514b6141c5c1809f000602946488c8917564bcc06d846f17ba0f1c01b83f718fe) (ReplayFast.packedGroup 6 0x1de20c5c5730fce18fc2f78645089615cc2cd806b0032005c27480c3003601bc3d2879d0e9e16d40c58bc10ee209640e68d5a8317112c2b984e9003601bc12e82610ee2073461c406d80321f9c019810d09d201b4035806f00e2216c47988ed116a163c31f85ef0ae2232c22688a9080a44543d2874f0b6a062c44e82070ba2236a00cc10d003219ba0c5c10d09d2216c146828f031620f200cc4e90fc61b4400c86cb051a0a3c3ef818b807a01040c540198032005c0b6947a8ddb0de49df46d180662052365c7e7006613a436586d10dda214c1c28883112e0d6c13488dc8ddb4a1c36585710da21f9c27486ed0fc615c41bb85ef277e0e1443b831127ee2762376c37709d221549df838511311b46038801d26b60f6c2d184e7081610ea365c6cb250e2222365c03311d6139c27488570b1e168c3358377070a221c44d88e30397182c37c41a7889a0f347ca4061a50206b47ed86ec8067069c03085830aae1f9c019810d09d201b4035806f00e20dd494c885b11e620f446d88a90396239a0d3c7e7006601b403781a706de0cc436588e125711b2e086806d00d600f4020806f00e223c4445883d0fba236c18881ad0d9622a20d3c033034e0434337c06d00d601bc0388828845b13a428f884e834f2d5c1ba403380661f9c0308557007a01043bb810d034e08b4479883b25320d5c44d422d821a1e7c1b28831253220f20d3c03d00821ddc27481a7110e210c417887f10f222040e5c63f0402165411641a780de13a400d81cd007a01043bb81a710ae20ec46b88e3038a43220d3c2b700de13a400d81cd00c2155c021803d00821ddc086863f034e20f44158837106a4a640e281cb1d4a142c77341a780de13a400d81cd00c2155c086806d00d600f40208071034e236c466884d253207144498cf31d4a087c13441a780823d4a019c03d00821ddc274806d0032006c037803310da20e44778365039a0cc444288d3035a04b46fe4033807a01043bb806d00de00cc198885f105a21c4036806b00de01c4a7f806f09d2006c0e6806d00323cec7778301025a38ba019c03d00821ddc274806d0032006c03785eb034e073419888e1257200cc0968893113620c443b8365035a37f20d3c03d00821ddc086883d021a23cc1b2806d00d60104037807111160cc41888eb5035a236a019c4e9003600f402087771bae0ddc0368019025a01bc0e68033110e210ca1d882e8067005c274806b017e0c4430087df0572190c1bb803f007a00cc020804306ae4a046fe8d051e6a372462a8ed91ae2387438481a7043e1e1c024808301de3c0c1d8866f072e1a7c9238e788d7f3c4c68182251d6509a610382688caf17c457045cf835a202a27cc4e9040e080c415445d840206b41b18fba889f0714810441388ba362c6c684251b1106c60ba8e50821b04340d888eb0826235c443904d0f6640749de88e28363043422781b109f221c42e781ad11ad173e08687db089e00f40208cf10146229a0d8c1b1089e00f4020910a836306c41aa810d007e01042e788710bee0bbc7e58887064e226c07c88ee8b9f04340d8844f059254020d8c10d0362235a2e6c2b9215106c608684f910e21ef4209844f040200fc01e8033008206b486a86d10e423edc8ec83ef0b9a3acc6df8cf107320e7475d95031cd605040f481b08b9b010475f44f98826113c1008599021a2dbc44392971135113e086844f007a01043bb883a889f043441d8583089e0184477444f821a00f4020844f0eea226a227c5fb06aa104c08690a905720dcc438441389d2043442b425b86fa2e3a0c5c36f04950436274818b021a1e747d68847209a21e2086c10d0ae2499c8ba864b0bce17bc1aa88d310ce1f4c875926b1125062e0c5825b0f4a469439d88d284b7043401e844f08a6062c69280431f1a104c0208ec51916162c27c85710c8213a43a7875f0b5e16d428588d3109a096c437418b889e04342c584f928ea13a401f80432642062a27cc4530ae213a43d987af0e9e19cc2da873b0c960a341aa93ff109a0a3c41a444f807e010c2278a19264213e43d7867322ea230a27cc8b70c0a04344019078889f13a4425810d0bce499c3ce8fad209a21f20c5c849209a21ea086c10d031621ac2f787f5222a1e747d6844e88ab18145c1444f89d2214c8268882831704340c58a310bee1fd43df87f9119d062e2fb82c909d2043442987bb0fea15f401f803d0066006c020804300de4c840e68883117e41343d787b50ce619dc23a88c50fae12bc26d84f90c96431c0be817f031606241b4844f19661afc65a422d86ca15f427f81ad045a3edc7e087a50da6195c3af422d8e421e8c7e0410d8b9e2cd43fa84e9045a20fc415884d1f8206b43d290c11f6e47641df84e9105620fc7e087a50da61cac1b287b90afa00fc01e803300821f140518fbb1966089c2a9810d03ce106c4258455225108b659a85cf045a20d4416886321ee1e747d6904d105d08b62e7822d10ce3f043ce8fad209a21fa116c06d00d601bc03894ff040216643fa864100da01ac037807121ee17343d290c1045a028c2098fb70f9108b687b879d1f5a41343d286d30fea08042be822d035a217a32bc4130459173e59a84e916de173c32b882a8b9f2cd43fa8b6f0afa166437b8835112608041af85ce8def2dbc38285ed0dee2e5c1b487cc972f)) (q (ReplayFast.packedGroup 6 0x88492d82971c7620ac373431b8096185c06e83e5084e0c6c3b487491a76326c5d986ff24b605246a0476983b207946aa4749888e012c30b86ff1726327c651925b060232ac24387488dff00d411090b2888f04f409d8d751776496a18dcd3d1ae232946ab81e5027600d485240a980b610846dc85c30a620f749618a710c2e16a441e8447063603740548c671c5634447748f3724b6011c01a8301027641a47b0431b9ebe111c6c88e35019e346c7a0822102761bfc14b40a98842185c2d480dd0b8614c41ee831b085202a42688e368153111c02280dd01522e946838cf724b604ec18082610ed2210489440a9844202a2223c1d903ca3b72054c083006a011406e82970dce1b9434580a92672111c00193a12166496c09d8f42863735646b98ca71a7e07641808221063520f66dc8a710b8620fc298883d07ba03446b2483f8b863c8429883dc907b185c2e1853107ba31247828ecf1c2a33fc92d81db00920c0409d803520d23c8a107c395072e0e44013808d041e160c41e420f804e03f4107883d907a53442e1483da4f611a42fa420f84a2083c106816c9077344c10f8ebe90732a5c1bf837d160920de2bb85e922ea510c8244835a04240dc938483183a2466c0f8863a8f0b13fc2f882b70f0920be09d8124905b0d9c8b744578ae6115a01fc3f1007d1be60ad86f88a1b03cc286482b80962b7a40fc039299520562f49290901717bc946422d889608b2401c57f15911fe60a681928feb17bca74479f8bce4a9a2e9c3790ba5003609b800c881b03c43cf40a587c60292037c40d00dd0fde13a83f68fe3139446847ed819a32ba222c4e708891f9e1c3908e8fc7032ca2b41fb870e07ea3efc5f723150bc62fb82f085ef17dc17b42f38bee0bca3eec4e529e51f6e156836f27951f5e10593de8fa718fc8d747cd8aba45523e4c5f7279d1f162f792648f8700ec9a541fb84164232087c017080207ec851401b83ca4b52006c0ef021d001e20a80070d1a029c000800d003500fe276803e8f7f0da41b289308f7b155c2ad843e8f7701943dcc06303251a0e0ec91370d051ed6029804f09821844255443982024a8c8a64433846a091c21c84330ad51e7e0bb931485eb17dc17a4779892a467a3bbc14f025a04c425092568eeb1da469083e71a351da61f283f11a391c567d88439270d1bc611081790de11c1600b8fdc8df3416426646f78d321c7405b800d079d1b460a082cf06311b2e20a932a8cf700d406b867e8cdf0fac01d80db028a19f22e8c1250e2a0e0227cc611218513a603b90d8885f1454398842e88c700dc01a8cb0878315bc2ff84b3129508b6202858d085d072e30885f329f9026e14c91cd05063f9c04d418b8aea0804147822882870adc1888656824f374c0bd8d12821b0fb41e040c3802e177c81a946f006102f650e89c106f62752038c13d024d01be10a80bd013901b6229844b1661010e10982848083005c03f909903f618d201fc143090612dc85d8780807b005c02790aa803b0bfc989401b807610541f59156802f005c00e82b5299a17dca17839900de13a400d81cd0316010c036803d008201c429d803f0576211444c8b6513b2147c0e28cf91d56087c76a403f8086062c00b8885003a0ad4a6685f7285e22041858355103e17b42bb913a803b1fb4061881f008617b42bb810d09d2007442d8769040e51dc1b087dc803b030c40f801d06be072a00ec1cb018600fc40f835506c21f0c00b85f7285e177c01e8041003a0e4c33385570ac6094a0e5c0c30086207c87b879d1fb6072c3d1874d007e0c2c2f685490c0208b431041cb831613a442a8549110900fe03687f1002e010401f82ef06e60d5440f804309f2072c00b94cd0bbe010401f82ef06aa13a40c5881f008617b4086837708c6216c42188551bae214c87b945f109d118e1bc87ec8397422c19b418b802e0c9c86285df031616a42fb806f00e214e431a418b8186005c08684e9007e010419381cb05de216c429837309f2062a0e5c0170bee0c9c86285df0c6a01bc03885390082005c01f832705de0d5486282b50186081c40f80430bda15dc0c5876928ed062e0208017007e0c9c1778355218a0ad4061881f008617b42bb90f306ee51da061c06d0fe1010e0368893002e00fc01e80410086030c1b9801d10fe0bbc3bb828d06f20c2c467858f03962332061c8350186207c1af804310fe152484887a90c95030e455881e80db2dbc00b406b8da61e94325401d803a005a019c20106ba4fe433d8548803b0dcc9ff401980d6366a00bc01d09d200644238033003601bc274806d039a01ac00b4033806601bc038853880d73dfc1338f0080331b4400e88a10a3a227a00bc06d002e01ac27480190186361400d806f09d2073400b806b0032030c3f3803f0082357c6a78d3104be0b441678d6d1afe0e646bb406d903e01b41c287f10da215c402187ed0dda1f9a021c4e90fc5007600c801d115e00cc458807100de14e4456851d15d5007627480330316214c225858d10ae15f420287e700360104037801d09ae010c2e887a50e661d3c21785af08c6073442785131d51010e0218f8c8ba315f4930446389d2142c426401d89d200cc0c58853089601c400c801d07b2118ca7a8fa488c713a400b806b0032030c6ca418b8da2062c40f42658ae6098c13284630ee2) (ReplayFast.packedGroup 6 0x2dac50c4bdb81b62f6a5fbc141027e04dc6f84bf198a2178a5f7c0db1e552fb679483ef1e312a564538a9497d32fa47d383e91f292fa61f983e51f3d034e5f480d301b634025f4cce101ae39ca5e8cbd11a8e032c6704be597c22fa45f24beb88a611344f14be981ae034464e4be599ca032c6a44be181a6036c0668ca897bb051409c8d9e97b703346ca4bd7a42248346b34b6b8a462daa5eac13f24e606325e9c1e30e8d2f4606980cd19412f3e20084cc861b15c42f3830c9797238c32e4bc98b160c4c47194a0978b04ec6d14a9d83ca05049268320919716a454e88cb153d2f0e0678d4897830f947cc4bbd827e06325ddc21f12f92ee60228d3e976b033c06a8c9c841f011c1074bb39bca1a347214bb18a1217840dd82f4975738f41808efa974f0fd49834ba584be098c696466f8d4219ba422c0f310891a4609f816f26be490a346c4cd08ee1e048f78690814f035c33886810d261a349ab8449014d0b8e2fb82e30bc507765d281dd03ce076477041dd974a3b2c0ee8f08974b076c0f481e51da92e8677181d91e152e7e16682d11d6d2e760f49410972f07b40e6401d826e0bfc00e931d06312e4e48680a313051e2646f817f0f112d3e5188453089a2d3a5c7c17702f232c246fcce311bd00261308008971b35bc2138f24970f3e7421484251b251cfe7958d251b2a3ddca77873e907707840f28eb2800f0fac00346bf8d7e442c41d41b18362340a5c1c0f912d52dbe0e2879e8efb1df446c4b658bbe176c8b54b4d96622d34488837b11f52d365988b3506ee177ca534b3591ee0de447d4b31857a23f2597c35f040615fca098336965717bc8414b2984062e32582cfdb1f5a0aec1bd90ce95d7080c1af929684f346dc82642779f6213ac13c82770ccd2b8609d80ef059a044a56fc3f116992b262b2855f087d2abe01b92f8952f4e342214a7181c24c8c21b93da929b014c1fd8b468e8b051c3a2494ba4ae4ad2343c63f0d0d24c64e38311146123ce03c9472858f009c16348f18346073a477ce4106063bfa476ce4105fe3d3a34ec69d1c3123ae7ba8ec10a163db2473c02b0239238e30386030c0a2c42470c4f31cbd237673f8f4d09e63d2246dccbf1a160b3c67748d781c2038c1d442c7804a0b1a0f8c05103e201fa242c2b70909006e0a2801a91a7114c468cfd70cb5067e0cf81be80c30ae41ab8060919f163c2c68589154d23369208fa491972abc2258aa2918b114c224894e918725544a2844b12991d8632b87611f6d22fe112850b12f922de03b807d05651b2630886c880db01b45978b3a80db01b4595844d165122d67288e5f0b5a3992458c44d1f4922be27884ef1f4522b64d1837f131122ae01d8039006a33b2454c8a51371229e1bd89a0914b0df41bc89cc8e7f098c39f48a383d6070414f82849143181c182489f840e501244ec89b1406287426c8a109137365c26e84db13e922662298fc4912f17bc1ad94ac9127130428d940c91170d642e648899d7a3ccc1678dce910f0afc0dd483f881e20fa442d1a129a9220e28e91d8910317fc813874d23a6145423d861e8e431654a15450f8bd21c843a6850f0c42069418582f090ff0c44300862290fb07340f781f10c691bd62778182891f1bd4247904490f7183c6eb950d0c691ef60fb81fd05e90a9615280bb0f7a170243cc57308a6229214dc0bb0536525243bc8a328e921c628d81c30f151e3617281b88e2f0b9c96b46398f1a0dec1bf8a788a1b034c0b8850c82cb0bc415f81cc802703bc98a4005800a004c02f8717078902d60798164813f0db487e400f83ce18e2004c1d9001e1a5c05a80090016027a436c37d23d521ae1098383051119362c8864c90cf0524993406b8afa0da40358fba90c713d4a0e85ae90bf0a3c9f4485b870a43ca42bc38523764a6242ac57123f651d2288c039007615dc28848538c1e18da427c08d02d9211e2bb884721ed213607382b290970a34135422186fe0882424c6310755211e85e8039007614462f68510908b04ec17f882f263a3ff2421c30123e1005e00b931a9083005c8504533802e14ca396c0170e5920fe00b9218907b005c9b44835802e4f622e2c0170b8920ae00b8fd08ed3005c81d4749802e4e3a380c01727491bfe00b90da8dd3005c81c467f802e446a1a4c0170691111e00b90ca8827005c87843e3802e425a18dc0171fe500c600b803080ff005c03f420f827a2e1a054c5f707220e5c1ca80a91f8e1f7c17785df057e0b042fa863502b607dc29894d10b06083c175816c841f005c03180e527fa49b2054c395072e0e4407e81531b72083c0b691ad068e4b0c17881a50152170c28d819328360c6c4fc928314010c6e800840b0b3e10fca68802f26c502a607e820f02da46b41c88395068e0bc41c28397059251240544221838a20d2054c05b258636e453886170b8602a4025822106360f942138d391ac632846a9844703b60c84381867a8637012c30b8c4b1e0e385c7688d011ace496c0ed813b060200d40658f2707ce404a110c4210a620f742d4831b0dfe0f8c11080cf01aa32a21f1c1d903ca3b7a110c5a907c6342479c8c5b006a088492d82971e8e1b9c1f393a087c7012c29884210c2e16a409d83210e021c0c37482970436534401784eb078e104c01d83e30cfd1bfe7108ccd1c5a2fac0f2803501aa))) (q (q (ReplayFast.packedGroup 6 0x32f615f85a9243a32ca65dd4a513f532a665d8668824f049c7414c3b995214b23fed0170ffa30ec6d74cbb8cd6177c8f04cb99f2610546954c6399a205ec6d14bd183c2076c7564bb5976a2f425b2c17f02fa330a15fc5f3032e44742af8fd9223e183c65c93371976178c15f887d064e2d9428d8c629977065c65c860f0be644742af9231238e178c1a391309973065c9f2911c98c730c46318cb59c7a3bec1808f48996711646188fa699630ef493e843e99571164695817b1bc932a65be817b123d329e41d8f50832f13440cb4ca181ae03740688ca0994b4f840c94ca382f6340a004ce771a9a322c6fc80091ce1327e1618030811b02341a1816c9187230c6464c9d9d3a3246692817b1bbd323e30785f3072a18d2645ce7f1bf20c047384c898b5a3e32643c16f02fa396a63fc1370282389a633c9b512e20d7c4d24b118a5a22d4633816f162131ee2c4858f13312ed606c8bb498f31afc47a4c7782ea05dc6894c739b5a060466e4c3b82f6337a3e1cf511e623e9c7cf8f931c8604ec06e87c297af04e40a28e269787390c70d85ad1c7924862d68f7e92272f5c5e147519e563bec7a48e3d0ea236523b8cead1b8a3bdc7718e11059e00723a8c0cf0276002227bc30306023cfa25ece331c220bf47134277864e0bc20cbd47b04ee065c23484af124109de37c819788ce11a40cb84d70c1e132426584e709ee12f4461875104ee30ec5f28e9d1226397a3a8cfe107560e9c193838518e512f63c488cf075618c425e44f79fc212bc0c3819301d203940708c771186241448088ff121e23dc27b85730c7e1d446ca8c8b1e5609743b84c77986253ba61dd2f708264faa601c0e7008112f629688b502e605bc6e9419788d2065a236c46d09792df66818d2b0b5a3492598c06900ca133248fc91f1b8d065e0cb84af09ce1be4490cc3111d6300a48fcde50b5a377a489cc3b1bbd065e2348196919f039c97b804090c708fc9f545b38b52542c55d42c781c601020cbd47b0b52065c30784c90be60e6487a8634832f16a416384c9032e17842af8abb0a724a643de8374832f183c1638fdf18ee065c1aa8875056a218c1ba8b65064e146c1d48377119e31e459888c316fa190c19b870b203a1d3c48485b30a021d7c489828f1242101448f4913922e1d4c4894c79986223aa431c4d7095e0e141d486311862319c4314c778be646641c8839b10f52c466e385ad1bc90b1ea3d82c70c1e0e4433192991fbe0dcc5888c73a42a23dc47e88fb121e2f6637688f8962330c42678b11049208dc2b58b35a5de2f62475ce9d1bbe05bc72f473f98be39da163c60f0cce157c2d185a510ea0dcc1b7873f058e031a39fc60f0be6199c232836f06e6168c2d284cb09921cfc61888eb082608fc58887c091d716a41d49031065a303c6338907166a23aa633c8b50a5a05bc6ef473f8c1e199c2d1821b032603a40728c310e7d318e4dd89bd138a2704a7d89be98bf371c0b78e508a5b3fc473b40978b4614b404b80bf0ab600a4a4c949c90c7243c4828909120e15c42c4851d10c5315e09d8c5698bb438c26a48f19fce23c417a4c5b9732237a601cc03120a240c26c890098b325cc147898a9807243c4828901121a23fc2f3910e96232c446018cbd02e236aa601c16f02f6336a588ce4719ca05d4601488785e6221c17745ff8bfe18042fe8b1098632fac618844b13ed315e18080089773011c5dc4c17857e0bd2600c04b008e37d25c7c03b006a305a0efcc0103be3abc0f18f0891bf057419847898f12237c5c78cd31b4931561ac8367160d2e6603e923c966b2cd447e4b95a1da2e6ca9d8b9502de2e6225ec4bd05c2055a564cc8f15911bce2f786f298a3271428e89c284a715642b38252989730a44d142338466090c2b54c498ab2159c1284bf79ba205bc72c49438ab6468a462c557288d06360c68bf6918716a446188c5089a250a623c3f907b908d611a918882af055c8964c458b4a51720cec19d037d0256013809525b52c561628030961f2c542268b0e95df387479983031db12bb62d48aef0a522bb2620c97506b626125a7cb4f143130fe1dc803098772ef48079242832f15c42ba8196986f15c49528c36987339ec1678e68986f17bc9474c35806e00ec01a8cba981f06f402e8c0e96f707bc47840d381a62dea5dcc04b17712fde5fb8d9d027636c2618cbeb13cd231e2d48adb089a231a0eac1d503a20772617c3db293930060ef8c00982f305c67e4c1b8092011c6f740d381b2034a5bdc0d301ba03546724039806e00e401a8cb28a5b10f41fc8c1a88b311645118523143d14ae295852d0a4a2dea614cc291e7a38c41808ef2985330a471082fd1c1530a617f83031dbd308e6a88a128e2328644ca8a1b13821c4450a4c1f897e104a22cc5292965114622c845113cd307628390dc97fb011c5fe4c1b8b461026220843d08120f6a5ffc04717fd2f5e06c8bd697bb16941084bc397862f5a0c6c13f17b904ae09c812b03192f0e06e8bc283bf079c0ef81e5180e3ae260bcd190b5a345a601c4691b692fb66018bec9803301c600419f833e06fc607c5090bc506460798190980f0be40ee4c0387d60fcc78e4c0183c207a47584bff809601247044bfd8092011469b4bfb80a207b403f4bf98b1e531a466d357241e3352457c8af11992e9e0f48ba696d7) (ReplayFast.packedGroup 6 0x43bc0f4801c9243248478b46f7923e1bdc5be4b6b96d648d269fc0cb247109ce9f3827295f7020c57d450d9c7e3a7c7308f7b1e9a0bfc2864d1783b6079476b40b5855a4e5a043c08701a2345c05a8449266534ee1fd822f03e1027610c809c82a32fac0a848af915e34ea470c8e11c9134f667384f31a4934b61058ff6915f22bc6964d3b915e3a7a378c6f11cc12eee7228ebd1776343a042c085010e32b2378cf2d1ece3d3469386f11bc12cf604388e88de310348f186f08813102459e939e8813167c2044c6786ae319a69bcf111afa09847764d3184be07649164d2f8c5a189c2f14d2d9d4213b474e4d17819602d495d920e8a1b38fc2868d2698830bfc4174ae98b3e0a8c158914d25b10d5e620835706ca277a521cae91486345a690c20d2921346e1c1829922660e848ed824a967b0fec21e4a6591362872521cae906ce0da45214a539a3629941b4836114a52996532835d1679347e2f691c89a3b23cc1d04d1b92ae4dfc48c4d1987060a1268bc92b06ca2462574ca6512ae0d8c5744d1193aa286c1ad89aa96bb08ec0e04b4d827a05246f840d981b239d46a58e7d1bee315c7374969828a04e4711493f969a0bca48dc93f12d20d7c48d4ad380f60cc220ec41d14aa0d8c5694b3791ee530c4884ad79a2228d2565c359166d2ac65588c5515960df453b491d923a2b5c1b08b0095973154565492fa33a24bc4b4835b127d2246448865a8897112c5ae4d11938e0dec4ed48a99152229465189e090fb21f451a40d99a2203640668d689a2339d40678d4a952b2a544c64ba782922e9a685c2130706425254cc5f50bbe3f1a1e1c57f078528f61b48a3c95272a4c4ef4a818bce477a492c92515022a62672cce5146d2dde2258b769a1314cc3194d079136284426c8a029a0303f404c4cff8bda4ada67ec907121a147c4844407877e101a67cca032102261a67bc583209533ce2ad85610b813396a5e89de99b72c7ca254c81a3da02bc0488440926f24dc5184c6389ba45f44644b839bc634a40bd8ea0926f24fc5c189368f8b271c4cd89db136228cc1bc87c49677398c69481751bc52c4e5bb8b3b01f22c4a5b3c0f913812d765ae844916cd2e965d28dc104c234ba5f6cb6b296d2f6e2af8559153616ea5eac59d27a5144e71c8e430a2638422a1c57f0a852e1e20085be8a87080c2a14b6b8802170a5a8c04d00a610f225ac4b5066e080c4b7487d93b60df44cd46f3870a508a295cfbf10d91256a0b8548878715dc4be41e3804e518a030c57b00c105464f6844913f902de0a880b72a3216a41cc839d0a42512c2958003007616a423b8c2d18c23064a258c8d03c605140458b6b08a613c41e18c81192d124e6318df888db21f46e64271a1c609c2163c04d058d0f561ea803088972fb4225844d16a10bae66d8c9082570bfc6e640b782a20e641ce838f025612fc261886305d62f9426084c3097e10842d4846908ca2e1c05b42eb809a235c33f914d1f8504ae0a8838f073204ac46b90851f620a7c175412b82a2218c1c7839d073211dc3798495092604ac2368c3119391bce5f292af18623a7425784691bbe32445ea82c90de50bae25f84c305d504ae6188f491d3a3ddc71e8bdb05fe04aa66dc4f11bc605ec6944cb38ae24e0c4934cab8b1616245174ca3914e0dfc4c6415182a2339455d4c3b859e3aca5f6c45308952ece814825f04c635825a5cf0b1c36371c00e8f16964b375468a81751cb906c60d88dc682a333940a8487d82f63432346cca31b8d068e0d1887c816f116423b8ea3016e32ac24c8bb282a31a3424d846702a11a36234846709821a3492a8b230a5a2c940468cdb1d2a125c21e8cb28d1b13045e1846908ca130c25f847716fa2e3c023891f026e1a3453580c901c20e6c1c887810d561abc35486a10d322ef41648b4b0ce22fb42288d950fc6098c7bb46f782ea22d2346c91f18761a3235ec6bd146d0f463c086f70d5d0f0e025867d00be1c6c39483c2816f34ac7cf8f931b3602940419253016d0f0e1d783c307a133be6ed817b1a3d2c96588891f164a03645f74b25978611dc592482781e64b92408c82724462042676c9bd09ba2732640c491190133ae618819699cb13042d4853499c7179c135400781ae001a453c379114d0a962d082a490bf15d442f48d98ae22362368c1e10da12ef609b9250811b04140464ac995922ef254bc153149d1f760fb8a968f1b07d43c6472d8fba1cb200bc04d002d1a0e02486828d9b00dc366442f8b2610ba007c0dd001d2d862f791e896ab1624a7c46f39222240448284dd0de5112e5b0844b16a9338666f821f1c9533761a083a88de7240448789050de623e2490c9211eed336e2f192310119322606780b90d360a4a603cf171c360bfc7854bbd8aca157c22043f987f20f625a5cc0703bd2c963c086a90d6e2ef2004ce771a9a033c0044ac79f26322478f40b5810e02d241cc839158e2d2c1bc8b24958f20e45634cd5a046203a669c5070aca157ca4d42858aae15741424ccd8ae25092661c347071507060f981c0962b2634453898a8e931d241ba8217162932fe01b8dc28b6b498c2da4ca786ba26120e0c88703811f0e65387c2997b0d7c1344cb5864e0eaa5c3c4011fd91d465c394f71f390afe06880dd1add065e65a8750812f065c15f9117197a3ee42ee828b012d)) (q (ReplayFast.packedGroup 6 0x36566188a1695df2bbc54b92d71bb649546c283ab049208dc1d4838b04ae370c3f691091b8a512a3f6c4eb186211dc72f8e9d1c7a36544138fc90fd9376e6c28a97075609246ecc3a90dbe0e2a577c0fd109d007657788810039374605b80969b9f03a44b24dcb9a563a8c0b88e649b3b08fc1ba403393aa25ec4f38033138135f65a68da51a7a23846a68c8b1a7e37e269ad1910ff92e4e18592d1138e1f9c2e9417f82fe35f2563cb9313dd174e4cd8a290ba6276a3e1c1971a622b1c5be84590f8534c65188d351335341637b8dc116412d7e4ba898712e603e44c14b4ba7c22c444c089b113b628845188b5f138d1dc65fe8b4b032e1dc43e282bf1a622482625c0e528d92eee7248d4d26a6367200dc3f109e6201400d4b9f84924fb2492cd2d03d522066888881124a11346254aefa33a2bbc4e3487d973e341220ec87d083a2eea428c851225109f613e838a9b9302dc6e1461988b228c430c888a9b8b11646e1ca31138e28d407c89da9b7f44d40128dbe911728d44cd89b11116276a6e0c93113612b76012913515b936fea4980ac807b1b240e584f907f600f241ec4ad107a12a2311c5fb240e188a6ddc28520c136d699083bd09f12c4e4578b129a7734ec7d143d19d2636dc6a68df922be0f4474b4db3a896259c58f4db19eca3c4c2d68f6a95a707f4569853e978b31fc5e24daf83c207a47644cdf86063b8a0bfc17f291a39220bfc17302fe337a6d6ce7f1caa05c4686446d9b5a2d4423693751e7511b62368e7e9b5b39fc0be8dcc96a3399c73f4aef96a22bbc71483011dc936ae1ac90fa990f512ca8e8af696cb321c0bb8e48824f049c5b28ce7030236da6d4cf651a4a05e472f4da794323444a1a4da59a7a05c44704da19cfe37e47248e8b14923a747488ce71ce203cc01d80d703b604a26cfc1731b5d36766fc87811b6d365e22688809a7716b47d54acb9c9e37140ba8cfa8b9b17340cb4129827604a23e1c4150f8517467968acb0ba134d65d990fe898f128c2634cc589e6486c73048e783a2074c03c88e68f3335343cc8e7099372ecc78b8ed704ce35ba61dc4f71ded064651e8480803b00740c84b3d8aba4342474c59f273a1702050cb3d0142087c4748d34967b326c59e8cc48ba3386c6b78c071dae099c2e84b4b969630ec6e34cd79b4205bc6f54cc19bda05c46684cb787ce0fb47c24c7382e2349a5fbc0e727d92e7e5cf81790302369a5cfccb702ee335a5bbcc7302ee05e46604b5195de0bfc17e8e0495630bfc30e93589073105422d4639907218e45584add84124d0231cc3110c712b2e0a4813d1c2506260aa94d281b32d340c480d8948f0f64253488191022b2c56e46bb846e09242b543d596a20f5421e44c78416291c127412985fe04a224bc4970bc50fd626383f51f420fbc7c344bb831e1aec3408049008e380c7078e0d0c3a12ea365c4e91a7500060248047000237ec6638e0b0d96381a571cae316ed29265248e9907da3a32524c3f107d63a3a263c3f1098d291e7f38282947b291c5248a3c969b051c5a645cd8b9a231a0c8c1911eae3ccc30e8f58898f0fac1f98f8e87eb0fb41fa8f8a898b131c262807e96ef2fdc7404a8fa61630322e6cb4f089601b42fd83590b9a03e44658a8e85972e7c6dd82cb1b952b7e2798ade8897112c5bb4ae395c605cc0be8daa95c7391c0bb8db49567148c2948ab295b7460ca0448c7918e2b6a56ec88115c51a0e0678682918f231c56e4b0f88e22c3a590cdcd1caa05d468644818902396a587c1532259120663b8dd288f311e4240477d961e2c822a2d0270a8a1df244cc4db113251d26c8cfa91bc2349c26881751cc136360b88e6090ff12cc43f48d98a46499c81788d89b1717cc8b34d7f835a01aa62ac1a50fb524be28d88d88b1b058420184d4867b163419e492586ce24bc1ac892518aa2d246bf89d88743016c7f1919b049651241d04c898bd621fa56ac5fb0bce297251ec361147929e6730921b1d3d29d62cc879494c324941b3836114f129661308c88948329045304a479492291c56a4a4986c60d641b38a588f7f29d43df8367149130ee61d8f0a9b130bfc2e84d85815e4d2405845038a46140a6bfc5eb28d5343e01783da9993179c9334a4186ce0da45204b018afe3eba572ccc91a1d29d6580836314e9297e571836314bd2986572836314c11b56a4186d5206535f67418d1302e2396a523c35906ba291a30fc5e70c3d35de1b984131969053e0a792589aeb093c1ba4d73a8ca2b4633a91e6883f0d8420f4aa18f5e19cc550471fa4fe1c7a295c3590a5522061b3836115a1217e39293f48a07514c392885e85f7501c17d888088c3140c23087869ae3177c31b4d6d86fe06b47534d699ece38bc2418f68885f0f34217430d8a460c32589cb1314311a1e2f786869acf1694021441f883e40f26b2c5e72562479a6b1d2fd1819357e6e98e8302de396a3c1c027039d14ae1be852b0f0535667788e769aab18a41d44d239a4637740bd8e9a8a5b22d4296817116f9354e26584c90cfd024691480ad012213526a8cd151e2e03546a34c57819e315a131c26304ce3b4a6a7c55b0ac216ea6a5c5f705e635262ef863497772eec7864d479e2e38cc6c38f3f18ae3bda0c8ce571e6638a47ac81911dc934166828dc902ea394a6a0cf5b003b3dac6e98f3b1c5e) (ReplayFast.packedGroup 6 0x1b8e1b3836912e1196e8cc9077074518e61ce82488c334164a5b45cd856e2d8227bc9b11442260451989c71b820adc40543d19432285c50d8ccd1439090612b91288473238473041919dee13dc71940c7998a453c1e8401d803a13440c882391b0a031c6e7817e8473007406382ab12ca0a6411c82ad0486064423482a7051a135c0568025226a04741d2807b06ee14fc6d3871121f623744b3921514c22fdc2c78663123a196c3d9874f0c3216c211cc01d0322031c155896503ab13440bf419186ea13440638d9d073a0a64156819109ce1f146188d251032397a0c8c0c7055a00741ce8299048211a40c88db30e290646063801d1b3a0e7426882ad08de08e41cc92d7071e0a64234850d1b5a222c2398be5242a14d4455814907ea372c6d7861d174e404c51b899d0dda277200ec0c703224fac2e681d5018e03a43fc84d1032229ac1ce839f072e466482c823b053218e4273853d03a2007231cc0c7032208ec2e681d501d21fe41ce839f072e466482c853f1a821b8c48e45cd818e0644250c2ad27d5064626881d5018e0e740c884a1018e07541cf839d09a203a453587f9072e466482c82990b9a139c29e81d10902220438845cd818e07541ce8299073e134443e8397164a18e424044a1818e07541ce84d1055a06420eac1d5088f13440efcd5f16ca367c6db41d5818e0dd411f80d2818f031c0ea8c4b1b7e075406394930162031c0ef84e503aa139c90f81fb18b613442508bd515c6111c6888d5e888f43ec22387c48943031c0ef81d509ce487c0fd84a1292613441858355071a173489c8b110ba6271a2e6c59d1bae17745cf41df818e13440ef83a70716133c2e68d5f233a2b4c58845cd8416160ca9393c283bf031c25084d1071a077c0b78ad722722c420efc0c703be128603d807d0661111e6cb8d1082df3a2c6ea816f1cb90f6e5d9899483bf4d1c2e141d5818e0f6c0aa908903be075406383db1ff644d40158447074e0d541ba81890a5a2e4a223cffb071a05fa1edc0c709a234d20efc0c72322077a11bc91d0b9a29820efc1d509a2031c3fe81890a5a370a0eac0c72322031c06981258312170a069c4d10ff9031e06381df23ee031c0ef80e5032604d43fc80d309ce487c54b9059024a139491a9199043607ec1ed83a3048a14f41ee81d503a208dc48f803717d21dc21edc0d3018e0e440ef8a9720b204942729235233213443be41df87b6077c1ed80d3018e416409284e5246a13441c88661147a12044b28b0f27c22aec38843db899e034c27380c720b2049427292352332134422383db0a7a128432f8b0f1a09128682c83dd233214f41d18447246a08d48fa8d0512ca4b1c23780e1005607ec0e787c287b7111c1c886610a7e2c3c37b871083bf0dd41d14125818e034c0928bd523ed0496069812509420e8a092c0d309a2031c82c83910cc22f545ed8a3d161e1202063c3a901a6139c37380c7099e139433183870cc20eac09284691b0a0f6c35d896711ce14d41ef8b731429049606983ab0cc60ddc37380c7099e13440ef8b4b0161031e37384d101a6139c1d483870cc21ff4062846908e20492062c0c726920312092d2d7104e259c4738124904f44b403d80790a7e14b43e246e781a60eac250cbd506e90f6e2388c1c846f07745dc89c718520f6c60380dd10a242cc01b8ba483bf091464386ba81a7077c26884a1046e41648cc80d30dce0394535877d8a7e1c4448f88b502ee36c2373d059233212048ce853f0ded077e0698237094213441c8835520b246641ba86e70efa039412287f90326495409a80ad0052009c10d853f078e211c0ef83f5039e0a0c3b8477d846e466426880d309422c84373905909ae364429f87758dee28c430e8d2b1cca05d46f246e7a0b248d453580b709c6039437394ee8e2328c48ce94348dcf054450b46e399ca1b0e1b38361134919ee13f81b08ce3009c0dc45cd86fa2a4c1b389a4894308dc124d059233252da11bc4d101a61ff411b8375075508de2e684a101a60eac1d48245046e0924643910907151736250859f07564f4c1ba44a189a219c41d480d306ee1734475443389421b0a1f9c6a115c10f6e1f983f117810c5e3888a128527130c0af40d389a2034a092cceb142d034e57792d701a6466482c815312ca047406480e105261084271923508de049420584e302a6047401683db2735049623980ed25560e2c0cb827f1e16301c78d87eb1346272468b831702490dae0a9811d005a17149b1836a8527034c4b280e115de0a4c219867b0746131c1ba467b86ee0e446d485cd8896231c0368b4f0bf617ac1ac80f905724eb43be443382a60474015896501c2466496b81cd0b990a4e069815312ca018c82c91990a76171213fc38b17662c546a840d387560dd410d83a915de4b5c3388dad08d211bc6ac81e50716095c371827f0dce10dc0698bff05261bac33d8bd71b8614b428d944b086622ac9168775196e3632373cdad1ab2079427580d308ee0a4c37386eb0d5a42b433d8bd71982209c7308e5f07e2238425b467b94923a7460d8ce71bf204ec33d46e39ab22ed41498dc30dc61fb4349842101723534372cd4502e232b2338c3ab06ea160c6ec41258d0219c434b86a9119a049469c400184fe22ac069829522521b943458000908f2024423881c911728c451a85fb1115))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c05880af0052009404080c50e7e2d4447581e5025e3f0c0368b4f089603e42fd86e7138d04be475847300e6007416484d709d60a2c097842107a208e46628a791b6e2eec25886cc818b01cc48984d10b52170c2288fc3071604b412b85a1050e06349dc8363018a400c6de873f16a220ec47592e922520fac6c74451803a17dc145844388ea0d8e22185c28013158c2ae80f12832158c00e836d0012034c17391b906c611442d681a10cce184c23485cd097636b22e6c9c1090214322d6c01d01a60d8c17383a888a3158c2ae8d0086c7002400e80d305c217dc18dc6610bc50c5e51884b3141508664e38ab913b500262b485630aba007406982e7001208649c483a88433002400e85f701a60b8423485e305ce0db40788355043109f60f2829521620c6213dcca3114e278210cd1b909a217e426b83a90a1a36b410c81a104e712ec3738dc2843346e46d683a90bf2007426b82a3055e0ac419f861d1b9608647e181a10e29086627587cd02360c6a004c01d01a60b9c1b6838f04fa13448dc8d5908d20e2c13d8dad03721b9400441b9828a1802078c373003902166d28c72803b021407885e1003a08649b280f1043206e4638944b15ee0d9c35e41b98abe54d415692dd272d03c610c84d1010a00740788385037103c610c84d1003a021407883171b0a418c9278a9704e64b5c2348fcd041a0ddc1a885df058a11c489a83ab051a08bc1b1823921f605cc8958c8b13910d8e50c8a17143a49e450943179b0a2a5c10682ad06a20b1489a83aa857f466429d41dd9a2e2e82078c219010a03c48fb80b127d6525a0b3c363136903c600e808509a208640dc9063249e4954199831708e6077c82c9199189603949b083970ff229ac0c9853f039a02040cb813503ba0afc2d688b5123e1144078803720fe1acc0b345ad946237044cd90ff1af2098477143178432134400e820d06a2493c3ed82ad062e0eac8cc805c862f4ecc2e14219803a08641c2808506de062210cc08506aa00741b7818906ee0e0c04280b1292636148fb84d109ae2d441e9831683733f340474189a3ee02c49f594930751021604285e109a200742b3835106a60e445d78c1902e2301206ccd591b5a1b9406c8008810b0214268801d03723f340c491990432418c8c8865a843306248cc905909a200740dc82171f9a02141998355073a0e6c2e6810925ae054c4b2811d0192038407682c506a6084c10c81cd032e351c234846f0ba22ecc2d6853f1972263a2e6c085003a06241cd839d06aa13440dc82171f9a466426b8b25164206c46e085cd04260e241a983d3058a461c37382ff19a237b40ba8da28dcf27344b989cb0b161e522e6c1cd18b20bf4565418989a200740dc8fcd010a06248318789069a176c2ef82c5225a44d468e44bb89760bfc17e8cc71bce05c46f744bb89760c0467a8e6d02e23932238c4712259086651989c7130226c46e0857f0b990626042801d09a206e47e687fd03120e646d68dc104321b9c47988b7023a008438084591b951b9e3fe92d708d214346d6833304ae13de0a48da51bf208e474580f31b11062600e84d1010a06e43fe8fcd0752062429684f68373134400e86e723320e441ca8397249e074c0dc86bf12e625c44c183111a1a39540bc8f3a8dcf007404284d109ae05fc1c283d307060ddc1aa836f071a0e3c6d68d591b82049419f94a3062215c454089b68cb70e8c07482b283a706f41254085810a134400e838523ca18e400e808509a20e241c292b90bbe0d4c2ae91e50c26167406981d3073206242de41d3a5ae134400e821703a636b4234850d0432120425e82ff187512064e484b3137d08664e08a19062226aa042c08509a200743a482191b9e054c08e82c506d72cf41a8421986d600742688085249e1d24240834d069e196c2ed85df058a086415887f914d6064c2558065234e00c2240c01d09a20e5c240814d167a47e4096448189a200748318d21072e493c8cc81b9039a16a426b877d06ee00e48c8887d030e3f0c3b891f309022ff43df86e71a2e1afc0d886f1178a165c9008ca107e242ca3bed19917d90dae3a4905909d6102c3be896500c603841b5477d810a134400e874920b248d4690906309ae1df43b884811b222c9452087bf096653723bec749072e09223b8ca4309011d26268808502fd180609d81491bed12ee6f98ccb02e237a21e9c3d30c02181c51c43d3939217ec4e643b5942212cc50e4317867e04941888971135a26dc4da857b0bd24722092c98b139a272c53a8972818b012c0238cd71801027630e833e810b18e42688085073204943fe408586aa00741b7808509a2085c1d482af05464ea43fe8dad25ae11a428681cd169a2f4418b84eb018a133c23b809d0e2a12ac3b880530e920f4c1da8be51156368429d8da507ea12ea38ac4eb09ae17e424e833f0e2a35f46d2915e8e2b286c50e8d7313ed0cfe4ce8a39130629d451b4317810a0ea415182af09a2007410b87fd25ae0734234850d1b5a0c5c38a84370b72372c237861d143236948a78da0862f1ff4210846925ae14346be8316810b00742d484d107060cfc1c68391071e034c96b8dad1ab207943be80c511ce1b9472480850f311b9666086e518ae393c0b88cfa8efb13447e184710c2a178a3b8c4710bc51c4629d85bc8dcf297c1b38369147d) (ReplayFast.packedGroup 6 0x17040a2812f00060eec2ee85670bc214242ec81bf233229aca8585b301c218d41ca821106964f1c20e41b3828a0e742af85590b82051409785dd0bb246641cd950b0c690516107812f09820514097855f223a08bc07d4145825e13040a285dd0bb207c431a812f09a203c492a8ac90bba157c0d984ea83e304bc2af81f1223a03ec260822f99a6086644d8c9683e304bc23481f0842b548c178420f88d204ba0f8c145025e132c09784010bba157c2ac85d925ee49546018ac90b824f84914801b166906e60fb82f0825f17742ec8637037217742ec8637041204bc1938ffa825f463410492f50ace17842ac812f01b20b9c1c6839906a635d20eaca5318e104be10481550bba1764319896725ea000c01d855f0ace17842ac8b79064e4b5c89a8add022a00840928351025e344407392cb082630346358be7184230cc4a683e1260a075c1074125aa6e04920dcc1b900ee018c42090e4837317742ec946d0c6d06ce1c68666831b05240a38c0a82df0f8c2904163982604f45f14151848a1e320a2c4d1172904d61c68352825f157c2ac85c1024b4f8405640f19ac64bf45fa8177179903669858a8f173605e45fa40a18b824f82013c101109d001600280270b3a028407394de8143009c002859d29be027603b8075296d022e4ff80c51379009e26880050002007401382bd06e24d92013c02709420012013c001074e00141c5808b071602c403a92550b4202bc0138215039e0a1a045c4cf278502161ae836913bd00160ea8001800a022c54b8001000a007404582ed010a14d400183bb06e60e7404acb092a3e25f2045c001000a00748cc837307362ec2042c001000a157c2ac839d20b24664388403980d2019c29d40058002000c01d83bb0bba157c2f08355003a0b2426b8373007214d40428399071e546433382f501f63064a258c61185a2c2404586bd07de36bc0a2800514d2192c0d9879d0d8a11a47d6874b1926421c2974085800200e429a8abb1452512c08c8a20807300042ee80391bae00741b6855f0ab202142dd953d12ce02f463a408598ca000201cc0010ab2157c1c785c0800300040788391073a0e6c01c809523da41648cc94b7013a03844b28a6b0ff2466482c801d059214f4042409d89c64de2042c08501b1025601c84e5003a000401c85f7014200048cc9059013a00741c8839d06da0d5426b80950a7a08442d38dc507a2370c5f58fa6812b00048cc801d07220e6c1ce836d01e20d5426b8095152e074413f83d3180e049204ad199003a025402d8c17039902860a68432813b18e4000409589a247dc33d403980020e741c88039013a466427391f32872169404a409d80020e4401c839b073a00741b680f1059241648cc86f917ba13448fa80a1152e52dc0e8853d01b202742408d511a6212f46038303220102868cc8bdd20b2092429e91f70dee0864592409d94320f6c87f403980020e6c1ce8391003a03c416484d1014203848f690590df21fe40c9896514e200e406c8b21045e1dd201cc0e1032604d44b287f923da00742fb82c909ae16a42218029013a02fc01c825701b22c8459281b129de20ec06e83f104fa44a417f804b1c7104a641d932681d73454761821f1e2d0286268800107360e741c8801d01e20d542fb82c909ae41648cc86f901422a5c17092cf12ca178c2fc94b709d20f4406c831716fa2b1c1da84b30b16283c3ca897881b3398471f8f7b1e9a211479640a1800200741c8839d073613441b680f106aa17dc06c85df05be252c26b91f7014216a40d894ef07a60f445af84530b5627c43ca89f2814300741648b21164a06c45af883b19c2211405040d98df200742fb84d705ea027623a91f70fba170c6c880858eea2c82036d1b90ff900ce7bb84f31ef5006e0a88d948013179c46c400189a2007403682ed05c20b9c004836d01e20d54000838f10c600742fb91b908d2133c2f1811b08de006c272865f0ad6161414682a31fc6173425d88dd0065006e2fc84cf09ae006c6d6850d07a2021412b809d07ee09ca04ec8ab047234f46d284f717ca2b1c7458df9149239ac0b184b303c204a2042c4d707a214342fc88b7067e36942598da1225613a45fd401b89ae0a8c00d8dad0a1a02746e5401b8b6e52a2000c4d1003a01b417682e105ce0db407883550bee0ea418d91b9003a11a4267811b08de00040429255115636b46ac80d904722d7ca829507003631ca06cc4d707a102161d4801d0592135c23983d1122623740dc883b010a02c40578075004e370c27483f51786211c9938301039e440a042c0d90716370c12b82810a5a1fb4365843e80030ea42d480eb24aa170c28d812f047223740dc8d59107600040428a48825f36b46ac883b037200044f38a13080e286a000c38b04ae0002075c5a909ae170c0759531016103ae48983771b5a356445580eb03ca06e4097847301b207c41c583e1048104be50c89e7143625ec50e85811501034e25e82ff19bd00ce0198994818f339451d406d803a034c078806d0bee02c405784e500ee0a2c01483c708e901b6069886301e2034c00e836d06aa01b41c682d923da244c268801d0bee02c40578029004a1ddc5af816f0e7e02f40638451025e0a446e140c791d63fd474a80c680db01b41d440c593a203e4501406d81e2034c004801d06da0d548f6891309a2)) (q (ReplayFast.packedGroup 6 0x2732092d255015e1e0c141411593ba0dec4e440fb8bde09aa061c40b20b60b0c06140f18006472a06cc5db1ae1029e12193ea807b00f46dc40a1a8f21f2204ac30b178902061b78d1a80ab0dbc6904049828e25a2022c045014d00ee306848e807306744514017850a1f5a003c57f1651000e00180650f72000c06c80810072014c028804f0bba40d45988a83118222e445d88bd0a3e32546044003802e000c6e7803b000e028201dc03b002e001c040855f0aca54e41fd843b0bba12942af8665043203ea01dc4690005005e0eb80030076001c234812f002d00ee00185e10bb2001c2ee89612011000e0f8803b01e2000c1cf845f073a06aa01dc0f100061424902839d03e2157c2ac85bb0129000e001800703ae005e2ac855f0b7e020455d820f1462325c64c8c7127e20d847e7400381e2001c08a81d70102000c01d85dd0abe17842ac85d90cca083c2de816301f6325c5f88bdf19322ebc63083ef00aa2c7c06a81750282137426d8c05111a310c024868120fe1a5c35793570f022f1c00b8bf2822b0e6c0728a6b022903c600380f1024a02862af85590b760282092c0812a7a0822078c0070abe15642e080a18102336c64b8c8d09e2306204acc990102000c1dd85e116120bdc0a28af0800f025409292170102007406c839f0142001c0788dcf262d049604a80d9073e02842f08dcf05e503c690b800307762c2449640d9800e06cc05084d103a90286040800102de001e04a80812a72416404a8081000e54f429a85670bc2259c2688351055a4fac06c8124800f0254040839d2a7a00044b38399031a25441aa851b051a135c00184d112ae15dc87b87a521821b4c9e680a1123206a4078822b000e3232078c9510aee020450c854d0402080c99d8923127a0e2407d40a18102546429a823f055204d204ac1d701e2028423485590abe16f40408abb1462324c97a8a97012902860dd80f108d2075c10783ab25ea159c2ac824d0abe16f455d896716da2dd45318369014106ee6328081000206fa078c20901e2157c2ac81bb170e16fc04082be8377085410480f102b6020429a82410376293c62441bf8a6a083a0ddc5e10a1206ec0df40f1845e085407842418102159c2f0855905ee093400e895d189a31b46159203043a2452078c20f09a203c2117c215041202042009347075508560f880810002083e040855f0ab216f497641f1810208242008a9a83af02042af85590b8214d20ddc1bb05e5075660c8c7102e630120d9c08102df157c2ac8b18826b000c6468baf03ae001a097c5670bc2156408a92f505ce4d0c1278134822b02042af85590b8214d45614081810206cc08a8469025e17840b78fc703a90206040811500a204bc2af8567073a43841c88b3f0f8d07564328af8836717642ee863702df04540328021010204bc1cd832718fa1f2c08e8144822b045404085dd0bb205bc0d9810f0c6906ce08a808102de056c2ee855f0ab2176431a85c1194905be040839f0c62157c2ac85bb025e000c1dd8abb12b60c9c63e8b08822b17642ee86370bba17643198081108201dca3640a1800630842858c6c8103028408a85090366178404082f1240a159c2909491184d020604080650042047408a921703660204050812f15f1020604084cb022a17742ec81b30c6a0204200816e8357094c0d541b3810218c428492d1022a05742ee85d903660b1c2838ac907b204bc2af85590b762dcc461895e8367132404041ab800631c464c8baf117e30b20a2cc7117be0b446164115810213042838081293205142ee85d9022a18d20a2c0a110920202050c08108d205142ee85d90c6a02040a28401036602840d59375010217742ec84d109960b1c0ea41ab810205140d581b38abe156422f81f70b82542a050c12f028a02040d98507098252640508003183232346168bdf180a31840f0866f265907560018c19191a325c5e38baf07d6105439b41b3828a06ae09786170bba17842ec8bf117be3184a8e8a9c82c7085404ac5670ab2093c00183bb012905162838081098252643188215025e000c1dd8b7916e62c244ac4115810218c42af85590b7604bc55d895f16f22dca040c081231902860d988731709020610480a10ece14249688bb701fa4d0c97a812f022a2f944b3825300060eec09785090a0e25144a887d1123230945d18031035208940408b9b1752051c0f8411592c2134460a87d0814304bc0508967022a159c2f0835104124bd4129812580060eec4a28a53174504564b38003077602840a2820925ea04bc1738717125625144a887cf022a058c61281ab041d028610489670bba176431980a10a364bd40aa812f0ace17844ab89510fa2254c2f68d0912aa162409283511096159c2ac824d03a904962ec85dd0c66157c2ac82e715ba049210ac5dd0bb207d41728c0e837714240fa81ba841f000c01d867d216e1a2c6088bf504aa2e6a0ebcc2d03ae310a0f8c145025e185c001803b0cfa1d1c3458c8326ba2ea2050c55f0ab2039c05041639716058a0c6c18d16fe304a0d9c04b008a2efa0a2c00307d60fb46414135826a0dd2097c145041e373c2ac855f0b8207c419381b3025e17742f085d9042a18d20f8c20f028a2a5c0f8420f825e05140ad91d10bc204bc0a281b31646142462481f105e60bdc19481ba83e306cc624855f0ab2) (ReplayFast.packedGroup 6 0x9ac0ea8393071e0e1c1c28397051a0ddc0248fe50082028411981311b7208c2119c28d275e08c66338430826323cc09888b711e608c430785f30c6e319c04b85590ba502860248387085e3ec41358393072e0a3415680a104660f8442982fa846717cc21140a1855a0104024826b0a2e0e4c1cb828d1b7241b42c380a10a82130c60f40a1942e26ac6118a18808301242178387070a17dc05080410c2609cc16182c104660aac15383d9025a20f21ecc5f70986046c56d4233916e08241ec404181420124217826b03aa145c1c98387072e0ddc7d8828d04660aac020842387c20bee23588af142e265450a82fb14350f8604b8c470ea227f2020c5f70c1e41948a58041237908ce14688f3116e08c48de8097133628a44c08cbd146508c6266846b115e285c4ca897b0db22852050c04904d607541c38385051a0ddc15693af086215ac0dd8ca6809301249d583870726012433085170a5e10bc1c28397000a103a024c6610cc610bc0ea826b0a2e0e4c1c78387072e0ddc050859b0092266c10382bb051a08c48a58a33082626041af8269145108c65188a330bce28842bb94c9121501260988fb10576025ca4f842307c222dc10d852d0592059441f8c8b046208cc00d80491d8a2f8440f8efa8a5b00742c9890e896b35841808d428847025c2098fb108461604a478984884712d487d8f651b0231bc3858a1b132a25ec4fb84230a59166e33194208b030d841af88f48143198ca10838f070e19841c99065085e075413583970b02025c050801d0b26286c51b89b5062223722c9c57117b223da2c0ca331462179c4fe84d7142e0c5c88789ec8ad723d41af890e88630aec25a90910f5210c41348a2b145a4cc44bf4431933a267c998896e885f10bc27384308acf1584267911c8a83198c457446b9462286404b88ae8863168c96c442f870e10c4a3d8fb084d7272c0ea8393071e0e1c1cb8541085e183c9d789c704d636e404b442f938215041c9838f072e11ac2d1947b081610bc220446b8a820e5c457846b0a820e4c1c78567012e271c83985df08d20bca2b3c9cb051a4eaca1089c70b0e27246288ce288d70e1c2a089cb03aa0e5c1bb88af08d64eac4e389c90acb26f42afc009138911ae04b89c70b3a2e64257846b080214ea235c5bb0ada11ac9df89a28a83272c0ea8393071e0e1c1cb866109ca139c2a089c7012e09ac4e089c9137e26f41e089c284d70a348de86370c76179428d89c121f60d6c135858f14ed15063308517072614bc1cb800511f507561c289b907260e140ea854113b636e43078097293d150628b81d50726183c29741d5870a27642a082ad07260e3c1c38385072e27744c681d5038a165429486dd204e4f144eb45418a820e1c1c2855e85f715c417d455f851a27744c689db0ae20bec4ec416583da059217dc85f28a5029e05382fa8a830e144ef4517870a1fcc1c9838f070e0e5c2a087ef0a2e157c1b087c08abf239442c8207038a165429486dd204e206c9e2880c8a2f208c1b088f706c2183c10387d50c1607142ca85290dba409c28b851b220915061c3828d0fde15043f245599c5e0c04777454184d2204a297d06522960f8a172c89505c914b631f8b00845315fc22f86d7045114a61d283ab06ee439a290c04f21a511ee246847b1c7d11f67cd847d1c71143604b91bc8a13166c284450b8c220902284c6430f55141e2b9940289ef162418644e98bce17eca1340eb807247b407544b186fe181ca1644978a822c142e4448fa10e28a2238c61104a50c762f98852842b04ec9b5831c836708540d9446b95222a2c5448a8d102a2a1a0b2c05b02c9117e2bf86468233117c08c8abd0a522afa22fcab715662ad2228c48709063d12225c5e725650a1e59e82868887167c220443fa93210f2219c1ef224510be1d284310755107654a88a513c1103e487890911fa240c48088ff11f623dc31f85010b26081c2be840519b2113a203c90f121223ec485890d16de23da1fbc38519510fae154838a87b718242174209a7fa0822080c101216a450c89243d18c2217dc31b82d904810ed61c9839906950e2666e83aa807b072c6dc81fd00790d8e280820726f9000e0018dba867f000c238400580060012194c003283d0c6e001849685f7000c5fb42f780061aea0a7c003029d0b8e00182e28467000c11942f5800641c2173c00319ed0266001809885cb000c92c4235800608d20abc00302ad0b86001877685bf000c8bf4231800608c216dc00328650b1e001943e8587000c36d42bf80064422154c00327850a4600190008503000c8bc427f800648c213ec00305b509ce00191dc84e3000c92d4255800611aa129c00310e9093e0018ff4849b000c74a4243800615aa120c0030bc508fe8dc8db4814302840ce422f937a0adc4d3422b933641344e342198aba158c2dd421586c20da452b420f86fe26fa0b3c6e302ce2612104c40f09a907c63ee82f483af0db43ef41bb86d206ea0eac207040225d20dfc675222906ee1b0897483672d241ae8a7283572f2c3268599133106a61b48986833b046c0af418d8bce499c3d1874d0c7e162429182fb0f3d05d62fe816282ab000c0aa900d1a5d05be00191792259038e7d8800301c609c20b1c58928a10516a6a946113b1049605893eb00ea049209ac40b281d04be4db8a390622))) (q (q (ReplayFast.packedGroup 6 0x14140448014807700a450d858b120a25ec1b483330ae218fc40385e7267613a432383770f4a1e8c3d3872b0e9e1d3435a8049132a46b44d589e7014640cc4fb85a719022eb441a8161105a061409f8457031e1adc389873d0702138415b8479191100a60078a1d142e2414014803b13aa01cc4ca8fe10002445a01dc59d25324b041b6801c8053285c0078a1d1382241401d897b00521674076899500e627541c2929925821dcc8f2938b235200145ad937715ca028c4f340ed9fc20a8c5c09117003a00141918618819b43dc50940739382241401d897b0052152484887a91426286c2f688028077285c0078b571439003e50b800f00e60334502803b052227dc4e08a15291608844ca403b93aa241450d8361019a522c4ca837d040e28542c88a05138215240e2870b212240743db803b0355033632788070c220334140883f05520e2c1568327296903364d580cd0fb611c48ed8db8819b286c48289d5291626545b890910f52533c4f34073801e285c50c807316ce2752039ca131382286c50c8073132a41343d9901d278a2852039c90500e60d9c0664073943217a487b87a30dde46b44d58311056e3154169400f920a25ec03989d5001e286450d83690bce117c3d186ef142601244ca89c1028603368d689aa809325ec48283690bce012422f408786da0af413b40498f3a3eb482689c0801f284c482897b005201cc4ea80490f4a1e8c860872b0da61bbc00789ab06da0af419391ad05e226540d282011f76279a007ca1b0afe24140148805100206b48ec89c113ce0adc0518fbb0cae089c2a98201061e003c20d407392f624141ae8a1300921e747ed94691381012687b8a1a808b270405e9371143900a61b48a1a804f05348dc812d05820bca008c0111cee0f6470d80f51e5a04f402380491b8e054c54b89651a0603240708f2b006a35bc1f880271e260e6c1c88f0b1e2e301c01493fb023a394401680ed1a7e2ac42108b8d27723cc2014c2c905da04a2013c0111cee01246e3896501c235bc79580c9152e340c1ec8e1b01ea3cb409e8355005205e4728846f1e3e09ac0138f2f09da120c214845a804f004473b80491b8e2a5c6818355005205e40134029802239dc0248dc7152e340c4b280e11ade020c07a8f2d1e560fc401a83d91c3604f44828029008a01cc1748f0b03ba07a40cd8f3101fe1a5434582c280e7004473b896501c235bc7958a971a060f6470d93fb010e3942024c0111cee03d479683d91c3601cc78980cd1a060604482802901ee0b34785946d1fd203240708d6f0106012476b819b25a103de08488f909f62a64259890c819b004473b8c4b1e1601cc78982cd01ca042406682ef11f248a40bb8e50819b004473b8c4b1e160f6470d80731e2603dc18080cc81ef03bc41783f30d5501ce0088e7707b2386c0778037233203d4796839b07223c2c78b8c07156231043f78f310d621aac35787030d421b4475980f700e608c46818f2b002239dc1cd83d90722301c7858e1b01de3c5c62086b10e061b4475986af0d321aac35080f51e5a2ac47988037027a011c1f880d720fe07740cd80ff1ade48ac72893792586169c2058235200503fe3f1825722b903de34c80111cee41648cc83d91c3603d4796813d008e064c99a8f2b0192038468183f11ade41fc3f181dd04ae066c8ae40f5802239dc1ec8e1b02b603d478581931e5603840728d6f1a0611a46e380ef01ee06040d88f1307223c5c62086af0d324d5c214824481ef004473b80f507b2386c07b8391180e4c0207bc0111cee0f6470d815b0326039407a8f0b1e2600a41668843019903d60088e7708d2371c0ad83d91c36064c6258fe9073603240708d031e2635bc0c0808300520124066cfe71dad004600880cd1ca23cac48284f1048900460668e5100223cb409c84691b8e1a340be84d124aa3c4c7978f2b1ade10a427889f711d210f450b80b71ba24cdc1398a1d1c360d0409a8f17132a4b4c1bf86ad262503365f780111e5a11a43488dc68053092c63c402789a23942008c011120a13cc79540118022061c01384d11ab1009e008813924aa35bc06684d11ca2317c0b991b91e26386c0008f2b09e62b7c4008477090e3c942578f2b07e2185c92a8473005200b401580ff004e3cc431d815117a63aca013c3fb004d00a626793450c760364014803f05ee02ba01fc435246d00a61fd8029004f4d341294011830e3cbc00884770906386c967803f0e7e1a34a6d8389004d00fe79784ef1209004679784ef095e28140088f25094e0f9c0a38bef0e89004679784ef0792241479784ef140a12bc09c8c53189e051c70d803f0d92286423784a91e3e17e430983ed143a285425b925f0e86004407a80f70e360f143bf85e90d1100fe6e3803f1e55051e1198d6f1e5613bc0a383f1096e42b496943e187f6343c8ae431f863e31021eccf2b029a064c8dc937b029a01dc07080e507b235bc68181b1244e2414480841508a63c7c485859f19610f666b7842108522e34797936f093e50c217dc24b118a34b2161d35d08de3c7a139d3fd087e4d52135c4152892340a122c4d11e5d08ce8dc92550d1904e609c813f1c3646e46e34231977a2b841648f131fde091433841d581de48cc1679384826311447a540a19a52339c2778d2680b327240e2899c80930c0c02c92cc8083) (ReplayFast.packedGroup 6 0x23f41bd92bf047d09ae48782350f3a3eb4059891106de23ec826804911ed091682688fa847f522c485423591fe1cec4834233912611c207fc2bb066d02ce05984e7016623fc1198901019e00a428d94fb1211033e48080b309ae243c07f88ff046a240c067890d0be618cc01484af221e17b448340cf89ae243c2f380ce846b1394059423389ca240a07fc9010c1e184c48689031212241c07f8814819f4b8401440b3921202cc06789030466183c2f98fd9013a41ac4804233921e23fc2be890d1212033c4818609005212cc67e844a81ff12cc01440b38166240c067d28b223204a420340b38466242c2ce93af20aa24341bb911701fe4b0447b88fd040e242447d81c5121e179c23b863f081e108420580b30912033a119c0290b52136448091171fb2101a07fc8fb056e0aec47c91c311f9007e00f80fe8463007c2624229803e35da110c01f1aa5071e00f8d088363007c61f410f803e043a0d5c01f168d069e00f85328333007c41a4175803e17120b1c01f1055054600f87688293007c99a4139803e1ba2040c01f0cfd01fe00f834880d3007c2094067803e0f8a018c01f0061019600f807e80c7007c382405380a63de42798f7280a713bc7b84051a1e6000482a404f9c7e37e42798e3c804300844e5404d8bce15c432287a30e9a1e943a7901d0a021624291879f294a17f49fa9407004602042d7814908064e9c3af86c704b206640e34023a2b6058a010c57109ce44447ec947b137e414c4e489c50bce529432294e10f4a40740ba401f809a014c00f843d0ff6054400fc02900a601344118021102606ac00f87ff0272205c02981a680431f0400f80290ffe04e440b806500c6019c034882910aa13441b0836706d206c43f9401f8f6a04e43e080530042007c011804d009e00041ea8521016e1d44459404f8f76013c3e08021003e208c014816d0fe60d840ef846921f5013e11085f702720194031805300a2013c0338069057a14f416d88171046206c40987ef105215c42f385130f3e0c0c82442218f82014c010801f0046013400e83d50ea21fea0a8c053009a1d4209cc13900ca018c033806910521fbc41187c1009a05443f0836923fe1e747d68b05209a1fcc68587e482a3208c0a887e5209a1ebc3399175101906c63f083710fd104e609c81b10f8201940318193000904e641187c121e60ddc09c885b0fca1fbc3f982070576299c40641b1a5821f04029804d21d241541bb93af10461fec40d87f30272179c3f2841f0fed06ae22287fa831f162c2da418d9c223be42438efc8317136ca3a848e82f315bca5741779fae19520b9c47b08f90546105829d0b4243820a3c523003104fe82688f682731674026806705460e1c108412d87060e5c96188c512861102094c4e5047e1b2208ec60b0e4103fe0828c9f02d903dea518a3281eb3b3421d40ed928e1922059c5950c1607149a791b507921b7405940cf8c1616541bc8207057641143b2876d1f7a19cc33c86fb0ede2cbc1369025060a033c0f282970d36483a05cc595017103361b0894724d502e630581c524b9027662392370c650226074809c810f169c435408183ca07a42d8403380663a2a039c4c107a1011619480988077130404b40299382005426b8029120a00ec50c801d008a287407c944d13aa1ecc8d6901d132a514c50a4045920a005401d801d14322704014804513aa46048d6897b132a140c50a40458076011450d89051382286401485710bce0d8432387a328c22852022c045132a0e1c00a89050076000401485a914360d84273801b1ea901164e082bb120a00ec50c802906f2286c2b885e706c251f201dc9c1002a00a450d8571008a3f8401d899513aa1bb44d591bd09ca025a022ca1b1382005426b8029120a28742c586070caa1ebc339804513aa0d840664045938228743038905143600a42c5801509ae19543d786730fea26ac3d9901d235a265450a93bd142500ee0148571120a215c4d5803b0eca19cc8ac403b942a4a642d189f71fc2265400a844f09ca281200ac029120a286c00a89d506c200ec4ca89c10a9242443d489268077241450d801513aa0d84014803b12f6011450e858b28ce2702022ca1b00523f848c28a191382184c50a818d140900ee50d807306e6284c2f68045070e00ea022ca1b142617b4482801513aa0d84022802880e726ac50d85ef120a00544ea8361005227040228fe10fce28640e1878f142900ee14c820b120a286c00a89d506c200a4022809b188a49541254015802a0dbc01d899500930e0c8d6829901364b2492a80812332074a01dca1b007628744e0904d0f5e19cc8ba8a12807700544e0836f143600a41c2905f238e265450c8b6f1429005650d8029120a25ec1b48015143a0e148e38a19142a1624186879f051a0a3c0e18d671329005650d897b0076286400a899500e601244d5407380520a3c1008a1b120a0da404381a5031608a436785c713823eb41bf902c809300a49e08a12802b24140148a1b235a26ac3fa87a50e5625ec4f3903313ee169c6408029120a286c8d689ab0fea1e94395903301461e9c35a874f0f4617bc1c182570b160da42b8863f100a2004403883502c2270441681850c0e0adc0c3813f08ae042408592b7031e1adc35c86930e7a02e4270847708c2414c00a87d30916124a00ac5510a9e)) (q (ReplayFast.packedGroup 6 0x406c51e83610e160ab45fc8afc817f00941ce839f072e009a05ec025073a0e7c1cb80bf017a0914013c165004e0342087c39d073e352c0878a98817f00941cf83971e7d00961ce80e9073e0e5c10a82251fc60054121937b230e009408180bf069a3b8c72a8d79066a099c4c64243873e08541128fe3048508f68cb860f047a214a121ccdf1c4d08961ce801505320a7c1ce839f110e0a6410a812b073e08941688ebb03aa4ea4771802b0606461c713423d821e18d2112c299073a0e7c1cb82430c9e08f44b892c920c64ea49bb8ebb044a3432121c39d053226dc8c98c66842b04ac1ce839f072e0bfc10a8299017a0b34121824f03ae4b2483193a926ee25c4700822519a1093e1cf839d042a093c88b8fe11fbe177c1798255803a027a127c39f073a04ac05e82cd047a085414f8299110d090e9bd91f5004e418c889823d934a0dec4db42158256085416680bc842b0bf417f839d073e0e5c10a81d7259222b45cb89b723ca4dec7084215873a0e7c1cb823d06f208544c4423d873a0e7c1cb89a5042b059401384bc825704ac0f4c0e90ff1075602d829903d504ae1cb8dd51b460e7c09540d181a238ca0e6cf3f1ef618747bf419b8bb611d2089c113136504f61a682c5230d044e16588888223319c00a410d9a2a06046ea40db96ba0bba06bc41d1526328c1b089b881a30c0477b4085810a261205ec39d002902964be835d06d22d02038c07106c20d74537407194aa0da45a2405f8d86027a025c51b0909011e2fd837d15a250a201fc61119d100de17f8214802b0054169925501ae00560418f6700523d942768f6907e20054717804b1ba603bc09b804700e211dc24384b31ec600dc08881130592007402f8f3b0c7600fc0528cbe80bf00a404190fb002a38bc0258dd301de04dc01b81111ece3d94276805f1ed100fe041804b0616076c0f290ef0c763bbc789900305320f8201bc0831ece00547178071090e3d8c23b80291eca13b47b483f10096374c09b8037008e1a9483f80bd1e7607540ed81e503d23afc7778f131ed6066c8ae803f047a0edc1378242817b005471780470096374c01b813701063d9c7b283f10d4a41fc03884871ec611dc01490fb073e00440f381d904a901c60418f67002a38bc0258dd301de02f4038869e817b0054717804b1ba604dc07780831ece00a47b283f109da3da408881130592007430b84b90e8201c6354807080bf312c268805e814b0c041274083814a3da47b280831d0613c4014408385d202947b48f65002a38bc0258dd301de04dc6c080d1085200a42788e8302b6293c5358d13233203a404193570d2e1a5423286a30d163d740899339082a0b2492286be814b027c052804b1ba6134472d8b2318ed02967b2804b1ba63a0c06d869109a2396a025cf65014a02f472d813d0192012c074801101c236040728d13006a11a47b383f1059e108403b84271ec60f5c0178075021a32bc9248257039a3bba086c04b027a039468980a5017a396c06480e9002203846c0803508d23d9c1f882cf0842109c7b191631eba105403b83d7075a1a5c38c810c859f005471780f3241e1a5c35693a1265e079c0ec8f6304ab3dac127d0051ddd04f64b2804a820f039404840bd88d2005405e84d11ad102f6025846f1eba2a5c689841513ca02960258153014a11bc2348f652892344c00a8e2f1ece04f47ae8477032603846c080bd09a23da205ec0cb09da10a441c40a588de3d742348f6707da00547178e5b014a3da408384691ece02947b484ed1ec9029672d80a51ec6127400a8e2f01e611bc7ae84691ece0fb423b804b02a60cfc2fb82e300e2093c75f86af05ba3cec91980c912c9029672d846f1eba0ebc00a8e2f01e611a47b383ed08ee01c492f86ab0d5e1c6c38e810d014a11247b2404b809611a47b3404b895e43ec0144015802a3a0c1678f69005213c47b240159eca0b3c7b4804b1ece13b400a405f98ee396a025c2cf1ed2467c24c8f631eca10941f2937b0096126c23b90192372040c6e98037017a0e5c00880dd04aa3d740528729072a3cec170814100bd02f67b48f631eca10947ad92af069a02f417682e908790bb66768a0306f62742174c0e114d50b8679d81db03c23bbc7f38ebe81af344c06b8f6485a736040688f64859f027c26882cf2372374c72d8c7701ca1fe2167c09f2372111a11ec23d29a10b0e1808866858309d499f429d8be60b846dc429b82d6007a0bbc16b0061015e26e81770b8e443a006c4a505c212aa005c04703c20b3c557800d00ae1a94005868e852f0a741059444851f26dc0d68986850f069c05d82a5200a0a1a139c5e7096609ca13bc7310a6d09ce26c910e84db2a84a3a424594c223da11fc5a7053508d657689b2827f0ac40d3409f921202cc488823f1216243c11a879d1f5a1e8c823809f121a179ca3088fa813f09b430880b31222243c11f890b046a1e747d6904706ee04fc47a87a52182091447e809f11f2220c483426d921e240c11a80b312221e747d6826b210d09160598911121e08fc485858b027e23d457588fa847f02cc488823f11ee243c11a879d1f5a091211fc23f121109ae26d8028847f243c11a879d1f5a1e9480e80b31222411c1bb82a30dbe170c4388284827f243c11a879d1f5a02cc48888fb027e243c47d80b3122208d43ce8fad04d6) (ReplayFast.packedGroup 6 0x493c1a881bd0bb601e40b74191a35a016a0afc20d2882050429a815f1ea225740bbc0151a1a06046e6415f849605043ef82f9002e05043ef8147841a510409f809f028e28c44e3893115fe4bac57a827914fd051e0a087df041a51040a386bd046a05361b38014828f0834a208535002a34ac0c08de4802f0e0c00b4141849608348ed834b06a21d8c1ca8127013d01de8a6912f00ee30ba09fc8c5070a04f682e917a8267027c088c2a30016009400281170266134c99f8029022212840938b83071e1c1c09e839908da11cc1568ae917ca22bc64e82eb095e118c6738d4d1b6e10a49ab814113fe280c4bb86970ca215fc5ce844a827b4cfc51d84dd08862802099c4a10222002c3fe411780824152088c029001611a40128005115d03ce002809e81bb00941d4405380a63a1c7428e888143028401440cb81ba035469240bf8af633fa054c37b0576181c24b407f86b60052039c3750221003e7758f0f04c235ea003c327004a001c1d580d70152011412b838b057a0daa003c0250b860db41aa8045000e02fc4e6400786aa0db41b9800713be26e44eb83c30bda12c2003c35506da0dcc03985a906fa032c007807f000d032e1e1825a80ff238c2cc851b01961d4c03f8b690a92136c38740cb8b321d948138fbd0f62152459c8bca800f16641b9836d1372272c4b9837d000d02fe28d80bf0eca1d4c51740bf9f7a15244f040a79dea3c541308d8280f700941b68cb4808b029c05f851b0c1e41cc7f080450c8601ec51289cb133e28b42bc859506c610142738a0080f70114059836100f5011602280a7017e02cc28d90f30722216c7f0898d13be26e44eb857d00fe17b43b287590ce64f3432381a505aa06ea053c0bf10b6029c581885b014e277c7f0898d008a43cc1c8851b00fe1d943ac867301962cb42f693cd034a535c16a8a508197029c42d88fc817f011464790f2814f26ec053820721e60ddc15d89f113d217b42bb94c9013d029e7f0898e80ff146ca724045808a01ee7f0885b0c1e41cc879837700f6139c9d5825300520ad403f898d139e27644e889d304ee113a03fc64300fe029c4f5898f13d2278c30581c5040e15242bb842a814f190c2be80a70b8e17b450f8997092a27e2053c57d239e51dc39782071332264429b899280ff28944f8899f140241d42bc84050a1101ee30789cb131626ec4dc89c3040e17b42be9477056a094a022c85b004a0d5465a8bd518cd00de2348012804b0ac415780cb004a02fa016c5db1a91009603d8037004a002c15882af0196034498f815f078e00b40994037804a0ac415780cb055a0a8c30b92cf01a2074431d851b0b7204fc2db8117014e00dc2698099008a01fc06b40378052002c02788dd047203cc04f817f071e00cc25d80371386272c5368972817f034405f41318bb6068a087c11f026104361bd8884820b01c448d40e98bd62c5a06dc5e90f4102d62ce80b481af0e8c00583a481a712d46bc40d18992132c03240cb8562018c29882191a9e0cbc1c9839901964b241a5834f0bb6177c08281c707fa05da065c32707320ab40884025856236e403185310395004e457802880170e5c069839d002a002c074839f20b246640128935002624ec9649193047a043c47b81cf236224e44948365122e0ab44e38fed028d0096069839d073e0e5c0129195047a043c00e4025804a03a44b280d3073a0e7c1cb80cb05e6177c268866881970e7400a800b01b50096069839701d2064c4b2839d002a002c8f2801301b60e741cb80d323ca0054005839f05de0bcc2ef80cb1bae08ec4e38d3318a22dda009c397073e03a40c9814d12ca0e7400a800b004a034449f801281a7034c087839d072e4b2406b81e9002a002c1cf810d05323f345cb93fb166e004e79f8013059a3752086c0d3021a043c06b839d002a002c09e80d7001624a209ec365122d043606b800b1275034e06b81e9073a0054005839f072e0434069813c82cb272c4dc835f12e504f6164801502ca004c095c41d13720df44c5401381d23cfc7198ef70276076c18c86fd0d42004c4b28dd4821b035c1ce80150016034206dc9cb13460d6c4dc40d7873a005400580e9073e0e5c4b2812b01960a6406b810d01b60642095c0e912ca0e7400a800b073e0e5c3ef812b0532064409e8b2706ce2b3a0c8cf3f1baa0b344d1413d915a0d9c4e5412b873e03a44b2839d0fbe044e0b38014821f0e741cf8397259245cc15e951705e1034e14c893312760d7c48b40d1926624a41ad893a8197032c1b08a4c8197292c1b48b06817f04fc31d40bd91da3df2005cdcf0015009e0698190804b07b41cf8fe311e20a64633400b82560e741cf8397004a009c0eb92c9017a005479f8c7f1c6606440d08b9704ea07541a782991b0e3b0c9bb8d15021a4f44065800a817b4dec09e4027804e0a641ce80bd021e044205ec0bd20b2009c1518fec817b03a4535802705320a7c012839d073e0e5c31d81cd0382221c0894027804a0e7c1cb8f3f073a0054012812b073a0e7c1cb80bd004e0b344d240bd82560b340a080bd004a0e5c15d80bf044a03440e1805b172e3b0c015819503c2461c71982150d4a1a9c3608703035e0c8410d80f90e71034616681411dee03440ed937b1cba10343538703064203e44db42259fc60344a1191f4842b0b34146840d0026)))) (q (q (q (ReplayFast.packedGroup 6 0x414c0ac81a7222e06820d3c60f0c26316c45741a182aa184c8298159070a06841c44159870a46641cd907d02b1068e2598059062d06867f1802681670004059419d946628dc51689850a06267a0cdc38523a906561b480a315c9064628e8879205e1cea0bbc0cd013d05660e8802682ab0e148ca408583760212032c40102ba01920a9c63f237d054630390a881bf026c06f82fa828b054c54b91d12881029e4db8365130d005e00580a7072234dc00b816680f70db403d413d8656132c08d813d0c7607c498f413d85b2036204cc5a309ce05b404c80932739015e224859700ad04362268890815f180c441851920f101366778e96808f1ecc2ba92688047016401189f30052114c5aa8a2e8047011c02c85e70ae219143ce8fad10de51343d1802300522324676946113f5008e20580590bce15c4322879d1f5a513426b886f06ee06640b087a50e9e162c0148023009a148ca5284ed062501364e2904d1331008e014809f09ae01642f385710c8a1e9c35a87a30e9a1bbc3d2901d07a646b42d38023138a26bc644836709da13bc00a80e91966060c1b7821f12fd011e04f80590bce15c4322879d1f5a513426b886f0f461e9480e863f015e022c40881450fd626e44e28361008e01342d3898a815f513426e802880b328dc04f8059003a00040c8809f00b2000400e84d7146e15c451c801506d20d844c189dd22e60ddc1e98d1f1445016651b80af00b228e41e98a5d0bda288a02cca37013e01644c191ff0f4a1b4c1b4810d133a52044f7410d939228dc04f8059130647fc3ce8fdb0f4a0da451585010b1204344d991ad13ba080c56c858d0eb904365158a37013e01644c191ff0f4a43040bb4059815e027c51b8571143201641c3829903f6082c62292551456092c2c4835506e627bc4d9845308b230da02cc9c9133a03344ee9181070a0dbc8bd89b30dc20d9c51580591dd902be0868a39013e28dc4e4815113660d9c3fa87a5203a05544ee8385145602bc1b7917b1f9a417c09e86e1133a01642d1811d13fe44bc2168d56815f043451c809f139205440aa89dd070a28dc4d987f50f4a1d3c50c8983015e184c9ad918502b102be4e48a370c7e05444d982b7013e1fd43d185ef021a28e40aa89dd145646d42808a19141a025c26c8479091627fc7da816b20a602bc5638cce82ab28dc4d987f50f4a40743d182b70bde15c431f80cd133a46142fc8613145628342c494010912116428a41519392043451c8a19146e027c2fb8155124e1e747ed819506e60db44c189dd04061d740b0815105b628347da84d913fd065651b809f021a28e40c8c01502ab0da41b094b0821b027c51b8a1902aa50547e18161145627240c889b3021a00541b089dd235a267422c8278821b0d541b6810d13b906464e48a2b146e027c1b387f5112e00543d289dd21820dbc4c181779106288a0b7c23b109905a6070937918b9052e01389c6814f052c053410f821e3d2c712847f1c3d057e0ae8631179d01de88b91110b46102ca3d820900ee4b620acc575133a0cf44ff415589b628320a0c83713b101f640e8511101101ee0aa807b02662cf40a08325033901ee0ac82bd0266170c03e815500f60af40998b3d06a2170c2fb853b07fe0fec90991b90482185426884a682b304cc59e8385201501f603e807502b21ef20aac46902a9056603281ab03710556099807b057a170c3de8bec8297098c6ae825f1ad5051e06a829482830af41a8914502961f7a09fd3f30426448a09dc283193623da096c611039617cc23884c1077a05540cd4107834e170a069c1e703b23c0201ac1590069032e000809e812b1e8c3d8916880f30bfc18f405d9936009c4c54035806a51248cc80350736002c02e80790496005c0f181bc80bb134401acc4b23320cc41cd8035072a002c04a80cb00ba059c46291fd278e08dc59240cba57a44d204ac39b0016092c03cc16700bb0e6c00a403580ba0e5400580950426032403c80350505032603a8432812b078c005839528da466407081cf050501e6005839505f6038403c805d2246084c039405d80160e5417d805c80f3002c1ca82fb006a01ca02ed06300e500d61ca8031a592073a00bc10702c601e41258017068e01748ed9470802f032c0188163041a510412584c100f24b142328c3505f2005c0b490190c2e04fc199821b069609c4129862900220eac53580e1025a0324239815f188e025401a8be91f9e299491d910d2202098406940cb8196083412591db06960e54106824b0196476c1a888af0ec6049c48240cb875600c41069441049618ec0fb90590a7101e60188cb500624e041258327036e0834a2090590a7211a431d40318496051c0c881410fbe04fc10680790bbe0d440b791b9118a250c0da80fd235a00c45fe81b7059251041998177075600440ee846908de4164065853f07ea34ec5c78bc305864402018c0310c2900d68278d291c823bfc6cc8f91006a04ec1308683150a0efc5454177938e3f3c8274031812644bca5f803082df05040a3824b041a01e42ef83510696510419991ad03220eac961812d00223b8c7a78f491af209844658fce828f083403c85df06a205040b7820d00f2177c1a881410756092c17c9133258600440a3815f802a3434771817715f635e203cc28102be0504106824b00f205be9fd83aa80f3) (ReplayFast.packedGroup 6 0x18c4da80d90c76283c0028a3b0052136c4e5837b06fe277c4cf821316860d4c4c290530102002c9fd9377263e13447669289021e236c17f869c810318ec28d8a0f000a28ec01484db001a0ddc516860301ba0ea4519828d20f215d466a4063801a001451d836d13960dec4ef400d801a272c31d8327136a0adc0028a3b061628b404f803500c6283c135864d0f6242bc45093ef005200cc1c1838d1b56277a031c1cb001b00342988a33144a15bc28d91491466001451d89f10052114c5e4400d9396001451d8a2d0b22003431d80d90a3636e450780630c9a1ecc3d7901d1f7a1e4ca92875300964fbc04089b52976027ca34898504160bd41b981b90a7102060068db9141e001451d8a2d0c76018c326851b0f6640742c8952527de1d3c8608029010228cc94289f08103522c51291d91309018e507800504d628ea006c005147628b42c8860306160c9c1978063136a0adc078851b0c4e18b480f899f010203cc3d9901d0a2a0f2400640f3865e001451d8a2d0b22180c32e84d7058e18f2040c0810a36001451d8a2d0b22180c50780f3179640b486f8a330b3e0a1a079c005147616443d987af203a3ef43c995250096070c05d823f010e261494089de81e30c9c4da82b70616001451d8a2d0b22180c3208a250be2072c50780f1146640b428e87b30f62407485790930a2a123418340f1865e05d203cc9cb000a28ec1bb837f0336084c4cf403b89ba0432002c03b203a00145198079133e272c060ca2d277a289201dc029000a28cc01d809988a627c201dc03b09ae1c2c03c899f000a28cc04f809913be030450784d9009603c43078fb5146e272c5168161214d03c63d6804a818301e44cf89cb0a921dbc1ac81610e5a26d204cc03b09ae1e5c0288281136a27c40028a3300f2267c2c78385254219b451b81af0d7a012c51685eb255a1c94283403b80f2267c0028a330076277c0288281136a027c1c2866d009627c436a898506de3f341d0912f145a4fbc2808ef31ab630f4132403b80f2267c10386430eaa001451984f5095e00ec51b870d141e1394a2d83c913e244440258c850aa900ee257803a812b0404573403b8c1e094c2f982b50c66146c0028a330076183c03c899f293e272c1858379203e28b203cc5a500f20144820407981221f642d280051466025c1c384e708163ed433685d7013203d407e8474800b06dc04f8079012a1674a108a0f0052011451b800509660824516807707be235402540958016466482c8045296d01de273807680f31674a108079008a069a03cc07920e6011400240798b3a5084307800500ee27c4014804b089201e2026c3cd009902368ba8a2680ab012c01484eb089a0154508889b1f490156025802909b222c2025ca01005203c402a808d13ea012c43b8a02809702344fa805501e20254500863f00a2025c06085f31fc2215c4c889a705ca027431989bd13f605cc02540c1811a27d401480550b52068c4ff8cbb1401023602a85a91402023409489ff13c6006c5aa89fa811b280402a8a030b16008c50080550ae203c401486110be6130431981c713c5022e2fb82bd08e20b6c011405580aa022c30884c11b72450414e812d0955022e02a89ff13fa03c404a8029140202344d381b71406027c00e808b23560d9c3d189e30dde1d342be89bd045e0c4425880e919122d844c881a509de13b41c18d0b033205a404980c1292630e2046c0950bee0af416d89bd1406025419994c1209a1ebc339808c80ab27f44fa80f1012a0ccc0148a01036e280c275889b0c0a027c4f18111222a15f48e4879d06ee3eb422a85870b322644a608d0b0086487c49280551d8e25da078c0f1140102564e88a01137a025450180ef813e02a61b080a8812b02444c889bd1402025407780f18bda27e2077c9d101da280204ac9d103422802048c3870b4a03ca046ca0122ea27e2045c9ff0bce17ec04a86ef15aa27f432789bd011603e404689912982342c4d3921f06ce01544bb814313f102362f385fb06fe47242bb89f8805b0364200802c80f311a404f809108d2377c04f8617011a002c535801101ca03c4692919f1eee060471e808301de04dc1cd8f4903ca01e2046c08d013d03c604f84691bbe0244046818714d6039469280f10302020a046c4691bbe3a74475817d011a020a048c28b0df2024464e40f187223a72046c4c1266e11a4046838f071a0d040f18c9124aa48a403a81cf032d02360c384c108d2471c04681dd1aa90236233846900520904078827f011a08240b68d23012610fc68341dd813e061c9ba8c9c83b7421c3d786732356027a0ecc4d10471075608882b2839b0bfc4e684db137d071e28d81c192da44520dec051253506ee1c78010836f014495c41af836e06d2079c0290cce17e4309860f01e606d40d781b79466283c50083c1144906d602c8a30835f06ac5048a0b001227d20d5c4b3035632ec4fe41ab8966179c0d58a2912c6287a0d5d153102a28820d3c00b16d503ce33586670c1e03cc333860f001609220d0c361013d066e8a293bb2285017600591f507360172028c051005105561b4801480a30e140d08155033625cc30789c91396271404f8369294a271c02880148343055430786130901066e2ef819a82b30e9c9618c9a82ab0e140aa84d10c1e177c065834c82ab0fdc0aa836d0c26)) (q (ReplayFast.packedGroup 6 0x5c8cf805509d6441c02280970c1e3f8413889c70262003c1c2801b1851003e37c801700aa13ac3078fe10062441c1388131008a025c0ad819301c2466400580570036266c4ed800f06c2001202bc5f3072221ea02ac01709ce01540ad819300ba015c1c8838b047e0214041405782b6064c070805d0062002c141805680bb102c0ad819301c246640e88ff92735015600b919902b6064c04080e101ca0744268803108d2075c02a805780ba035a02ac39100f1005e37c815b03264664031805501c2002c2048081233e00c423481d7254210fc994802900ae019400b8075139a27cc5178453038a2eac76f407589b627941078a0f13522cac50440659342264c136899e80af53ac00b899a80ab1be403192a120b2002c25780550096119402b85c319e60f7413883b900c9015e0148a3513da015c5194065853604e2031c06302b6064c07093fd087e4d5404d40638df2056c0c980e508d2002c26a8fb50ace33cc02a8b3b09be28d2018c0310df2018c04f403180ea0c9c018839b02b6474403283950616020c04480bb015e44448cd91f3193502be45480ae817746cc8cd8158815f056c8e885c3095e24845188a35146616642f38622811300442e18089015e24844cd40af8bee2c548d9900b057a093418d92c32726026e3a8804a81134abc8888613233612448f980d304fa04647d38f9f1d923c046cd8427043a296203ac0350062056c8e8839514d60384a49862f0c5204ec098850a806302241cd815b23a20e5404d807501c2037c141803100e5026e044839b02b647441ca809b03ea07bc142813f002a0724633409b8462237a044c15b111e0e541cd809b02b6474488980650b860c9c00a91ad064612bc0c38165020a31a45298211124204542d38c630189019681881fd00ca18c40444099800a28ea03cd24f2332002c0e9811280c70c9c01a406186be150a023c0a3013d00ee51d8599005700ec015899f000a28ec4e5837f001a031c4c28a370bf640ac3d886ef013e011c4da816702862892023c011000a28ec0068a370bf60db415e80150b86088c28d850f144900ee099802b93960674006c00514760034015837700760b240238061130a018c519858b0106319c1c189cb133e03dc95f820100221ecc1c9800b202a4fbc294406380c2011c01d802b06ee001451d89cb0c0e018c4cf85990132197403c87b2813300141c580291476135c26d8163141e330c2384079944a43040308985007600948ec851b0b85018e4e582b70b5226141bb80051476207441082570706277c1ab8a2504064ed43ad81ad0af61c2c38490c10da61bbc7db90d5298a195c1f781e7061e44a2030c00d0982018451680290056283c4f8800514760ddc26d864d0f661ccc29b804b08160a441f54061805200ac1bb800d095e001451d8a3300c2283c26d8062808f00ec014802b06ee0034257800514761304507860509b6011c1b7809f13be14ac4cf948b1466018e46989f0808f0b24014804707060dd2023c9cb056e001451d8a0f09b618141bb8641133e166432e87b30f621ebc80e90af145a4fbc08e8309091a1e14512403b805626d4023899f000e00ec1b980f7037500ee04f89b5064e0034041803b196a018c042846903ad018e15382ab01a100ee4da8047133e001c519802900560ddc006800b14d6004407080e501ee28942b7803b0a3a28b201dc943118a001451d803b0096110426b80991121011e01589cb04ae52ec0148377001a001451d809f0982132c2648a0f09b6011c11489f1030e2264a458a32808f001451d898500f251a2015c02b001a02bc4da80630c62035c1b789850c56189428d8061141e272c0028a3b008e0ea453588d70176342c512819f133e4fbca2a8d6c8177001451980550022020407b40478052001451d828d004a28cc2c5804728e902be193836d01ad018e0028a3b0176267c2cc80af00c2283c4e586070052136c32e87b30e9e018c146802514660c544f84063815e170c03140bb805602bc0308a0f000a28ec006802909b63df405d84ea815f02bc01285c2815f28cc01589cb000a28ec1bf899f001a018405780bb810202ec1108a6b075102ee19680d0815f001402a4081854202ec043406189820032015c00d098200a4030899f00560c2c4ef89cb0576001451d837b0c0e283c26d886d0f6242bc9f788a080c300ac19389b5001a18a431789df13960204030898481030034015863113be001451d89cb06f6522c14c8063924228ca030c00514760dec0308a248057277c0028a3b13960dec00680d706aa1304507802b133e00a426d8063130a4ed403cd0910f6e1934516406385320ea4535815b20b246640a488d7098d00ae15d800502a228ea006c02b1b7200ac0068377000a28ec4e5837b06fe277c4cf821300c602045bd847080c700340028a3b13960dec4ef807906fe267c015837704261844031835309a212a2031c6110bb618cc25583fb227900ae00680051476283c01484db00c64aa44e5837b06fe277c4cf802b2266418c5bd84d111dd0206012906e805700340028a3b00c6272c1bf899f06f6277c1098327136a0adc185837706aa0e641b789850be60204519906f144a4b443b0802b07764d1423a408180c60c9c4da89cb000a28ec5168029141e00341bd89df06de261426d80af1449018e006837701ae) (ReplayFast.packedGroup 6 0x266c1298207003e036400783ab06aa03fc84887a9006d007e5198327071a01fc4d8401b93b628d44e380ef1465002e4e3801b0016138c00f80491462013c019801c809f28cc4a4896b120a2bcc4a740498c220a0400584e309ae007c519890b146a27b44d894850c0e15f42f7943c8037271c519801b013e0d844ed401b8036007c51a401b803e2b5c00584d7146601543ab400b803e006c6e1801f00362b5c0058a291f8618442f9825309821b2427c8633056a047c89083c90a3602e409a92091589006e005801f00361844024825280370ccc7e78a29146628c42f38a3513da06fc843400b803e002c260801b1b85002e00f800b0d92006c1048b1320b2291a005c01f0016006e1998fcf00363e92005d1b91b6a013c589937b09aa10442b085690016461c9b0816902060a242388391126e00544a18070809f2b5c8dc838b009e1354014841100a6461c9b0810308e22c9449b404fa28a4dec033401f89ca1bcc3099185009e102c7e185a3003e1fc421c8440803f1bcc0278fc30b46102c272820908ce0b6c00f80930881013e27290be809b28cc505827300950126162861109c64f7482d86ff0185010600c8385250e183c04a84e50fe212b410483f8806728d451991ad29ce08aa017c36f009100b61c280188027027c1c7800b002605fc0ef8015008200b4017829907160e3c005801302fe00540ef802d005e0444019804106ee0a341b881b51b8204bc93c89ad06ce2892017c0e7022201041c78377051a45c4026838306a2075415e861a805b0e3c005801302fe039c0ef8111002a0e4c006804f005a08ec01790630109013e1c7839302ce1b0c153820d06a2034406c402d8be6046c178927b01b200b4467404d98d204140d992790149004e1c7800b002652e40934013801611a4268801280670e4c005809f08da11a446e8028805f07cc0b74019a1e6508c00c802f012e282a017d0f3005e508c00c8a0a805f183ca5388310032508c33385a30052012c5048993137e11340304019805e183c33385a300320f340254019809a183ca538831009e00bc014805d0cce168c2ab91c700c600647b78ef904be099c00880e31b250066026860f294e20c4027802f00520174a1186670b46158c9929237013a326c31d80190bb6002c1da851d00662c2c1bc8b3280c7135c226806d0a3a270c030c1c51df5013e026860f294e20c4017805d2846199c2d190f300c2013c1e68b0d038a17cc031949e80c3183ca1186670b460182027cef9038a271a026d423005e017430794a7001e019c3178631065a0c9c0e8804f19364c3433385a3001e311c33385a302ae012c02680ce809f508c00780670c1e0c9c318815d0cce168c00b8015099201a40b380ce805f508c017800f009e057c033c0d7002e0ea2027d423005e183c33385a321e6025c5b18b89095e00a48e384d710d22bd42f7910f16b100be30785f30c66146ca4f802f00520174a1186670b0e529c87985f500ea053c033825f0022002c027830316362c7407d8acc80eb18b4031c14f10620632017c02900ba508c30786670b46158ca5391c7264a0f7c91b809d005e18ec2ed93e71936002c00b83b5006600544ec833503b1018691b886107b9017602e860f00c2529c3338aad0b462a8c0318793238e135c1e6876b0e6a08b454f40638a3a2aaa030d42300ba025c30786670b0e471c26b94a700c22634031807500f2362c0364079889a2b0453e835b1b1630da03ad4230a1a0172036c44d07b615143c940638c1e529c030898d2846017433385a30b0e2a9c031850d14f5019e8938f6e80c7025c03186090a022aa42b8860f26e61a1c3d2901d0a2a17cc172847a80c714745524061800a01742b8860f238e0a04a1180970cce168c2b194a709a20d3c1a983550bb651e4325809d02e61e8c4c4899902a6262a02ec60f294e43cc4cd403f84f604aa013c9e1136e261c2f78060804b176c1d480d9007e003a00bc133004a005c26b8355004e06d400680570ae20174031877b0ce6192a031c025145e32ac0068571051a21742d8405d804e06d40068355002e135c012802900ae15c41cc828d00ba1e943ce874f1f5a203c0c590870a362824260863a80bb00342b8926e80af28a451a908700ab1ebc3398037a1ee2882018c5771441009e00b86170195009600b80250c2e02ca012c017004a3f840654025851a0d540138025036e26744e48a2b04d22772013c1b5071e005c1cc831d1ba21de47f1814a802f0e3c1aa8017022e19a42fc9351238e4abc327828d005206d404c81ab141613dc50440178266005c01380290016467c45740278052005c1cc838f00160d540188037113a009c7da4037817a00dc4e3402786aa2274a7584f1006e009c16080550132136c5074055851a0d54659858725b100de4e589cd10aa26fa018ce8b1bf239fc0e68ea0802f005c0058036802f00c400b80288063002c26a841101561ff404f40178062002c02b8069001600c402b8067002e01541b68dc9115d00c61cc800b00620a4a02bc4bf115d01569ba801700160dd419980550052027c02b92c5115d015e151800b17063f3c05b88ae80ab0dd419993750732002c04f811111e63ffc5c1846d1f9e04bc011858b005500c6005803109aa1044055806d013d00c6014800b0f3622ba00bc3991b71003e04f80310df2))) (q (q (ReplayFast.packedGroup 6 0x47044e4864f07a60ccc00289c30aee17b40078b5f02ca117c41287a30f3a1e9c025874d1f5a1ad47e189c502c2027c4dd80db210e028c37a400f800a193c8e083d30066003a017c01b002200a4002802f006626fc302800f834200144e185ed0aee096c412800f131500be01480110666006c00289bf02ca25cc4e1860509b602fc2c889c48037004407780048023000c0148005003600bc0188011000e41343d7867322ea288c8d289e8802300a4001801b06da00bc14085f9013e46b4002899722ea1e747d6801100a605544b74031805e0a042fc91ad000a262c00389c913860db403882bd0aee45d43d1879d0a1e3eb428d942900ce4a52017c005011600bc4df88770bda270a017c64f235a00140458065050217e43278005209a1ecc80e881106fe45dc2f685cb0f6242bc80a90c1140e01f450f84db04f2071408e852706120f2c243812102460814468401b8052000c01783271b72006a017c9b913ba00140a089d68037274c26d89d9000a421c3d7867322ea275a001c00300e600bc002801b03b600a426b84dd00963ed40b0802909ba012c205802f0006001400d864f013e46ac3ce8fad208e00c401c8035139d00e602a803e806b00140c889d68063001400d8029013e46ac3ce8fdb1f5a1e8c3d280030d861374025840b0c0614042f7863f112e0ae49d8833b0f0e07fc2a3855300c200a410d800513761d3c395859108a60c5494281910836105c0f3852501aa0ec438f83c4805f000c002801b13b2225c4e2402b829a027a001c0050036027c1b3800306de0052008c64f00964884a2740038036027c0018011131625cc100802a802300a400880030036027c26e804b08160b7c26b8383033205842b68973137600148d587a70d6a1e9439583670146060c278841b0aa600ae0028973137635fc4e14011800a006c04f91ab0f3a3eb484389c50007001400d809f23561e747d683670bde181c8268003002220cc84386550b2e012c4cc8213010202c401540118052001400d809f23561e747d6904d056e1e8c37787a521820d9c26d801112de264c4cb8143101647644ce830b0465004601484dd0096102c001837709ae06640b0865309b6001400d809f23561e747d6904d0c0e1e9c35a87a30f4a40741b3821305be00bc0a9803100e201d40e190450f160fa41d983cf0e461c9c34286eb0022042c0f38147030900be26e804b01020ddc26b819902d602b420582df042600c4015c37700e201d40f589eb143e173c4bf40038052001400d809f23561e747d6904d0c0e1e8c85783670bde175432c9177208e012c26b84db08163ed44cc8383002a0d0c03882b70006070c4508311141211c4515401b800a006c4c489a3209a1ebc33991751359006e00d800500be006c04f802f02cd006e00289ad0bda006c4d294ad1345006e0028029135a17b42bb801b0096209430389a2803700a400289ad21ee1e747d6801b136600ac2f68577010226bc2c890871722135c01e89a88057262400289a3209a1ebc33990f71359006e00289a3135a20dc4d7400f8416024a006ca4508920eec9f184fc800b0014006800e800b27c404c80050b16006c01584d7006900ae0cc816307060dbc0154035813e00140148453003615cc04c89cb0c0e41440c787b3051a1cac01a836f130a528c0518fd304260e0c20d8419009604941a98199042e100c1dd806f010e0b1421b81b0806b00a404c80051396114c3038573031e006c831899f29460dc401a89b48037001404c89cb0c0e006c017899f06fe50a43d9901d018100d64e5809906fe181ca1487b10e9a003451b929d1449006e00d809f013200142c5802b002a46b40b3401b813e0dbc1b68345068226149eb80a3001a26d404f89cb013228dc1888d1506fe267c68680350036237c26880a0800b003451280050a961014025804900a6027c4c2802b014646b41c189b50072062452d4005944a15e44e58099000a155c2ae8033130a00ec1bb837f22da267c4da803900c606b48f6804719e100ee0028033130a155c51284ff00e20ccc04c89cb0c0e3ecc4cf94bb070603ac0314005944a13fc03880110132272c3038641000a015c4cf859906fe00eca14836f041a09449e487b3261a016c3af825d04b23582049c2bf009501062d48040811316a40d1400ba916002a03dc07b001502160a2800a8107041c0054045808a002a003c007001501fe05a800a80f30a5c0054075a0de002a038c1330015000e001800a80db2cf40054069a0aa002a033d5090015018e685800a80c30b9c005405d854a002a02bc6df00150156154800a80a70a440054051a516002a027d073001501362d0800a8093167c00540378b3a002a019c583001500c62d48584805b170c005401f8bce17bc4d94013805a004c028838504aa19a200dc1f90191003e67280988017007c519800f1462179c00589c70066006c04f80290c8a1e8c3ce874d1fb6282c4ed83170062250415d836128f605843ae83390a9a0bf451491511441006e00d8033803e28cc0078a310bce002c4e38029006619143d1879d0e9a3eb45058a3510fe08ac8d689b0806700a40de8031801e28c4005804d13d9007e0188a3280270144140400f801e271c519802d146a53c44d88a33013e0d9c01683331f9e015a007c01b138e3f8400c801306ee183c0058a3313b6) (ReplayFast.packedGroup 5 0x1c4c380a71f821e9439586d3001606940f589f3013e002467c80a300d60584006822703fe009c4d0828d1a320afa005c09f0002000c003898713e6028c00493d719e20a3c5134009813e00140008003136e001c4c38fc10f4a27cc3698009001a26841c1809f000a000400189b7000e261c7e087a50e5600a44f98cf90da6102c26a801d001a26842d380090426273410b800b002e010c968802506a5003622e8a2680173f0c047906323520d3c5ad8194801300040398007800e000400189b7139a0adc00285ef00520d541b789e1013e46ac07687a50f461e9c4d0872b0dde19dc1058009034a091c07482d7057e28e4084804b0be627cc2be8fd502f60032004c0050002000c4db8029013e46ac3d2874f139a0dbc4f083550bde03b44d08009009a169c0258a2f089a05e4513400980062734002836f13c20d5400089b70bde00a404f80ed1342082c8d587a70cee1e943958017056e27cc2be800905120ddc1c6916128ee002c2a685530046114c0e0841b0a3605c4a71863a8013000c4f989cd000a0dbc4f08355000226dc2f78029013e03b44d091ab0f4a1d3c92a807908a6289c0bc8a2e800f00140018001005626da000c00f001201c40018005000227848d689a1000e28e41e985e700221e8c3a6801b0616188428d802c8037000c007800113c200240eb836d00e2000c002807b002a01b404f80850351004604680048003000c00789cd001201c40148005013e0d8400a8373130e15fc10191ff019a1e943ce89a10e563f6c07f875d06ee0584008855b094627cc26a8cf9000210dc02e813d010500460048056801f002401b9421001e00240098029000a18fc008804b0122006c017857d234a101413987a513a6282444f8992805f012c048801b13ca12cc4f5881513d1006e0228013000a27745068a2b133a113c3b28fbd03421522008c01300ed003e0048045005200144e289c90bce003c00889bf20861e4433991a51375004600480372841003e28f89c28013002400780590bfe001401480110112332400280590f461d3422c861e8023016400285e70ae228242c4852303822792004c011001e00a40098059000a00bc02580910062002400d40318abe0012017c013000a01642f385710fb2008463d801b16de148c0e0898e803700142b8899902ee2762008c0050046003e001800f0a1a00a40028a2f13e60644513400f8052001400180410396146c04687a50e9e28bc43c89f28007004400281a1000a000c2b880110052193c00780230396027c28d80a924d61e943a792851375003e01480050022000c42a8005013e02a44df4003803600440018029005e)) (q (ReplayFast.packedGroup 2 0x1f9c0e1940b135d0026002801f002601fc0348051009e445c28d83770bf219243d1879d0e9a3f6c0048d650c42410c24083111351002600289b313ba475c4ce40078052001400180450ae20064009800100824a1c04b804b013e1b0c32580150f4a0e343a7892f0c75000e0008003136e273415b80050052) (q (ReplayFast.packedGroup 1 0xa40028007003e027c361801d001201640058059000a33243d1874d001a00842b2400d80b211645a9400b800a33243d2901d0026268c4d280ed1312) (ReplayFast.packedGroup 0 0x60014000801300e5001600180130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28745 : (runProg 6 (evenMask 217) (s28745,get4 s28745 0) p28745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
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
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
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
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h96 h104 h106 h109 h110 h114 h115 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s28745 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4093 u15 15) u79 79) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z5010 u15 15) u79 79) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z6274,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z3003 57),(R (R Z7214 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z175,(R (R Z4350 u91 91) u115 115),Z175,Z175⟩,⟨Z1173,(R Z5206 u126 126),Z1173,Z1173⟩,⟨Z2195,(R (R Z6650 u64 64) u128 128),Z2195,Z2195⟩,⟨Z3353,(R Z7447 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,(R Z5417 u126 126),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6823 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3585,(R (R Z7632 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z669,(R (R Z4917 u15 15) u79 79),Z669,Z669⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5858 u114 114) u126 126),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u53 Z2763 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3830,(R Z7797 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4115 u15 15) u79 79) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1090,Z1090⟩,⟨Z1977,Z6362,Z1977,Z1977⟩,⟨(R Z3074 u64 64),(R Z7242 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z236,(R (R Z4494 u102 102) u115 115),Z236,Z236⟩,⟨(R u96 Z1216 96),(R (R Z5252 u102 102) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2234,Z6719,Z2234,Z2234⟩,⟨Z3413,(R (R Z7487 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z503,(R Z4773 u78 78),Z503,Z503⟩,⟨(R Z1420 u32 32),(R (R Z5504 u91 91) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2669,(R Z6869 u104 104),Z2669,Z2669⟩,⟨Z3641,(R Z7667 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4936 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1653 96),Z5986,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2836 117),Z7046,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3875,(R Z7835 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4193 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1117,Z5079,Z1117,Z1117⟩,⟨(R Z2027 u104 104),Z6442,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7291 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4612,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5305 u115 115) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2271 106),Z6746,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3493,(R Z7533 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z560 4),(R Z4825 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,(R (R Z5575 u114 114) u126 126),Z1476,Z1476⟩,⟨(R u53 Z2721 53),Z6912,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3725,(R Z7712 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R Z916 u114 114),(R (R (R (R Z4959 u15 15) u79 79) u91 91) u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1734 u42 42),(R Z6077 u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7098,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,(R (R (R Z3976 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4258,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,(R Z5163 u126 126),Z1135,Z1135⟩,⟨(R u57 Z2097 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3256,(R (R Z7391 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z365 68),(R Z4699 u115 115),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1320,Z5369,Z1320,Z1320⟩,⟨(R (R Z2423 u15 15) u45 45),Z6781,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3543,Z7586,Z3543,Z3543⟩⟩,⟨⟨Z599,(R (R Z4895 u78 78) u115 115),Z599,Z599⟩,⟨Z1510,(R Z5737 u112 112),Z1510,Z1510⟩,⟨(R u117 Z2744 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3780,Z7749,Z3780,Z3780⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4978 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z6170,Z1818,Z1818⟩,⟨(R u121 Z2943 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4052 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4097 u15 15) u79 79) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1039 53),(R (R (R Z5024 u15 15) u79 79) u115 115),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1909 117),Z6298,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3013 57),Z7220,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z199,(R Z4365 u91 91),Z199,Z199⟩,⟨Z1179,(R Z5213 u91 91),Z1179,Z1179⟩,⟨Z2200,(R Z6666 u104 104),Z2200,Z2200⟩,⟨Z3368,Z7458,Z3368,Z3368⟩⟩,⟨⟨Z440,(R (R (R (R Z4746 u15 15) u78 78) u79 79) u115 115),Z440,Z440⟩,⟨Z1367,(R Z5430 u91 91),Z1367,Z1367⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6833 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3593,Z7641,Z3593,Z3593⟩⟩,⟨⟨Z771,(R (R Z4921 u15 15) u79 79),Z771,Z771⟩,⟨Z1594,(R (R Z5864 u115 115) u126 126),Z1594,Z1594⟩,⟨(R u53 Z2807 53),Z7009,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3839,(R Z7805 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4120 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R (R (R Z5047 u15 15) u79 79) u115 115),Z1098,Z1098⟩,⟨Z1986,Z6382,Z1986,Z1986⟩,⟨Z3088,Z7248,Z3088,Z3088⟩⟩,⟨⟨Z251,(R Z4510 u102 102),Z251,Z251⟩,⟨Z1221,(R Z5266 u126 126),Z1221,Z1221⟩,⟨(R Z2238 u105 105),(R Z6725 u104 104),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3422,(R Z7495 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z517,(R (R Z4784 u78 78) u91 91),Z517,Z517⟩,⟨Z1435,(R Z5521 u102 102),Z1435,Z1435⟩,⟨Z2677,(R (R Z6882 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3651,(R Z7676 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z877,(R (R Z4943 u15 15) u79 79),Z877,Z877⟩,⟨(R (R u96 Z1657 96) u128 128),Z6010,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2859,Z7058,Z2859,Z2859⟩,⟨Z3879,(R (R Z7847 u64 64) u128 128),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4218,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1122,Z5087,Z1122,Z1122⟩,⟨Z2032,Z6466,Z2032,Z2032⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7306 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4667 u112 112) u126 126),Z334,Z334⟩,⟨Z1288,(R Z5312 u126 126),Z1288,Z1288⟩,⟨(R u106 Z2282 106),Z6754,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3501,(R (R Z7566 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4845 u78 78) u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,(R Z5584 u126 126),Z1487,Z1487⟩,⟨(R u53 Z2726 53),(R Z6940 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3730,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3730,Z3730⟩⟩,⟨⟨Z940,(R (R (R Z4963 u15 15) u79 79) u91 91),Z940,Z940⟩,⟨Z1765,Z6102,Z1765,Z1765⟩,⟨(R u57 Z2916 57),Z7118,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4294 u115 115),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,(R Z5179 u114 114),Z1151,Z1151⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z6546 u104 104),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7405 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4708 u115 115),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,(R (R Z5401 u112 112) u126 126),Z1328,Z1328⟩,⟨Z2444,Z6793,Z2444,Z2444⟩,⟨Z3548,Z7590,Z3548,Z3548⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4899 u78 78) u126 126),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1520,(R (R Z5809 u115 115) u126 126),Z1520,Z1520⟩,⟨(R u117 Z2751 117),Z6977,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3789,(R (R Z7767 u64 64) u128 128),Z3789,Z3789⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z4996 u15 15) u79 79) u102 102) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z6206,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2948 57),Z7179,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4060 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4103 u15 15) u79 79) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1062 117),(R (R Z5028 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6326 u104 104),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u121 Z3028 121),(R (R Z7226 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4374 u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1195,(R Z5219 u91 91),Z1195,Z1195⟩,⟨Z2220,Z6682,Z2220,Z2220⟩,⟨Z3378,(R (R Z7467 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1398,(R (R Z5476 u91 91) u115 115),Z1398,Z1398⟩,⟨Z2585,Z6841,Z2585,Z2585⟩,⟨Z3598,Z7649,Z3598,Z3598⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4926 u15 15) u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1635 96),(R Z5871 u126 126),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u53 Z2817 53),(R Z7016 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3859,(R (R Z7816 u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R (R Z5051 u15 15) u79 79),Z1103,Z1103⟩,⟨Z2014,Z6406,Z2014,Z2014⟩,⟨Z3098,(R Z7259 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4538,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u96 Z1228 96),(R Z5297 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2247,Z6733,Z2247,Z2247⟩,⟨Z3428,Z7510,Z3428,Z3428⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4798 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1444 u91 91),(R Z5535 u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2709,Z6899,Z2709,Z2709⟩,⟨Z3683,(R (R Z7687 u64 64) u128 128),Z3683,Z3683⟩⟩,⟨⟨Z887,(R (R Z4948 u15 15) u79 79),Z887,Z887⟩,⟨(R u1 Z1668 1),Z6030,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2881 u64 64),Z7071,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4237,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,(R Z5103 u102 102),Z1126,Z1126⟩,⟨Z2042,(R (R Z6490 u64 64) u128 128),Z2042,Z2042⟩,⟨Z3230,(R (R Z7342 u64 64) u128 128),Z3230,Z3230⟩⟩,⟨⟨(R u4 Z341 4),(R Z4681 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,Z5329,Z1305,Z1305⟩,⟨(R u110 (R u109 Z2325 109) 110),(R (R Z6763 u64 64) u128 128),(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3530,(R Z7572 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4883 u78 78) u112 112) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u125 125),(R Z5662 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u53 Z2732 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3758,(R (R Z7732 u64 64) u128 128),Z3758,Z3758⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R (R Z4968 u15 15) u79 79),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1789,Z6118,Z1789,Z1789⟩,⟨(R u57 Z2926 57),(R Z7131 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4306 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,Z5189,Z1158,Z1158⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z6566 u64 64) u128 128),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3319,(R (R Z7422 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),Z4726,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5405 u114 114),Z1336,Z1336⟩,⟨Z2463,(R (R Z6805 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3568,Z7597,Z3568,Z3568⟩⟩,⟨⟨Z654,(R (R Z4905 u15 15) u79 79),Z654,Z654⟩,⟨Z1531,(R (R Z5843 u112 112) u115 115),Z1531,Z1531⟩,⟨(R u53 Z2755 53),Z6982,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3801,(R Z7782 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R (R Z5000 u15 15) u79 79) u102 102) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z6226,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2955 57),Z7191,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4066 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4110 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5039 u15 15) u79 79) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1946 u46 46),(R (R Z6346 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3061,Z7235,Z3061,Z3061⟩⟩,⟨⟨(R u65 Z218 65),Z4410,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1210 96),(R Z5233 u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2224,(R (R Z6710 u64 64) u128 128),Z2224,Z2224⟩,⟨Z3386,(R Z7474 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4761 u78 78) u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1415 u32 32),(R (R Z5498 u91 91) u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2639,Z6861,Z2639,Z2639⟩,⟨Z3620,(R Z7661 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4932 u15 15) u79 79) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1643 96),Z5966,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2821 53),(R (R Z7035 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3866,Z7825,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4178,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R (R Z5055 u15 15) u79 79),Z1113,Z1113⟩,⟨Z2023,(R Z6425 u104 104),Z2023,Z2023⟩,⟨Z3102,(R (R Z7277 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z306 u15 15),(R Z4596 u112 112),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5301 u114 114) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u42 42),Z6738,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3470,Z7520,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4810 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,(R Z5557 u126 126),Z1470,Z1470⟩,⟨(R (R Z2715 u114 114) u115 115),Z6905,(R (R Z2715 u114 114) u115 115),(R (R Z2715 u114 114) u115 115)⟩,⟨Z3691,(R Z7691 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z911,(R (R (R Z4952 u15 15) u79 79) u91 91),Z911,Z911⟩,⟨(R Z1706 u105 105),Z6054,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2898,Z7082,Z2898,Z2898⟩,Z3907⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4248 u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1130,(R Z5113 u126 126),Z1130,Z1130⟩,⟨Z2047,Z6506,Z2047,Z2047⟩,⟨(R Z3234 u64 64),(R Z7356 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4690 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1315,(R Z5352 u102 102),Z1315,Z1315⟩,⟨Z2406,Z6769,Z2406,Z2406⟩,⟨Z3536,Z7578,Z3536,Z3536⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4889 u78 78) u114 114) u115 115),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1506,(R (R Z5698 u102 102) u115 115),Z1506,Z1506⟩,⟨(R u117 Z2738 117),Z6964,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3763,Z7739,Z3763,Z3763⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4974 u15 15) u79 79) u115 115),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1814 u115 115),(R Z6146 u104 104),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u121 Z2932 121),Z7150,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4322 u91 91) u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,Z5194,Z1165,Z1165⟩,⟨Z2190,(R Z6630 u104 104),Z2190,Z2190⟩,⟨Z3339,Z7434,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1340,(R Z5411 u115 115),Z1340,Z1340⟩,⟨(R (R Z2477 u46 46) u64 64),Z6816,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3577,(R (R Z7617 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z660,(R (R Z4912 u15 15) u79 79),Z660,Z660⟩,⟨Z1564,(R (R Z5852 u112 112) u126 126),Z1564,Z1564⟩,⟨(R u53 Z2759 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3826,Z7788,Z3826,Z3826⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5006 u15 15) u79 79) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z6250,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2999,(R (R Z7201 u64 64) u128 128),Z2999,Z2999⟩,(R (R Z4078 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4094 u15 15) u79 79) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R (R Z5011 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z6286,Z1871,Z1871⟩,⟨(R u57 Z3010 57),Z7216,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4354 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1176,Z5207,Z1176,Z1176⟩,⟨Z2196,(R Z6654 u104 104),Z2196,Z2196⟩,⟨Z3355,(R (R Z7452 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5419 u91 91) u102 102),Z1358,Z1358⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6828 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3586,Z7633,Z3586,Z3586⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4918 u15 15) u79 79),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1581 96),(R Z5859 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u117 Z2783 117),Z7006,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3833,Z7800,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4116 u15 15) u79 79) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1091,Z1091⟩,⟨Z1981,Z6366,Z1981,Z1981⟩,⟨(R Z3075 u64 64),Z7243,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z248,(R Z4498 u102 102),Z248,Z248⟩,⟨(R u96 Z1217 96),(R Z5261 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2235,Z6720,Z2235,Z2235⟩,⟨Z3415,(R (R Z7488 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z509,(R (R Z4777 u78 78) u112 112),Z509,Z509⟩,⟨(R u96 Z1431 96),(R Z5505 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2671,(R Z6871 u104 104),Z2671,Z2671⟩,⟨Z3644,Z7668,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5990,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u117 Z2846 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3876,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4194 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1118,(R Z5081 u112 112),Z1118,Z1118⟩,⟨(R Z2028 u104 104),(R (R Z6446 u64 64) u128 128),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7292 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z330,(R (R Z4650 u112 112) u114 114),Z330,Z330⟩,⟨(R u121 Z1279 121),(R Z5306 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2272 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3495,(R (R Z7538 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4838 u78 78) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,(R Z5576 u114 114),Z1479,Z1479⟩,⟨(R u53 Z2722 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3726,Z7713,Z3726,Z3726⟩⟩,⟨⟨Z917,(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),Z917,Z917⟩,⟨Z1735,(R Z6078 u104 104),Z1735,Z1735⟩,⟨(R (R Z2910 u104 104) u128 128),Z7099,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4266 u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R Z5174 u112 112),Z1137,Z1137⟩,⟨(R (R Z2105 u42 42) u45 45),Z6534,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3257,(R (R Z7396 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4702 u115 115) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1322,(R Z5371 u126 126),Z1322,Z1322⟩,⟨(R u109 Z2438 109),Z6783,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3545,(R (R Z7587 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z605,(R (R (R Z4896 u78 78) u115 115) u126 126),Z605,Z605⟩,⟨Z1517,(R Z5743 u115 115),Z1517,Z1517⟩,⟨(R u117 Z2745 117),Z6971,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3784,(R (R Z7753 u64 64) u128 128),Z3784,Z3784⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z6174,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7171 u64 64) u128 128),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,(R (R Z4054 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4098 u15 15) u79 79) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R (R Z5025 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6306,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u57 Z3014 57),(R Z7221 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4366 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,(R (R Z5216 u91 91) u114 114),Z1180,Z1180⟩,⟨Z2202,(R (R (R Z6669 u64 64) u104 104) u128 128),Z2202,Z2202⟩,⟨Z3373,(R (R Z7460 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z446,(R (R (R Z4747 u15 15) u78 78) u79 79),Z446,Z446⟩,⟨Z1394,(R (R Z5458 u91 91) u114 114),Z1394,Z1394⟩,⟨Z2576,Z6836,Z2576,Z2576⟩,⟨Z3594,(R (R Z7642 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z773,(R (R (R Z4922 u15 15) u79 79) u91 91),Z773,Z773⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5865 u115 115),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u53 Z2808 53),(R Z7010 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3841,(R Z7806 u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R (R (R Z5048 u15 15) u79 79) u115 115),Z1100,Z1100⟩,⟨Z1990,Z6394,Z1990,Z1990⟩,⟨Z3092,Z7250,Z3092,Z3092⟩⟩,⟨⟨(R Z275 u78 78),(R Z4529 u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1222 96),(R (R Z5292 u112 112) u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2239 u105 105),Z6726,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3424,Z7499,Z3424,Z3424⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4792 u78 78) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1436,(R (R Z5525 u102 102) u112 112),Z1436,Z1436⟩,⟨Z2678,(R (R Z6883 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3675,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3675,Z3675⟩⟩,⟨⟨Z879,(R (R (R Z4945 u15 15) u79 79) u112 112),Z879,Z879⟩,⟨(R (R u96 Z1658 96) u128 128),Z6022,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2869,(R Z7062 u104 104),Z2869,Z2869⟩,⟨Z3880,(R (R Z7848 u64 64) u128 128),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4226 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,(R Z5088 u91 91),Z1123,Z1123⟩,⟨Z2033,(R Z6470 u104 104),Z2033,Z2033⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7319 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4670 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,(R Z5313 u91 91),Z1299,Z1299⟩,⟨(R u106 Z2284 106),Z6755,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3503,Z7567,Z3503,Z3503⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4847 u78 78) u102 102) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u125 125),Z5585,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u53 Z2728 53),Z6941,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3732,Z7724,Z3732,Z3732⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R (R Z4964 u15 15) u79 79) u91 91) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1779,Z6106,Z1779,Z1779⟩,⟨(R u57 Z2918 57),Z7119,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4298,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1154,(R Z5182 u114 114),Z1154,Z1154⟩,⟨(R u106 Z2176 106),Z6550,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7410 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4714 u126 126),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1329,(R Z5402 u112 112),Z1329,Z1329⟩,⟨(R (R Z2452 u79 79) u112 112),Z6795,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3550,(R Z7591 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u109 Z645 109),(R Z4900 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1526 u32 32),(R (R (R Z5838 u112 112) u114 114) u115 115),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6979,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3791,(R (R Z7768 u64 64) u128 128),Z3791,Z3791⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R (R Z4997 u15 15) u79 79) u102 102) u115 115),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),(R Z6210 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2950 57),Z7181,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R (R Z4061 u15 15) u79 79) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4104 u15 15) u79 79) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5036 u15 15) u79 79) u112 112) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6330,Z1931,Z1931⟩,⟨(R u121 Z3037 121),Z7227,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4398 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R (R Z5220 u91 91) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2221,(R (R Z6686 u64 64) u128 128),Z2221,Z2221⟩,⟨Z3382,(R Z7468 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z464 u42 42),(R Z4751 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1403,(R (R Z5490 u91 91) u112 112),Z1403,Z1403⟩,⟨Z2623,(R (R Z6847 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3606,(R (R Z7651 u64 64) u128 128),Z3606,Z3606⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4928 u15 15) u79 79),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u96 Z1637 96),Z5954,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2818 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3860,(R (R Z7817 u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,(R Z4142 u102 102),Z35,Z35⟩,⟨Z1105,(R (R (R Z5052 u15 15) u79 79) u126 126),Z1105,Z1105⟩,⟨Z2018,Z6410,Z2018,Z2018⟩,⟨(R Z3099 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z281,Z4540,Z281,Z281⟩,⟨Z1231,(R (R Z5298 u114 114) u115 115),Z1231,Z1231⟩,⟨Z2248,Z6734,Z2248,Z2248⟩,⟨Z3446,(R (R Z7511 u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4799 u78 78) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1447,(R Z5536 u114 114),Z1447,Z1447⟩,⟨Z2710,(R (R Z6900 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3684,Z7688,Z3684,Z3684⟩⟩,⟨⟨Z888,(R (R Z4949 u15 15) u79 79),Z888,Z888⟩,⟨(R u1 Z1674 1),Z6034,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2882,Z7072,Z2882,Z2882⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4238,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,(R Z5108 u112 112),Z1127,Z1127⟩,⟨Z2044,(R (R Z6491 u64 64) u128 128),Z2044,Z2044⟩,⟨Z3231,Z7343,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z345 4),(R Z4682 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,Z5336,Z1310,Z1310⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6764,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3531,Z7575,Z3531,Z3531⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4884 u78 78) u112 112) u115 115),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1499 u125 125),(R (R (R Z5691 u102 102) u112 112) u126 126),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u53 Z2735 53),Z6959,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3759,Z7733,Z3759,Z3759⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z4970 u15 15) u79 79),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1793,Z6126,Z1793,Z1793⟩,⟨(R u57 Z2927 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4026 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4309,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,(R Z5190 u126 126),Z1160,Z1160⟩,⟨(R u106 Z2182 106),Z6594,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3331,(R Z7428 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z398 1),(R Z4730 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,(R Z5407 u114 114),Z1337,Z1337⟩,⟨Z2472,Z6808,Z2472,Z2472⟩,⟨Z3570,(R Z7599 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z655,(R (R (R Z4906 u15 15) u79 79) u91 91),Z655,Z655⟩,⟨(R u96 Z1537 96),(R (R Z5846 u112 112) u115 115),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u53 Z2756 53),Z6985,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3803,(R Z7784 u104 104),Z3803,Z3803⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5001 u15 15) u79 79) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R (R Z6230 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7193,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R (R Z4068 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4112 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R (R (R Z5040 u15 15) u79 79) u112 112) u126 126),Z1076,Z1076⟩,⟨(R Z1948 u46 46),Z6350,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3066,(R (R Z7237 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u65 Z219 65),(R Z4414 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1211,Z5234,Z1211,Z1211⟩,⟨Z2225,Z6714,Z2225,Z2225⟩,⟨Z3388,(R Z7476 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u106 Z482 106),(R Z4764 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1416 u32 32),(R (R Z5499 u91 91) u115 115),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2666,(R Z6863 u104 104),Z2666,Z2666⟩,⟨Z3633,Z7662,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4933 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),Z5970,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2822 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3868,(R (R Z7826 u64 64) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4182 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R (R (R Z5056 u15 15) u79 79) u126 126),Z1114,Z1114⟩,⟨(R Z2024 u104 104),(R Z6426 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3103 u128 128),(R Z7278 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z317,(R Z4600 u114 114),Z317,Z317⟩,⟨(R u57 Z1248 57),(R Z5302 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2267,Z6740,Z2267,Z2267⟩,⟨Z3471,(R (R Z7521 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R Z5568 u112 112),Z1472,Z1472⟩,⟨(R (R Z2716 u114 114) u115 115),Z6906,(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩,⟨Z3696,(R (R Z7696 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R (R Z4954 u15 15) u79 79) u91 91) u102 102),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨(R (R Z2906 u104 104) u128 128),Z7086,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,Z3959⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4250,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1131,Z5114,Z1131,Z1131⟩,⟨Z2052,(R Z6510 u104 104),Z2052,Z2052⟩,⟨(R Z3235 u64 64),(R (R Z7361 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4692 u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,(R (R Z5356 u102 102) u112 112),Z1316,Z1316⟩,⟨Z2407,(R Z6773 u104 104),Z2407,Z2407⟩,⟨Z3538,Z7579,Z3538,Z3538⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4890 u78 78) u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,(R (R Z5703 u102 102) u126 126),Z1507,Z1507⟩,⟨(R u117 Z2740 117),(R Z6965 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3775,(R (R Z7740 u64 64) u128 128),Z3775,Z3775⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4975 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1815 u115 115),Z6150,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u121 Z2934 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4334 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1166,Z5197,Z1166,Z1166⟩,⟨Z2191,Z6634,Z2191,Z2191⟩,⟨Z3341,(R Z7438 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1343,Z5412,Z1343,Z1343⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6817 u64 64) u128 128),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3579,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z663,(R (R (R Z4914 u15 15) u79 79) u112 112),Z663,Z663⟩,⟨Z1566,(R (R Z5854 u114 114) u115 115),Z1566,Z1566⟩,⟨(R u53 Z2760 53),(R Z6995 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3827,(R (R Z7790 u64 64) u128 128),Z3827,Z3827⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5007 u15 15) u79 79) u115 115),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z6254,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z3000 57),Z7202,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4080 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4095 u15 15) u79 79) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1036 53),(R (R (R Z5022 u15 15) u79 79) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),(R (R Z6290 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z3011 57),Z7217,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4358 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,(R (R Z5210 u91 91) u102 102),Z1177,Z1177⟩,⟨Z2197,(R Z6661 u104 104),Z2197,Z2197⟩,⟨Z3357,(R Z7455 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4744 u15 15) u78 78) u79 79) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,(R Z5428 u91 91),Z1363,Z1363⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6829,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3589,Z7636,Z3589,Z3589⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4919 u15 15) u79 79) u126 126),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1583 96),(R Z5861 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2805 u102 102) u114 114) u126 126),Z7007,(R (R (R Z2805 u102 102) u114 114) u126 126),(R (R (R Z2805 u102 102) u114 114) u126 126)⟩,⟨Z3835,(R (R Z7802 u64 64) u128 128),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4118 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R (R (R (R Z5045 u15 15) u79 79) u114 114) u126 126),Z1093,Z1093⟩,⟨Z1982,Z6370,Z1982,Z1982⟩,⟨Z3086,Z7245,Z3086,Z3086⟩⟩,⟨⟨Z249,(R (R Z4505 u102 102) u126 126),Z249,Z249⟩,⟨Z1218,(R Z5262 u114 114),Z1218,Z1218⟩,⟨(R Z2236 u105 105),Z6721,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3417,Z7491,Z3417,Z3417⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4782 u78 78) u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1432 96),(R Z5507 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2672,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2672,Z2672⟩,⟨Z3647,(R (R Z7672 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨Z864,(R (R Z4938 u15 15) u79 79),Z864,Z864⟩,⟨(R (R u96 Z1655 96) u128 128),Z6002,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u117 Z2847 117),Z7053,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3877,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4198,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,Z5084,Z1119,Z1119⟩,⟨Z2029,Z6450,Z2029,Z2029⟩,⟨(R (R Z3179 u46 46) u64 64),Z7297,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4658 u112 112),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1280 121),Z5309,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,Z6748,Z2276,Z2276⟩,⟨Z3496,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1481,(R Z5582 u126 126),Z1481,Z1481⟩,⟨(R u53 Z2724 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3727,Z7715,Z3727,Z3727⟩⟩,⟨⟨Z935,(R (R (R (R Z4961 u15 15) u79 79) u91 91) u115 115),Z935,Z935⟩,⟨(R Z1736 u42 42),Z6082,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R Z7106 u64 64) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4270,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1143,(R (R Z5176 u112 112) u126 126),Z1143,Z1143⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6538,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7397 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4704 u115 115) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R Z5388 u126 126),Z1325,Z1325⟩,⟨(R u109 Z2439 109),(R Z6787 u104 104),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3546,Z7588,Z3546,Z3546⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R Z4897 u78 78) u115 115),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1518,(R (R Z5745 u115 115) u126 126),Z1518,Z1518⟩,⟨(R u117 Z2747 117),Z6975,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3786,(R (R (R Z7758 u64 64) u104 104) u128 128),Z3786,Z3786⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4993 u15 15) u79 79) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z6190,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2946,(R (R Z7172 u64 64) u128 128),Z2946,Z2946⟩,(R (R Z4056 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1058 117),(R (R Z5026 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),Z6310,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z3015 57),Z7222,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4367 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R (R Z5217 u91 91) u115 115),Z1182,Z1182⟩,⟨Z2204,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2204,Z2204⟩,⟨Z3375,(R Z7462 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z452,(R (R (R Z4748 u15 15) u78 78) u79 79),Z452,Z452⟩,⟨Z1396,(R Z5460 u91 91),Z1396,Z1396⟩,⟨Z2581,(R (R Z6838 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3595,Z7643,Z3595,Z3595⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4923 u15 15) u79 79),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1633 96),(R Z5867 u115 115),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u53 Z2809 53),Z7013,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3854,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R (R (R (R Z5049 u15 15) u79 79) u115 115) u126 126),Z1101,Z1101⟩,⟨Z1995,(R (R Z6398 u64 64) u128 128),Z1995,Z1995⟩,⟨Z3093,(R Z7251 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4530 u114 114),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u96 Z1223 96),(R (R Z5293 u112 112) u115 115),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2241 u105 105),(R (R Z6730 u64 64) u128 128),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3425,(R (R Z7500 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4793 u78 78) u114 114),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1438 96),(R (R Z5526 u102 102) u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2683,Z6888,Z2683,Z2683⟩,⟨Z3677,(R (R Z7681 u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨Z882,(R (R (R Z4946 u15 15) u79 79) u114 114),Z882,Z882⟩,⟨Z1659,(R (R Z6025 u64 64) u128 128),Z1659,Z1659⟩,⟨Z2878,Z7066,Z2878,Z2878⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4230 u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,(R (R Z5100 u91 91) u126 126),Z1124,Z1124⟩,⟨Z2038,Z6486,Z2038,Z2038⟩,⟨(R Z3183 u46 46),Z7323,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4674 u114 114) u115 115),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,(R (R Z5322 u91 91) u115 115),Z1300,Z1300⟩,⟨(R Z2293 u112 112),(R Z6758 u104 104),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3505,Z7569,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4852 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u125 125),(R Z5586 u126 126),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u53 Z2729 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3750,(R (R Z7726 u64 64) u128 128),Z3750,Z3750⟩⟩,⟨⟨(R Z966 u115 115),(R (R (R Z4965 u15 15) u79 79) u91 91),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1782,Z6110,Z1782,Z1782⟩,⟨(R u57 Z2920 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4302,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1155,(R Z5186 u115 115),Z1155,Z1155⟩,⟨(R u106 Z2178 106),Z6562,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3263 u125 125),Z7414,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z387,Z4718,Z387,Z387⟩,⟨Z1331,(R (R Z5403 u114 114) u115 115),Z1331,Z1331⟩,⟨Z2459,Z6798,Z2459,Z2459⟩,⟨Z3563,Z7594,Z3563,Z3563⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4903 u78 78) u126 126),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1527 96),(R (R Z5839 u112 112) u114 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2753,Z6980,Z2753,Z2753⟩,⟨Z3792,(R Z7770 u104 104),Z3792,Z3792⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z6214,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2951 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R (R Z4062 u15 15) u79 79) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4106 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z5037 u15 15) u79 79) u112 112) u115 115),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z6338,Z1937,Z1937⟩,⟨(R (R Z3050 u91 91) u115 115),Z7231,(R (R Z3050 u91 91) u115 115),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4402 u115 115),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R Z5221 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2222,Z6702,Z2222,Z2222⟩,⟨Z3384,Z7469,Z3384,Z3384⟩⟩,⟨⟨(R Z466 u42 42),(R Z4752 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1404,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1404,Z1404⟩,⟨Z2634,(R (R Z6855 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3611,Z7657,Z3611,Z3611⟩⟩,⟨⟨Z811,(R (R (R Z4930 u15 15) u79 79) u112 112),Z811,Z811⟩,⟨(R u96 Z1638 96),Z5958,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2819 53),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3861,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4166 u114 114),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1107,(R (R Z5053 u15 15) u79 79),Z1107,Z1107⟩,⟨Z2020,Z6414,Z2020,Z2020⟩,⟨(R Z3100 u128 128),(R Z7272 u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z302 u15 15),Z4550,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1235,(R Z5299 u114 114),Z1235,Z1235⟩,⟨Z2259,Z6735,Z2259,Z2259⟩,⟨Z3456,Z7512,Z3456,Z3456⟩⟩,⟨⟨Z546,(R (R (R Z4808 u78 78) u91 91) u115 115),Z546,Z546⟩,⟨Z1450,Z5538,Z1450,Z1450⟩,⟨(R (R Z2713 u114 114) u115 115),Z6903,(R (R Z2713 u114 114) u115 115),(R (R Z2713 u114 114) u115 115)⟩,⟨Z3686,Z7689,Z3686,Z3686⟩⟩,⟨⟨Z895,(R (R (R Z4950 u15 15) u79 79) u126 126),Z895,Z895⟩,⟨(R u65 Z1689 65),Z6046,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2883 u64 64),(R Z7076 u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4242,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,Z5111,Z1128,Z1128⟩,⟨Z2045,Z6493,Z2045,Z2045⟩,⟨(R Z3232 u64 64),(R (R Z7352 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4683 u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1311,(R Z5338 u126 126),Z1311,Z1311⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6767,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3533,Z7576,Z3533,Z3533⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4885 u78 78) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,(R (R Z5692 u102 102) u112 112),Z1500,Z1500⟩,⟨(R u53 Z2736 53),Z6960,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3761,(R Z7735 u104 104),Z3761,Z3761⟩⟩,⟨⟨Z970,(R (R (R Z4972 u15 15) u79 79) u112 112),Z970,Z970⟩,⟨Z1802,Z6130,Z1802,Z1802⟩,⟨(R u57 Z2929 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4032 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4310,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R Z5192 u126 126),Z1161,Z1161⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z6598 u64 64) u128 128),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3335,Z7429,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1338,(R Z5408 u115 115),Z1338,Z1338⟩,⟨(R (R Z2475 u46 46) u64 64),Z6809,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3574,Z7602,Z3574,Z3574⟩⟩,⟨⟨Z657,(R (R Z4907 u15 15) u79 79),Z657,Z657⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5848 u112 112) u126 126),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u53 Z2757 53),Z6987,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3806,(R Z7785 u104 104),Z3806,Z3806⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5003 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z6234,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2976 121),Z7195,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R (R Z4074 u15 15) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4113 u15 15) u79 79) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1087,(R (R (R Z5041 u15 15) u79 79) u112 112),Z1087,Z1087⟩,⟨(R Z1949 u46 46),Z6354,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3072,Z7238,Z3072,Z3072⟩⟩,⟨⟨Z225,Z4418,Z225,Z225⟩,⟨Z1212,(R Z5247 u102 102),Z1212,Z1212⟩,⟨Z2232,Z6716,Z2232,Z2232⟩,⟨Z3390,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z487 u78 78),(R Z4767 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1417 u32 32),(R (R (R Z5501 u91 91) u115 115) u126 126),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2667,Z6864,Z2667,Z2667⟩,⟨Z3635,Z7665,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4934 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1646 96),Z5974,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u117 Z2834 117),Z7038,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3873,(R (R Z7831 u64 64) u128 128),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4186,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,Z5074,Z1115,Z1115⟩,⟨(R Z2025 u104 104),(R Z6427 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3104 u128 128),(R (R (R Z7282 u64 64) u104 104) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z323,(R Z4604 u115 115),Z323,Z323⟩,⟨(R u121 Z1268 121),(R Z5303 u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2268 u42 42),(R Z6742 u104 104),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3472,Z7522,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4819 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,(R (R Z5570 u112 112) u126 126),Z1473,Z1473⟩,⟨(R Z2717 u115 115),Z6907,(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3697,(R Z7699 u104 104),Z3697,Z3697⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4955 u15 15) u79 79) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1718,Z6062,Z1718,Z1718⟩,⟨(R Z2907 u128 128),Z7087,(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z3967 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4252,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,(R (R Z5136 u102 102) u126 126),Z1132,Z1132⟩,⟨Z2055,Z6514,Z2055,Z2055⟩,⟨Z3237,(R (R Z7369 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z353 4),(R Z4694 u115 115),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1317,(R Z5359 u102 102),Z1317,Z1317⟩,⟨Z2409,Z6777,Z2409,Z2409⟩,⟨Z3539,Z7581,Z3539,Z3539⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4891 u78 78) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1508,(R Z5704 u102 102),Z1508,Z1508⟩,⟨(R u117 Z2741 117),Z6968,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3776,(R (R Z7747 u64 64) u128 128),Z3776,Z3776⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4976 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1816 u115 115),Z6162,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u121 Z2936 121),(R Z7160 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4342 u91 91) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1169,(R Z5203 u115 115),Z1169,Z1169⟩,⟨Z2193,Z6642,Z2193,Z2193⟩,⟨Z3351,Z7439,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,(R Z5413 u126 126),Z1346,Z1346⟩,⟨(R (R Z2480 u46 46) u64 64),Z6821,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3582,(R (R Z7626 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z664,(R (R (R Z4915 u15 15) u79 79) u114 114),Z664,Z664⟩,⟨Z1568,(R (R (R Z5855 u114 114) u115 115) u126 126),Z1568,Z1568⟩,⟨(R u53 Z2761 53),Z6998,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3828,(R (R Z7795 u64 64) u128 128),Z3828,Z3828⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5008 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z6266,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z3001 57),Z7205,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4086 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4096 u15 15) u79 79) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),Z6294,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z3012 57),Z7219,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4362 u91 91) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,(R Z5211 u91 91),Z1178,Z1178⟩,⟨Z2198,(R Z6662 u104 104),Z2198,Z2198⟩,⟨Z3359,Z7456,Z3359,Z3359⟩⟩,⟨⟨(R Z436 u105 105),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1364,(R (R Z5429 u91 91) u126 126),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6832,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3591,(R Z7637 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z758,(R (R Z4920 u15 15) u79 79),Z758,Z758⟩,⟨(R u96 Z1588 96),(R (R Z5862 u114 114) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2806,(R (R Z7008 u64 64) u128 128),Z2806,Z2806⟩,⟨Z3837,(R Z7803 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4119 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1097,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1097,Z1097⟩,⟨Z1984,(R Z6378 u104 104),Z1984,Z1984⟩,⟨Z3087,(R (R Z7247 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z250,(R (R Z4506 u102 102) u126 126),Z250,Z250⟩,⟨(R u96 Z1219 96),(R Z5263 u115 115),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2237 u105 105),Z6724,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3418,Z7492,Z3418,Z3418⟩⟩,⟨⟨(R Z515 u15 15),(R Z4783 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1433 96),(R (R Z5508 u91 91) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2673,(R (R Z6877 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3649,(R Z7673 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z869,(R (R Z4941 u15 15) u79 79),Z869,Z869⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z6006 u104 104),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u117 Z2848 117),Z7057,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3878,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4206 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1120,(R Z5086 u126 126),Z1120,Z1120⟩,⟨Z2031,Z6454,Z2031,Z2031⟩,⟨(R Z3180 u64 64),(R Z7301 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4665 u112 112) u126 126),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1282 u91 91),Z5311,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2278,Z6751,Z2278,Z2278⟩,⟨Z3498,(R (R Z7565 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4843 u78 78) u102 102) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1485,Z5583,Z1485,Z1485⟩,⟨(R u53 Z2725 53),Z6934,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3729,(R Z7718 u104 104),Z3729,Z3729⟩⟩,⟨⟨Z938,(R (R (R Z4962 u15 15) u79 79) u91 91),Z938,Z938⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z6098 u64 64) u128 128),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u57 Z2914 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4290 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R Z5177 u112 112),Z1146,Z1146⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6542,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7398,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4706 u115 115),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,(R Z5399 u112 112),Z1326,Z1326⟩,⟨(R u109 Z2441 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3547,Z7589,Z3547,Z3547⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4898 u78 78),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1519,Z5749,Z1519,Z1519⟩,⟨(R u117 Z2748 117),(R Z6976 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3787,(R (R Z7762 u64 64) u128 128),Z3787,Z3787⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R (R Z4995 u15 15) u79 79) u102 102) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z6194,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2947 57),Z7175,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4058 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4102 u15 15) u79 79) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z5027 u15 15) u79 79) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6322,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u121 Z3026 121),Z7225,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4368 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,(R Z5218 u91 91),Z1186,Z1186⟩,⟨Z2207,Z6678,Z2207,Z2207⟩,⟨Z3376,Z7463,Z3376,Z3376⟩⟩,⟨⟨Z461,(R (R (R (R Z4749 u15 15) u78 78) u79 79) u126 126),Z461,Z461⟩,⟨Z1397,(R (R Z5462 u91 91) u126 126),Z1397,Z1397⟩,⟨Z2582,Z6839,Z2582,Z2582⟩,⟨Z3596,(R Z7646 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4925 u15 15) u79 79) u102 102),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1634 96),(R (R Z5868 u115 115) u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u53 Z2810 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3858,Z7810,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1102,(R (R (R Z5050 u15 15) u79 79) u115 115),Z1102,Z1102⟩,⟨Z1998,Z6402,Z1998,Z1998⟩,⟨Z3094,(R (R Z7256 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4534 u115 115),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u96 Z1226 96),(R Z5294 u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,Z6732,Z2242,Z2242⟩,⟨Z3427,Z7501,Z3427,Z3427⟩⟩,⟨⟨(R Z543 u91 91),(R Z4795 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1439 96),(R Z5528 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2690,Z6892,Z2690,Z2690⟩,⟨Z3682,(R (R Z7686 u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨Z885,(R (R (R Z4947 u15 15) u79 79) u115 115),Z885,Z885⟩,⟨(R u1 Z1663 1),(R (R Z6026 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2880 u64 64),(R (R Z7067 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4234 u115 115),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,(R Z5101 u91 91),Z1125,Z1125⟩,⟨Z2041,(R (R Z6489 u64 64) u128 128),Z2041,Z2041⟩,⟨Z3211,(R (R Z7331 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z340 4),(R Z4678 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R Z5326 u91 91),Z1302,Z1302⟩,⟨(R u110 (R u109 Z2323 109) 110),Z6759,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3527,Z7571,Z3527,Z3527⟩⟩,⟨⟨(R u68 Z580 68),(R Z4855 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u125 125),(R Z5660 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u53 Z2731 53),Z6957,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3756,(R (R Z7731 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R (R Z4967 u15 15) u79 79) u102 102),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1787,Z6114,Z1787,Z1787⟩,⟨(R u57 Z2922 57),Z7128,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4303,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1156,(R Z5188 u126 126),Z1156,Z1156⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z6565 u64 64) u128 128),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3317,Z7418,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R Z4722 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R Z5404 u114 114),Z1335,Z1335⟩,⟨Z2461,Z6803,Z2461,Z2461⟩,⟨Z3566,(R (R Z7596 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z653,(R (R Z4904 u15 15) u79 79),Z653,Z653⟩,⟨(R u96 Z1528 96),(R (R Z5842 u112 112) u114 114),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u53 Z2754 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3800,(R (R Z7781 u64 64) u128 128),Z3800,Z3800⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4999 u15 15) u79 79) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z6222,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2953 57),Z7189,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R (R Z4064 u15 15) u79 79) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4108 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5038 u15 15) u79 79) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),Z6342,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3052,(R Z7232 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z214 65),Z4406,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),Z5232,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2223,(R (R Z6706 u64 64) u128 128),Z2223,Z2223⟩,⟨Z3385,(R (R Z7473 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4753 u78 78) u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1410,(R (R Z5493 u91 91) u112 112),Z1410,Z1410⟩,⟨Z2635,(R Z6857 u104 104),Z2635,Z2635⟩,⟨Z3613,(R (R Z7659 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1640 96),Z5962,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u53 Z2820 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3862,Z7824,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4170 u115 115),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,(R (R (R Z5054 u15 15) u79 79) u126 126),Z1110,Z1110⟩,⟨Z2021,Z6422,Z2021,Z2021⟩,⟨(R Z3101 u128 128),Z7275,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4594 u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1239 57),(R Z5300 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u42 42),Z6737,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3469,Z7513,Z3469,Z3469⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4809 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,(R Z5540 u126 126),Z1469,Z1469⟩,⟨(R (R Z2714 u114 114) u115 115),Z6904,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3689,Z7690,Z3689,Z3689⟩⟩,⟨⟨Z901,(R (R Z4951 u15 15) u79 79),Z901,Z901⟩,⟨(R u65 Z1698 65),Z6050,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2892,(R (R Z7081 u64 64) u128 128),Z2892,Z2892⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4246 u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,Z5112,Z1129,Z1129⟩,⟨Z2046,Z6494,Z2046,Z2046⟩,⟨(R Z3233 u64 64),Z7353,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4686 u114 114) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,Z5339,Z1313,Z1313⟩,⟨Z2401,Z6768,Z2401,Z2401⟩,⟨Z3534,(R (R Z7577 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,(R (R (R Z5696 u102 102) u114 114) u126 126),Z1505,Z1505⟩,⟨(R u117 Z2737 117),Z6961,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3762,Z7736,Z3762,Z3762⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,Z6142,Z1813,Z1813⟩,⟨(R u121 Z2930 121),Z7145,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4314 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R Z5193 u91 91),Z1163,Z1163⟩,⟨Z2189,(R (R Z6626 u64 64) u128 128),Z2189,Z2189⟩,⟨Z3337,(R (R Z7433 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1339,(R Z5409 u115 115),Z1339,Z1339⟩,⟨(R Z2476 u46 46),Z6811,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3575,(R (R Z7604 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z658,(R (R Z4910 u15 15) u79 79),Z658,Z658⟩,⟨Z1553,(R Z5849 u112 112),Z1553,Z1553⟩,⟨(R u53 Z2758 53),Z6990,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3823,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3823,Z3823⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5005 u15 15) u79 79) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z6238,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7197,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R (R (R Z4076 u15 15) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4114 u15 15) u79 79) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R (R (R (R Z5042 u15 15) u79 79) u114 114) u115 115),Z1088,Z1088⟩,⟨(R Z1950 u46 46),Z6358,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z3073 u64 64),Z7241,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z228,(R (R Z4490 u102 102) u114 114),Z228,Z228⟩,⟨(R u96 Z1213 96),(R (R Z5251 u102 102) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2233,Z6718,Z2233,Z2233⟩,⟨Z3412,(R (R Z7482 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z493,(R (R Z4772 u78 78) u102 102),Z493,Z493⟩,⟨(R Z1419 u32 32),(R (R Z5502 u91 91) u115 115),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2668,(R (R Z6868 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3639,(R (R Z7666 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),Z5978,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2835 117),Z7042,(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3874,(R (R Z7832 u64 64) u128 128),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4190,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,Z5077,Z1116,Z1116⟩,⟨(R Z2026 u104 104),Z6430,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7286 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4606,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),(R Z5304 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2270 106),Z6745,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3489,(R (R Z7530 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z557 4),(R Z4822 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1474,(R Z5571 u112 112),Z1474,Z1474⟩,⟨(R Z2718 u114 114),Z6910,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3699,(R (R Z7704 u64 64) u128 128),Z3699,Z3699⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z4957 u15 15) u79 79) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1724,Z6074,Z1724,Z1724⟩,⟨(R Z2908 u104 104),(R (R Z7094 u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩,(R (R (R Z3974 u15 15) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4254 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z5146 u126 126),Z1134,Z1134⟩,⟨Z2056,Z6526,Z2056,Z2056⟩,⟨Z3254,(R (R (R Z7387 u64 64) u104 104) u128 128),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z361 68),(R Z4697 u115 115),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1319,(R Z5366 u112 112),Z1319,Z1319⟩,⟨Z2418,(R (R Z6778 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3540,(R Z7582 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z595,(R (R Z4894 u78 78) u115 115),Z595,Z595⟩,⟨Z1509,(R (R Z5736 u112 112) u126 126),Z1509,Z1509⟩,⟨(R u117 Z2742 117),Z6969,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3778,(R Z7748 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4977 u15 15) u79 79) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1817 u115 115),(R (R Z6166 u64 64) u128 128),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z2938 121),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4050 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4346 u91 91) u114 114),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1172,Z5204,Z1172,Z1172⟩,⟨Z2194,Z6646,Z2194,Z2194⟩,⟨Z3352,(R (R Z7443 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4739 u15 15) u78 78) u79 79) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,Z5414,Z1347,Z1347⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6822,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3583,(R (R Z7631 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z666,(R (R (R Z4916 u15 15) u79 79) u115 115),Z666,Z666⟩,⟨Z1571,(R (R Z5856 u114 114) u115 115),Z1571,Z1571⟩,⟨(R u53 Z2762 53),Z6999,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3829,(R (R Z7796 u64 64) u128 128),Z3829,Z3829⟩⟩,⟨⟨Z1023,(R (R Z5009 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z6270 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z3002 57),Z7212,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4088 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28745 ok28745)
