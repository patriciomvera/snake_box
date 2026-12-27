import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35624 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 7674674288259443916838) (lf 90117)) (node (lf 125906229469349) (lf 7527082324569524437036) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091053) (lf 1035953265466703950) (lf 16980091053) (lf 16980091053)) (node (lf 134705812644005) (lf 7674638245168773726220) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1006739467) (lf 3359063) (lf 1153040264479834172) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 1035923578652573742) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047159881) (lf 1022399588314824718) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 1153040261392826382) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526761) (lf 139650191573046) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586579) (lf 846764697520144416) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 7674539171474529533974) (lf 1859795) (lf 1859795))) (node (node (lf 12684845197) (lf 1736839) (lf 12684845197) (lf 12684845197)) (node (lf 135801968320663) (lf 125358687682646) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087579) (lf 1044959920737026108) (lf 6376087579) (lf 6376087579)) (node (lf 141304358953183) (lf 1153049058291286042) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1138823) (lf 3457325) (lf 6936804530807277813808) (lf 1138823)) (node (lf 100616656707747) (lf 126455380754476) (lf 100616656707747) (lf 100616656707747)) (node (lf 17114325167) (lf 139652204839008) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288167) (lf 1153035863212032012) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000834017446539126980612) (lf 3277149) (lf 1153049061244076102) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 9298194936729743179822) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 1044959917650018318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484325) (lf 792721498568917012) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429659287) (lf 3473791) (lf 14429659287) (lf 14429659287)) (node (lf 12148170899) (lf 138550948364346) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109380) (lf 1022421580024102948) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 8560027923010472411158) (lf 2023543) (lf 2023543))) (node (node (lf 14966841505) (lf 983045) (lf 14966841505) (lf 14966841505)) (node (lf 94300641405253634983526424) (lf 983136) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 191323345518682) (lf 1022439175163199568) (lf 191323345518682) (lf 191323345518682)) (node (lf 17249059068) (lf 1153018272367902752) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1613957) (lf 3309881) (lf 7969930285327948841008) (lf 1613957)) (node (lf 3825541159) (lf 1135023665873649708) (lf 3825541159) (lf 3825541159)) (node (lf 117111747289283) (lf 8486529214475047567450) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454227529) (lf 8559964868217642598414) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9961593105863866925062) (lf 3408231) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189316623) (lf 8043699249423435006004) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 124809065988116) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 891809487940616212) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 95666572099630) (lf 5972959257) (lf 5972959257)) (node (lf 93091568007182266614972436) (lf 13690847308) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881991) (lf 1022439172344627238) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 1153022669743390742) (lf 16577650871) (lf 16577650871))) (node (node (lf 999903581216882830) (lf 112159112298572) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 94905178124558541550665754) (lf 17046683768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 720652908340871180) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 1153030366995988512) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3162439) (lf 8191291218610912624696) (lf 598033)) (node (lf 15637815465) (lf 119858445107246) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768159698950) (lf 1022399588180606988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007725) (lf 1153012773601722382) (lf 1007725) (lf 1007725))) (node (node (lf 10805715087) (lf 3375473) (lf 10805715087) (lf 10805715087)) (node (lf 105015105872015) (lf 9298185932829023305780) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 140754333909014) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 1044942872669356052) (lf 974947) (lf 974947))) (node (node (lf 1269907) (lf 12214255621) (lf 1269907) (lf 1269907)) (node (lf 34638441930775) (lf 15435874382) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 1022425979412856888) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566525) (lf 8560289131788860375062) (lf 8389566525) (lf 8389566525))) (node (node (lf 12013854883) (lf 119854821228551) (lf 12013854883) (lf 12013854883)) (node (lf 33539064504365) (lf 8486529206778466173004) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 6493947545257412608012) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 7674674287159932289060) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 8560136018197622521894) (lf 155655)) (node (lf 8412526037914533249156) (lf 8486313016404165951532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705591) (lf 1144040757645852750) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229092) (lf 7674674273965792755724) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403029131) (lf 3178841) (lf 1153035866567475262) (lf 10403029131)) (node (lf 26941055082509) (lf 116559910273070) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 1022408384407977998) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 738672804676943892) (lf 1663147) (lf 1663147))) (node (node (lf 945853788618670227) (lf 3219847) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 797232803100295312) (lf 1144014369366736950) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916691) (lf 1022425977802244128) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 6493974572352735019030) (lf 8389599349) (lf 8389599349))) (node (node (lf 12617777306) (lf 14630469639) (lf 12617777306) (lf 12617777306)) (node (lf 9076626847213796245654) (lf 138552827412566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 1022431477373730878) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358756543) (lf 1153011675298037792) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335435) (lf 3211569) (lf 1153022671488221232) (lf 1335435)) (node (lf 100617059360931) (lf 139649520484396) (lf 100617059360931) (lf 100617059360931)) (node (lf 13356277955) (lf 1135032464651026532) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 720654007852498958) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11610988683) (lf 3277151) (lf 8560289163674697580624) (lf 11610988683)) (node (lf 130303739076749) (lf 12080234548) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 124804904730644) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 999887084514967572) (lf 16980484269) (lf 16980484269))) (node (node (lf 118209782145171) (lf 11543085061) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 918836586081779770) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 1022431475628900388) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 8560036930209727168534) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819062927) (lf 16912449541) (lf 12819062927) (lf 12819062927)) (node (lf 833265998702641304) (lf 15301738596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332690034767) (lf 140751448006736) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 1153022670414479392) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3440955) (lf 8191327243009885143088) (lf 581639)) (node (lf 7046766629) (lf 98967723868206) (lf 7046766629) (lf 7046766629)) (node (lf 954875284410613892) (lf 1035953265466703968) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66528037642281) (lf 6125039686479826386958) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3178857) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 918833288083767348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364581849158054887438) (lf 1022401787874983958) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718383) (lf 1044931877552914452) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877015) (lf 12080685108) (lf 14563877015) (lf 14563877015)) (node (lf 101716973740197) (lf 13690994764) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 846773493613166640) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 1153024868766679062) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 158336117121048) (lf 119855693643854) (lf 158336117121048) (lf 158336117121048)) (node (lf 105016045559987) (lf 1026932871938031692) (lf 105016045559987) (lf 105016045559987)) (node (lf 139652943790294) (lf 936825693675880460) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260685) (lf 1153035864554209312) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3293511) (lf 1153040264211398712) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 11677925422) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 1022408384273760268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 7969786151448175050766) (lf 811083) (lf 811083))) (node (node (lf 11879456909) (lf 3482023) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 837769592691966006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 1022413882771505178) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 1044943972181000212) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 12482723845) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 17046683726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438467608) (lf 140749837197368) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224653501) (lf 1153011674895384602) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 55528894341157) (lf 8926396512) (lf 55528894341157) (lf 55528894341157)) (node (lf 1423171021246464044) (lf 1135019264605814860) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1876195) (lf 8191075021639542636556) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 8560145024297365651492) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 1153025969352065062) (lf 548875)) (node (lf 30239724216359) (lf 102266124582956) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325111) (lf 1026940576035799130) (lf 12819325111) (lf 12819325111)) (node (lf 1892455) (lf 7674692288364302270476) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3293529) (lf 1153035866970128452) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 981880382721572910) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 1022420479036063758) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 936831191234035732) (lf 8389533805) (lf 8389533805))) (node (node (lf 1243022086067363844) (lf 3441021) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1466419) (lf 14228602938) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1022439171941974048) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 7674566193072293806102) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805797007) (lf 786439) (lf 10805797007) (lf 10805797007)) (node (lf 31339772813353) (lf 126458467762266) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967331803290) (lf 1022435875822960708) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445881521099734106334) (lf 7674593220167616217120) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597603) (lf 3424565) (lf 8560145030894435418160) (lf 1597603)) (node (lf 6715398561535624495238) (lf 981879282807193644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14161600707) (lf 138552693194872) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 140747017977870) (lf 1908841) (lf 1908841))) (node (node (lf 13758505101) (lf 3490145) (lf 1153049062452035672) (lf 13758505101)) (node (lf 8707655931444491223180) (lf 12080382004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697860) (lf 124806381305876) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211047) (lf 936838887815544852) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910037) (lf 94565516541959) (lf 1677910037) (lf 1677910037)) (node (lf 31339638579237) (lf 102262098214970) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 140754334023716) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 7674638250666331865110) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966513807) (lf 17046683653) (lf 14966513807) (lf 14966513807)) (node (lf 101717040758936) (lf 15435956326) (lf 101717040758936) (lf 101717040758936)) (node (lf 69825498701903) (lf 140752387334238) (lf 69825498701903) (lf 69825498701903)) (node (lf 3416479) (lf 1153024869437767712) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3350935) (lf 7010609525898806263864) (lf 1630343)) (node (lf 11342766245) (lf 100067235512366) (lf 11342766245) (lf 11342766245)) (node (lf 1026937276964839556) (lf 138546787516512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608659625) (lf 8191075022739054264334) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 3309929) (lf 5435957263) (lf 5435957263)) (node (lf 97318524477583) (lf 1035926877187457076) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523156041) (lf 1022413882503069718) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510992464) (lf 140749836845076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 116560312565767) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 13691191372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1022431476434206768) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 7674728322658879438870) (lf 1040507) (lf 1040507))) (node (node (lf 1319065) (lf 8053702663) (lf 1319065) (lf 1319065)) (node (lf 105015911276715) (lf 116561923539020) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 140746883760140) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 1153043561135718432) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187973) (lf 3408207) (lf 1153025970828460092) (lf 1187973)) (node (lf 11611234467) (lf 8043699246124900122670) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 1022421578413490188) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 1153022669206519822) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 117659958689846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027423888) (lf 1022424877887946778) (lf 14027423888) (lf 14027423888)) (node (lf 2007251) (lf 1044949469739221012) (lf 2007251) (lf 2007251))) (node (node (lf 14698373275) (lf 102262634921991) (lf 14698373275) (lf 14698373275)) (node (lf 101717107957911) (lf 15302557796) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764505) (lf 891816086956720188) (lf 119311441764505) (lf 119311441764505)) (node (lf 1139548161054703804) (lf 8560081968405024210970) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274414894044227608580) (lf 126451891093511) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12685107381) (lf 1026938369496236110) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 7231862344203410636812) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 8560226089090658467876) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 8560226090190170095654) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 117659287601196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325179) (lf 125358553464928) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 1153029266142167052) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 8191291226307494019142) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 1135002771931267118) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448837) (lf 936826794463068174) (lf 5436448837) (lf 5436448837)) (node (lf 7315693613) (lf 792718200033984532) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517546404981246148614) (lf 3359103) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405347) (lf 125356808634426) (lf 3691405347) (lf 3691405347)) (node (lf 134704738771141) (lf 1022408385884373028) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549813) (lf 1153009475603660822) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819112087) (lf 15435874309) (lf 12819112087) (lf 12819112087)) (node (lf 66524279119913) (lf 139652607492186) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389402715) (lf 1022431477910601798) (lf 8389402715) (lf 8389402715)) (node (lf 9408965512754617893054) (lf 7674638256163890004000) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 303109) (lf 3178809) (lf 1153029268558086192) (lf 303109)) (node (lf 8486322024707295297670) (lf 94566053691436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953832472922519257092) (lf 1144031961552781398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243913) (lf 6493929531958414721038) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9961448974183116652550) (lf 3424613) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 12080578612) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 124807723646996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 140748628738068) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797333) (lf 11678031918) (lf 2214797333) (lf 2214797333)) (node (lf 33538661720085) (lf 963872581281824826) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511405016791359471638) (lf 1022424878693253158) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 1153018271696814102) (lf 17114783959) (lf 17114783959))) (node (node (lf 999887088542466190) (lf 112159112151116) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 34638710399003) (lf 983152) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364418639) (lf 6493893502061884063756) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 8560172043696106668064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598023) (lf 3227973) (lf 7674701319752812838968) (lf 598023)) (node (lf 11879653541) (lf 112161863598126) (lf 11879653541) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 1135032458745413732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638249640) (lf 1153011674090078222) (lf 15638249640) (lf 15638249640))) (node (node (lf 3288604689) (lf 3441003) (lf 3288604689) (lf 3288604689)) (node (lf 131403519221903) (lf 116560313122868) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192783) (lf 1022425977131155478) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 936853181466918932) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1270064574753816586) (lf 1035926879402246196) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1098981675520925860) (lf 14362001486) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076770979996205891734) (lf 140754334122032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 8191291199919214952470) (lf 2089211) (lf 2089211))) (node (node (lf 11208532131) (lf 14228062215) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150619963546) (lf 1135023668021133388) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288929) (lf 6789077436038792790028) (lf 6510288929) (lf 6510288929)) (node (lf 3326223) (lf 7674638258362913259556) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384593) (lf 3178833) (lf 8191291220809935880252) (lf 1384593)) (node (lf 12550791339) (lf 963865983540903982) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 1022439170599796748) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1153029266276384782) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 126456051843126) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 1022407286104293408) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1044957166320730132) (lf 2023603) (lf 2023603))) (node (node (lf 14698111115) (lf 1105998) (lf 14698111115) (lf 14698111115)) (node (lf 135802102669463) (lf 16913170556) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564376728) (lf 972880880249536572) (lf 14564376728) (lf 14564376728)) (node (lf 14093884496544902398014) (lf 1153024869035114522) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905692565667) (lf 138547391594616) (lf 125905692565667) (lf 125905692565667)) (node (lf 16980091067) (lf 1135026961187029070) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076771388835266596) (lf 1153011673955860492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277083) (lf 7674638259462424887334) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 8560118003799113007142) (lf 155653)) (node (lf 125906229502117) (lf 810742496161595436) (lf 125906229502117) (lf 125906229502117)) (node (lf 1135011022429913260) (lf 125352379449422) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108474179749) (lf 7969786150348663422988) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812045835) (lf 3424599) (lf 1153043563014766652) (lf 1812045835)) (node (lf 1417261) (lf 95665028448302) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1022401787338113038) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 1153043559927758862) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526737) (lf 9298077847537477845046) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 1022420480244023328) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 8559982887014198624278) (lf 1859763) (lf 1859763))) (node (node (lf 12684894349) (lf 14362001413) (lf 12684894349) (lf 12684894349)) (node (lf 7010591510958326464662) (lf 126458199326806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107586587) (lf 140754334220348) (lf 6107586587) (lf 6107586587)) (node (lf 141304358953151) (lf 6493992592248802672672) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335431) (lf 3522861) (lf 7674674293757002055728) (lf 1335431)) (node (lf 100617059377319) (lf 11543642156) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019321196298414) (lf 1035953272848695396) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 128108608413863) (lf 1153040261258608652) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797121270128132100) (lf 3342685) (lf 8191327260602071187536) (lf 9887797121270128132100)) (node (lf 103915728511117) (lf 102266661453876) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 140752723230734) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 828750296124751892) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782161559) (lf 3506559) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550856883) (lf 139650460008506) (lf 12550856883) (lf 12550856883)) (node (lf 134154714497220) (lf 1022424878559035428) (lf 134154714497220) (lf 134154714497220)) (node (lf 8523817079) (lf 6936723451720333836310) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111055) (lf 1089656) (lf 10403111055) (lf 10403111055)) (node (lf 11511308765289750265880) (lf 16912449632) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 191323345518668) (lf 1044959922079203408) (lf 191323345518668) (lf 191323345518668)) (node (lf 2105598) (lf 7010591498306157215776) (lf 2105598) (lf 2105598)))) (node (node (node (lf 122887) (lf 3326265) (lf 8191291214212866113584) (lf 122887)) (node (lf 7046766631) (lf 1026915280557473836) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 9298185953719744233562) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227497) (lf 1153003977508569102) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745239183) (lf 3424615) (lf 11745239183) (lf 11745239183)) (node (lf 34637904994319) (lf 918833286473154612) (lf 34637904994319) (lf 34637904994319)) (node (lf 43435743043599) (lf 124809468690452) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 936845484885409812) (lf 7449731119) (lf 7449731119))) (node (node (lf 5973155865) (lf 1035923580867362862) (lf 5973155865) (lf 5973155865)) (node (lf 93091568025196665124454420) (lf 14228750412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653084887) (lf 1044959919260631078) (lf 135804653084887) (lf 135804653084887)) (node (lf 66528306077753) (lf 7010609507207108591638) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1318945) (lf 1026932874152804428) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550600218) (lf 139654889193596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070935) (lf 738667307118788620) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 7969930276531855818784) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335897) (lf 3211591) (lf 8560226100085774745656) (lf 335897)) (node (lf 15637881001) (lf 11677728814) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 1022401787203895308) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 6789194530728616263694) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3408241) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 9371972909123995729972) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 1022405086678351898) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 936857579513495572) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 12214902838) (lf 1269899) (lf 1269899)) (node (lf 31339772698647) (lf 917582) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882073) (lf 936849884207251512) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389500989) (lf 1153043560464629782) (lf 8389500989) (lf 8389500989))) (node (node (lf 12013887651) (lf 125353251864672) (lf 12013887651) (lf 12013887651)) (node (lf 68723570860085) (lf 1026932873280389196) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 6493974566855176880140) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 8560118002699601379364) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 1153024869840420902) (lf 548871)) (node (lf 8412526040113556504708) (lf 810742498980167724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705583) (lf 1144052852273938510) (lf 69823216705583) (lf 69823216705583)) (node (lf 8707908163813707907236) (lf 8191183108030599725068) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 3211609) (lf 1153043563148984382) (lf 11476770955)) (node (lf 33538393350157) (lf 1135023666007867438) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 1022413881966198798) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 792716001010696212) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1243006692703223812) (lf 3375485) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 97318457409680) (lf 8486529194683838267446) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698602707) (lf 936836690067718176) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 6789122477532624715798) (lf 8121131109) (lf 8121131109))) (node (node (lf 12617728140) (lf 14630838362) (lf 12617728140) (lf 12617728140)) (node (lf 9076653869361651826838) (lf 139652339056726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 1044959920871243838) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310388959) (lf 6494001599448057430048) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597579) (lf 3260721) (lf 7010609521500759752752) (lf 1597579)) (node (lf 127005338427555) (lf 8043699245025388494892) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624713411) (lf 126458065191014) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 792711602964168718) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758472331) (lf 3318163) (lf 1153043564356943952) (lf 13758472331)) (node (lf 130304812884109) (lf 14228553780) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 124805307432980) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 1044923081459761172) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429905047) (lf 11543814188) (lf 14429905047) (lf 14429905047)) (node (lf 12550824083) (lf 981886979388588090) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 972867686110003236) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800679) (lf 1153012774138593302) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966546575) (lf 16912523388) (lf 14966546575) (lf 14966546575)) (node (lf 101717040857256) (lf 15301804132) (lf 101717040857256) (lf 101717040857256)) (node (lf 69825498701915) (lf 140754334384208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 7674692299359418548256) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3473723) (lf 1153040263674527792) (lf 1171591)) (node (lf 3825606697) (lf 954862088726413358) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878448541828) (lf 125351842578528) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807456308923179341512744) (lf 6493974567954688507918) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 3211625) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155307) (lf 9298077846437966217268) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465358) (lf 1022405086409916438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 140749299908628) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12416458905) (lf 12080701492) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 125358016593996) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1022424879364341808) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466033208) (lf 7674701301061115166742) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 158336117121040) (lf 119855827861582) (lf 158336117121040) (lf 158336117121040)) (node (lf 105016045559963) (lf 112158239735884) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338137) (lf 972854491231715340) (lf 6510338137) (lf 6510338137)) (node (lf 3293453) (lf 8560262115688654241824) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187975) (lf 3342663) (lf 8560289150480558047288) (lf 1187975)) (node (lf 3959791659) (lf 138550143057966) (lf 3959791659) (lf 3959791659)) (node (lf 126458200121478) (lf 1022413881831981068) (lf 126458200121478) (lf 126458200121478)) (node (lf 811051) (lf 8560081961807954444302) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 3539313) (lf 14026940557) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 112162400469046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461298454544) (lf 1022418280818081818) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111830139851395718072385586) (lf 140750776483860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111123) (lf 12483338298) (lf 14698111123) (lf 14698111123)) (node (lf 93696104703966975552176150) (lf 14363033686) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900403601495359512) (lf 855787289937690684) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609606975724) (lf 8560036932408750424090) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88253503491431971867082756) (lf 1035953267681312868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1423205656064114740) (lf 1135019264605880396) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1892579) (lf 8560009903114404757516) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 7674728330355460833316) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 8560181054193896308774) (lf 286739)) (node (lf 30239724199971) (lf 112161729380396) (lf 30239724199971) (lf 30239724199971)) (node (lf 140200551866551) (lf 1035947775290556506) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273252903) (lf 1153024868095590412) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3342681) (lf 1153043563551637572) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 981880383795314734) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 1022421578547707918) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 972859988789870612) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 117660227125306) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1044959918857977888) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 7969714098252183502870) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819112091) (lf 1106016) (lf 12819112091) (lf 12819112091)) (node (lf 66524279136309) (lf 14630649946) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 1022439174357893188) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445881521099734106302) (lf 8560036935707285307424) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 1153025970023153712) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 94564443078700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161633475) (lf 139652204839032) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 5903633721598635327502) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13758734477) (lf 3514795) (lf 1153049062854688862) (lf 13758734477)) (node (lf 8707709976289488486540) (lf 125356405981236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936861435992506508) (lf 124806918242324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523751535) (lf 1044925280483049492) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797335) (lf 1135001673023848492) (lf 2214797335) (lf 2214797335)) (node (lf 33538930286629) (lf 1135009369000886330) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 1022413883576811558) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7969786155846221561878) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966841495) (lf 17046741118) (lf 14966841495) (lf 14966841495)) (node (lf 101716906541208) (lf 15436021862) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909938767) (lf 140753059471464) (lf 52232909938767) (lf 52232909938767)) (node (lf 3514795) (lf 7674701306558673305632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 3547567) (lf 7674692312553558081592) (lf 139271)) (node (lf 11879653543) (lf 819750796135940142) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 1035953266137808996) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 8560009904213916385294) (lf 15638249700) (lf 15638249700))) (node (node (lf 2214731789) (lf 3342697) (lf 2214731789) (lf 2214731789)) (node (lf 131403519221927) (lf 98964100202548) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 846759199962005526) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 936852081955274772) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738707987) (lf 98962489376775) (lf 50031738707987) (lf 50031738707987)) (node (lf 1098981675520925874) (lf 138552156323916) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798002144061571270) (lf 936845487771353136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007707) (lf 7674737329858134196246) (lf 1007707) (lf 1007707))) (node (node (lf 1319057) (lf 138547391594574) (lf 1319057) (lf 1319057)) (node (lf 105015911211163) (lf 1026937276964044876) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 5903633720499123699724) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 1153049058693939232) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253509) (lf 3440975) (lf 1153029269363392572) (lf 1253509)) (node (lf 12550774955) (lf 918829987938271278) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 1022424876948422668) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1153024868229808142) (lf 1941731) (lf 1941731))) (node (node (lf 7674638256168252850316) (lf 3473779) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (node (lf 14027423888) (lf 1022425977399590938) (lf 14027423888) (lf 14027423888)) (node (lf 2007219) (lf 140751447654420) (lf 2007219) (lf 2007219))) (node (node (lf 12550627475) (lf 13691297868) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091751) (lf 15436775526) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564376788) (lf 1022425979681292348) (lf 14564376788) (lf 14564376788)) (node (lf 2089087) (lf 1153018271965249562) (lf 2089087) (lf 2089087))) (node (node (lf 95119098552483) (lf 1135033558861054054) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021045) (lf 1144031961552699470) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 7674584201973245181964) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 1153035864822644772) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1153035864956862502) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 119858310889516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 126458065109088) (lf 12819292335) (lf 12819292335)) (node (lf 131407277777095) (lf 1153030365653811212) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3473755) (lf 8560226107782356140102) (lf 1155085)) (node (lf 103915460059277) (lf 1144009971320225838) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 1022431474152505358) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 1044919782924828692) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777044238889312262) (lf 3383707) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12282405043) (lf 126456320278586) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109380) (lf 1022418281489170468) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443547861) (lf 6493992586751244533782) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966595735) (lf 15436144742) (lf 14966595735) (lf 14966595735)) (node (lf 66524279119897) (lf 15301640288) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389353549) (lf 1022435875957178438) (lf 8389353549) (lf 8389353549)) (node (lf 17249059068) (lf 7969786161343779700768) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 565253) (lf 3211577) (lf 7674737344151785357360) (lf 565253)) (node (lf 1384489) (lf 1135001672419491884) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 1026938370838528086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243881) (lf 6789077437138304417806) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9961593089371192508422) (lf 3457381) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 26941189349415) (lf 138550545711156) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027648652) (lf 124807857881108) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927759) (lf 828759092217905172) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410069) (lf 11678048302) (lf 3825410069) (lf 3825410069)) (node (lf 93089501971846011145191444) (lf 981886979791339578) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110882003) (lf 1022425978204897318) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783927) (lf 6936804516513626652694) (lf 17114783927) (lf 17114783927))) (node (node (lf 999903581619568790) (lf 112159246368844) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 33539064422427) (lf 16912449648) (lf 33539064422427) (lf 33539064422427)) (node (lf 12913153249393756520526) (lf 7674485122781442850828) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227913) (lf 7674737335355692335136) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204805) (lf 3260741) (lf 8560145035292481929272) (lf 204805)) (node (lf 12416524453) (lf 11677581358) (lf 12416524453) (lf 12416524453)) (node (lf 98531217785703672605851654) (lf 1135033558257041510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638233256) (lf 7305658328797149446158) (lf 15638233256) (lf 15638233256))) (node (node (lf 5436088337) (lf 3457387) (lf 5436088337) (lf 5436088337)) (node (lf 105015105904807) (lf 1144030865665278004) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843434513) (lf 1022431474689376278) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 1044939574134423572) (lf 974965) (lf 974965))) (node (node (lf 1270064576834265106) (lf 98964099989511) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1499191) (lf 14630469710) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 846777891659677752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 8560226081394077073430) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 138552693194759) (lf 11476967587) (lf 11476967587)) (node (lf 9224218816401005428890) (lf 981896875395989580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510223393) (lf 7674521151578461880332) (lf 6510223393) (lf 6510223393)) (node (lf 3178773) (lf 8560081973902582349860) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384601) (lf 3244369) (lf 8560226102284798001212) (lf 1384601)) (node (lf 11745452171) (lf 981880382318821422) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 1044959917515800588) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 1153030365788028942) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 12214730806) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 1022408385615937568) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 140752387293204) (lf 2056419) (lf 2056419))) (node (node (lf 14698373275) (lf 1736709) (lf 14698373275) (lf 14698373275)) (node (lf 105015642841255) (lf 17047388286) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564360344) (lf 999902478013808700) (lf 14564360344) (lf 14564360344)) (node (lf 14093884496544365527102) (lf 8560145018799807512602) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229436579) (lf 139646433427463) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685058221) (lf 1144034160575987790) (lf 12685058221) (lf 12685058221)) (node (lf 130307766132933) (lf 6494001588452941152268) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178785) (lf 8560081975002093977638) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 1153022670817132582) (lf 548869)) (node (lf 6641602578041397330052) (lf 954862088592195628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 1135032458745249870) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 8560081960708442816524) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812062219) (lf 3473751) (lf 1153049060572987452) (lf 1812062219)) (node (lf 33538393350187) (lf 1135002771931119662) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 1022405085873045518) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 1153049057485979662) (lf 2056395) (lf 2056395))) (node (node (lf 12013756563) (lf 3506553) (lf 12013756563) (lf 12013756563)) (node (lf 797232803100295312) (lf 981884780365332534) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698586323) (lf 1022421579755667488) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 1153006177068728342) (lf 1728691) (lf 1728691))) (node (node (lf 103364831690892) (lf 14362386518) (lf 103364831690892) (lf 103364831690892)) (node (lf 9076653869361651925158) (lf 14362214486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107521051) (lf 1022424880303865918) (lf 6107521051) (lf 6107521051)) (node (lf 141304358887647) (lf 7674584212968361459744) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597575) (lf 3457327) (lf 8191183127821809025072) (lf 1597575)) (node (lf 127005338443943) (lf 11543707692) (lf 127005338443943) (lf 127005338443943)) (node (lf 1597507) (lf 125358553563236) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 1153043559793541132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797121270329483268) (lf 3162463) (lf 8560262142076933308496) (lf 9887797121270329483268)) (node (lf 130304007577741) (lf 837768491972378676) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 140754333843470) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 936836688792256532) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159251) (lf 3539327) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 918836583800078394) (lf 12282388643) (lf 12282388643)) (node (lf 134154915848388) (lf 1022425978070679588) (lf 134154915848388) (lf 134154915848388)) (node (lf 8121147495) (lf 7305658333195195957270) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819062935) (lf 983047) (lf 12819062935) (lf 12819062935)) (node (lf 11511308765289616048152) (lf 17046683744) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 140751447810128) (lf 1826911) (lf 1826911)) (node (lf 2105596) (lf 7674674284960909033504) (lf 2105596) (lf 2105596)))) (node (node (node (lf 188423) (lf 3359035) (lf 8560226095687728234544) (lf 188423)) (node (lf 3288670245) (lf 1035922479812231212) (lf 3288670245) (lf 3288670245)) (node (lf 125908377182403) (lf 9298194960918998990938) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738601) (lf 7674539167076483022862) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11745222795) (lf 3457383) (lf 11745222795) (lf 11745222795)) (node (lf 34637770743823) (lf 8412634130898297126964) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232104501263) (lf 127558583386132) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718439) (lf 972874282441244692) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780631) (lf 95666572230702) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593222676) (lf 117661435084876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881943) (lf 140754334040102) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 7674692293861860409366) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 158331889188880) (lf 112159112495180) (lf 158331889188880) (lf 158331889188880)) (node (lf 94905178115550791936065562) (lf 981896874993238092) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587355) (lf 792710503452540940) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 8191291205416773091360) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3227975) (lf 1153035866164822072) (lf 598041)) (node (lf 8560118009301034123428) (lf 125356003328046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117661100425350) (lf 1022405085738827788) (lf 117661100425350) (lf 117661100425350)) (node (lf 909411) (lf 7010555459613533536270) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 3441009) (lf 14026940559) (lf 14026940559)) (node (lf 131404458745999) (lf 1035926877858742324) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192721) (lf 1022407285701640218) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 972886377069330452) (lf 974899) (lf 974899))) (node (node (lf 1532059) (lf 100063611633671) (lf 1532059) (lf 1532059)) (node (lf 34638307581975) (lf 983118) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1022431476971077688) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675347516) (lf 1153049058022850582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8338730055520019054755) (lf 125353386082400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860077) (lf 1035940072535146572) (lf 68723570860077) (lf 68723570860077)) (node (lf 811075) (lf 6789122472035066576908) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 7674692301558441803812) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 7674701309857208188966) (lf 155659)) (node (lf 8412526040113757855876) (lf 6863008545114027376684) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216672815) (lf 1135024768069632086) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003056068993060733092) (lf 8560117989505461846028) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 3227993) (lf 1153049060707205182) (lf 13624254603)) (node (lf 33538124849165) (lf 8043744282121173909550) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 1022418280012775438) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 828744798566531092) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97318457376912) (lf 112162668904506) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 1022431475360464928) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 7010483406417541988374) (lf 8121131061) (lf 8121131061))) (node (node (lf 12617777292) (lf 786437) (lf 12617777292) (lf 12617777292)) (node (lf 9076653868811560468630) (lf 14630518874) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 1022425980218163268) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140204310257855) (lf 6789149504627947126816) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335443) (lf 3309873) (lf 1153024870511509552) (lf 1335443)) (node (lf 127005875298467) (lf 918828888426643500) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161584323) (lf 126458065256550) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 936826793187508238) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552835723) (lf 3342687) (lf 1153049061915164752) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 117659824472116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 124805575901204) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 140748226035732) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7896026202252887867526) (lf 11543085063) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6863008549520194945170) (lf 102261024473146) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 1022435873675477028) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 6789194535126662774806) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966841499) (lf 16912449543) (lf 14966841499) (lf 14966841499)) (node (lf 101717040857240) (lf 138553766936676) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332690001999) (lf 1044959922616074328) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260675) (lf 7969840204539308245024) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3522875) (lf 1153043562209460272) (lf 1237127)) (node (lf 7046832169) (lf 8412526041208705155118) (lf 7046832169) (lf 7046832169)) (node (lf 1026937276495052932) (lf 1135032458745249888) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 6789122473134578204686) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731791) (lf 3228009) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510351) (lf 981883680853704756) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644899552838074382) (lf 1022407285433204758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722499121) (lf 936849882931986452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14563942553) (lf 918833289090400308) (lf 14563942553) (lf 14563942553)) (node (lf 134702591025317) (lf 126457528238156) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1022425978875985968) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543862660726840) (lf 8560145016600784257046) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1297089471455625232) (lf 8926265422) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399648939) (lf 1135019264605536332) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510338129) (lf 999876089398591500) (lf 6510338129) (lf 6510338129)) (node (lf 3326221) (lf 1153040262600785952) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253511) (lf 3457357) (lf 1153043562746331192) (lf 1253511)) (node (lf 3959808043) (lf 139649654702126) (lf 3959808043) (lf 3959808043)) (node (lf 1035945575395639430) (lf 1022418279878557708) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 614443) (lf 1153018271159943182) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 12214452278) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461164236816) (lf 846761398985261082) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023669) (lf 972891874627551252) (lf 2023669) (lf 2023669))) (node (node (lf 12550627467) (lf 12482723847) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730988573316399126) (lf 14631469146) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297584074776) (lf 882808887701962812) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153060609606975676) (lf 6789194537325686030362) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88255274378863047984037892) (lf 125351842578439) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1423205656064065580) (lf 138552693194830) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1859779) (lf 1153009474932572172) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 8560172045895129923620) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3260711) (lf 1153030367398641702) (lf 548899)) (node (lf 56628540203047) (lf 11543363628) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819325103) (lf 119860995489882) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798918) (lf 8560145011103226118156) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3359067) (lf 1153049061109858372) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 9298140893534214635566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 981896882577490058) (lf 1022424877082640398) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584194605) (lf 1044917583901540372) (lf 7584194605) (lf 7584194605))) (node (node (lf 10256632912558071889926) (lf 3506557) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 140748226584608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 8191075027137100775446) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966595739) (lf 15301910628) (lf 14966595739) (lf 14966595739)) (node (lf 66524279136297) (lf 14630715482) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 1044959921273897028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 6789194540624220913696) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 106501) (lf 3424567) (lf 7674728336952530599984) (lf 106501)) (node (lf 8486322021408760414342) (lf 1026915279751987244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8338874188302428700867) (lf 9298140915524447191126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 6051207674188580175886) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 126455917625396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 103360737280020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 936839987327189012) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410071) (lf 810743599498428462) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286613) (lf 116560715579450) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 846767996055027750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 8191147084731138834454) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966841487) (lf 17046683655) (lf 14966841487) (lf 14966841487)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 5534662810227242549260) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 1153025968949411872) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204807) (lf 3178821) (lf 8560136028093227171896) (lf 204807)) (node (lf 12416524455) (lf 102266258800686) (lf 12416524455) (lf 12416524455)) (node (lf 47834058006599) (lf 1035953266674679908) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542568) (lf 1153009475066789902) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3288473613) (lf 3359083) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155279) (lf 1135006070466002996) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 1022420479572934678) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 1044938474622779412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738707979) (lf 98965106982964) (lf 50031738707979) (lf 50031738707979)) (node (lf 1098979476296319140) (lf 139651667968076) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8191327264458147414166) (lf 1022439173015715888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007675) (lf 8560181045397803286550) (lf 1007675) (lf 1007675))) (node (node (lf 1335331) (lf 138547525812302) (lf 1335331) (lf 1335331)) (node (lf 9224227824150620029098) (lf 1035944476218802252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689952801) (lf 6051207673089068548108) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 6789194542823244169252) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384581) (lf 3457359) (lf 1153030368875036732) (lf 1384581)) (node (lf 11611234443) (lf 918829989012013102) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 1022425976460066828) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 8560145012202737745934) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 3506547) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 12214599734) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712272) (lf 1022431474957811738) (lf 1712272) (lf 1712272)) (node (lf 2023651) (lf 1044953867785797652) (lf 2023651) (lf 2023651))) (node (node (lf 14698111123) (lf 13691314252) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091735) (lf 1736816) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374647448) (lf 936852083230507068) (lf 119311374647448) (lf 119311374647448)) (node (lf 14093884496544902529118) (lf 8560117997202043240474) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 99517145063587) (lf 1135033558995271782) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685107373) (lf 1026940568519524430) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280644) (lf 8191093036038052151308) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195163) (lf 1153049058962374692) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 8560289140584953397286) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 11543511084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551833775) (lf 14228062304) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407277777063) (lf 8191291194421656813580) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887652990688889487364) (lf 3539291) (lf 1153035867104346182) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 1026916380069101614) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448781) (lf 1022435872199081998) (lf 5436448781) (lf 5436448781)) (node (lf 8389500973) (lf 140747823333396) (lf 8389500973) (lf 8389500973))) (node (node (lf 10256777044238822162438) (lf 3408255) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550840499) (lf 12483166266) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708356) (lf 846766896543399972) (lf 118761551708356) (lf 118761551708356)) (node (lf 16443547829) (lf 6789140491931134230550) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819112079) (lf 1089648) (lf 12819112079) (lf 12819112079)) (node (lf 11511025036863824265240) (lf 15435874400) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389402701) (lf 1022439174492110918) (lf 8389402701) (lf 8389402701)) (node (lf 17249059068) (lf 8191147090228696973344) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1155205) (lf 3227961) (lf 8560181059691454447664) (lf 1155205)) (node (lf 2751782949) (lf 981901278542774316) (lf 2751782949) (lf 2751782949)) (node (lf 11953940559313576148996) (lf 1135026961187078234) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500754985) (lf 7305586271203111387150) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723237347941498886) (lf 3539301) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 139650057355316) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784583) (lf 114355853721620) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927727) (lf 846773490995822612) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893717) (lf 95666571952174) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025198314593337380) (lf 102262098362426) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 936839988602601510) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 7674674279463350894614) (lf 16577781975) (lf 16577781975))) (node (node (lf 999903581619568782) (lf 981896877879017548) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 34638576050203) (lf 17046683760) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932669026382) (lf 1152999579327774732) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3260681) (lf 7969885240535582031904) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3293509) (lf 1153025970560024632) (lf 204817)) (node (lf 15637749925) (lf 14228504622) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821732469624815622) (lf 138001326563388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 7674593210272011567118) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3506539) (lf 5436219409) (lf 5436219409)) (node (lf 96218744414351) (lf 981883681256456244) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 1044959918186889238) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 140750239547412) (lf 958547) (lf 958547))) (node (node (lf 1270064576834265098) (lf 1135006071070359604) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 31339772796951) (lf 786510) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 1022420481854636088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 1153035863883120662) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 119855693693018) (lf 12013838499) (lf 12013838499)) (node (lf 9224227823600260169882) (lf 9298140910026889052236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 8559964867118130970636) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 1153018272636338212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 756688309946728580) (lf 3260753) (lf 1153035866433257532) (lf 756688309946728580)) (node (lf 12550758563) (lf 95663954706478) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 140754333827084) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 8560226076996030562318) (lf 1958091) (lf 1958091))) (node (node (lf 5570256915) (lf 3408249) (lf 5570256915) (lf 5570256915)) (node (lf 11215841098488869093392) (lf 12214796342) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151123) (lf 1022413883174158368) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 140753058463764) (lf 2056403) (lf 2056403))) (node (node (lf 10805797005) (lf 1736837) (lf 10805797005) (lf 10805797005)) (node (lf 105015642841239) (lf 119861129461846) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1022439173821022268) (lf 1794139) (lf 1794139)) (node (lf 115457101795695841518534718) (lf 1153030366593335322) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413531813) (lf 95669054717996) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971885) (lf 138546787385422) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132901) (lf 7231916387398939181068) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211553) (lf 1153018272770555942) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 7010609516003201613862) (lf 90119)) (node (lf 8412490009117514285188) (lf 8412526040109193527340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148527) (lf 1135033558256894030) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229124) (lf 1153018271025725452) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9597722763) (lf 3490135) (lf 1153030369009254462) (lf 9597722763)) (node (lf 33538393350181) (lf 981901278676992046) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 1022407284896333838) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 720658405899026452) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409704) (lf 116560447143990) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295916739) (lf 1022424878290599968) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 6125039690877872898070) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10738679948) (lf 14362001415) (lf 10738679948) (lf 10738679948)) (node (lf 9076653869361651925142) (lf 14362280022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 936853182742134846) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358887615) (lf 8560027928508030550048) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3178801) (lf 8560118009296671146032) (lf 1204363)) (node (lf 127005875314855) (lf 138550008840236) (lf 127005875314855) (lf 127005875314855)) (node (lf 4765294659) (lf 125358553628772) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1153049057351761932) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731940491) (lf 3244383) (lf 1153040265822011472) (lf 9731940491)) (node (lf 103915460010125) (lf 112162266251316) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 124804636262420) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 972865486348091412) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429642899) (lf 14228168711) (lf 14429642899) (lf 14429642899)) (node (lf 12282388627) (lf 918836585008037946) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 936838889090973732) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7674593214670058078230) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966546583) (lf 1106040) (lf 14966546583) (lf 14966546583)) (node (lf 101717107974313) (lf 126459138850916) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332690034775) (lf 140752723771472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 8560118000500578123808) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3391803) (lf 1153035865627951152) (lf 319495)) (node (lf 3825541157) (lf 1035922480349102124) (lf 3825541157) (lf 3825541157)) (node (lf 125908377247941) (lf 1135026961187274842) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 1153006176531857422) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 783705509597364358) (lf 3539303) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34637770711055) (lf 8486421107193269551156) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 17181925396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 999895880608120852) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 95665565057031) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447603) (lf 119860458373196) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 8560136009401529499670) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1297089471455625232) (lf 1135019265209892940) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 94905178124557991190806554) (lf 112156629123148) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587351) (lf 891789696731086860) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 8560226086891635212320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3260743) (lf 8191327247407931654200) (lf 598057)) (node (lf 1400875) (lf 11677859886) (lf 1400875) (lf 1400875)) (node (lf 126457193447558) (lf 1022407284762116108) (lf 126457193447558) (lf 126457193447558)) (node (lf 909355) (lf 7674638246268285353998) (lf 909355) (lf 909355))) (node (node (lf 10805715085) (lf 3457393) (lf 10805715085) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 102266795671606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 1022408385213284378) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 999907975236206612) (lf 811091) (lf 811091))) (node (node (lf 1794203) (lf 1135007170581987382) (lf 1794203) (lf 1794203)) (node (lf 93696104730989123407855654) (lf 16912449614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769369) (lf 1044959920468590648) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224719037) (lf 1153009475872096282) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1351717) (lf 126452897726560) (lf 1351717) (lf 1351717)) (node (lf 68723570810925) (lf 9298194953222417596492) (lf 68723570810925) (lf 68723570810925)) (node (lf 811043) (lf 7674566187574735667212) (lf 811043) (lf 811043)) (node (lf 3162391) (lf 1153024869706203172) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 8560145025396877279270) (lf 286731)) (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 105015911309487) (lf 119860995293274) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074083391570215076) (lf 1153022669072302092) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 3277145) (lf 8560226106682844512324) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 9298122879135705120814) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 846754801915494414) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 891795194289242132) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243022085866012676) (lf 3416479) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 97318323159184) (lf 12482887738) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134419) (lf 1022435873407041568) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 7305631311597431685142) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797015) (lf 1089632) (lf 10805797015) (lf 10805797015)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 1022431477776384068) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140203773386943) (lf 7010510433512864399392) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3375413) (lf 7674701315354766327856) (lf 1597587)) (node (lf 127005875364007) (lf 918828890037256236) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624729795) (lf 14228062320) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 1044913185855012878) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11611021453) (lf 3440993) (lf 1153043564893814872) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 124805710135316) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 792723697592205332) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 11543830572) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 1026922976333381690) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1044959919126413348) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 7231916392896497319958) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819030159) (lf 16912539772) (lf 12819030159) (lf 12819030159)) (node (lf 833265998702641304) (lf 139653278580836) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825498701911) (lf 1044959923018727518) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326211) (lf 8191201133424225517600) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1368199) (lf 3309885) (lf 1153049059767681072) (lf 1368199)) (node (lf 7046897705) (lf 810743598491795502) (lf 7046897705) (lf 7046897705)) (node (lf 8412670172895966150788) (lf 126451354222688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487591464) (lf 7674566188674247294990) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288473615) (lf 3260777) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155303) (lf 1026919677798498356) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1022408384944848918) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 1044936275599491092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14564139161) (lf 98965106835508) (lf 14564139161) (lf 14564139161)) (node (lf 846777897163571364) (lf 13691125836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609976533143) (lf 936845486160740400) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 1153025968278323222) (lf 1024123) (lf 1024123))) (node (node (lf 1297089471455625232) (lf 126452897726542) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399648923) (lf 981901280690257996) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510338081) (lf 1044912086343385100) (lf 6510338081) (lf 6510338081)) (node (lf 3162383) (lf 8560289137286418513952) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384583) (lf 3359055) (lf 1153049060304551992) (lf 1384583)) (node (lf 11745468587) (lf 918829986730311726) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 846753702403866636) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 8560117990604973473806) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 14228570166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712332) (lf 1022420479841370138) (lf 1712332) (lf 1712332)) (node (lf 2007267) (lf 999913472794427412) (lf 2007267) (lf 2007267))) (node (node (lf 14698111115) (lf 12483354682) (lf 14698111115) (lf 14698111115)) (node (lf 105015777091763) (lf 1736800) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987383320) (lf 1022424880169648188) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1153060609606910140) (lf 7674638252865355120666) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88255274414891845003001860) (lf 126451354222599) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916399665325) (lf 981902372551442510) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859747) (lf 6493992581253686394892) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 8191291207615796346916) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 8191291208715307974694) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 14228488236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866543) (lf 1135026967092887642) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 1153025967607234572) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3391835) (lf 7969930297422576746566) (lf 13624369291)) (node (lf 97318390292645) (lf 95665028595758) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1022425976594284558) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 140747554865172) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777027746147745798) (lf 3539325) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3959873587) (lf 12483035194) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 140754333990944) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549845) (lf 8560009908611962896406) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805764239) (lf 15301927012) (lf 10805764239) (lf 10805764239)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510305357) (lf 140752723673156) (lf 6510305357) (lf 6510305357)) (node (lf 9445881521099197104318) (lf 7231916398394055458848) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 172037) (lf 3522871) (lf 8560172052492199690288) (lf 172037)) (node (lf 8486322024707362447494) (lf 1035922479140945964) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1613893) (lf 9371927891819419615318) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 6124994650483552600078) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3391845) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 12080513076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 124807186710548) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584210991) (lf 1044926379994693652) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893719) (lf 819750798753185838) (lf 5972893719) (lf 5972893719)) (node (lf 31339638464533) (lf 8043744288718243676218) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1022420480646676518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 8560081966206000955414) (lf 17114783975) (lf 17114783975))) (node (node (lf 855771900466610318) (lf 17046757502) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 34638710399019) (lf 139653412798566) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825364451407) (lf 5903597691702104670220) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 7674728328156437577760) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335879) (lf 3195205) (lf 1153024871048380472) (lf 335879)) (node (lf 15637749927) (lf 837765194645454894) (lf 15637749927) (lf 15637749927)) (node (lf 56630687948871) (lf 9298194966416557129828) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108541542568) (lf 8560027918612425900046) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5435957261) (lf 3391851) (lf 5435957261) (lf 5435957261)) (node (lf 131404458762415) (lf 1026937275353432116) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434569) (lf 1022424877619511318) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 140750105313300) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1270046982567772170) (lf 1026919677798285319) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1098981675319574692) (lf 1736782) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571222) (lf 1044959919931719728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 1153030366324899862) (lf 2072827) (lf 2072827))) (node (node (lf 2617548835) (lf 125358553464839) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150620029082) (lf 116561923735628) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288977) (lf 6493929530858903093260) (lf 6510288977) (lf 6510288977)) (node (lf 3293455) (lf 6936768495413189017636) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253521) (lf 3490127) (lf 7969930291925018607676) (lf 1253521)) (node (lf 11745452195) (lf 9298077843139431333934) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 1022431474018287628) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 1153025967741452302) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 3539315) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688721) (lf 125356540198966) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027423888) (lf 1044959918455324698) (lf 14027423888) (lf 14027423888)) (node (lf 2023635) (lf 140751984590868) (lf 2023635) (lf 2023635))) (node (node (lf 12550627467) (lf 1089614) (lf 12550627467) (lf 12550627467)) (node (lf 101717107859607) (lf 1736824) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374647448) (lf 1022431477239513148) (lf 119311374647448) (lf 119311374647448)) (node (lf 14093884496544902529086) (lf 1153022670011826202) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413499043) (lf 138547391594608) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021037) (lf 119854821228622) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 8560027917512914272268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244315) (lf 6789194543922755797030) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 1153049059096592422) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 125355869110316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325175) (lf 138552693194848) (lf 17114325175) (lf 17114325175)) (node (lf 135805324288199) (lf 8560226075896518934540) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887797105876965343236) (lf 3244381) (lf 1153043563685855302) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 1035923579323858990) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 1022439170734014478) (lf 5167947789) (lf 5167947789)) (node (lf 7315497005) (lf 738678302235164692) (lf 7315497005) (lf 7315497005))) (node (node (lf 12282175639) (lf 3441023) (lf 12282175639) (lf 12282175639)) (node (lf 12148170915) (lf 12483231802) (lf 12148170915) (lf 12148170915)) (node (lf 134154915848402) (lf 1022420480512458788) (lf 134154915848402) (lf 134154915848402)) (node (lf 16443416757) (lf 7674584207470803320854) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966595727) (lf 1106032) (lf 14966595727) (lf 14966595727)) (node (lf 11511308765289750364184) (lf 917600) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 191321466421324) (lf 1044959921408114758) (lf 191321466421324) (lf 191321466421324)) (node (lf 17249059068) (lf 8560081971703559094304) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1351813) (lf 3277113) (lf 1153030368069730352) (lf 1351813)) (node (lf 3288670247) (lf 116559776055340) (lf 3288670247) (lf 3288670247)) (node (lf 11953940561512800755716) (lf 1144034160576036954) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642341) (lf 7674521152677973508110) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9961593105863934074886) (lf 3359079) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637904994343) (lf 918833285265195060) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 124808529051668) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 882802288551657492) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825475609) (lf 963865986829303854) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 1144016568389992506) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1022431475763118118) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 8560117995003019984918) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581619536014) (lf 981896878013235276) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 94905178124558541550665770) (lf 16912449656) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12913288357932668993614) (lf 675616911396077580) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3293449) (lf 8560181050895361425440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3342661) (lf 8191246182614638837816) (lf 335889)) (node (lf 12416589993) (lf 117659421818926) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848774) (lf 124803965157388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893027) (lf 8560036925811680657422) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3285391) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904783) (lf 1135006070466150452) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192781) (lf 140747555495958) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 936856480001851412) (lf 958515) (lf 958515))) (node (node (lf 10404369013426299748362) (lf 1135006071204577332) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 34638441930791) (lf 15301640270) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1022424879901212728) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 1153040261929697302) (lf 2072701) (lf 2072701))) (node (node (lf 11476983971) (lf 1035947770123173978) (lf 11476983971) (lf 11476983971)) (node (lf 1548349) (lf 1135019264605683788) (lf 1548349) (lf 1548349)) (node (lf 12986944728738332016672) (lf 1153003977374351372) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227925) (lf 6936804524210208047140) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138699) (lf 3342673) (lf 8191327249606954909756) (lf 1138699)) (node (lf 12550758539) (lf 1026916379263615022) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 124804099375118) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1153035863346249742) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795094032) (lf 138550679928886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 1022418281220735008) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 6493947550754970746902) (lf 2056371) (lf 2056371))) (node (node (lf 12684894363) (lf 1736711) (lf 12684894363) (lf 12684894363)) (node (lf 100617327796375) (lf 14362083414) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087635) (lf 1044938474623098940) (lf 6376087635) (lf 6376087635)) (node (lf 141304358953199) (lf 1153035864151556122) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125905692598437) (lf 98967589650476) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091061) (lf 139646433230926) (lf 16980091061) (lf 16980091061)) (node (lf 134705812644037) (lf 7305703363693911605260) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244321) (lf 6936804525309719674918) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p35624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30e40345201859a0b541ee51ff80d230e405251fd8082148a8fdc8e9117531f66ac8d31051231f23e7c043120e1f3c05d51f982920e228fbc6b90c291eee47c87bb00d147d643f81c710a2200a8e4c069239207aa8f9c8b9120224428f8c14700f90b3e1678232a3df15042a481bea3db22243f3c9070fcd473e0a591ce91df243c47786eaa3d747ac50883e313fd47ae1f283e715451ef63de8068a3d3071c8ebd1d70fd5479e1608531127d479644587dd92121f7261cd1d30f7130de3ff81ce982f16642cd8bd097ff03dc08b4bf397fe169c2d485ab17e52ffe60b8bff0b6630e25fdcc370b5a2fea890c5af0b622fba60fcb8d182f16d45bf4bd9982e307c2cb8bd88f8b44843e251e3923e20d64808834a3c31c4c8efc90111e323c4375488d91f222328eec7fb23b7241c3e751d9838e22348ebc8f90ffd4756462884aa3a724243e251d1829a473e076807ca39b03bc03e51cb808a1fa408b4bf18b3230424f2c5b50b6e2fc24f1c9e313ca01f28e4c8070f711ef63de810b11be1f82896c069225a223a8e3c88d11f221ea8e2c139038d470e02180350102032c05c81ef23831f4c404c8f9101146fe072807ca37b053c03e50c38eae430a8ddc50b08621192292c24503d5147628e86f10a49144e8d185930d16144c2888275237309c401951b7886210a428d51b582ca433e1fa90cea3670cac194915aa2d31d643649168a3631d6439b86c50f2546be3aa8409116144e63ad9138a35b1d5c89c48839202220a8a6c5050b19235633786d1229a235243bc8b310ed432635985b50e5a432289fc0f100f92136429884c918b23a446249198eaa102489f4777923221143a887770dca0efa8d5d0f1121546a636982f305d1469e33a8671083e42ea437c91b10dd469639586b90ee9468e34087010b25468622b8614a33f1104019519da16a466e12f83b2a33312342828592a32f1d7485f83db21820ca4195915ca32b0fe43ae87170f461db23f9c9070fe5464e4009191a25a01a285fc75d0d1209f413f90bea31f1ffc41ec8f91079463612e865891af235c4878870908322ac420518b8c46195a8c4c6b30ee9236e46d866ea30f1ce43c8490d8eba24342c751858eba05c42c8858f0d12243638283dc8f631ec4486518389aa1b528c0c323228d1ed63da890b0ec945fe22384b0a2f31aac8bc517d8abe147a8bdc27307ea45e605982b2912b246c44a477b8ea21dea8bbc7170ed945d635f877aa1d31d7487448b18e5e1de23d9c7b3116145ce1fa8306a2e31d74191841107ad45be283850900650c2e3ae84190f310c1e1858079060d156e3a0812b071915562ad86f70aa945b636087510e5e10343bb516b8ea21cac35c87768c33178c30c5169882e1e4a8b3c41d0f25459612b82510c11458e2f585ef046543268648774a2c31ed446a866ea2bf19bc485891b11a9225e4878896a2bb124c2488032a2b7123c2458032a1db1dd48768896a2b30fdc35482aea2af17b42f78032a2ab1cb42dc877490db23a4436515392421dd28a8c90d121e238a8a7d0c511c1453648d88e0a2971d443bb51498bd21c543508608a28f1d040958386a28b44d448c51438e0a1572461c90111850eb61d6866ea28302cc15a513f862e0efa89ec6630cda1b5415e84caa277142c3a085c3025615723bac7510ee944e638b876aa26f053c1d951359236242a412c8e9104944ce11886c7046944c602782310d8e2182897c3a300d220fc896c8df0f7944ae193870702060e1a894c42908cd0b4e027861d05a608ca893c041011a129c05a5125807e09440ec820886b30dd41d4434f869e1bcc1ac51238fba448648487fc82bb142c2c7415b82ba00340ad511f81a6071288ec31d07a9446e18d8386a17b1cfc85e51198a76150c3835117a22e3e541278f9ea22f092c1268fa6a22b44547e5847f1f854456240847d1f8d444e31190fe8c4b17ac312868aa223076410382050e3a0d4a887c1d9040d4436028910ca217442c7dc84771f8d4436217846487a70b6c1e981df0501442e23f847b1f6d442611f824d1f250aa601e82a9095a02d287fc04f21fd441e027825500f94416125839ca20709bc355848d0d15440603c806b21ff08d40188468a1fb3f4c87dc6cf1f9143e6151830ea1ef17ac3ac87370e0d43d60c18356900f2424403486184a2013c0ec82348cbf241c43041798cbe198c37583bf11e22404424417582ea05e401950f38a161d6c2ca849108cd43c648d8844a1df1d4418b872f078e436c3bb50ed8f622472875c12b03810f0e3a8840b0d8209b43bd90db0785434e2f087130d32434a303c5e90c0d43a61eb83d90de619e43b850e78fd623e43e950e58e821c1a871c75b091a164a870c7570d4e12343b886f10b25437e2218032a1bb17a4223860ea1af1c4434e83e70ec943463a890dc908f1d4486b87b51216434442387b1123a43763bc877b0db619743b250d187821b7c86850db923a43664878846a1af1d44422891907821b943bc50d5862a0efa869c1e90bf143461e186630ec9433e13983d8a19b0e4c3a550cb8f9e241c43c50c98cde24741d6c90f11ad0eae1d6807b0755431e18b83c4a18b246c48c50c38e2e1dc2860c5930e0a0f6a85fc5930a22144c01950bd8bd61b1c117862ea1771cec3cc50b98b5a121485bc457098d42d603b807b061d) (ReplayFast.packedGroup 6 0x18a293bc6290c5a19c4363916524ee08c2940c63124ff157c3a3527da28a1d9293dc1dd040949e607282eca4ef0764304527588521192939c50524e3111c291519f863e467c29143c18eca46ac1e0526f910e2372936c6c50e6e18bc314926b84ae196a934c4372439499e7e084bf1ca9499612b8230a4c710e442f8068a4c31a8438a876aa4bf1c2c2fa525d9212496e3a388bf917e23ea92cc8ef1239495e1c78350a39f1a848e75255829e15e2929c14f0af549461318654a49f1c2c31a8748a49b09cc1ed524b87e20f6a924c25f0751491e17682ef04ee08d2922c27907a920b63dc882d05fd490e1018350a18f431c85952018a0a111c28d51ff8f521f428fbc1190fce1eba8e7c7150c0d45fe351917ea3431b248c351678d461c6c223860691f3134c47c51418d4246b289ec5410af14446353876aa1f3142c2c650f38ac21d1a877c2610cb1435643990c9910614d2863d06d0e8a42ba860c42908d942e631a874697ff00d48ff45138eb6144a48dc7512191243e361913c8cc300fc88841798cc205e2484c7312341241e02890f292031d7486048ff881243ba47cc6bb217123de3ac916691eb1d7490048f38eaa4352476c04517fd23a62f191f6859f013c16748e784be473a292c0390a490d660a3835891bf1aac8a048b18ea222c2467c0e921f117d62f085f48c2b178c30a41ed807207b20f7c03903dd07ae01c81ea887700ec21d4439807610e221ec03b0879028601a80a0814700d4051409d806a027204fc035013d029601a80a48233011408c4117808a045a08ec0450239046e022811a822b011408a410d806e043205cc043017102f602180bc8177010c05d40c18086030205fc043017d086602382188437011c10d4217808e085a10fc047043d044601b8110887f00ec21f41f1807207c210ec0470439043e01b810e821700dc08548cd8eaa431a22dc04908b51176024845c88b3012422c44618092118222fc04908bd1de63a887788c2f178c30b481d921e207245bc90f116d1f0648d87c0917f246c45f4881923622023d6c8df0f59216e46f885a902b237c40a480b91be202a3e4c8df0f9122ce46f88ce9057237c41547d591be1f5243ec8df10f9219e46f88668f5723e43d5486591f2233242cc8f910b1204e47c88128fd723e43f547df91f21f7a429c8f910c920de42988369047214c41148879166221a46dc8e911b5234e47488e69173240447f4831920220c2456c9011171214642888ac91472144451485f90a2217a468c85111a5224e428889290ff214443f486b90a221aa455c8ab11a1213e455884e905b22ac41648179156205a406c8ab10191ea648487a890af242442b47f592121fd23d3c9070f4d229648388a4901f241c40746eb91ee1baa46ec8f50dd5236647986ea8f8323b4375466f91ba19ba3dfc8d90cdd01a63e080688f731efc03447b78f7201a23d7c7b700d1005e3d780168f5b1eb400b47ab8f56005a3d4c7a9002d45d63a89174877f1d541df43c78eaa0f1a1e0c75507810f163aa83c48efb1d443be45898ea616222fbc5e10bed17e62f085f8a4530144914517b8d5645ea8ddc0512375433e3ae90cea36b1d748da51878eb2461a169c25305a544c61289130a267013c89951778eae45da8b2c5e922c944a60289128a2b309cc8ac51558d7e45520aec75b02b944763ae911ca21f094488743d3812a0f4a889c25722250aa607582a8a483098c32c4231809e08c2119c04f046508d602782348473013c11c446d80a211b2233c05108cd1196028846488d7014423547958eb21e523c9c7590f251e5e3ac87968f231d643c847998eb21e6285dc759217508de0278236840f00fc10345918eb616422c7c75b0b1d0f763ae83dc8b2b1d6c2ca458d8eb616322c9c75b0b2545363ad914c8edb1d5c3b641e58bde079221ac5ed0869031e02580c68c5f17ac317412d809a04b205ac03d016918262f486088c1b17a4306462d8bd618b2315c5eb0c5518a62f58628840b00fc102420d807e0832104c03f0411082e01f820a88970104225444980821122227c041089d1136020844c88a3010422843d58eba0f521ebc75d07ad0f663ae83d887b71d741ed50d78e9e435a305c5e90c15183e2f4860e8ee31d5c3b8476f8eae1dba3b5c7570ed546663ad9198a42b00fc90a51a38eb6468a8b1c04f22c5235e46b866ea47f0a2c1438df88f4f1e9c00b523d81b203747d2409381261a2a91dc745214d48e680f86cf203548de827904b0e8a40a291acbbb14d60bd4513446988d217b42188706a4671c1c084922ca4631a0c13f827d0e0e48be286850f006548b634186810132455a915c18d0312022405a5229885e119a913c04b009e0baa912c69903d20a42911c3230822156a910c0510aa9487e24284d30995486690d9218a43b140c290521b8b6216ac5fc521997fa16dc61e5217829e0ea290ac06f00460822909c04d009e0e323dac74f0f69484686288b4a41f178c35e8733042a185a3bbc74f0eed44be09d912ea41b1c3c34b87658e9e1d92419c33d052220cc410c8e9104144d61c7834ea1ab09b486a47778eca44d43bb487591d221d2422c5b50ee91ed63da8844a4170cb438352098eaa09b420383bea40f0cf445dc8bb11d220ca40fc8b91202207a902c825109523c648084f911e1480e11e8d429873)) (q (ReplayFast.packedGroup 6 0x17cc4eb534187020dfc383843108d943fe03d846d21fe10c41c09340a84b095411a5423808e39840248e7b194a328c2ee85d31cfe3a0c99c854f08d600bc21886270e0e0dfca10c12d00ee13d2a0fc1d90409507638b91108a6b13ec29a52658c5e4994314541b8c1e0974303541989be136453754178d46110c30754158d560ad29e4c70b2791504e07480f109695046026804b0381503e2468590a81b13ec2c4540b8e5e452aa04c7d50ff14b4e28192d2a80f49f43ba49098bc62422834c39320d1162e382858b217e0f72a02c6150e8e114c2af8552a4bb1ad42f1863724b922fe2f186370e9222fc48454039226234c36848458e5a2112a00c7bb186d4ffe35282b2a7fb121426353fb8c7e1d1a993c27104ea4c9a9fcc84d124a452a86ec71b21b94fde9e385f69053035417e809d23a620a29fad3c70e8d4fce8a58667077d4fc63a493ef917223929f6c73d0c510f5619183d491b307a446c91fb0bed4fae46d88d8a7d323f43a453e784ba08329f2c875098d4f8e3ac873b27c30c6c38353df8d661a4c26f86d0a7bb09ac1df53db83b208c2463c6b30e4618fc463914aa7b31234248844aa4af248448f91fb117217dc3a481e724ad4ef69de8920a7af22dc4715303a606247a9eac63f0bee4f4e9e38748a7a3111c9e7c51d279b148c9e5c5030af14f2631f85f4a78f22dc47e53c5904623aa9e1c32106a54f0628292aca77f18cc2fa53bd91a61b4a95ec71107c61d928a7d14f0ee9483e0b8919894831a9495e48c7a29e1b4241bd20f042a231c41b836c947f107c0964a3d947e28f42cc8a40a7770b1c10b41eb866e07aa9dcc12d0203040c0808706a76f21ac3ec53b58d8e0ba29d9d3950f5d4ec607b810c897712ec33b84b2a3eb036c8fa84e6a75f0ca413e83daa75b04349d5c39d275321043f153a788de109c0858a7b08714e963098218a74700a4018844b016a1c6c9d0c1f9273f1a94304539d895613c29cdc0db186d4e66003809ea72f051c12a8377075d4e563f38114a58315cc2bd807b258219629c9c03501ae1eba9c8c5fb0952112a9c7c61b08cd4e360698035008a03dc3de538b8cf21a2425b5389829603849855387a3b215a29c2c42708714d5e3628798900b4d5c40247cd8872217c3e653838cb24e0603d8578a6ff40fc2628e6ca6fb01dc2bc537b81d613d2970c07b25c14de608a8013042d4dde282937582ce163a9b9c48d22994dc637686f70a3d4dbe36484210f2d4c76338867d096d2a362c0931c94f7217c3f24a7994f2169c2d68a7a94f32a342d48a78a6db1b3c859536b80f213d29b4c4750f754d9e07884f4a2871d0409591430ab54d9639f86c7045e18aa9b1c6a926c31c643b8535f894a12b4345438b848e00e4022813523210e0e1c586f907054d76131865aa6b704f407b853102310e860eb805d00be205c420880d04360e8431a81eea6b3145c28c8706a6af203c10c530781be4c1a9aac7df0fa54d4e301844ca6a30414383534f81ee042a9a6c6570e7a15e29a5c60104114d26301865aa68f0194030806703d620343f187cb268b0434006809ca67f0194030800f00264cfa9a1c54924e90de61bc83710e0d4d061bf8706a67f027499ed2e302154cee07c810a91531f5445453398a9e119299bc7e90fba042a99ac00d013d4cce07b810b0fb61f9c476533180ca019c0f78111265f20343f1531f81024c7a996d1d30fa14cae5d28b550b3a2f0a994cba116a216745df52e9821a4ba408b5327864200ca992c4290ab94c8e030806705160bf298fc0bb263e1f42990c0fb02b2045c3f587f6a63f474c04f531d810602740ac87f30f854c6e38186f507114c6637086e9262f452c98ad0db077d4c4e12c8208a6231c7c1a98357261f096c103530d83ae07bc10d85f10c22195a985c04100f94c268f58abb144e0f845905307810e02d2982cbb518361664609530391721d22482c887120914d639385610b4e14d283fd07f20ee17547d653018f8223ea8f9d1f30be94bfe37283bea5fb03ec08a52fb819e03347cc52f9810a02ea619c0db01a2392a56dcc330e1a2b6a97bc7050aad4bd645c891ea5e7075c0f552f1853e081a977c041007a12d2976c6f307b54b7e19192dea5d70434974c7dd0fd14b9e360877ca58b09e496252e58492464296bc41704f245a437c83dca5ab0c8c20992d525ad4b8e3e487e0a5c301dc18652df881e4b7613c83dca5b71c8c3bc5231a4620f5296cc22f07192cc6189836896532cc42698b28a5af1cec2098792a5ab19fc1ee52d38e3e1c1a968c1e90e2617da967c3e311e523de39d86c911ed4b3639291dea5970c9411952c983d20cf2963c20306ad4b161f8911ca5770fc495d44cd89121b0c26652438e3a490a961c71d0c0d4b0639e862ea57f080c1a752bd8406182295dc31d07ad4ae638f8520a56f18c431552b591721d2a959c7c11215464e8c981c4a56301ec2bd52af8cca1dd2956c71f0a3d4aae38f8352a553052c1d852a78882146a952c31d06a54a8e39c8798a49b0fd492652a18fba1eda94fc2030d4a183a94ec0770af5465e0b89196a5371234942529982e2438a94bc4010ee14a560a68578a52709cc1ea52918cc60f1a947c31d0e0d43a61fc90e8a51b09cc88e528ba29a19dc89c5289885a1122943c7370d8a1e42942c6ab016612da941c63108a6) (ReplayFast.packedGroup 6 0x50f415954578d9e3432a2accab027a343a94bc6a90dde4a5a611c6371845514e24d80d7014951463098ad0a89f0cd409d810ca89b04c4a25c0f7022951261af839ca86718dc5d34be58c662f92a17d42f1b2a11dc6d15203a866480c697544786724bca660c14102723302a22c7e10215510e01f803d05695106069943f81060272a1ec5e90bde4c4aa1dc0dd019e326aa1cc19f05e132dea1c8cb7066632b2a1cc335066e347aa1bc357075550ce12482431a3150be23f847b1b1d47260eb91c8a84f509c3db542981a6036c63b53458fba4d12a13c7dd0221508e01b803b19714e7604380c69a6734cc6ab823f1a8534ce12682431a654d063f68116985b236c42583c4984f01e403b83b2918f1a3c4634bd5984e18cc6164bd397ae2f5431a8bd2a3c7045c8f68568a34318cc5d94ae58c6a2b928c5c0cb232145ae8ed80b8a25b1f140e34c4fa72a1fea4b8c5e90bde25c2625cc4b189218fc6274c4b8c6a18dc6254ceb99d6339419b8ca8a20317cc68350ff8266045a59dc85b0fd92ce637a87010bd617b42338558966f17a42f7825d0411290612e82b093f717ac2f6854108d927c66978cc5066e359a4f0c5c713b74df427a49d981d64e724e8c0eb09e125c612d820892cb33fc67c83371955256e0d882f092af17a42f5807b0ca923fe20086278e2a1dc22ffc6b30e46452a2b5c71d14810d362da85ab1671089e59b85af167500b6022802d1c850896896856880b31ee4420910480af19c433c82ec805b328c65280471cc2012473d802d0c4e256c0808623044a0d3447f80571d02251c1bf822726b2181c30686a5283d015e47f85f1044a011c73093971ce2328c65280491cf600b4313895b0202188c742861100aa016402b87450c9a23444598843111e15ac2ff812d06b60e8a47fc225008e39849cb8e71009239ec01686231d0a449472c895711fe3a024abc0471cc208948928e59194632940248e7b005a189c4ad81010c463a141a6894706fe255a4adc0491cf6011c730802d0c463a143138225069a329465186f30e364e5c8928e711cb223fc7408957a6b2255c73c402d844a0d340238e61009239ec0268ca5194600b41c0837f06ee39c44ad854928623a0438d912512ca396447f8e8492b739c40238e61009239ec8608e7912b61c6c8928e5912ca3a144abc5f30ada255a4b2c2570cad256e0248e7b194a11a24a8d125283e249e3528606805b011c73080491cf632946518927046a00b40f08951286243fc0964951809239ec0238e61124e08d401689471d02218472c8225069a1c6c9cb8e7111fe195c7424947829215240964927808e39844308e59009239ec03d89271d021524236802f0259249e0238e6104aa39c412b8e85044a23fe3a2895b0adb0cdc7184225869a011c73080491cf6044c6528ca30e3e249c2a7854928623a04188837f03c20c7411282350472095c12a91a11d0a39c43a2896512e227ec4f8872f08120db48f1916a844b328c65280491cf60d3438f892728620c740238e6106fe1524740854f1d06188c9438e850ada09541128e710e8a25944b889d113f6251c13685b70d7e23fc4f0815102b915b60248e7b008e39843118e85069a249c38f85491d0215b472a9341285d249e1a6871f008e39840248e7b194a328c4d28927028e052487f8e711d02188c3a28e84924f0d3438f80471cc2012473d8ca51946509c1c0837f0e0e141c23245ff80aa01640a281491caa3a04a11856e8ad7012473d805500b2149c2a4856b1d010d360238e61009239ec880834d06ee39c449394331d021c740238e61009239ec8c585fe924f012473d892728663a02493ce31008e39841a683771ce244040238e6112a20cdc72c91250c0217fea148e84869b44040248e7b069a152474089271cf250ac38e85ff28723a12493ce31009239ec1a685491d02153c74185272202011c730892713b62544a1b89d90be2449472c8337272e39c2a1bc04d0ba6174472a8e7f028a03bc03e910704a239c419b8e5893b7149c005800900aa01641978719021a276c3f087e510b6224c21c859d0ad1462e12b918aa85710a422649d98016015402c8569087a275e42d888e869b50dc74080491cf6011c73091131d0a0d34096814728550d36880802f28721c742268e7913b2275c3a285f31ce20d3472c5439808e39849cb942aa86f05242bb5101809239ec8809433829215242bb5427825a00bc080862708d944060238e612202095412b8e71284e3a029a0c0471cc20ddc0a283b0a2034d0472a81451d02011c73080491cf63294651943301de39fca1b91010a9e3a0c2e88990a20304b48808627020150de1c0837f28621c1ca1ac43108c950ce9a08e55028a0134493807ca84f509c74254318a9a154438353419d02011c73080491cf6329465193410a9a1544383837f03c215b411a825704aa3a14a17ce71284f1d144d2456d809239ec2938e812846011c730800900a601543118e850ada1d147389397065e38c48ecc1cd0ffa1f74086456d80a6015402c91d90ad94d067409423008e39840248e7b00a6015402b93410c46189c742942706b60ddc7388745074650b641e8c36a84f328c65280471cc2509ca15ce7128531d144ec5427828e4e5c096832102061c1a9a0c0471cc2012473d8ca51946430473c934110c2444c72c860d1d0a))) (q (q (ReplayFast.packedGroup 6 0x55861f3826905ea435c91289179046245a93ed27d22954b3e95e91ab259d4f7618a83e127b9308e31f8c22aabf0e4c3948748a61b08f498646198bc61862a45c139291548c63ae92308a271a44289549788de525aa2ec06f28b900160248004a8cb04e4a3253ad82764eb292ec73124b94f4638d93d088d3014423453f98e5e4fe213ac3fb04e94d1e2409346a983034ca6051e981f647a22dec0850b792cee2398b3aaa0b1c8ca8254eb81a253aaaaec5cf29690d3609981c6844f0d34113538d82664e32aadc71d24e120de3998836a633199498c52738e3649ca330c2510cc1499618b926488271b14209554582925512a9ec4732a7954c609d9530a39b01348e65473827651caa76c0d129d951fe068947ea90b0344a42461d84ae1872a3ac13728e9511e11e9446aaa304e4085531f81964c7a9c4c26327114e9612193a483d7091c0f5524f8e4a493a47fc6a311fd553639b9550aa8f03a4aa655358292551aa6bc25d29ad547e12e9534a6c30ffc9b0534b84ba4d2aa48c25b2921535612e9348a8db098c90b545984ae5352979c23d25e54f2634793c8a5f71a8447f52f18ce65162484c6bb1211480612c92f0a2d7034497d4c3381ba30ca476c71b240123a609888ec919f1cac47442cf84a60b3a413c25f119d0bfe06782ff22d6209a9edc25127b502460718090805b010c016539d81be4e729abc73726ad4a7e38e929ea8171a9c861513183b244c2887c03f221d4fe620493f9123149961358409077d104e39b926487ab104c1ea51b98642547a8d9d15b236605a41ed4513a4fa502a0b7c13d28d905ae05985e9091a144c25c868b02d605bc22191b8aab310043b7555783a6074403e5417a1e20efa13ac71d0406237ca0b827504e200ccaaac32106ad554e32e8663262d55462e39356a37b097c8de554f889600ac05a554d84b20a7c187554b84b20812aa4c2610cb5551e2a5812caa8b0ddc29f812c93af175c4eb54f5889253d4226554388fa03743d755418e361832a9fc6a70ee154f629684bd08b14b0e10292c3040d54ee0eb81ecaa73004405e5537898202faa9ac603041154ce07c813d02154d1e12781430f75216601d88590f76002c21c50cba196139a001c001000605623e2c7c5223d4cfe99f9346aa630cdc08847cf8ff600343e7552f85825182a96d26d0ca554ae338867f055d524e0328061292554a602080eb095601f4a93c025089554964158800a6a303ac9a8552384c244faa90c097012a1a2aa8fc31f0065547607284f0a39b05148e649d788ee12644eb8438a51f1d74947551b8d9210843c9551982da05a48ab5517a2a21b529adc0cd186d0bbe97c80fb26b50b9e177867f05cd545620892ba8c4f1a843135513924a1deaa88c1f903c912ce25984b70d4650aaa87c323248954362f685e908994efe34793beaa17142c2e0858caa131bcc1c355078d224af2a82c709280d540e3388798aa03164c0ca858ca1f3170c87c54ff82b21fcc3ed533781ee4cdaa7ec131269d4d4625580b4820f041c9a854fb893a53de04094f6a9f3194c86ec6a321b953de065809ea9eb1a8c30454c7897a531aa79c5cd29e316042dd54ef83ae085a896d12d013d53b6042947ea93b00d406d8133293953ae24e931ea9d321ac03454e79002071aa72c47b2325537e01794dea9c7176c0e354e190820e9215bc14d0af50ab61568679056d537e2a48464a9bb0cbc08654db8bba07329add0e702292cee213935b167610f2a6cc14d28f1187630e8658a9af180c32b49d793ae15a2a6ac6230469534e0a783b0a9a3053c2bb4c4f989e0712a67d4b9021922a621484488b7b034426085cd0b0202ec45485bca99b035c24d809ea997127404f54c98106027aa5ac1392969531e2388458a3d304cc8f48116a98b14142c9544b90821fba99bc131266e512aa61c25507515306260931ea97f020406580baa94f529ca5b54bd838a463c1d154bb821652e63ee87fd038952de3fe81cea96b03dca3254b3893210e2a58c53308b1529e8e98857294d52be39d8794a95b14142c754ab8a66519aa54c2630765529e24f84390022027a9b4c04926d152960ee832ca9470064010807ca68b474c9a253a9a7520442a50c49f013d527e03b85790a0615eaa4ec0452325526e07784f0918310ac225461991de230430c54998a821192a4bc049084e498aa4ad0b504de4b82a49c06705124cfc0f6880910161f1c3f0809d001a042aa48c3490411523e09c933aa91b022c046868aa91700dc0e787fd0ffe1f74a44c7bb0012042aa43c6030895521626080baa9070b1c05c541f84a2507aa40c7ff038951fe25f80ba8f7b00dc3de547d806e04f423e87bca8f7140c2ae5479807a039c03e5363883e10841184c178e121d925ecc3fd26c52f3e60b8bd9181e16745e74c17982e2f62166c2cd05b21a2aa3bc0f9274d51d62988116a8e703e419b810ca89301ec3118658852b0904a24428f851e198c14a54718c4648a2300c601224951be09980fb23d20452a36c10b23ca15a2a35c23d03ae07baa34c26304b61822a33c131266500164339191000a1162048c091059a031aa32c1c72246042aa31c03b08f24642a30c085017122de45b88c0a8bf023c8ab54598d065162a2ec04b00d60bc41864d5d82c6455a68dccb71a36357419c8cb2a8b7033464d5459856a) (ReplayFast.packedGroup 6 0x4dd2b43c3df08120c5c3949319117220d441893172d1a0e4caaf833f067a5a1c3a5836906ce090c0eb85612d1e23a43f781ed902e203410c924f03d95a3e1ef826b27f21acc5ba568d87fe2aaab45d17d0e955a2626f88c6ad0f0f7c3948409062e1bac98c88b9106a20c41c9955f067e1d2c1b480f7090214ac0b7568584d64fe435f8b668efb1afc2dc877cacef0c5c20495530eca59dcb3c56838e7a1b1c315568180f201dc1d742a1852e0a8434543198bce0c643e0567f8156123c25b53ff84e64ffab3ec4372cc12cc61c98b30acf709cc1825679aaa649f2b3bc90b0cce43c448c5675a1e223ca9f6c6c727d959ce3fd81c8ac77596c49055b58c7e56d20b5d63b02d5144e3598512ab4b1b1439b95a4ace313d498e566f83d24f5200bc86b002d595e20483170b1a164c2d281512cae1de2b36c26b27f159ae10a8849106a0d9ab34c4850da24a0c263566784ae0b9a68ac0790186491a0e5c7ad1a2a20040e4c1c900ba072ab32c1470259598e1369642acc318fc9fa93c8acbf09e4ac0c3f92b0159760b283d6acb71d5413595a1890a5682b2cc5b916b9595e86d83c6acab0854aef565387264172b28c3bb11b5593e3919188ab8b1c5430795c52af159363598844ac9710142ff56498bd6194c6d956478d1e0bd4968881f903e489245dc1e925a222ec1a1531788161b041369316866317dc1988748a1c3059c8704a2d8d2a1a4c51648d98e461d442f0863f11b14fa61c793e8ac8b0f1487888b4ac871b0c2429160abdb1224af65641a3ae046a864d0c9123d58fe33f82b2ac7b08a41c2563b8cfe45e2624c63f189101661258058a5670c5495992bcac5f1cecb1756398f4a46c2628c2052af92ff65ef8bfd09aa3142b1bc5c12b4d54be067952eab8f0c94ae3561782ce58c2a85d50b0cfa585ab1ac6890922124ca218032ac671ce438356318b860572b17c7a50f2958b601f8356ac571dc433b950aac531e8c3b650eb883643aa375c7510dd51ba63aa90d90dd1589e360914aac4b43142ff53f382e2503a88dc41b22354c6642493f28dd74c6437591df109a4fce48f93f2a63319ac98c5623837e06ec04780c6aa2b0594a8a40a18102032c050562184a60c12ae5c5e30912572ab0fc5c5217558762e38794ac371a9c1fc876eac3305c485f56178b82461ab0ac41f0e761e4aaccc5c5083205ecacc46e98dd223bab09c5c52b654bbe03884f525dd584618e83f1082d42ee20f90baac1f107c2e390baa083176c82055d9836e1e240dc55bb81ee04c4aec4a45883e451a521ca430c6a2912922d5bb0af5105e20b9244ac1b1b1431455cdab9a045a8e5c7a90262472aaffc7390d9257fab05c7152c131a8430756078b8e1e62affc5c72bfd5816020803f0c1d57de20c95f68aa71ce42a95603883246d2b00c6c92bff10843cc55fd883e04ac2e381be8a1f02bc0c641298252143c08452cd8bc64b32afdc7df10f557e60a3919aabef059495d55f5a1e21ba2af9c6810e0d46a620d91a8a2bb0c7c8ae524387f6490a374c66b0dd20efaaf8c5f30875492e18e924aabdf11fc3dd46078c6210dc30343d9882a0f62af6c6c311b557ae25e8614902b205440055e98c624d92af3c04f00a218baaf2c6890561578e10b88150fd957861fa9196abbf1ac431b87250c2d577605d95dba3ba071a896c08301a644b2aecd2eb0229575e07c810ca3b303e409c91d8abab448c0e355d38c6e1c943a4460b8d46182aae8c6b50da546ee19291baa41700bc018920aa5b3106c96c55cf87f602cc9c59178ab9b1eb43f6450b8a161c1aae5c6bb22c1572601884432af1571e1938032ab8b507c192855aab871cfc31655c1889a12eaadfc6a726c156f61b982ecab7701ec32d46e58d2a07a431f93d50bee1b9490355b98d1e18fc36855b789aa1b42adad3c927af4f5c36855b382ce503a95bd307030d209641288d305921b4c10792b6ab631b1439b862aab5f1eec9cd55ad8cee1a2415a55ab84ee08ac0f255a9807e00f415655a78d92107485d55a5841e18aa963c71d258d4b1620a92c4ab4703a405a55a18d3e236aacfc25f060956762158494a51b02cc0c643ef87de4a328c1c6b52305566e03c80770761437e38e90de98b718fc62d559987ba19fc34487990dee1652acbc4a7095e1a2a96ec41725b94f5634793d4ab2b1f0445a559384be0ec2a87c6b70da5437e351860721be1822207c40f2a1d56462249578ab1f18c40f38608ab1b01442318032ab1719f42ca5589a21e0ba417882592af5561e130830ea5b31cfc96c451581e20c3a219c4330a29243648686890b2124164828746ab0b506c32c8606ab074594119558182ca0f62abfd1652afb1964304557b81c60c3aabbc1652aed437e0fd90deaaf3183ca0d8204a5bf059496f5577864610441ee557584f210541ee5573845e1cfc9b283850c620e3c3a4511d84f244728ddc27704520792886d0bd237644342c955718d2e1c3c2fb515d8e0a0c848ae8594845b08b40f2556f8a2212442c6556d891a02cc35584b8aad700fc03a807307620d3aab4c165063a4932ab3c68f0c7e47ec46993c909321b42ab2c63f26074c0c2ff4c2d8eaa30b29dec6b30d1e17fc31f93bca3531b1c9b2822f0c6246a2a0bc90b0cce505aab1c46521795056389863f2abd4c4e355941526260aca9f8d3f10da5)) (q (ReplayFast.packedGroup 6 0x4ece02393b2a4af1c2c92b519f8de6467ab29c3e1240d4f4e10993d317850ad635283fb253e080c15a92c7088a02a48dc53d384261e8cadc87170a0645dc93083ff26322ebc10993d90e52594431f93d3279159461098bbcac5701e432d52078d324b440f49206ac1b1004b02c6a9218556e61098b7aaab34ab4291855f2cf94f1e34c863525a24f1c9275525ac46038c0df51d5a26a4754b2a5479862e59ac89a53d987262af29bac6a92ab1227639b960c913318fca19466b913222748ef884d0cd60f12980c67702ce16423b6c3ff0ed914e602480450a714ba63509604a57f1c641ff962a82d756a43ad816aa52319dc3b852818d1e482631f93fb27de46ba8f1d1ab226946be35a84d90da1460e35886d0a2fb296417a8a12936b2adc52482f513fd072e2f289b50f3a072a89ac317241143363d19260924b178498093fa91e31d24375cbaf0c7e2ef2336c0f725d117fe13683be8aff1a4c8c145118d6a1364adc43978cee430a109c39704261024394914b0d7e1bac3b98b57078f1c5cb144397842610242ff83970e122eea1cbc4090e52084c8a58665235e17fc18b8755072e21248ef84f90afe2e4c2d29374872f16948a586bf0cce0f1c0a8858116b652b45ab4213872e084c38c86eb0ee658a21cbc409123a43641cb83170e521bac48f892123f6084c28887170eaa430c350866d11e2288c9ee8ab68cdb287c9ee8ab28a23285c9ee8aaa872f084c35486eb0ee60db63d1876e84271bac3948317076a084c492969506da47ac50b8709123e22e43aa8397143e144450d859b1426111c8b392810a391446384891f1172141493f8a130b3a28721b6c36d042619b428888ed8b322dba288cb6d11da2494384892111a647ec3758729124e1234ab6929b086e133c3b1844d0a22595c133866711be45e40f382f30bf21b545d44927968616745b748ed8e12247c45c87290ad618c43a4838f0dd64afa336c36d042624941f18aaa86db084c3758729062e1d54336836d11da0e5c2cc8b9a91db24941f1874d8b322ac21b6c2130cda1bac39483170eaa0db438f8397171e141429193d902ce164a1cbc7090d2e44d21b6c2130cda24941f183170e52102448f883506da2acc55b91e3072d19b649283e30e12247c45c86eb0e521c6c35296050cda0e3c95f894b0e9a166c55390dd088e02cc93f81f90972123c8b7474d8dd61ca449283e30cda0e3c95f8709123e22e44939281155e23b43a649278ad6459c3a6caa70b3a2ac2336c71b0e12247c45c874b0e92157c318856b22ce2a9c2cd8aaf0a03141428f421384262de21b4c4290895084e5d1836904261bac2cb8b530e3a14045d644ff8e36249a109c213123e22e455d870d219a2e8a109cb791746084c1b4891d21b21bac2048317135e13fc1c7834f0a022eb41008203144e09ac1e381510e3e140c28f8189031615c4a3c4501862e1ca4204891f123a436437587550bc21c2c8ef8583252244d227fc36904261c7c281872922fa247c45c874b0e9a1c2c3188597175a459c5a942138ee61e7c1b485ab0a4e10241ad83ab2ca62aec48e90d9123e22e441a883108121ca418b875507261c349ee906d1ad2477c0d684ff0a023ddc0aa821286d32e8cb518b970cda2de43aa8317123e1c2c39485e123be13e42f888b90dd643341b496a1091a5492866c7291712433455d466d96f219b49398bac8cdb1ca4282866d02ce1dcc3cf89210dd65942a1cc1a1287159463aa8b5316ce1afc26984ef177641f47bf8da50d265942b29c35b0756594c55d56a3ac2e2e5ab50c70b22695a7e9be84f0ad3b1ae446d569789b21b52ab7c4df0d261b52ab3c6b30da1557e35f95a0a7fb1d6c2f586c722052fa626c8be88cdb19b4b4b43698dd61ca418b87550a0a1c7c291844b118255bcb2b85a50cc644d48d7434189a64ff2109c72906da0e4caaf836906ce1d2c09b811704861fbc3f487dd02160d0401c821303d955962cc859d1455549633196568e3b1c7422393d10a4614740a7870506a544d638f85e11242247c8fd88b923be13e495685230abe10dc89a53bdaa4a071293fc71b22ce111c318927f0a3544d62fc874b03ce44d28f1c5ff123e22e446385d727f5228609b91e286db011c022836c8c0f1b4430384a0872f1c242ff891f117224848fd86b30e524ef4ab288c727924fecab380dd072e0e54a3188a10b3d5a6e0ec951ead33041c19656978906595ab4ac3e5124923c645c88f0ad0b19f425c476d8e321db2478c5e10e1623c4b4255cd8e1a557a109c72906ce0da43a58213026e5732b49c75504d61a5446d569189b2131a866c56121995a169e493fb086e157c28d53fb8e164fea5e4c4d909be2f2298cc4370a451bae1ef86eb124a5a1498c9677acee2aeab46d37d224d4c661ef8409062e1ca498c88b9106a20c498b83930e1a557c19f833d06d20d9c12181ed0fc653f20f6c1d703d95a2e24087baad0b0f7c49286eb2d095a1e2ab873d225159de1fd8a26924b1ca43849676900b075c40281ee8dd70ffc49286eb0e1a5a32492c6eb0e1a0f7c13593f90d7e0ffc55446eb87be102418b8729263222e437584f92d0e1c5c49283932d15249649283ff2d1b10044ff492587be09ac93293f9109a1afc492968d235e5a3e5ae85ab16b55a361ef9265109a24948d785a50e52102418b86eb09f2) (q (ReplayFast.packedGroup 6 0x54540b28c272aea0f74aab827f018e06da872d5c721c95abe73f84c521394266855909f097e3a0a80bd099202e184c32c90a8a1731c9485c532b8d7e4caab46c6c50e6e579aa6fd4df128d5666086801303dd562e02680510ab947fe8ff80ba82f705ecacc86f90e0a562a4bec97d130201f2aeec0812bb9597e24e84c1263d4bbe028807ca1471a2433c92ee923316b426984ef214517e648e90d9123e20c4490882123f61a64135831507c21c4c0f492d112320a4419e9571068617e423d824d225d46de8db9562aa7304fca00486b80d21eec43587d32a72116a10ac6bd042957ce3608776a5db1054b2f43f782ca1aa41fb827325da1dc236fc6df0ec916563ad95f30b2951e6b4681868e671ccca3c55f5815612e2af6c7550eca244c48595f52bd9457e2f0869722be48323dac7b507895ab62f585e90cad4c561ff96288eef1ddcb5686df26295ab68a586db0eed5aae3488764a40b1a843d25135ac1a1e92164c71b0bd21cec3ac867904de09ec8b793e30e0e55e422295c6842b101c89a8215240a0b22b54c25d040d5a9e194827d07b95a968b48306acf3110c25c5553888a148aa0bc0890065142e3ad850a97f7554cb3c94170ec92c065f98bfa95c72b8c58056a38a7a15cab28d10f2ca218aa582c5a70b5a2c12b50c5a70b5a2fe2b35c5c70f4a4a1ab31c63f0c6a2ec2b10c41907dd562eac58798ab6f4a1cb3551458bc256dc4709144a7df46bc9f790f38e4e43ca8a2c6b5228956de3aa9662a80b1c94a02513b81c60b44b104907920e44ea467c635119d2cd6205840d15cd249e493839c960f2cd41098b06a28b18fcadb471f871e4ad238cd1450e321c7c3788b6f0b32438c5b655718526035414849278c8a091cab847198e321c7c5bc871f124d463e09f81cf231e0e7297fc7232c9e4bd49fd51458e3e1c645bc477ba28a1dea333c77b0ef2199c97f56958b8a5802af6c26d2bd930762cc8c1ca61b205c406930ca5d703dc09892eaacfb16dc8ba566f901620fab35c6532165595e359877a921318cc48451838c66460aaf5d5eb0da1595607c94cf8272533ab28c25d0cb530be35f85b70ee930ae1f29504984b2e5431f8b8e98473094617863518552f566118bd4ac932dd4b17cb710c7e2dda62cc6370c663162b0cc7170a4556e6076830ea8834b8ca7e53e9897e3d728c4c5af0e5a4622871c16721c546660b39198a7b3107cb175379883e52ba995c7230ee9472611e91c8a64f1fac4099378a54b020405c529f8082012c07191bc87b30fd41ec51e3886e14728efc0e9061d35a60b2957495c7072c591816503962c8c5718bc307f21ca43138baf0e1635a492583db27b22af437987710d522ef4b378a289ad32b8c5e181cb16460fe433c90c316f52406b0c890087b309e40b283d899bf05940c44ae383962c8c3af8ba5265616645cc920f16f52b6e0b2924c9363035ca3e48f187e21c7c95248cd888e147238ecc3928811bae469884a8a57448c08842b587fe45da0e5c213039623c43848a6d0a560ad4514869d07ca478c3b2452b880e084c5bd8709062e1ca48a08abd226a4b3c424869702f21a6c45c8baf09f249fc5aa436b8a3a141c22542b584262dec4d989b7056a0fec0e58a6d080e23c43af835b076a108c3ce86eb06d642341c7834f03fa196a15ac3fb253e0ad49638445264d0dae1098bbd16f623c45718bae863303dc3de41ed890e236a0e5c2b904260c5c3aa83b50e520d6c38e88f10ebe1c243ce81cb07564f648a08d6920ae100c1418abd17162ef4a838911106220d445c91df067a0cfcae6874b09fa14ac09e810b0c920dac0f687e2839723c4384871d04260c5c3aa872916f62e2c5de869115b628a413583e50eca244c488890b23f622e487883bf119a4fa45d795b906c2084c4d88b7b0ebe1e7438483170eaa1ca41ad964909f2141428491df06322e6466f859902a6055409681450395592645c87090ebe49fc99555b98e121d2c2b08ba4a7d322e42f093c927f6477c21b855f09f24ae256dc8f104262ef45bd871f136e26cc13783fb056a2ebc571838f15b60d4a571c71f0e121ca49ea81e706ae2b6e3828ae291e3084c56d88f127d22f0c8668baeaab34524a0f862aa7d3084c9ec87290e1659449ea8a2903d22af256dc21315b62f0c5d793d387fe189a56dd5b90e3e084c18b87550e5217842f8870b17862ef437583ff2ab213e438288ef27d20d4a478d5b9042658345e1471d84260ed41ad8adb0ebe1e74adc871d07564f648a0905711e2100c109914127b21c2418b8729157a2ebc5de95070e361a94488883111720cf4ac7874891e3084c8a093d90e121ca42f8920d122222e4478514187c62af238ecadb2b72140c38f871d07be4504281875f0426148c5d784472655450638f82130e524504906471d8a062b8c38e84970ebe084c995471d84262ebc38e8b5495c7084c3948ae2a283244c48891fb1172450421b85210abe4fec5de514184264f245de4ae38e3e1c24aac8bbc95b7084c9e987a317861c2c38682132c922b6c8a08ae2ac930ffc8bb95b8900b08f4402561d8bd25922ae5c7532b9557c623d95f0a2071d6c88155c98d465722a9bc0d12a6d1df6396877caa8b1ce4b0e422d864a08b2968c69925a152460819544a713012c9c4529183ba5242480c3f902e20f6c37992911201) (ReplayFast.packedGroup 6 0x17a42f7920101d2348c11e8359054606041828cf1057202140c18d0702721eec3e980b886b317bc2f492011a46363412f854f1a72085c40387dd0cf61a0c38186ef1ade0d5c19c9447050650f40448cf101f2043409c81311a0e335cacf835905e150f634086730962568a9a2c0f92e41363610b88070a9e34e46cb87dd00964d146918d8d1a0e04e4a1e803d010e455c07a94751ade564e19c810ca8eb1a0433982a32e4950f601b854f1a72085c4038d97268a348c11e83ef008e363468381390f761ffc88f8c72a68b012c12f821723a617a42f7803f12e2081c900832f050631cc9a2943f026233c492d8cd69b1b085c403854f1a72348c6c68c73285f50bc6b7828d288d50be6398217100e153c69c8d9723a605fc67896eb299136360c197271b1a35ba6cbcd8f0bd217bc06e80d101ae036c6a58c9518e6341c0c192012e4e35bc6918d8d8506511a2a7c3ef1b1e09548b1854f01ba03446a582d11929153e2a7942506ee335c098958706b600dc8c887ed2899153e12a91630572153c3f687d51b2e352c1688c95017e12fcb638d8c9b2f17a42f5824d1b2d2ce61ad944c842f1fa410b854fae5e509200ad3a50c26005422e4217842e335c3f480f70dea1c0c37d85eb0dde153c6c88b3908d251d46c6454f842e335c3f487010dde053c47485272dbd0fbe2f485eb0a9d085e10b83ef1a95508e06592a4842f085c6c2942f01b2508aa17cd39047e085c6c28d39008e00dc2f485eb2e6a04e4a11454fa4a250ba10bc147042e34e42a782bf2b26352a8e4c5e90bd61b3c6cbc6531b29153e6cb8d3907de352c33d8405042e1bd42f592411b2a153c3cc83ab2e061e7a2a7c8110fa217b499c81b11b1a32549d280cf001e5c621f7c1472b26085e69c88110dea19ec2f485ef06b65c5c1ba854f0f325b046cb96e51b2a090c1f786131b1a472410b81d71a46096c10392970f3d47266c286f50cf61e64b6081470d061c0c16382bf081632546a5825f01c647240d183dca39325ac97743ef9b0a17ac10e821b057e102c0eb8d4b1636348ca1e83ef2d75153e2a781390336341a2a7c3751b0a0d6c40880370bd217bc8e497331b2a5be4b6b973b03ae348c01f897104b6081c1a583ef1ade153c64a80cf01965cda2a7c04d0bd617b492d8cf107722c6c3098d8d0a9e11b2b99d73306ea36140a3804d06b62044b9c8d2303ae5cee9dd81b119295ce6131803f00f95cde63992011a95472611f82432392352ab99c5e90bd65cdc1219732ae6f032402385e90bd65cd63db96f92e6749446ca571786b61fa4b8b57318a4e17ac2f6853308da3632b97c37706b65c5ea268cd6adaf011c12187b6ab0f011c0228d3906ee335a41fd72d107e0e3c107972f2dae561c66b95bb1971561e0cc81971b0a5c5c64a54238332341a41fc38f2d7a5cc41b18cd7107e5be48e4d6ed1b2920feb998d07071e5af4b98835f1b0a32e469183370e061bbc1aa813b2846090402385e90bd629245598ab505aa32540669191239220fc14183a52b0e18d46ca56f9adf211d4b6c8d8cae670e3cb5e972d2e6332e409d82411a46075c19b8217101e20e41ce572f865e50f4691833719715b9e2f496e6ae5b0d8c1af8cd703323612b95c2a3060d5ca60c18d6eae4f1a04339972589624c1ab91d1db25495c8609c810cae3f5aec141809cae3b0a34979571b84820d8c10b57178bd617bc15c82c72e2d5c662f585ef0172520c15c9717847234e29dec0d9277a0bf2645c0cd01b2322ab8ac6350c662ee2b89c04b009e0bc28a8c6d322a25aaab88cd6706be350ab87c5eb0bde094c11a52a18222012423a92a0ae1b06bc0845587ad92561ab85c5eb0bde095c11a5709819a5c1eb8280b8905302044145705a3b61fec0e256c3999e33743098cd8977b5b0c5de444fa52e1c0c2f485ef0bda0ffcadf9311089d5c0e3399360adff5bfc6cc56fdadfa3422b80c28917fd5bfe6d186131a7d5bf667d86131a255bee28f950cadf311ec2408d90adef348ca358d38a84b17ac2f79424adeb119c6c656f3893e2ffa8f2d1e50add5bc612f8514addf2b8c5e056ed84c25ab2b5dc5e90bde5aeab75cc73093a363ab74c6810bd219cc2f684b708955b9e2f58652a2832f0c8a08b22adcb17a42f59250adc7319467e828919f15b861299162adaf1bd438196d707095b7e2918574adbb12ac22556db8bb63662b6cc5eb0bda152423656bd8e061bbca1e96bd06a54c6e37a87030bd617bc1c382cf263544068808cf8adaf06641c455f58d0219ccafa56c58bde17b4b6256d581b2463a604c6b10d6a3022b69c0df00f95b4618a83e306795b3e33986ef03061dc2b66c25722c55b2e37a87010e061bec3778199032648cab64c5e90bd601e432a56c78bd617b423356c1977a1e8cb6056c582ea468ab61ca6d05ea28a2b60c5e90bd62ebc5db86332c395afe37a870305aa0b441c256bd8bd217bc14e96bb84b2081aa2bcd1328ae33f238ecd0718e633c406981390e39517e0069550a4b703fca2f46178e4a1c2c31a925b0c2d5ae694e84f4ac8f09a4b2356b781a65ad609c81c4ad631044b5856b39dba3b2c1618e30ab3f03b4acf4f899f1237b41448fa0aa2b298417a8a1aa447411c7f982891c4146062ec90a6882301cc911841123020954a8a83b2ad63488c208918104aa1d0419192130256))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc02789cf0cae5bf24e5c681099e010438086730bde17b40a880850b263644503859d0b322f144e5967f006603d464a947e940f1c0434081510b26133c2f486730bde1bbc5038bf517f24a5c227877114622b3410581e919f2060cb744a079b22175c2e6868102a2133c23880d10e0617a433985eb0bde165c6c784e91b2612dc9428a07180a301c5f68a3b0c6636540c18b3326222b541058cb7062a1c4cb294d958bd217ac3298d12940f0214b678d0f1a2232aca3f80f90fa61f7ca7e810b199604bc5034d938bd217b42254b338d061c0c0c196cf07b62cca6c8c5e90bda364424b844a9b2311c406884e71b1f21e48ed94ec9b0b17ac8944d6fa1ce23a26afc5e90bda5b726a5d6c10dea1c042f591290aba2fcc69cd121183d348e6d084bf1b39341e02680ff107d33c638085e90bda1bbc28f844c99af13042628d9899734cb404e4c95a8120562625c7e72ce5085e10b8cb893eb01bcb5649e798962e824efc9df13ce16644fa4c4f826603ec6274c738c262c6a625c5e90bd6312a1a6c5cf06992b962f585ed08d923f606782c328c120fe2f785ed007a505a182c25305a2458a10bc2171abe04ec38185eb0dde23f41828cf101f220fc1978355021a5af43ed8d4b23b62b9464a93ad06b62184a978d3895cb0c1467880f9042e357c09d883f065e04343f188410e061bbc1aa88fd0bd64eb41ad88611a720a541b18d85035e335a503c5450af120fe1828cf101f2085c6af813b1ade04343ee87fd107e341c5038d4b141303640e24a07842e5af41828cf101f2357c09d8d6f021a1f8c42087e1101623f42f593ad074a0d6cb73970f1b2a5bdc31f8ae4907f0c1467880f9042e357c09d8d6f021a1f6c3f9867b0bd617bc503883f1a725c3c129931b04665afc64a819b025642ec042815917e6364a503cd8f1a460c1467880f9042e357c09d8d6f021a1f843e48d4b140e31cc1448d8c940f352c6c78d23060a33c407c82171abe04ec6b7810d0fc621043f0880b11fa472450382872e51281e10b8d5f027617a42f58a0714124bcc6c88d391b2a44141ad970aa393363c341867303060aba6c8c2171abe04ec31a83a49b1f0c1467880f9042e357c09d8d6f021a1f8c42085e92d7a44946a58d392e5a44126c6c08301aa02726b7c30519e2085c6af88fd027600dc2f485eb0bde17b419b83351a4635bcb5e8b3704160a9c6a58d95050631cc06a943f1b1e1f1a182c2171abe0c146838d8d066a05fc6b74d8d842e1c0438186ef1b2231cc8e48d2306aa36346b792f1051a148c50251c9860a341c6c882170d0617a433985ef2d7a4724105817f0565472610b87030dde0d4c6c6c3051b193646182817d1a0d0c1610b8d5f02760c1406c80d3019a352c6398c952d7a00f40c0804b0356496c68d8d9319ae5cc43364305842e357c09d8305038923f62f485eb0476093c32a8d94860b085c6af87ff060a348c6c8832f11f9364610b8d5f2d7a352c125813b006e17ac2f68b371b2a363e9b496f491fb085c6af87fd0fba04ec088435991fa1d1a182c7fd0fba54c210bc3051a960d6468380d90272363c01b87010bd217ac37792411b2a093410b8cd72df2464444791c91b2214842ec8c1b183218d42b751c9842e335c0a387010dde148c2bd4217842e468e3ee94fc8e3b09349b4458d810202721acc3051a960d6410b91d30d021c0433986ef02fe05f46b78c730972148c3b8828b01aa02740408c95035616345e7430586b2085c3ee85e90bde0c14639803d011248040c08d231ade0ce40be8d070272043407a80f722ae013466b4305860a085c8e991a30e3a3254040854f01391c7638e8359042e1f740c88d070272043407b81a319ad468e1ac80d30196341c0c88c948e3b0d6419789711a460ce46b7871d01a636360bf8d068e3b0cbc10b91d30e3a0274006919b042e1f74097810a8e3b0c142a7c2832de10d661ac854f1a0e085c8e98cf10e3a31cc07c83050fba468c0864359842e474c678871d18e60d646c68d4aa3470174a648d97892e526a1acc0d506b250fa6c6c54f1a0e0cbc0a5919a8e3b33c46c6871c9b1f011cac394251a7136366c68d4b1b1e5ca407c82170fba0434197833912e2348a6c7c14b060a03ac01e8217100e04c466b9107239a34e412d8d23030635bc14394469b1b0c1401e80f9042e1f7412f8d8d021a04c48e68cd69b1b17bc2f492011a460ce4b94471d9a0e153e678821707df1f74a474305842e201c01b87010e0617bc2f68d8f07de153c69c80471b2e0c146a5823f1b1a341c09c91a31b0a47241608c9500964c3c38e803d010e5c34019471da61e36342a78d39060a352c11f804707de00dc63983590e394c3e1828d4b0a9e34e401b8047042e201c6cb823f1b1a341c09c8d8f07de468c6c291c9058206a464a51c99b1e47241f7882ca34708fc02382bf239220b26c6c3051a96085c403854f1a72365c8e986810e0219cc3778d8d18e605f4b6785230962468c5e74d8d81360d64b7580a486b317a42f7828305124c3c6914305842e201c2a78d391b2e474c6c68c95060a31cc04083591a0e027414196bb285e348a1accd8d192a0c146398081042e201c2a78d391b2e011c1f78d8f23a600dc09c971f1a4653dc11e87bb0ffe1f4c05d84d3038d0c166c68c9504be085c403854f1a72365c02383ef006e) (ReplayFast.packedGroup 6 0xf6e38086ef029a5bea113cc7f044e01bc026804f09d23204644844f266e0d6c1b183a91919089e02086f50cf61c0434187030df61bbc41f8c8307b6060cb659233245a324c1ee81270336049464f87990b025b041138c1f10f210245828bee87b7320c64b8d9300821c04341870319220f6c0c58d5f0156326c8ab81090332066c6498c9f0772160425e8b2a93df1a043809500914303ec45049ed81c213d2327c0bd042e3214b73864f12e3039427a493185aa4e72327cd131a1a11fc655864f18ca035c4988971027604f467f929f1a1d25c64b88cf9060a33ec0238d13049200e402087b70fba27b499d8ce293db0c1467d804b0bde17b4047925b0066332c07a93b306ca06a468249319a1a193c63280d71956344c23f897119f2092402580410d0619cca2b96e3056224c40c3925b0632332a327ccab1a1a012c02085e90bde17b406f8087006603d44f6812f027604c409e8cff1996343c94f844b19fa515c32785cd0af2151468849ed809617b42f78041010e00cc07a8cab1a1a344c4b88cf90e0217a437789ef01ba33f41828cfb03ae4e7415c82d5148629fc08687db101e4e944f68d0894ff0cbcafc89649487341467c830519f603d465587010e06332c084836503024e5468187db2b2527be689897119f20924686847f13de012c2f685ef0082021c01980f50f7a32aa4f7c7010bd21bbc02480451a12332c4f6d42b2db2147a4b8cd130096010434085e90ce617ac2f785ed12e2343423f8a4319fe093c65596bd1b2604ec67e9457096e0374043803301ea1ef44f7971513d9290e68989710bd217bc12d82070d024a146c94a3b8096010434085e90ce617b40a7844b2da612da4b8c04b00821c04072950d1476096c4b8807d029e4ab251dc5eb2252342423a8d5f18ca00d42f485ef19fe28ec14196bb0416443c67e832f19f60354655813b02221f74b6b4a3b99fe093c2f591291a1211d402485e90bda112c24b8d5f18ca32acb5e813b19fa03545ff464f892e3434689847f0d0217a42f580dd049a13b443d87df10ca043c08594fd025e04ec665807d19fe5b6412a825b2dfa33e4629864f03d24a1452149df8bde17b44ef4a31a25215724efc04b010e00cc3808703032e064408444e98bd6012c0278c971942322430989de817b085c05e84e9042e28c4a864a378d1e56d2518c21714061c04377851f0bd644a466b8d2300821a042f486730bda112c25b817d146128d66d184bf1b3d28c638087030d02066c0848673096e05342f485ef0bda59fc942818300664c442f7806f0bd2082437a87030342484c1d48d1b1295281e2ae8578940703bc27a49d586c64cda473c1310cd921e62d88c1e89d317ac8948d09097e13146868d110bd217b422584971abe3194a7b87c70fbe32ac0c394fd034e332a05ec2170bd602f427491291a1113a610b85e90bda13a46af844b092e361498f8c74907f05846ae44e9842e17ac894821709d21a042f485ed08961a0c38185ef0dde4a14b748cbb2d5205f40c196cf1a4a43d46b983db13a913a641f86830e0617a42f58d851b3e5ba46c9849702fa02cc0c196cf19e635cc1ed887909d2301c58d83e5146d21e66028a3507ca2cba274c47f01a218cc274887923b64be241fc5eb105b44a46cc42cf8f9253da05ec217107e280c50380bd1b4611d4229867b016e1a0c2f58cbf059e362441688e714625bfc69f82f1058e2a02518d70f06b60ddc99b8cda91cf36246d180b70cf61a0c2f485eb1aa20bb41618a7f150218cc541482d9b1232fc01b8da308ea19ec05b80430d0617a46b2824f0276239c6a882ed28760b0c435882d0c6629fa473cd65197e368c38185e90bd61bbcb5e8d2906aa0cdc5688acf0c6a2b4a167ccbf0e0617ac2f786ef14620b3cb7f88e71aca5af46948355066e2b42473c5eb139e01044734a319b46010c05b8d512876093418c819919b502f62f485ed0896125c98f8d5f008631ec23a8a3118d6033c12680bd031e357c6308c5f063304c418c40bd819e357c0208c63017a318497c87d30fbe2a9205ecc63010a0934067847501de010c05b804d239a051491680f518be1ef409d8c6d220e096c6348c670582075c05e93a50faf205c3eb4a319abe010451d8c63010a28c402e80bb0fa61f7c5528c61009a239c636813b18bd28c66af8a3105725b8463482c718e20664631808518c22b340d08c78959b160429993209477357c37a867b0d021c04a80818f032a064c63c87991a9528c66af80b70082318c04280c10fa61f7c5528c61009a48b407a810b18bd281e50380cb019e28c46af96ed18d5281e2f485ed0896125c50387c70fa653dc5188d5f2dda31ac05f82b905825b346344a078bd217b42258497263e281c6af8a3a954b53f462f4a3b8fbe17a42f5865524a209746368c672a62317a518c5e90bda112c503cc770d021a0c38185e90bde1bbc942817d2d9e060cb5483db06ae35dc65f89d51a51280e2f485ed1a1a357c2258c65092e4c7a4e5c377284920fe3408453099e11c410b86830e0617a42f789cb107e5ba40be96cf03060f6c6778ca91b264a14a869311041633944eac339154a2b541f28a02907f338c41f84cf2dd120fe02086730dde06043b88a0713aa058441f4a079a0e332c65580d10bde17b4503817516b6166c2cc94fd2bf6139a503c5e90bd6)) (q (ReplayFast.packedGroup 6 0x7143fe8217016e02f43ee948f089e364c24b84ed29fa193c6af866d1a0e176c66d466d889e02f42ed8cf48c9f113c05e8c6318c2173c0d38c78889f02f405b8139006e139c10b8d93092e113c6af8a430cda193c41687fd0ffe13b4635871d18e920b605e8217089e357c2738a43107d19b605e8217089e357c2738a43016e04e4416866d296e02f410b84e7148602dc09c8d93092e1f74276811118da0cbc19b8b3718cd19b605e8217089e357c2738a43016e04e46c984970cd920b605e8217089e357c2738a43016e04e46c984972dca19b663d8657a96e13b68e987dd28be027a227c4e7042e364c3408673096e200c32b844f09da368c6ab866d0496359a276c44f09ce20b4276824f049a351a416c2170bd611fc23a882c89db200c05b948b0179113e33986571006085c6c98681096e24c422784ed0cdb19b4024847110f5113e273844f042e19ec34185eb0bde08ec6998a3b046a56f4119487b817a02dc09c8ad1063233dc6838cdc89db24c443d84710092113c0a7867309ce195c40182171b261a0425b80bd016e04e424b80410162441c5958ad1063213b46748d0719a121ee32b880313ce19b605b844f017a367c4fd96d90cd913b601b847f0d9e13b443d87df291124c632b89e71b45195eb728803017a02dc09c8037042e17a42f594d70cae08ec12b912913be24c43ef87bb154a11c46b295311a512a9605b8d252a623582498c7ff100602f441fd1c5016d200e27380bd01b603646a841cf81b2073a05bc2170bd644a410b8d93092e02f42738cb101b232ec05b8cbf08e2176c41f84ed10fe200c0e4483f89ce32c42f485eb0d9e194c66240b7816e3314b6484f4816f085c2278d5f18be02f42738cb101b2364c24b8041107e32cc0a78aa5016e32bc0728c7f29ee0b04b9187c2907f11d42738217196209346af8c5f006a02f402480d91b26125c09f936928021f1c2e794f72992330c63f81ab195102de23a84e7042e113c658824d1abe317c05e804901b2364c24b81c30082053c05b8c7f009646fc12d8cad05122ffc0c3813324b6329a05bc217089e053c0209107195e184c62f84e71962364c24b867b0d0617ac05b94f705820bac3e38943102601f49d2825b03ae32b2336cdaf2aba3372327cd85042d13a697194c889cf19cc10b8d930d02139c9b384b689cf085c05e8d5f09ce13a42ed8cbe89d3139c05e85db017a085c6af84e910f204e4273866d030217bc2f49201089e34a464d8cf50b9e010c6d089fb2dce5b6c6d1824908ea2b42274c0bd0272139c336818101d2085c6af844f00821c04381804b010e0c148ab80f502120524b6c807d13be5b6c11d826109d21ef423884751b4513a605e8139042e113c0258041010e455c07a810b0fc6210494f85ef0bd248046af80db126234a419b8d6489cf19b40c082171abe364c24b80bd00821c0438184e701b621e465f8cf50096021ca4791570fca0424451859f0b0206c46d044e78cda060410b8d5f1b26125c05e864f197e32a42748c7f107e1f648ed887f0ff6071c03284e71b0a12fc65d483f842e17aca769129197513a62f785e92402085c227864f195a357c65f866d030213a405e80410e021c0c0258087060a4a7c8ab8caf19660424023823d027e5b6465d84712b5d193e10b80bd0082193c025808722ae03d4a32464f8cda060407485ef0bd2480410b8d5f089e02f4020864f237a2fd441f8959199217bc2f49201042e113c0748041237a19b40c08ceb1abe33d438186ef06aa17ac0a496d900fa09841298ce719e633dc25f945092b303e4a32483f817a04e42278c8d1906326c6438c81048e5b6464b804908e22b42327c0bd027201340288959296a085c6c98497017a336464084710c9d19b607485ef0bd2480410b8d5f089e02f402087030dde0d5c41f8bed253e46f443c804d00a219b44ac8bf519b232046668cd5097e0ce44a74bf5a96a02f24acc0bd10f252d466d466d80a2013405e81390dde1c0c1ab85eb2db62fd46948d7719b60ce4336895908ae253a5fac5db01792fb605e8bed0bb62fd25fcc47123212fd605e883f027217bc2f49201042e113c68d81110fc621045f689310fc213a46af8d651a52173c123839d1b420d6c4fd96e72e1e277c6cc8da317df11d48c84931842e357c05e805f01b621e46b28305073a34fc1af89311b112fb641f80bd027217bc2f492011a360444599c7dd0ffa0722597d5d5022120fe10b844f0bde17a490084e901d2357c05e8041197e176c06d883f009a0524b6c91bd00fa32ec659823b009211c4a9c483f817a085c6af8cbf01b6176c2f785e9240232b4653883f2636346c659970f048e32bc1b1918e907f02f40998217089e357c65f85db01d2364c24b8041253e46f40288cbb08e220fa595c5e90bde34cc9009202960b439ca264ad58ff6071a569cdad049234b2568c0f90f792b3e131930a954b19ec34185eb0bde09541198235220e0dcc0789278950714c42b448bb8e2622ea540c47d09ce471c2b44a7f8bb2073a521c0d901a631aa4f7c5310449277e02480471a7521e606d945a907f31fc65d8cbf0c9f12fc8fa44e9806e00e4656444f99e2085a113cba1183618d460c40bd842e193c05e804101c2364c340867313be13d425b40bdadce193c05e8227042d0f6e1b09336844f0f6c4f78d85044d) (q (ReplayFast.packedGroup 6 0x7e8168e07051a3f7200dc01b0cf60ebc038803d007e01d4336830d055a01d432d83af127226544a4892b1346267431f830880370ffc4b5801d00ea0ebc00f8233107e0ff400d80730ed619c4b07407387fa01d403983b30de6291200dc3fd0e7601d403983b3003626143b586f3071228fc1c2498587fa1cec338841f0f2525ae3b388f5939a23d200fc83f07fa19ec00f926d08ca0ff4362960e92c71a3c8a2483f87fa19ec1d7801d00ea08c441f865b2b6108561368214907f0f7c33d840113462654b3183af127226544a4892b2c8e26723cdc71325910c261d78071007e01d414182f503d20c247ed43fd87fa26ca208c699107d0ff64d187230822248446983af00e201d4186879b0cf6271c360803f133a2654347863f0da60bd449583fd2b5245644a4896b07be26e2208c9c722da589c4b1899d081625ac20889852312263a4e0c49d206926e618a93168f371e6c4d543fd875e01c403a83fd061a56a2305c03f0082182a413c3e3104d1e6e3cd88f4904f102c4e4479b933a1d7c3b9807300e201d4413849709ee1e6c4e6871b0cb62c2c2ce89dd1741209e41389c1008214742af899d139a271438d872313864a044dc49dd8c7e278a4e9c59d13d1272613695f28eef0f943bb49c7875e24e24dec4c5263d2576095838292672484469956690f71acc3694319808a0c6240fc6b30d22501a1d7c8f5104e0ebc4e08073008227ac4e385990a3a26f4b0b8578875f27ac1d745c187260c4c19e43af95ca27e440f863f131e209c03884f113e20ebc2ce85c0875f18d43188073007e01d44ae859d126627cc4e981e926ca134c1d7887b1fc125762ce895c903f263c40f89dd13f21c8c5728a3b154a27244f3859d13a52c2e01e80411c4e425424d90ac94771c2c020891f117228ea40fcae513f227742be85971616157c40f92ff13d12c2e020851c8b8317044fb49f9904e2e844f589f90b3a2712572c9950e362732552c5b12655290e27a84ba94771d1c2af851c904f01c441349f18e3227324f5c07300821c5c9e749cd80e601044e691fc93cf1414020961893cb17848f049dd91ea27744d949cd8a0627324efc5610e4e1d2a4eec073008257fc4e6c5790a3919b6336956a93971c14291497d8dda1bdc29149678d560ac2498c75f0f4923d6039807500e225f243dc96712ba0e4c4fc48798102032c65c92a4907f17848b0881b2449207e40f89dd0b622722416c4670ab9209e27a8041007a12ea40fc5ab0b6e2732401d2d107c2207a38ec26f061d1a0e3a087190636142a33dc71525d1170620085c08cdb1c6418d962c8b8309bc35494428b2b013c02586890cfa0bc22a7c173065655d2227c0350086462a21fd32f28e5107612596d4860b17049b9410d8a4e519a05ec6810ce612e2029c0c900a613d4a144053817a036c06480b7086e014c43c9475010e0c146bb8d3f021a17bc2f492011a5202dc21b86810ce632fca238283096202d2086c0db00a602dc2f780bd0bd248046948879009600f4043915701ea10dca3a805d10161f846bb9593197d014e2f780bd0bd2480406680b72dda014c6508c870be65b1c64b810d193a1074b87835b089e272c646843f0e8a300c22b812b1875113e64e8c97016e320459d8c7e883b0334029810d2d8e325c05b80bd2dda32842f785e92402321c2f980c91912184c21f825f0bde17a4900867b0d061c0c3778ca3104e5bc41869437252e0bc420e879c887f327465085e90bd632343a28c54821b033402996c7192e02dc05e96ed194217bc2f49201190e17cc01e80c90bd610fc640810d1912184c4f591bd263632341b18b0a887f02dc06680532d8e325c21380bd2dda32842f785e92402321c2f9803d019201340a491bd00fa32341298c890c26049442e95f1092e2742092c1d700c2017c40b880d1156086ca3583930c990436027970f237a4c6a029c053009600f4043816122ad014e025803d010e455c05e83052dda17bc2f4920100a6032437a87030bd6113c06382b905aa23d42a796c7087e06c4092810d2c0234646928d212d82184c58d840915f110fe07a80b70d021c042f58cc9199a333c66c96c303ae109c9d28b1b0b2619b4408410d816e153c2f980870192031c05e804b007a455c18286f50e021c0c2f485eb0dde06c409385952c022b94b60810d198632bc38e8cba821b021c37a80c9018e5804b6087030dde1c042ca80b70be6012c01e915701ea0c142f485eb021a0ce421f8d7d1a6e35cc38ec9e50c26310221fc0b70be6012c01e808722ae03d402e806101920a8c05a8497087e217c3f2810a887f10fc05b410d80ba017c2f4810d0fb61f843f9880b28d607bc6738d41001e27940ac454f817a021c06480c705aa0ae4025803d22ae03d418296ed0bde17a4900805d00be350c6978d8b198a1c7408687db0fc2203c40594ef25e6153cb88471d998a17bc2f492011a5e0ce44f888271b0119b605b803b0bd217ac0eb85f30f520554620464f8b9e0722273c42708b1113e043804b007a455c38087030226042210bd5e3022902f606c8a43191602f4089804b007a021c8ab80f50e021c0c10b8d550356042210bc5cf03921fec3f390ff0a4e14cc5728d4c817b32c46688d0719d202f4599948e817b33440d885cf1aa902de10b80bd09ce02dc5218d5f100502de05e80b70272) (ReplayFast.packedGroup 6 0x2c065f98b00805f00bc018832c8aeb01ec2ba4b019a722c0461f41ed8d3e07b2506c3131419351e331891c9a87124424980329a8317149bb4d3f8cee059ca6248c38e0e146c21b80b68e9318cc96845298e4e230c45c92cd0c2a14a43a343518e1622b445c85f70e92079c1c783509a7b0e4c394874a9a775c549eb93be9a6f097413183549a670c544f24d2f8b5e16d461e450f997a143c03e4d2d86960812694c2712a21349e216844c9a4b034c6274a45948a5202691c03501aa4642690c13708e62a0a68cc361039a475c63a47758e4616ac3ba466387c6198a182ca631a3229ac52d851112d6238452f90c50b3a2a9452e859914b229b41828a609a33296c52e8a630d6a136451b843712d6297c38b8d118a06148a687c4d514b52cd659a8a51081229523e6d4cd09361f32686c0fb02b1341e5a782f514b1341601b813901b21eba10bc23f264e1f4c05c800d001e085a681c361023533fe07d852f022d33f606595db284533ee20592e699f30ffc55b4cf78d2257b267ad583070533ce08d90e7297d33c6a4680b48c4318844304cef85ea543a0f6c75303d933ae05995ad250933a62ec85d71f75339e1b18c4e99cb096c1d44917922e0a4a671c0350076121434984d50941336e05c8e7a99b300c40ed95970895335e09a836118ea512c8824cd5961a0f8c5534cd181f6055a632c2c318c9333e1b195ba999b511c19c880b0fc231aa665c0fb23b61f9ca30805d0229332639884570d7616cc24484fb21aa131a00cc019237d330e00c9518997f0064b6242c980320b2265ec0192aad32ee00c92ee9973006487249018032240265bc0192b8d32ce00c95e099630064ac64caf8032437a656c01922b932a600c91cc994f00648d94275803209d2651c0192371327e00c91bc993b00648cb4175803205d264dc0192a45162e00c858a993300649184c97803248ba64ac019233d324e00c922a992300648e84c8d803242fa645c01922b5322600c916e990f00648ab4c858032441a019c019006501f600c807c93df04dc4f749c1990a127c4e04c859c0212646fe4c8385160a1c6f94c819c260a247f34097812e125263fc701263202da63dc7592c6531e62f08713062623ba3bdc77b2d5531de00c913e98eb04d408a4c71826e14c425f8a809233125c48c48d98d322362596c04916590af623e82bc948b0d9452244ed81a613b21a6c0d3069931b63a7915e91771a6445d49e78092279a49cc4d51271200e1358802920f170c4834733880e1cca635c131276127e636489f898d303e4a2744e788de139a633c23d29dd3196066946082f710640bd4129864e04a2631c719251d318638c93c298bf1c649f143518e320d421abc71906ad0d4e38c835298a71c649a54c418e32495a46cc70d11b130ee35095c482d71a8c0b546e58e1a1b9260fc71921e9306e3a8955e98331c4c9034c078e165982602c6772c69300e38593d497f31c8c9814bf58076525a5f6c04f28b92cee00c826123a12ccea4285d52bb5006e24d88590f8e027c0038011003511a631184688c031c643004b2d81b62fe2595c49b13092c2e09880f70a6627349a042bd8ba20af2331c7b121b20c5495e8663077d02b600c84470a1245bc8ad80ad097127e6192841f04ee08a44fc82f095cb593c90893c895b30fe43134a7f81ee04c49d3437d86fa1c1a522c2bf047e4c9a1aac71906a928ee0a08a7e93f3569c39d81b1071927de4b884b693d30c6c4f449f388f221624f8c28b1b1927ae29991e893d31d0496949e788ea13224f1c0cd12b1277677b8efd0e8a3b424e9ce0f1c4e1d1471149cd8faa219c05d801108b1272609d83370739271e213846f0879271621394b2938700d406587ae9367034c06d8e2093571d0409585589347115c29a499d80f219624cac38325960e1a4c7c7090e222b624c2c0d3299125de0a4853f0af125ce01b80351b8125ae34787270ac248224a4c6b511a621d426a966886cf22e441a8729072657341b386312b4924e624286b5098d24ae34a826905ea0a4247ac3e104d60c540f487130d32244c488890b23f6208441890f121a60a44ab896d106860f1423d883f849619ee09d8ad08c1711e421c44c980724b921fec7192aa90ebe09b811686e7137c26a8b2c858b1aa4104c2ad0566076c10442bd827a14bc2b491ed11d10aee00c804d23e101d606884bf017d01c62a48947005e11b201fc361289900f600c871906a64f0c382919e803700ec24d847724c5006600c871911e9006600d89ab003225cc01e892b075e24e44a4803f0c62182c4ce9561132900fe4ce89c70032252400d86b7135625cc3888691007a24ac1f382f522a100f61d7807100ea0c3401e803f0d56428c15842339cd640c41638ffa80e73a1484682c7203d00664bb8019138d01067f98ef3066e419200cc0190036274c4fb4019803201ca00ec69305860b142bf964311c1006626a869300e2125c2798949007e01043a7871100321d9400e849f1fd60ce476f401d807a00fc6e483391be5006626a86930d861214038849709e60ff400c83af018e252400e80751226242c43a88d30daa1b4431882bd099232642299643113a0aec1198e5c857b135434983af003a00fc03a82c3057a0b04b218d3d1b0e32f4693823106e60cdc6b1466d8d22101c9674309866e3e0a039c01b1355)))) (q (q (ReplayFast.packedGroup 6 0x13c955834f20aa1c1412888fd20063cfc706828b01aa3fbc04080831cde06447ba42e1865e0fac170835b06364aac0bf81350496455c1ce8e9b107203ec3f38c7485c30fac478801305c20ffc0c1817f065e0bf441494fd0fc621043f087c9080a0fec1ef81350496455c1d2835d12622844b3b86910e120f046c6882a9263004c17083ff009e1e94415828912623fd2415c18307fe1e9471348299b9e3a6c07d804f15c603540d08a8d1df10bf666b94fd0fc621043f087c90fb61fcc09a824b22ae0d8470a8e4105123fa47b5886085c30fac009804f255631841a786f90e0a0c7c898825110c24f6c3149003195a4f6c15c804f0e0a094480182e1105253f43f0882b22621be443086290496062c12887050e061bfc0278719255a148c0a68cbb0852032465182fd2a420a0c302910e9053092c76a8dcf1c5e0a2c4144cad85e632b40c54f6ba2ae0e94b1c8f6a99af3b6c74d80fb19ad32b638c80950a4610a401943eb80260fac18d835504a232b2720ce151b1a3dea656c04f19790fae00983eb195a0ffc3d281991ec932b6656813b065e04443f0882b006e092c02792ab069e23f4382825127b63d1c15c82e11c82010c067919126463774801d4d9255932b60cc8e9487d7092c0098cad02760cbc08887e3109e21043ed87f322ae0e941f583ff030605fc7b587a5236221841aa86f9063e1e4c36482389ed7072c3ce8e271f02020c07c815687d70cbc1a788fd10c23d1c1f591b10f4a5834794c627221d0fae0e583eb0ebe1e747b24cad809e3a5476d81971c5e0b0c47e81831b9e21e4571c2891d6624c61288cbc91fb0514027834f04a2074c03e401391fa004c8018ecf29fa1f6c8ed832f1e52416c0c9819d1eea54bc737401391fa004ca7e87e3108203dc09a82f31fee23c419793ad074a0d841b1900f15c6407c47e94fd0fc6213c1978f4d201232b417a83ed92620fb27a6c3ff0f4932b63c4901d11fa4aac3c4832f0842064c47387a514c624ec1828cad0c4e169c5c74ae386b6072c57181a1162e239c2d7901c80273adc47e82f31fee0cbc0098edb06c604d4197839d10721f9c63a80fb03263a6a009c363026a004c1ce4f2986ca56ea009c839101e0afcb8d801319ad23f647e8ecf1d2a3ca447e8e950332457c3d18efc9e533adc17981971c5e0b0473a81991db539d6202835f05ce294247ec32f11fa3cfc801915d057e065c73780cf031e3dd407c94611cbf4d5408748fda2b20cbc09d81110fb6476c47e8e5f1e523d340c9819d1e0654bc7204e5f8332403c0cb818f1cea54bc7bd48fd86be3ca40cb818f1cbe23f47b5515985e63fdc197915922ae457682d81991e7d45661798ff7065e10148ab8f3f20060afc8ac915d22bf1cec18d8384a2bb29440cb82e6a2b71f1c3ef810ea2b31c6498a87a120dd455e09d93ab0221451675583191e2d002e09c948f15a21f84005885b087144fe86a87c6821b04342bc51398a9244ce0a48578a24300ec93151078eb21d5c3cf50f58b5216c45cc50f18b9a175c8574ffb853e568a724c047008639227fbcffb1fee093411f90029fef3fec7fb8243204d3fee120824f04963fea873c3752cc91f3623b80810f99439653d89c6a1bf052465d50d5849e57ba835d5d707721f8c42783e8a0c3409483086cf20d542fe5dc84df09b22f2a851d0bd2ac649d40189578842f0b0410b437d8a7e0df284ac67d01312c2e23884bd161540c626f8a129fdf510404e4feb82761ef26cec4c51b3938667f5849d093238627f5d091093e38827f2ce6d097e40fa7f0d099098212f473d4e5d8f2206843c94e23a08e388473f8d4d21113206123824b1fb9007e00f923f190135767188eeb1df613147688e311d3a3a5c75c81351ab93846721819b1d05382e22080329bfb194c89495848c1b111430646df87ca09ac34e86df077d37d63588637280937ce94381ad236137c638c85eb0e7e4f823bbc26b0eed23d648991fb11ea4b42636c4890d6a31b26e6c6b304d60f949fc4da1809600626cec0cb1615366612c829d061d365623894b09b27076c10248a188fa22826c8c6f30e0a146a6c7c4bf29da4edc22d4095811e02541764d8b82760cdcacc4235829209541bb8cbb046a44cca9a8628802b203c32f80149a4f180c94887070a06349a6c4c1d905a6013c301910f0542322c4604d8781b612741a687fb0ffa1f9c8e9933521fd148623292750a0e14823a7c74f2565292e2d490aa940b281417a8a4a990700a46414d859c9e3e441608f989afb3fbc19b90609aef04cc67e4d7383c218ba6b3d1390cee53126b2c5c90375283618a8a0c9467137c5194d6388fa15ba6b0c0e300f9357e6af8dc901aa3b0a6afc0d701ba37126aec36305dd355e30193e69aab35546ab8d5d066e12747774d5d893a41826abc49d1fdd35566e68e0b066e37d26a8c04d009e0e0a6a5c1e30502320e013832c967b013c12b807c805f00bcac884491a952ca60ee820a9613320c5844a9784da30b253eca9709aa29f2593c24f027e50b41d24a3389aa28ca592c37316522cf21b9c373164e13645924b3f9ee63dfc3678f8096133f941448e1095d339fca118e20953719e4338971294af00ec01c80351be1294e5298b3f1612101c54d4a5394a6295c2068ae894a7102c2048a529a9b0b0c43c4d4b83ba183a61fc36323ed) (ReplayFast.packedGroup 6 0xbcc9b5839d029e368427a80c901d6061c3d28b2f12622fbc78c8f891bda335c72a411981ee04625f7c32f027204443ee87fd01920712597c14f034a069c1d883770af244e48a14931829e1c6463f87a50af2566c66389e8873b13bc24b801310820d2c1ff832f27824ab428e85090a06276425184a924ea13d40c389f700ee03241ce893107d62fbc6df8111165e1f82498c01307fe4f0495685090a06147493a818700ee0e74064834b12623a7c7438ea71b823aac1248289008a120409b8bfe9263004c1ff83fb27824ab428485030a3a49d40c38077073a0d2c6e389310f4a176477b4931819201ac28182f3126217240d68163113a32243da86c913f234526e3cef50bb23a4a1cec2f3065e439c09681a706ee1e949ec82e716023b64857839d1fa136fe7c38f171bd60914144933f06312cbe5f78037049a20e47de8e091e1d24c65978931049a371c0228dbf1b96348ca734dbf808a36fc01a89ef044a14bc7734dc79d123a3c4f394e69b7f370c6e38dbf007227ba76cc2f31c625acc7758efb098a296a766c475063110c693a84650862148a74dd601018d27be02289ee9d273aac74a8ef51b9e3ba475980d9165e011401a84730a62091411243a785760e9c0964e75943e0bd45324e4180765392717c28b0b193826240831899af02047f74cad994600cc0ec835697df04f40988f1281775c1405d4b2f826605047494931890211d4772492da2123f2c7df847322892106501884091fb3bf40868f649133528c9a84841802606340758743029e2c9c27b870522ce02cc1ab931104b6008c03e4743831a062404492ad0a3a1c1428384ab26a24b1c225452b8bde19cc38192c306a90a5609c852b2d6d004e14a80130d9e1d0c8328f4d0e860a5400986cf20a64194420892d1c120a2c4988cd69083004c36782950e863b341978fa5247a0faa41cc04917dd1d0e50187428f6b287417a8a628e870a543a18ed1065e20e47d4439d8bb2073e09c81112246073a1aec139165d0c5e36782f31c4241f44f88b3e852b22641ce83170f6a04ec19781110fc621043f087c90026093436783a50c8e0a541ae87a51c4203546918007132226b42ce809e86bb0cbcb0683ff2186189c955834f0ce20d7437c9650852b053409d832f02221f8c42087190306039c95587050a46043441e87a51eba23f40cc901b052a422244cc39d0f6a04ec19781110fc62104009824d0d9e335c656439d94060c5a1aec89907490c5e3da831700260e7487d835d1c2b3d340c6435d8d9e43ec09d832f02221f7401b8f4d049a1c64955870506ba148c02484750f6e032448b4cd7a55a1c143d283ff25550e763da831700260e741ff937b030e335c06a87a51bd9363623d831899af0cbc12687a51bda04ec08887e310821f841d28e150c8e3c6422781a31ca92b8e07f812c8f6b004c3678ae307fe1ed43d28ef28f6b280c3da4ae38f6a004c36792ab0e0a4ab45018ed31de624b46e4828b12631e943d192952b7e583431392bf142628742cb8c24925b4aac38287190a46039c48bc7a5107b56fcb0686272a9d1ed618b80130d9e3a9475687439e9a0e72365c3210e32148c63f84a92a4232521ced2ab0e0a2c9a1aec2e11f750c5e19780d9027e0d7418b8013049a036457183fb07fe0f7c365813f038623c4197818701360e7402281c50ffe200441e83a50e86191c2648916873b026c09f81c50ffe200441e83a50e8a1d0c32387a51dee245c74b913913ce3baa18bc32f01b204fc1ae8ae302a20cbc009824d01b223c41fd83ff07be04fc3658cd712da26b4496826b12620e741d283170e861ed266bcae303020cbc00980d907fe04fc6c681c4922f335c3dd896d135a245c4964cd792d226a449489178eca09ac48b4ae3827e03640e18013049a0cbc5718e1519ae062270ac11106321f8c32394e09b1b04fc12687ff100220f41d286470f4a348c6e84cd78d9e335c955870501b2070c126832f164e00f42e781ad1ddd335e95580d9049a011418d8705027e070c1708b271dc63b6423a836112c2464a571c1c315c60622656d23b07492b8e09f80d9065e0d7400986cf25561c1406c81c3049a0cbc01e8ae31d222c9e38c818d13b2148a571d2ab0e0a070c38c818d0a46069c4ec8a098b9e3bba01ec13f13222c9c4c686472801004e009803d1f4e03647678139065e0d7201ec03d07fe004c1978ae3027604443ee87fd0f4a28247e94ae3807a0ffc3d28efc926320f4a40403d80260cbc01e8fa71d9e20e606c83eb82720d76a5c8110807b4aac009835d07d600f2415c0d9189d0fae09a824b0e0a1c64197818d0a460b844ec83eb006e455ca7e83630fc23e4c8098b2d20310fae7558ef10bb6092c75b8eab06c65b5201ec013007a06221e0c35f22ad00f6009818d065e092c009835d078204ec08887e310820e943f09157006e4aac38286f911e21c64044852305c20fac02681a7007a06940b38829056a1e5417e48298f4a1e8ca8190c287d73c5c7aa8b2d13b23d6a170c05105c10f06955831b1d2a3adc17981a503463b6c15f8e7486bb004c955831b0df20d3c027913110c218a4170c18d05c2062217ec1cb16422c542cd8b0c85c31c1438c80890a4610a46514013865e004c1708ecf05fa060c0bf8e0d1eea035407c810f0fc21f24a648497093a526c83142fd9d9e)) (q (ReplayFast.packedGroup 6 0x1c24125851322ad0bf6190865505fa061c010827b011e1b2c17580f3167937766ee8186812b1c64291870307f63a3c5418095030e39040439666812b023c04a861d05cd3a3eaad80ab0ca6061c36380949b9b5bbc5df8a25163e373457e408d80261c64291808d030e058c63942fdaab60bf464a4c73a9aa31cc1aa4ddd99e25234674c06b19451956aad839d05fb01bc6e78654811b1c64291816f0302004c4788235056a53541aa86f9063631cc70f951b011a531499482fd15ea2bfc2ce8aea98e731cc3298ce90cb131ce3638c7294730c84aad8ddd192928be51784d51471390637c86ff0cb6196422286c71b9e52346514e1faab60e746eec06f0cb5376e1ce9306927724ec17a892e99af3b447a08e0f19ae39c23e6d093213e3a0c8558e25084e1f326e7c6c72bcd05be009816f069d343e2d48b6499d301bc2228ca298e71be4af38ca308521114935862e9613189c3d24a838bf61ab21d2c13b27520e92049c27b01260baa53ec013255a147438283551a6e4d22523c4df09aa2d7211ac0130c6608d24f8d41914fa29ca496c0cf1c9d1f2e0538ca28c674d749e987a487fb4ab428e870529aa0d5a1f6c92d05ea343c683439d86421c140558c94862f1964b46807c846b3d3411a42878956521a11ac013039f4aac1a7870502df1c64a6a852280270bcc1978013073a073c1f68b3f02de08d43678ef31c4203e406a810f0fc21f2418b943f0696488a11ac32f1c4e3bf406a80f9021e1f843e4943f13e20a247fa834b210905be1ce81cf05e60fb459f801302de052c197818301ce18cc367824d1de641f401b80f9021e1f8440582351eba04c4143825b1976427441c80cf05f641ac73f819d21110a1e83e8ef3050e3fca11ac32f0c661b3c1f6839d1de6073c1798b3f01f2043c3f0880b02de060c83e80e7002601343e5823504b6066486f90032576422484e86f729220ee491c862d18e508d683e8ef306ae0ff411a8ff28f97052c9e092ad0a12140c0cd812d26f22c04855463382de039c0c1839d039e0bcc1f68b3f0026052c1978efd01f2043c3f0880b0c6642b406e8f65148e096c65d90a108e20c6411f87ca948f421477e8ff5050f0a1ca2387cb990a48e2319c633065e0e741f68efd039e0bcc59f80f9021e1f84405816f01ce060c009804d0f96096ca6c47cba10a3bf41ab83fd1fea08d618f8287288e08d491c4633865e0e741f68efd039e0bcc59f80f9021e1f94449816f01ce060c009814b255a1c141ab825b197618cc85690b121423d942eb813d08fa2a0a319c01302de060c956870506ae096c07382ba8a4b56fcb068627016a00a410343ed87da073c7a6818a87db05bc38c818301ce1e94adf960d0c4e02d401493110e0a20f429141cf802605bc0a5839d02fe05f40e785250d9e09347798e2120fa0354145818f1eba0c647f784750c82020484e94931cfe01441f68ff28a4b0cbc7138efd01aa42b4842849d051602943e387df18d6063c7b241cf82de05f40bf839d031e073c36785250f4a1e8cadf960d19d2189c12686cf0f96287c320863f0c660c645178a471bb6127c44e83691ea11f2e12686cf16121f2c88783192b62191c31c8bb299d3033c06a81911b751f2e6ed828b1e8914960e786cf02de05f40bf839d1da6372414587a50f4656fcb068627143e18fc3198a2f148e127c44e83691dbd073e0b78013031e05f40bf839d039e14943d295bf2c1a1f2c06e84dd06320be4496d0311439137626e84e316911f2e7a38ddd093a0a2c5094525839e05f40bf814b065e387c83d818f01aa0a2c7ad94fd1fde1f8400780811016149473e8ff100960fb6070825b00f9073e0be817f05e60cbc6af8dcf1daa3bc4145849d014a1f2c42783ec82df0e7449690fd02de1c6419781cf1c821b3c7798ce90b9e42748558541086139062ed90ac839f43f472086cf039e3bca720d0fd039e3bf24f7ce911dbe01140998e40925b27bc4964a3f8eb228fc3c1810089373a546e78ee10266126c52288611b7d27be4f78e149d133bc4854955d1eb538f612d8356995b279c77149ef8e3231fc044816f00261e9488395bf2c1a02d49be89e92b3505be0b7818d07fe4ab4281851d073a0cbc3d289ef21f905be1ce82f3065e05bc65690fd167e036471e80d90d9e59547794e3dacaa3bf24f7d2751c7a1b3c4f74e3d81b23bf4749835c995b05bc496cf4d031105be1ce832f03020224956851d0a0e14242818cad24ea24b4367816f21fa27be7798ce9213905be49686cf255a140c9b8851d24ea18b4284839d00260cbc7478e8902de27bc6748f111f2238f47e14ce9806e093406c8139254127be6749096925b0e74197892d1dfa3a7c87e492d873a3824956850326e2147493a850900260cbc747892d13de3a7e0e78e938bb6176485249ef9de2176c4f74e8fa1ce069c4144dcb828e372a0b7c1cf02dd3a2675a8eed1d223b8c71ec5310c262e0a0b7cf111f7644547e180f70a6205ba4f7cef11d2a3bd475b8ee908fa08fc298898313dd32b60278cac9c13036406e8fc69b970ddc0964a459de23aac74a8eb71db60374522439d94060e726e3c11118d604f47af4dbf81b23a547598ee11dd204cc1228bf49a2b1c644ec8bff92ee148a5f7c0431c792cbe6f580d51b7d24c64ec851c9083033c06a8db6873b004c420834b07fe) (q (ReplayFast.packedGroup 6 0x17640888ba10fc248dc31f880b06960ec47ee835b28d63ff46e595bb1e7108a603b80930e8618cc956850326e214749e083070a2a0c3c071806b019203a40c3951b0452172487891811f9108a65d089170a0e1c141978163191209dc11481e5069607ec4e989dd0896371c1ae84970fc20b3c72a422983b208a41d88354922f140c28493c1025a069c0b18c89160246ec1a590c68c674ab4382851d031a06241ab8687011218ca3a1c07700260cbc3a190b51f42412c7658e070bb2034c1ae4743825e004c1978743030242d44988f731f42412c7659047268a177448b4743825e4ab43828013065e1d0c9558357028e551c7d0904b1d96411c2ee8dc7122f1f7c9cd407781263d3403b46fd8272044489186fc91e304444f387e08f3b3b147618d5f1d1638ac6388ec08dfb071c36cc0d3019a36e236bcec71b8a38ac4de8ec08d973e7c76482951c0901de95687050a3a06340c48357011201dc3198687804601ac9889167192518ce283807d191202c40fd844a80ef063428e8077122d18767658f391c0e3fbc0408e6c8c3749d481f45fd886218ba1fed46b1ff9073e93a862e8127024c1fd83fd039e4d740a782630c3a4b1a049c013065e024c2fe8263060e186c281868702964aa41ad86331d9615e428e83fd209653549c48183027a3f747368e0702221f843f187c9261a53ec7fe904701de3212343c61b0a06142404983070bfa004c197868706961b2c92a924104c61b5c2f8865a8daf3e847658fdd209604e408885d90fc21f94405889328d63ff43118dcb207e348479c46cb9e9a1a1a32ec6d90cba1b5a343c61b0a0617f492a83fc8c37024c18385fd04c61c6463f8013255a4d74920814f27a60ec462f8df10f3a35622fec0930e3231fc009832f039e0ffc18386870dfa1c1428385090a0634dc1aa94d50a3a196c32c85f10bfa07ec94a87cb0f3a40a47659039027604443f0885b138e40fc028861b0d951f2eb4686c50d973a3c01946878126073c18383ff11e2004c38c92ad0a4653541aa86f906361a1c03d82570f4a15e4365818302fe39749b587ca8d9701ec38c92ad0af2073c1ff806f0a4653541aa831b0df223c400989e326d61b2c3299129088a28e465140c39f42030c53ec5db208d28e63d295450b8e058c2ae81af05f9278e3d284232066233659a96ee91331a4438491508d971c6429194d506aa0c7c18d865108261b2c1b446878e32148ca6a8355063e0c6c9568093039e0c1c1ff88f118fe004c32d8659046217ec22284470d0e060c0bf9295293659ac3e5c7a5084640a47658ffd2066381c7b99047190204ec0238a5301ae03e427187bc8d0f1e941aa831b060e0cbc343842320523b2c7fe903319020f02343c6ff1be61b146ee40c39cda3e8476580cd06b9024e06180930e0a141c2818d370cb619643438355029e558c1d846878a0617f40fd92951b9d024e06182b90e3231fc197852329aa024c131935d2482053c2f893d30c220ec462f8df1045e1e746a288051a61024e38c852329aa030c1a78c730042024c0a68b3b030605fc51c4095a07e3b2c79c94ab2099024e38c852329aa0d541a783ff18e6004c343807900f6095c130809501261b24172879d0d96058c27982fd9f42411c2ed8e6d1f423b2c4f18f7281271be437f83ff0e32148c63f809305fa2a0a343d4d506aa1bfc639871918fe196c32c85fb0d8e39046e640c3a55a147438285070a06535469b865b0cb20d542fd80c32ac64aa215ac1f1046b16742cc8b4683e32d242cd8b8c814f37b47568fef1e310236075889880270234053850324aa029c28285030a0e004c0468263046a0ad41fe865907f64d7446686872552558c0f846878a3a004c046935d0bf60ff446683fb04c61964a6a80a70a0a08d415a80c303e348d470f87b481871c14ad58dce814f004c04682630186052c30e808d0186004c1318235056a0bcc38c92ad0a464d7492094d5088e029c1ab8c1f07f64aa491a8df10eb631f4ab287b48187004c046826305e64ab49ae9241029e030c1a3834921ba1c64291818d088a1a1a061c013255a02349ae85f1029e49040618263046a0ad438c832f0a465354223835707f60ec491a8df10eb6331c68b8d310272091408887e1101607c417a8d070b362982343c6f90d0e01ac3e54687a616528caf3952b0169187618d83b08a2732c421a40c3a55a1c6429180a78026023492086c7029e098c17980a707622b3c6f8822f0d0e030c17540a780a201b485e83b0811b02342818a7d252a02343828355002634dc53e865b03f617f432c92ab07f60f7c38086f70dfa23c411a82b5065e373c49d8c8902c6061ca4680a70c3a1b1403e91f90a25373e38086f70dfa1b1c6e78c891d1f52346e6d521030d1a1618f8321192a322c9c580988ceb19d434284b682df483438791f2811b1c640b7808d0a4629f41fd83df002623c411a82b529aa0d5437c831b1d1e4a546e68e5d9cba59ac2e395450ce237f40cc855c9b9b48d43488bbd1b9a1acc3848723166a49f2747c71902de0234291801302fe29f40a6818305e631cc51cc27b03a6031459e909505d502360b7808d00261c6429194d514720d5270fc59d1a0e559251cc3fb0f6a08d415a923500261b2c2ce8d0714251b2e70f8a3902c6061a32ac2f514d1144e91a8bbd08462cd46e6905d1dba) (ReplayFast.packedGroup 6 0x94c16782b90e0a0c8418d86850cf6044c4a383fd1d3a38c47798dd1019614921fec6ff07fa03e4041810f0fb6476c3f9942302b2160470843fd9ed23ddc7be8f8107fa138237fce211c4e37e47078e1b09b6138233dc07b0af2149c016823b11fa19ec74b8e9d1c623bcc6e88ed11d7203ec065847f006a04d461f467b847601ec0868f5d1bbe3d0478280d708fe19ea356c43111391a1e6dc8e051c02375c0688d368a4b518499694fa89c304ec47844db89ca138426d8bc687fb032c06b8e448697002c501800b01ce060c00a834b2b7e149405a835700421c14801434b80160054adc80e702fa060c0498013065e1e9459f8ecb01f2043c3ed91db073a4ab438292ab02960d2a1cec14d069732ec100d0471cda53b481f40158016039c0be81830126004c38c832f00de08a4382839d0a46553c41e85f104020d3c12a825f0f4a2cfc76580f9021e1f8440583fc8017002c9b5801483eb07d406980db1c0107d66f180d71f310056049800b002a06341ff81f5030e023c30681a300263d341a5460d80de1c6463f830704b20b3c37f87050642325465185230c1a10ac35682cc83eb002c9b5801503ea245c0c6818700260cbc7a68686922f005400c81f5031a0c1c7a68c7c83eb002c9b581f48db30d747cf8f091f163e0c18c81d70c824cc21d3c6d91c96032c6f141f5802a004c48b89b2803300641d381f493670cbc0618c73065e372c4d98dc897932f241834917802a38521d3c0d701a236da0facde70196393a00cc0d301b603346dd4015801601ec03c806f0e320054043891718e200649a885230a12140c64483a703ea0d5200cc00b002a245c16780190302024c009832f19b62cfc76580f9021e1f7c7d090470272176c9cd4cdb9e9a00622cfc5810b3d31c60058015122e4c1c0438019030201bc38c807703ea0d5412a81e504ee4e724f3c07b021a3ce203bcc890a460424705401580ee002c00c8181002a279c68a80131e9a0bf24f3c013001600544f38c7100f601dc38c89d9279931c619780c293cf002c00c818107fe57643d04515a66e408c1b0902e802b002c00c8181047601ec03c806f00ee024c38c832f060e096412f8253059e0ae4382832106360e7429180b52a9e01fc04586090ce20bc428a89e7025a251c0d9852709de005477d8ead1c623bcc76880cd027e2cca00ac03718e204e408887db0fc2476c66d909d215a406c23a801499b7036c5968cda98e300dc0168c711caa3f4c7e48fa90fa6034409d90d493cf002c03b807b00f201bc1678515073a00640c0832f13ce06e2638cf671caa3f24a768fc093cf13dc2bc85270a8231c474e8e3113ce3ab474b80cd23d131c6638813902221f6c8ed810d1e0a3d7472194ed1ead31c60868f188a2b002c129807900de0b3c1ce80b501160c1c04982590e321c14291954f0c1219c4178801907fe10843d0401980f201bc114839d1925002e03b80930026002c0c6818718e2385400c81a32af60d2e765832f208e3e8479c80db069631aa00cc04b003214540d581491f423b2c7038f39209a034caae4d5fa08a20e481d4c718016004c1978d5f1aee371c061832f060e0c3c0648c711b9636d4638cead0572279c6388e309b973f246f68f191caa31ac97194fa9b930c1c6dac2b9065e36d2639c9e718e5371e6bb8d5f0016061c009832f0d0e0c1c18780c918fb0ae40c381a718fa3f247e88ded2cbe395263ec1a7065e31f46dac13902221f6c8ed835d0bb62ba263ecefb1c62374463e8ef29aef357c0058515002635dc7d08013065e04e408887e10f9239b47038d87a9ee125c2774d7780263b2a343c1a71f423b2c82685cf0d0d357e0058e149a8b3e647cf8f091a6f11fc18c4d31808600dc6e98f171e1653ec09d913e9a4353ec23f8045026a093c61c4d179b920204b8344c98bb63bc21a5c7e10272411c8278e071e7211fc022938d0992093c7ee834b2051341e7618dc51d423b1c7458d870a6610c47604ce99c96378c7cc965f1f3932067618dc51d4238ac7638c7d893a5302639c307057238c47568c719ba235dc74b4c5f9ba6597c78a4c49827e04cc7464bc9884206fa343c6fd1f41002e049800b002601dc5e491df0d0e2cd40a490471f423b2c79c8b2781b61e762ed94b48d0f037c27a400b8026024c03b8bc923be0cbc005814f0d0e06041a582fd01d632ec7d08ecb209e39b47ee903f02720334478468780ee002c0a7801301262f248ef832f01862c9c07587050d0e01f2005c013012601dc5e491df0f3a060417e809300261c644ec80eb0a4613dc382849722ce0d548878fa11d96413c81c8f731cda3fdc23d80cd00152f267a68bc8983f176c2e7904297931c6463f879d29a61e9488395bf13d24df46494b358096037c03e4a839d323b0c71585bd1d8d1e760c480890f3928e60668e7e93cf3ab42ed8ef293c745ac6198e6693bb18dc62449d3a17e18fc5e449319d86176c75049178096376a3cec719069e4aac382831f0a46081c8b3844519d2324a3a1c5d9208118ce6da94cb1c7d01de95687050126004c197807704520ffc16787a51f42412c765904f027217640888ba10fc248dc31f880b069609541fec3fd1fb90ec67618dc5093a1e72167c25904be0d52114ce3d255501de95685030a12024c009832f00ee1d0c31982291f42412c765904f0272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fda61cc47708fe40da4f7c9ef1de12fce01d919297db3a843678eaa9657133c8a286cf1a892b460998a39a97253f23cec0db0f3a3cb2503cebb0d9e3b3a4f6cf950d9e3e9a4f3c991131a50021d2d1171d4a0e947c249538d9e11fc1278eaf06323c6a1c5c247027e036c367847f07163a2c77f85db066e254c568438b848e04fc18c838b1262539a4e9c16d006526fe005816508050e9619b83a49367006468b8e2c9363442c18c8f10874349d44ec8fbb1e223a947d28fc71f0a3e4423a94fd06320cdc1b183a10fc525ce02480471e49245e02380431c6d23c6033806301b6091c1278fed1bee176ca53483d81b6538a3e6c80703dd1bfe027825300f91a16267910b08fe11c493a8fbe87230e444b98e291d0e37047518d211d550e4606880db1c51092612484e308fe135c1c883371c1a577473743919bee577472b42498d0a0e4437f8f3f04923c7237fd4fd0fba1ff4a714391848e093c1c893371e411a1601b83190d0a0cdc71d8dd929f6010c61c4685863200dc6ea8e35093a010c27687b68c87133c00c864329fa1f843e48685122e3794a7d8e4c8d0b394ca7d8dea8c87133c00c8d311c65149602f867b0a4915ae0218e3e8a43035c0658e7e8a1f00dca1344e19d423e2c7cf82431a890ff627280db06d63e7a1d8cfc907d63bca1cec9d306d727745d0434f858e21e2170c08129090ab606d8a38852f04ec09c81311e15024e7619045206a408c0498f30845313847614201826a006a0fec6490c8618ec62a41f79c42163473f409da8a602740408e78814f39546f68081014d062e0258d60827b3dcc7038b2b2071030ea5180b4803b3b0c7648dc51d76007475f40af809e01f2049c24f1b19007609f824f08f6006a009c365266d002e00e8a0300160fec00992ad0e0a0d5c114851d003a4aac0a580930ad6030c28380af2b9e112a057c3fb03160a5c0c9850f17da4c742254013802602bc09e81f71c0e002c1fd818b1d9600740c8818f07f907de0098093015e04f476581f7003a053400583fb065e05f40738b3f01f2043c28787db0096476c1ce413d83ee02bc00e814d0126002c2b583fb0e3203b41868cbb04de04f40c58191032a064c0b3936f0a1e00945f6931d0896148c70c87cd0a062fcc4df413d87f602cc14f813c83ef02bc00e814d0126002c2b583fb05061c64009832f00f207f411486ff19d60ab41a787051fba3b2c0be8c850a46279c7b98ffd06d2065c97991c1040102be89a800a803b024c005856b07f6063405980af018613dc00e40c3816600f61b592ac803b0074025800b07f6063405480af0166024c2b580130e320cbc89a80c3027a07dc14f8c891d96148c01b8369166a04bc0a78111007a1f8402f8fa1208e2cb481f40c380160fec0498013065e07f411486ff05c23e848238fdd207e3b2c827813901b623c200ec00b07f6063405780b3012615ac009832f226a007409e829f018500f60498013065e3e84823904f2052176c127803c827b1c641ab834f0e0a053c00ac0150a45007619786ff01850056a93807c8017005400589ed00390056005801d0126004c19783b1002a14847659047209e412c2eb847f027a04443f28893033e065c2b4860da09a14bc79c4521802a4dc4005801d033a067c290450981ae14247b7401580160074070804b029a005403e45219e9a20a2284c08300ba035c798903b159a410a00ac0150476002c1d8801d0126004c0c8819703163d347658e07208e413c79c80d71a6d13868118f31199e3fe21d8c00b003a03840498307061e1bfc1ff80c50c190d2e1a590ad08ea42721a5c47f08e24282167ce671cd634dc71c401d8016280c00582cf2b720d2c04980130e320cbc284818b09c24ab4281818f0d0a007429083b0803b004c33d818f01260cbc4d887db0fc21f948ed87c9112620f4a7b8193064252fca118d531a9e0074817483d9cd2399c7358e3908fa04f42eb83190c92358a342cdc51c0a38047018525136211fc2eb813d0c924792270c00b069614240c5818f0026002c16795b901260d2c284818b107a053438c832f03a606540c98cbb0d0a13844d983fc8cf7032c06b8e6689c319ec27087db1c72398c73287e7007d26cea6987a52186469cb1444e18cf60c842709045049e408a1fec3fd0f8e1f7ca7e8f38922f11fc1278318907b3814703818f0a4a090c1248dfb1bde3ca43d24509801605fc1ff82cf2b720d2c009832f122e4f0495685090a0607440e98cbb107a26cc0cd812d27b22c047a6904c9367004c19783b113621f843e48f4d07f90ec67628ec30bae0ec24d8d4fd022204f479949178126074c7a6817f00260cbc59f8ecb01f2397c1ce483d9bc236e46e28e011bfe03e40428e5f28fd0b3e9b582ce8d0f39b498f8e06859f0d2c0058719059e062c1148705031e4ab434385228dff096412f834e8d0f1c1437c818b00f601bc0ca8163194610a450346859d86127436b44e18fc200d4065832109c119eea7e811102763cb2190c7db0fc2476c3e494bf09aa53da167c34b001605fc19082ce8a4b1a1c6e242cfa55a1c14167823b0126004c7a68b3f1d96381c016904b208e03e44d844e19e6204c46af43fd9cda53ec8234321801605fc1a5809300260cbc7a68321167e3b2c8238e6d1c0e03e48ad94fa8643002c037834b01260cbc183825904be) (ReplayFast.packedGroup 6 0x43dc0f0837b0659025e8858f9f1f7237ac78b8e0913d9024e3d2960d0e2e1e0c3c38105004e1d64005818d18fe061c1ef876902a219b41e885230a0e140c282949f0352580420f84f50976006404b84a72b6222741e986250906006c3da95151cea317c2f0868f0d6e0bd450889ff141a2a5a00dcb090126006c478879c812f1d6425d822b1612006423680970d160f4c36c8d1707da3a221e8c1870cda31fc3ac81070016145c9ac81a92c02107c6a582db065a1a2c22581e109463fdcad8912900320f4458486d90f6a345c2648e8907d709241f546d99fee0f4458480191902307c36c8c4906d609247ad466d83522f220e7c1cf09aa2bb45b38aa90cda2c3a082c10526ae348428b8a310f4a4e0c8a44d21a6ae1c6caa0860f270619c49514d1781b234560e289319002093436789310ffa1f743ff803729fa4da47a94c7da22e2fb47cc8c7d1bc5073e52c8b5315d62c343368aa6820b1e0c38d85e9004e1d6400581050f4a2b64350860f26b2061c1bd81e12d31041638d8105240a183a082c7830f0e1e948a4810500f615c40e7865899e31ed4a8a8c5f05ea165c509485990b21ed4a8a8c5f05ea40c46c24c5f8b2e2962082c7870bd2009c0c387590f4a1a84a90878326b20414222851721ba15e4ac5803303c61a2cb0b959c98ab31540868dc11d523a94b2f8e2898ab3c4462f8e328c833d6c99b8ef08c731904323863918a915ae3db83190ad533ae3778c7e995b32b482c8f4b06c64032656ccad1e7a0d7c7934cad86c20d948004c9386c20d947c64c3386c2313a4e5c6f3139527be2e6836a92a704cc09f8f3c925b1cec4ca40bb810a02ea1d0c109190d0b6e2f6920a84571a142538659125a194a013c0270f4a1c5cb06822b0302148ca0582da84570e84115838b829e33aa115d5d901be13d41d087a52c1a009c38b95d9260e148c2818b290096021c6448cf116121a9c24b80df0f0a1e2400584b10d12031c174941f0456183c23593830a2a324c0fe838b0d9e07144f787fd0fba30ca1c5c0930f3a0e2c4a94c93961232b464945158a2a0dac68a4cf187421e94b0687170f0a1e2401395d9010e037c98386a70a46140c59484f50096148c6448503092e002c2588689018e0ba4a0f822b0c1e11ac9c184a717da0ff47db8f1114fe3eea4eac63f23410e861d089d50302502c3d249d5abb2009c4ea4cad9b7e5ad43fe87dd29fa523c7814c93a06e40f476494771ee130cea4794fd1e012cae34284a6965342d42bc49d592fa26c606f80871d3525ce237909a87430e8489a9306925b1c6ca0d4917a83e13fc89248599f2a3c247c589d51d41129e2538bec895f011448b44a7a216445c59589b08743009c3d287172c1a57640c0852305b7527c64942818cb2194c12e9608816301144b9402787421e240138441015602c40058c33004e02cc0558437016e1d641d087852b2e146428b87810e0e078c3d2953f07f20a04005844716521e2416d8441095e129c255892d0096216416e803301ea2c242e392752a5a49b468b851519e207143fe88010fba042c26486cf126332b4758451581b2036c49885151e61345e1b58d1528ca29147644d1581b2036c8224cf1961252ec498492d804e14643d2892d2a7d278e06c89e28743009c05580b30a32145c3d2953f03020fe40dd8437016e1d643c387832b2e1c1c0f1960105010b6e3ac8437016e146428b82db0f021c1c01387852b2e078c3c48441015612ac05880b3088e002c3d2953f03020fe414083a11867053c61943a18eb210dc05b85190a2e1e043838b2919d601ec2b894950cb6445caec927505ba49b41d084e107fb03741fe4bed97da3a92675c5c70af130ce1d583b3190a1cec1c6806f196d2166166830687a31a1427042db804e110405580b3086e02dc28c85170eb2002c16d873918f628c4ac58cb70f0e565c1e895ff1a950b6e01384470a32145c2bc807b029e196c16d47bd86be3c1a16dc0b3088e002c03d820d08820b6a342c85913c50b6e097806d015602cc3d290b52a7e06041fc82db0375138604584e085b7445c21b80b70eb21e1c3c195970e0e078c14082db00660b7c1d08e4901ea2fb43428c330f790dbe1b783aa989353f407b87db28ca1f9c06d88e9207614cc8214027a26a009a518c73926ae28c2584c139189117ee09996410389009e98385190a2e009c2fd80790cb657640c08b088bf710dc05b87592a9e17ec5038cf0804f145c005802726fa33ac68a937d0e72171c4144d158e721e242ae8b0906d133ae983892c804f146428b80270f49336e19b91568c1310dc05b82a705560a6c30488c10d1530e63ac878307921c1a503c77f0d8a1e149c18dfd0ab9022e0458fbb1e223a947668fc6925b0604aec4027ac1a4e8c649954f004e1da48a494691a59022e3678a06804f10dc05b8759016a324c893954f004e022c1fc876922921a2ca0f877f0f0e0e0ca52870690b30374496401d90b2007461c4951849a091412589511fc527b688b8cdb026a27b42778fa499b7011461cc03b0f761f1c24f94a10022498a0f8c1f1174508066f18f971e12442c1008f98803b1f1c9cc401b899e30e400e83191bae0c6400d8f2e992b04fca5e4a07a28a11c47df479d8f3a281a63ec4cf01ae3512639c047232531c6594820b0bde1c1a61fcab109be2a9a4a8c23b12a2)) (q (ReplayFast.packedGroup 6 0x145c04b801b0292002c07f81650a1e2b8ca528c7a8a1f006c276c149094f04ac2bc449b804e2fb47e38d851f4a3eec72784e10d0a3e4401b813b08ea184c43543d1854e4c1a1e0c149009a1d6457181630e7632dc9ac43a586fe078411c4309ad6a448ca474097812e006c3d2871717fd0a560c382a30311025e00d814900160df49ab87a52c1a0ff42bc854b0f3220a436483f9093618c432c899d0ca613d411d825721ba129c1ef800b02a206040fa8097187e0f443da8309074a0a5450443099d4a3e447d283c11f65025e04b87b507da0fac2768a08812f13241848097183e28b224dc3f9029215e42a587990d9214643ac91392c1a0ff49ab85172292126c253c187136206f224dc6af0cfa19c421b800b030215ac22584972ce212dc4fb80790192133c09582371fee009c2fe849b094e39d451b8ab8893718e424d86d70a1e04e409d8f948bfb024c2538e750d1e28dc3898d3b176515ae09582da89db173c6be43eb87d63a92184cea106123e52270cfc51c9e13147dd44c99d86408c19b8fd8893f316462d8c568937126c17a8a1f0c7e282a24dca4d0c7e293a1f5cfa5066e3e121e8cec31f32307c1ae437d886e02dc28c851702921d643c38783147e1c1c080837d034a1064b0b818703121e9416d8c83065a1da40f1868b2b2e12521e7cb5309be2e8a0e7ca85151e2a846648a94825f073c4f841078e225aaa013c049008e010c72d401b8016006c013814f04b60eca013c00b0eb2009c00d812f0f121e0408387a5139633ac3c287810eb21c5cb06838b2232507c2fe8280820f10dc28b8519016e06340c38707020e0f3ca528383226a507a1d2c5cf1c39092614e8306825f092400d800b025e1e941c5c7172c1a0834291807b279504be124801b025e4d5c8c691cf0f490a0614091ce84cf1e0c3ac85e90e0e07743d2960d0d4255e2097c01b049204bc013800b030e1e9438b960d0a46507c2768505097606a4210885919e20f42097c259025e1e94a4f96188493006c005851704ce28c4124857900f644d4106429782ca058420181f900650926013801b29aa002c0c6824904ce4d5c28b8a312182061c14b873b10c2111c3bf85190af201ec7fb969f0716061c00587a52c1a08140ed82e902ce0e946568af515e60f4e2cb8aea874b07d42ed87b51a0e1374a45438b83ea138214bc60526ae10dc05b85190eb21e649ac81070d9207741e78cf50659099e0138187031a10dc05b85190a2e006c3ac800b0f0630e49ac8107083e5292124c437016e1d646cc829d04b2038ca0f8205060e49ec13b86c926b21e0c178408b984e13d200dc01b0716022a0fac1f5074904be3d2960d061d006e00d8027031904160248bee81630a5c74381351d45025e61f837313e20c5435b826d0da61bac1e2401b87be022c3c287810f12009c3d287170ed20fe4058860f012e13b400d40978cb654b403d913c8037009c082808b0f121e043c283df0f4a1da41fc80b10e2e183c00d409393aa50cc5d5401b804e022c25d809703ea1e043c48759001633ac0c389cb0a4644641c385070356006c4a886ad093e07d452b846d025e07140498931211d04be24f81f509760e741f5849a820b022c3d287690e2e009c3c487810f0a0f7c1fc80b12c1a1d6485a8ceb139644642bc40b1ac1a1c5c3ac800b086e145c05b81870e0e041c2e3937d0af201ec036812f216a49d427a80b10cb64e0c2228d730f9502c638b8759086e02dc08395210b8e49d438383d32292227408281f50492099c220803303c23fdc0588cad0c8218e48c9426787a610dc05b844b11820b6c345835b132a0e0c15c82dd1366099c99b8f5a84cf07f431c83190ad63cf43ee8632849304140fa8437016e54840a881070e0e0f4c133938b088206ac176803303c23fdc05884c9094e1ed452284e30492143a264c47f2325099e21b80b70e0e0c4422588c1073a0dcc16d868b132a0e0c133820f05ba0f1442588c50cda132426c84df04922afa336cba12bbe2e72045c08b0cda002c1d58c272b4e588a336c00b0116107c1d54643847608dc7fb451581c6062c18080c68723190c1c8449f92a604cc09f8f2d0d9e3cfa049c7fd0ffe474c28a809312e61eea00ec49f003918cea7e95311e3d07d606c81f4874b07d406e80d51bcd041663e911717da04143678de71f4a3c4406a83a50c8e0c6228ac0450086001c319409383fa18e43dd408b8f4a1c5c045809309db148ca4f84f48127024c04585171462276a253c6cb204e3f6c19b8ec887a700dc01c80351b8504167c38fa71f3e3aac19b8b2e8117041404993570ca6009c3d2960d07fa022c25d80972c1a4d5c329897d0f321b24100c3d10f6a39d44ea83d2812f442c04b82010d9e3edc6f38f1101aa27b2045d60d07fa157c28b8a3126fa15e409793572182022c32984372c461454b008721094e307c68a83d2894f2e846038b9a87fb42d4253408b8ca6445c63e808b01aa0ff46f344a7860e1b243cc87390af10f4e2ed85cf2151024e08280270f4a0f4c049865b0ca654b403c807b04c215e4281846309ea129c01387832c1a1c5c291844b092e06a4b008c55161213b43da85db0b9e1896777810d1eb113b662a80191902307c08681c71bae13b43fe44a7804e061a1e9c3f903190f4625d89c1183e2d22100d11703ea08047ca437bab62) (q (ReplayFast.packedGroup 6 0x24c63c18ecb14fa24c455848f79cfe388404089b28aeb15d432c825d29f118ce8d888f70c65292625d86a724c212dc245844c948b2de42cc8b6c947f04c409d8f4094173dcc05d8e6c845708ac2b948419416413a199c9311d760ccc757478b81b22102115c22b10b25074005878b03421064503ca0703111e2e005822b10b2507494a85790312061c0a480b3036e1e2c9ce42b38d560aca519cf65145f3ce4506c6cf1eb9282e7fe8613207d281e0c380b3080527dea52840313db1aac13882b093c719c4b42468593c61a1210bd047203641947ae8e7f019e04d410b49d586ca0d8c82e492d9e9e3cac1af8f408f2742b48428efd20de0cd4312478f943a0f9c558422b84564a540c4478ba5ae100a304ce071c4e1b3c71044958bb65002217c8f71259104e036857885fb2cfc3c1830905370a6c765422b84564a549c08187052a477a115c57310b208ac38b92610ed61aa494a937d05fa25f4aa7818685fb08ac38b88590ed619c43c992950d52359cb4f951b036a33c417e422bad3e08ac376929512fa1e3439b878b0eb24df49c181870c124c1c89394c513d90a6e77e86cf1de508ae42c951b252a061c9ce938109de17140058ceb10b21d6492a89ed0f1e06cc20f841908060aac14d80a90d161254ace8031085e4d8c209812f13aa08aa4f6c85923624e0c59f8783133a278c1848ef293ab278c4ea49db9eba3bcc1a5831893ab3d747bf901b19ce41924d9cf5d1de63fbc7104229899208a24cec2b5079d25de5238b4109b22d223c1d0fd1f4109f6675878280ef0f3413f827d00ed25ce3da92350b3254524b3c0890169123e74d81b88133123c04c48298b9e0daa132c829180e09945cd84d916bd254e339868109610a066458e0b05010e863818701074125463938725170524c631c8339066a3f5248bcb4316de16745bc4915a6ae1b1439b88a9089218bc0189362820b011408248f18092011478745758aea19622bbd2e10aed2306238847f207921ae0a48ae290b3006c2b9483784c2062a414cba1170e169c5ca47cb880e0c82152d0431d86399c700903b1b3a3cc214cc299054a1a2a3cec6712c7d19b6644866c86b31c3447783588f3318fc31b8be081632c240584783a6b212ea3bfd2e10af11bae35584b68daf09b463646cb84d630b2356c6ad14491abe347870b27ee4fea356ca0f0396284232ac6551449009e3598c088037002c00d802707561e941be9295083e1c5c28185c71462148a336c71b2aa600ca320c71b273d05be367923502de39d231ccfd720420cdc75e46338d92491a312c6251596137c56f46258bea137c2cd8adc8c0b165c5cb45f595962b042cc8ac286432bac26f8af4839f073c5548ab5155a332455741cf8642073a253cc8b25090c862538320839f073c08389150f6617d42feca910b3629ca2faca790bbd16f679d905106ca3ffa292c97909b2264a013c01b004e171c94a450f8dfe50e2276ccad15f22bcc5788cc915d913768f583ce894f1a4408392cf122a2c5c5898b150f66169c2ef44358cee57921e0d38b12cd0e9628b82db08950c865b38b89176a33245cb42cf9552136455841d58d221a3c5d64027804e1e9438b81d50a061ce4a3d84350036074c01381d50e72053416787a52c1a57fc18396170a061c5c3b9818302fe1da45038799033a13d41e0830706421ed426c83a487170ff417a8a2486432a0c1c5810d0276375c71c8eff06424cea167c7a503aa140c39c802728f61c5c16784358c4e502c1e8c3690a450b3e0ea85030e72562c00d8cbd04761e94b0695ff060e585c013947b0a4e1c5c0e9814d0ee6002c1ef818302fe0fe42918437146210143c3819d225255641bd80f509ea0b3c1e0c62507a21ed4a8a85a9074b296c17a8a14859f0c1c16783c10d9a1ed473a84d914b62c3c55487130bea59d445a42cf8d9e0e942928a8300860b3a1e8cf31021a3b0a1e0cec928ce3cda1d2c6cf08fe14945418feb0715075694a801a812f42fc5d040278226013400d814d0eb21dcc00581d3031e065c0cd819926ae025c318918d0f4a15e459d8b3d062e194c4bb91390e2e5834a56854b2286049caff802704764dac2f885e921ba2b64313870707be060c188832d03aa0e941e087b52a2a0f441fe8a5b14b216a46aa8a4887fb0bd45078a2123aa28421e8cb1f17662bf45348407106d0f067fc84c9205e399c7008fd9058e470a1d2c4db187e13741f68a8307163fac19b80f907a10e2e8128f6d0b7a398a132cba717022d7c6648b8e812f006c0cd81990f4a58341fe800b19d613b404b87990e724a5204bc717033606649ab804d029a1d6433f877f0d925604080812d0a0631ec65e94a5074a099200dc0970036002c1bec149094e0eaa140c033191210d2133c36b0c7e18dc26c8c0084670b9c1ce89f107da08ca04bc01b012e15148994097812e006c005838b06fa0a040a48b3704ba196c38d8a3f0a06099a140c01b0016025c1c5837d122e56c4140438ba6ae025c00583c105031e9438b828107150f4661f89f1164a09b41e2884b1092208446288b9125628bc519870d1bea2d321e0c0970036143c22384450782061c0c483d103790f0621b80b70a32145c02680ff02c60f0401981dd18f5143e21b80b70a32145c04b87590016143c0c38189054e082c638877f19b1143e21b80b70a32) (ReplayFast.packedGroup 6 0x1ce4b00929d018d00be0bf8a95005e1ce43d1402f8ece2a843d287690f461e1cafe8421152e441c0d283cb035a149c1ef816103023d3420080a1040215ec4ab807b0cb61964017891518f6183cb51941f25810806100853d05b60dec23342018aba227428684491656473c10040a196de1e9494e8497148612dc215857b089a0a94301838b2892028419083eb0c710e2e1c580a18bb617340508ce887170c846f38e4f09c24c7a190c3210f6a28242e78d7d14090c866408c1f09921bf2152d4f52ab221848948643054a0c8424d42a5895e190c058868507163204152803709ad0e2e1c58a5c86430c843c58ce88ecf1d9c3d24aa18f46171c0df8a99824215ea54bd6b9152b006c3d14a918d5610d425c4a83a1ea2a0a050cde91ca23aa478a80a111d12a3e3da8bbd0b565452542c7fb2d6902863f487ed23a61f5405082f528452a0eb478b6894173f945054a79a1563bccaae8f5c93b71e0c4ed820d035a173c4b348c1810a343226bc5db1182135ca004a73977a2c441e18a5c94af39546f68d4d1f69293e77d94fd1ec529365268a0c94934c7c7424057880646b4a0e805719e10f6e7568fa91e320f6c7da4a47a0523b2c81983db1e7129069ba80b3179d28ce05890471ee640a47d08ecb14fa40cc79c80f901b63462505c0b10d0a282a506ce55263e37b24f6d0471ee63e847658a7d01f223c606d946483bb3f2477981dd1efd20fe4788fc11d5a3ea47e48f6708e220fa4f0c0b1167e1e0c14d84e9291e06d43ee88590ffa20f2460c8c123e9276e3c1820d0bb62162274c68505f9035e14d8b3f0c1228fc99d849d01ae13a24ded06d21163bec1ed8f6292cf42ac9b6904c80ef01dc1ee49319d064c7c71248599de6422483283db1eb911469308a4908a11e663cc8efb1c4a41b47b1904d2156135c11c824b06311b6614d8b3f01f21b620fac99d03e91f2e09787999c4a3a0ca7590aa8f2f4f5c2fb479380a200cc64484290a451e4638d92708f171b3c729965f1bd51dfe33e8689244e24ea10bc799042d1b561b4865121810c867e78f9d0d9e3f120ffc1ff0c810c0e35584bb2716535415840f381e60c82180c303060201f21e6c44126b20ca419583cd013200ca2bbc5810b9a2e3227bc7d10fea03e4196c58102b10abe79a8f590d9e3d820f1d4a5065a078c15743b19a8653120f0c04f03c20a021b9c037225d08ae8a786d4842f2f945f14095a26602520e7c1051aba19ec18c80f91e0904be7f096af2131025604a8572812f034406e8e6c812b2164097941d012e4dcc0e7936f250e11ac059830712e602520fac22b042d04be097857283bb0364184412f90b2025c9b781cf273a216404b929503ea4de40dc81cf26fa002c1d589670302581420c936f09ee1dfc342812f07623bcc832833520f9073e0ee8859012e4de443581cf030e06641b987968aeb034c04f41dda52a216404b936f250e073c2ba849703ba15dc8b3846b2a4a061c0d4928701261e2a312c7110c491e2e74295b71c4e26f4850429782c2058c3518caf04ca122cb3c426582ca100c0b0816304c907ce0f989ec84cb0a5c4f6803283bb073c94a818702c2058c0b2818d2c26216404b92870aea1d642af857326fa104ca0e916719d6002c2018a43086e430428b8519050227b40ee87070e424a1c04982652b6d142606a85088db3182414d834b0cf6035406b90468cf70c647f58f40854b41141528475207508e606a867a839f15cc0e79295031907d69bc936f03ea21ac9be962283eb44cc0dd41cf8016025c42c81f512fa1e4433e914d26f21e2c4358671252a46b40b181ce83eb002c42c809726f21e2c4358519252a4a1c235936f075607d494592610ed6112c33886a900621e5c11c820b035213bc183865319e21b620fad29510b2025c9bc878b10d6058c0b381cf89de216404b928708d64dbc2af937d0efe031cb1181f5039d1e2e94a81868cdb0d2c7ae8e211de642748558d9d1cfd18e67d28f111f22333c7524633897a3652312c6912a2e5aaa1d3c78b074d13b609c81331d2d10be09c813f1da10e4603c967086e74c740779670839f1064201828307be4de42778405250e073c47b8a471fc2176c5e34321948201f20e7c12f039d08ae7ae901b06c6419204bc22b035621641158321012d0cce1998638864306b48d89382841b1a143c1829b296a28ca0feca0d1ec9025e04b822b10b206b40ca85c513c215cc9c081fd283a459c2bc814f030202cc0058b29041a18cc4b9893083fb15cc42c822b035a46c4209938126fa27842e28097011206044b3917702c2002c0fe913701261e4a0fec64103f219b204bc22b0356025c11581a710b206b40ca89e1236215cc9be9381270611acb3891672c2a002c90b801904660dac0fe89db0bb60e42119d08d1eca3bf41ed906e812f15cc9c0969f0456069c42c855f035a17140d591b12706025cb069255165249842178633046e08cc276409784560654b4f81ab003221640d691b10b8a15cc00593810f96069c2af9255085e025c1418b29080618cc1b9409799ae23dc04b862507260c82526cded093a3f224f8c0cd01a636f24d9c59d0b2e2a522fec5fd153118168198f391ffa004c76544dda66e3b2a1b9c373046e13b21f6c60516a50dce1b984dd07da40aa3e5c165045505de0bb832900650dce1b987cb13e1)))) (q (q (ReplayFast.packedGroup 6 0x5be493839e81af1c2c49240a581a65772047c689194d022e1a79032802b0054052808f0116053c4b8800b06fa52a414d810d145e23f2047cceb0a061d9c3d185230b8e31ec1a3836f06fa28c2045c015029e029406b8183152a05fc005961703a60df4a5483ab190a022c59f829b0c1203e40868239011e259c9bc90eb151a0a0c5478f38811f16940d0808f0c09035e0528ceb0a06005406b808b0016053c1be94a90f060a6c086820d0bb63d72094ccc711ce3382045c0a50016022c00a40d78ece1e8cafe8c7b068e0eaa052d253002902865448a8b0b322a1a017c5430a9606e200ac015030600ba047c29b12ce04342a281fc805f00bc052808f014215c428180152c62035c06f809f13da077406e82fd167a002c4ce87910166281c329897304f21b1c20a82e8813f507404f40d7805e029404780a1002a58c402b80d713da07740058129080610544b94129816625da06bc08f0142140c0528015005e507493087170ed6148c155954f00f2196c27440a1802a060c017963101ae029400a8a41147a023c09483df273a57fc050857b029206ec519854105f62dbc0b7883e825300540c1802f002a029406b83df26f64a74b188bcf148202ac09487390b8e2a642474129953258c402b81b9014204a44b98fa0837b2e945ae85b7171905be2ed81dc825358c402b85410a8a02844b98a0b208d028620d80a081af00540c180a524c20054017937b248a1e0c59f963101ae259c2e78581181d035e2a289e0814b2a540de80150f461ce44d887a3005e00540c18a992bb1027e2009306811f4dec00ac08f04ca00bcb18809f29360054052819d032e267442c40a5805e02942b88265011e027c0e980150252526cb1880d70332152409781f3037e0b9c59e816e83e70fac823849d1c0d06fe4b989770506388a0b7cb3f12ce16045ad40d7805e0294132808f013e074c00a949b2c6215c40b7829b01ae04347ae416f967a07d2094d49b0a8a049e0d0810592ee216200ac08f005e0294132809f0016526c2b885032c621d5c38b926126ea0fe4291844b06d200c41058015014e51ec39e8653167e182414d850901f204341578a8d0aee488a053c12b0a960e9200ac265005e0294047809f03a649842b885030e2e005411d852306d2112c1fc87570016526c2a185450342067c16d810507062cf436c409f811e099405285710a0600bcb1883df092e50743c881fb27164c7414b809f02de029c025819d032e01f442c8a47137a1b3c47e83030ca6095c9da8a8e814f0f7c052857104ca023ca0e85030f2207ec017816f001612ec22085190cea4e2c6758099014e50440e08cb90a961524093827d079a27dc14040a783f64e2c017809907be02942b88265011e50742818791092e027c0b7800b263a0a5c25d85190cea33acb18852703321e640df8129014e2a3c1e483eb0a8e1c1a094c3f5025106fe20a82eb080644941e0416f897610dc98e938b092e15042a281a1033e0fac17688590d9a1b3c0df816e813f01e4064865b167e182414d8083013e03e43e387c30fbe1fcc99d8159147e04ec2c0819b20c104a6281819908461d04094958b28f61e4c0f9807c852f171c8c34265952a0292100c7392c0d028620a80a083f700bc5018186837b171c3d140a5856e023e017818680af06dc2a281bc805f06040b38057005e068c0d5808f0ae207ec38b941d24c20294a3d873d0ca6024c47e41fb811e015c0d1802f035226fc2b88a4712e221644bb86cf037f0c0c47e40a788060cbc4b98200811f015c0c8802f035625c4047926108a212ec9228e190f06259c2e78bd0811f015c5e7897127164c7425d81a9011e068c0d5804b253a031c17480a707f60c0c35582b1052e4492053c165080606fc1aa86f9014d06feac494d5052d029e38293251945015e0b3818102fe015a052c50307a1015e0fd802f014a4984a0e87170a06148c22583690ed61aa43ab800b02ca015c05380f38a9615aa053c4ef025e29341d3897714f1015e0b2800b034e06b402b8a46814b07ec2b88503005e029439c85c72a8a461c943958b03260f2c0d286710cfe51ec89489e309de002c4ed80f3080502960bf81fb005e02940058165014e06942a48403050606fc24b84ef025e0ad45b341bf874e0e2a053c16503f6002c01783a7014a149c1ef81bf016210142018283014e187466b81c50642092c3fe82b90fba108c527835b0b9e0dec20e8ba316ba2c5c5c6870d19ed02960fd8571005e06540d683a7034e02c452383db00160594201828306420294b598497021a13bc4bb8f5c83f7060401781fb0b8e461caa281a50326542c94e96b92ce22f3c930924513b507ee0b3818104ca07ea18fcba1160e3082132d6b9005e114425d8e19168507ee0bf8a99016200bcb5c929d07be2f3c0b0816502c6125cb3884bb271615ec036849b085e04bc8948429285612cc6588265052e07eca38831f03c9126e1d381510b4a15040d683eb05da29cc14180a514ad10be2178497179d10be50689310b9e2dba215c5cf16b90fae8238fe50d0d0e2e1c58a57085e02960e283210ffa474c0528dbd0586385a1c5d04d26fe1a1a1bdc5fb192a3d02190c1c5277a1fec12591db1c1e508c73842a5a0663ce41b0902884033ce44738eca814328f45bd8aef0d6659b4588402f952a00bc04781ab0f46) (ReplayFast.packedGroup 6 0x43643d886de84cf099c0b38188852b0a542ec85db20ed0b6e2d885af16b10b6616d82d88177033405d426799be099a175caaf07ce286a16ccfd10bb242ba14acfad0bae3eaa133c26705b20a5216dc5cb0b9e3f3214acb89178634bc3cf8bbf0ac20a5216cc2670b322e643cf8599172a2df42b085af052b172485742678f3e099c14a90810f3e3ec40a0832f03921ff43ee81111dad0a560f88b1717460f949468a1c85032e8c58b83e31561099e5d0879f160217246d8908317461d8c5bf8b8d09f61c245bf8b1715621c9c3a7424995ea072c58b423597722bec1c98ab684675bbc58a8af304262e5210bcc150b2e2f5a10ac0b7086e02cc05e41e58256106c1c141e1924247ec0e7d31921a506de9ee90db25b505863d296a4824f053c8cd4109846a0fb2082c9b314e2166453b40f395da0e4c55440b184460e0a053c7412235027e42695128123105418340778816296a02bc4192a8901069ee8a1a805f46945a6402b8ea21cac92c91a48033436c67d4015803219cc00a802b252e107454a91ac805700643408673079202dc21b84b10bd217ac3d2961d073a369a00cc019002a1004183802f152a4984aa4802b22765a0c04f82d50e2e50741ff919d216a0fe43ab83c9008215142a18383074a386410b82ea8083005416a954900820f340cb8859073a23f2020c36b05d500ae00c802f152a1c5c3b586790ce200549309549283a0ffc200919d0a0642d418383c90a460da422593ed0056568c020854500ae03b42874057830e06b4119839d10b1010600a8019080200bc54a941d24c21c5c2818523089600acad19549060e0da49f683ff233a0ae485a83f90eae0f241a5804101da05fcadc86ff014e015c11d84db039d01061e680f306d623f2017c0150032100420e402787b612da00cc0910792009c2a080150016006402581b50356067c0178295256d00be14a8187140e0c1c055854f2d4e0a0200cc5410a8a15c400a800b23361e94293802f030205fc0b281ad00320d1c058840310b2538c1418355092e0102017d6170a82150c2a28571002a002c8cd87a5005e049c3d28015001606dc03b828305460064020c97711ed00be005919b0f4a00bc076818303421bfc9e882fd11fa2164316836b093e099c26c859917ed00be0db829500ed009e0488571002a1e9428183c905e60f7c0138739052e57fcaa2837d27b219f412483072e56106487786eb0c82085401780e3018e06bc015882c805f005487787a5025e15248948e19042e23f2013c0910ae2005400587a50792009c017816502c6100c28a817f03020064020897705d901060bf8549091d00be2b880150016466c3d2802f0082065c0ce810480830054017818300161e942b880410a8e152c39e81c121de01dc33688fd053a19041ce40418ae2005401780ed0dfe002c8cd85032b162cec64880410382157403b81ff06020da41d389cb071101de03b83068083005401785032b16324412c85710016466c3d28549025e25dc0208aa880af42ac73f8ef31efe2ba404284f6805f002c00a802f030e0a8c04395a2805f15c42818057005e06e4ac5812b074e0c0403bc4150805009e048800b0ae20f2400a8027030205fc0b2816302c20f2c20185190882145400a857127a2552424b87a5079201dc2a3854b0e7a04bc1e04077879219d43d285710a060054ac581e119720c041d391ee804f0244b0b800b0ae2140c1e4801507be0b6407681830dfe59c425d938b27a214642209549004e012c0c58197033a096418f86f9021201dc0f282da863f18ac4164027812200542b893d12a921e941e480270a8e152c39e866d11fa27bc3e540278792024400a95490976110424b800b0f4a0bcc1ef862b004e119c097893116ba2aa45b385cd0c490b663d2857105e60f345d082d901c620dc0c586ff22ce0c7c39e96830c564e741c8431f804e27747c088992166160461e42d98372152422840918122585c5e7421595da2d84587821514b5024600a839f01220f4416c82d105aa57fc18f9439035610bc0c3431f856e1e841e48015079a10bc25d929f07d606ec1c18165063d0fae0a4857a873f1e9415b839e87b7122cae0439f8792125c29383eb23de015c0c08019091e15141ed82b9073e0d1c276835529c5123e1e68451825e2d721f5c45107d606b40c34451802a10be059841da16a15ea1f5c3c9079a4c748c383db082a106c18f43db802a0f46970857a879b0f347e485cf21550f362e685db1fa10f2e0c084ba868f3f249338a4c84fb1ce43ca41e18cea4c7424b827d05fa459c0f0862b025e29341a3893087934d9c00a42cb85960b5c34543c1837206044988a0d068f20a41a343a7a2e6108a1cfcef315d235bc7ae438b88e2363a1bec5c7250d0dee04282b486df17540e343558ff61ff43f391d306aa53dc1908e4286ab37444748dde869f23a44e687ec868f292471343218ff61ff43f391d3266a045a181c0fb21fd0bf698e93d10cb6194c12b862e85db29e47e442eb92ee42b216dc4a708050b2606681c6856b036c59942b18d661dea157c2770591029609c80a482ef0bcc3bf417382e605da155c14119fd0a6e0998d0284cb1a5467742398d2246ba106c043138507f612389c8823304c408c41fb847a54ea0fac25b1a5905ee2e2817a83e7184480b41dd8d26181a0dfc6b71049)) (q (ReplayFast.packedGroup 6 0x29237dc04d244117f628187170bf91bd61f089b882f31cc40bc46ef8a061e4236fd63b26551b6606680db099518665a28b51169216bc2b08619169d10c621890bc8c331dcc97f84c98f4649845a543c9862a0f8438686b30e5a18fc0f488030dca236445d84cd0a1e092c17d83c882f3115c2f1875509f61224477861927d621c4264817887431c941d046cd8bc218fc46a46af85ce233234ec69d0ec91a3639688450b6a13ec86444a98d6a4582251c4a90946136a345c1372665138634e84e08d13102c53046878e522cc2342c5030aa515deb1288e080a7014c2bb429980a60a6214ac05305290b2e02982ca8d07014c9dc468180a63622339c0531a4d19b602989e88543014c150437980a60de22fec05318f517be02986828bdb014c65c450b80a6142a2f5c053220517a60298c62859b014c166457380a650c2080c053020114ae029935889fb014c9af44e980a644aa26dc0530d1512660298706881b1c9427443d1884e11721e4c4fd28f90f06530840d15e50e862f1863706b10e269b28b1a86ab136c50c409f8d82027a113c55f0711085e1e4890c842b1c4c1aa409b81360f42053c12b014d082e0a09386820b04142fe40bd8d3a1dda05bc2471b15014e02980b7029a33ac2bd40b78df60f0402980b7086e1a04339868d041602f4b6784b909dd02f63d280bc84175b9c6d686fb0782368c2eb8b6e817b5b9c37d83c10d5d014e02985e90bd619b4029806b09ea1b62029c0b7086e17a433985ef0416085c10a8ceb00a64ac42bd96ad2586053c689852b2202259456b4053842e02dc21b95f5042a082c05e84970ce617bc3778ceb00a64ac42bd86312586053c0a4852b0742330c0c087711a364c24344405380a602dc67592b10af65ab40a48cc519ba557453f8daf13f6367a10bc22719d617a42f58216844f33ac105929d25625ab4689822709e2368a113c0b70932176c5e8420b816e10dc36684970bd61bec1e085e90d0a089cb7386730bde17b423386df252e4d84afa820b190e15cc07a868700a617646cd8ad317e91a1e34380b68dbf17ac37d83c10bd21a1411386df197e4c1431a8bf118511b7e6188c1d197e3052366c5eb0df60f042f48685042f089c3668597042e32fc60886351825085e65f82168d0b5b9c37d83c11a261a145b746d98096014405b843712a627d46d18ca1093228d44dd46cd8bd217ac5e946af8d1a36ca34dc0f1193d1a362f485eb17aa17a42f58c228d1317a456b80b71a3e17cc6c041f1a4020632084c10903e11a1e65593a71a111a162ec8dac8cef24ec4cf467592de252c1f189ae8ae73304a2a41f5854e07d201ec573007919b64cb89a70c6a266a280d2950a0118e649683610c7119ae7d183631f1d196e80889d51e9d195684085d720f9194e12582451fbd190e00a80948c83090c41c40f389da17fc2d480f28c730d9480245b98b722a9a315cbbf15760e4c57f45bd8c5616f47a18363200d18b626292f88c5716f41b0835f1e4517fe5d085ff15611896391872f15f9156628185588b171d044ca456ba0fe162c2b5417382e6326230ec6551771155e37686f10aad18263a086088c1f2c3c5b281cb15d906f654181bc8c1304ac97b91468c0f1ef478546058bba22822ffc39315e9172e58f839315cd0f2e1e58977173d16e65a8839315d503ce0798b648b17174c2e88faa8aef05149dc42098d5608222b8c5c50f4a4dba149c1e90d320a4a1f6c5c907d915ae83c85dd1f5d152e2f188d711f1027e205809f0bfd151e2698be88a7b46948aa8b608a371c3469e4515aa2a2e4a287c68f0f2d14365558b7707262bba284c2f514b913de69c85b70b6a2d621c6c38d190a0e1a276caaf15e60e4c5ca44e98d6a18dcaf544e18d36284a26dc2f514bd135e2048aec899b18fc357402b8bc600aa264c2c7099912de391962689670d9c4244359862a0d62257c7110d221acc25740ad8d5602b2198c8b90e1a1a3c31f833113c912be2dc940686cf0c4c1b3445188a21622253c507254d127e06890cb25f1126e31f92d0891f42047a4852f2105122e349894888a31d5433543c18dea0f02217c7110e9d107613c967a881f1ed45cf40198816006447943ed9602420a1f3cb17174a102c53143db94a641c21c4c5cb07110bbe06582ee87a327c40658e54879725dc5b184d3169d0f262c585928127024c5d4966317710f0637787030e02230a1d3c25b04090e9660685611861026613d809886a70c6c1a9439f81f253fcaeb42db85b62e2c2d68b68873b0d8463a43978c7e31021c8c24f26d10b163138bd905890e2682485d91f390e0e09981c486fb1bdc28d436d872e53121b5c7431f32175c7cd431f9266595a14ac71927c1099e5648635158d00f614a8b6f04ce0a5418f836b0c4e430ca0596050d1a2dfc5c68ba5173628745a48b9f0e5a1d4c27d85e1090e1acc48d884504d22474531840f007a2bd463c8ab086d72dbc31390c3281658143468b7f171a2c5c5d28b9b143a2d245cf84870bc209ac48d431f852a099c18f8b6e86ab17843aa83152b2a434a18fc7170a010a5666f8267052a0c7a1a5c7551a650d1e2cb8b0c863f0f1c18f86a706d90c7e5a183018b2e2db214ad0e1052a1c64b144295852a0db433b8167298a2c4214ac2fd06da0a5469f8aab07c2285a14ac4ef05290bf6354836c85db) (q (ReplayFast.packedGroup 6 0x3ce409a81b9209a12d60418acc837301c481f80031f420a6c7b980c11e7203ec21587ed0faa06e40cf8e6d29da526c823442b81823ce409a839d022e40cc299830383424132001c29b00e204fc7b981b9207e01e40018e6d096a07ae27890468007000c70380d305363dcc0418071027e40fc0f58f39159a30cc82681b5206507ae0018e0701a600d414d8071027e3dcc81f8049047606c482685cf232644b423a81ea800706e4001842b1cda0c0c983442b80e204fc14d8f73207e033425a904713b240e4237842a896b20f48ee94ec885701c409f804904762fca001c071027e0a6c7b981b9207e012411d857d13a2411c53e847101b620f4a0087fb0fe6000a181d37502110a6e038838f207e0c0c79c813505363ce40be8191032606547038e6d054a4134262853319e50c0e0d3904d207e068c73684c5018210ac7d041b9a07e06e40608fa106063dcc0d181a71cda4134262842a860703047d082df05cb0c2476542df82a203047d080db01a612d48238e07209a12942e785810b222e320dcc497207e01c46ac8f39026a0b947d0829b1ee60b7c82685cf225a27ac70380db0372411a16fc071071e125c79c81351f420a6c7b982df1cda03ec0da9033054a30cc1ce8d2500c2036c3f48e07208e215c255938520710b7e79c823b019a0b7c18191e90fd229f48e98bf5130a40e44ec8e0685bf3ce407d804904760b7c3ed8ecb23b619ec22a92f885373e8479c8071071e01ec154829b209a06ac0d68e6d054a03342fd82cb8a4e15e214dcfa100e204d42e78533059639b40d4903318960a6a165c2cb0a823b2a172c0711e7204d481f838f0ece39b43068f7303260654152904d0a66131408d87ed0faa52fc172460d8ece39b479c8497207e01c407d80850d160684819839d0fd2474c3fa94f70e621834703468b9cda02140388f39026a1a2a3b3c0711e7204d424b903f071e067c0ce8191209a0a947b9853301f6046c3f487f10fea21443b3904702ae381c4ec903928ee3b2a0abcf730106055a3b3d4f3011740fc7f284bd033e4132038d02901163e84038876b208e036c131876704b63f7401c807900f632147fe8047047629f43b794008ed74dec0384767a09e11fc23d86aba08e276481c4071a052022c0c3807101163e8470380d302b306943558f3880e3022c7d08e0701a6096c7ee803900f201ec6428ffd03ae011c131904f047640cc0388e6d02b23ce40d8904d0eba412c3b587670edf04e4765476b88f611d481c8769a68640fa3b3c0d318e63ff23aec1410902174ca004159811605647d047038a5e3dcc0d5904c82b304cc70380d314723b2a038c0d31ffa011c8278081058e520c3e98813277608641ad83650c22210479c807120960504b45408b80f201ec6428ffd04b605640c8817d032605fc7368e07003e022a0acc32d01823ce403c807b190a3ff47b9876703063b2c703813101061c0c826875d0b0239b40ac819d0fee40cc3f587288e07030479c819f034239b481980cb0e051d9e7b980c11e72096c7ee807900f632147fe902d1d960ce4add8c6b06ca1f6c81987f3034206748268e6d0b022302345cacd20990cb60608f3901ee3b2a0abcf73065a4132060c199032e39b4765814520661a2c0c7819b1ee6413407c808503a61d7481683b902ae1fdc3fc87df0faa31a481480c1098213d482340c1810a4be4060805d058e575c7fe832f29851d767b9808501f2074c0c18e072cbe160482381590ff21f24a7b849709e11a2e0cd812b209a52bc16d8b7f2cb22e921e0c3c117310dee09c837a8c1b060c816435da67a53ea172c17d1c0d07ae0f5904e85bf53f476541b9837606e49ce82df05ca13f2154d04b0bb20504765835d1cda0334a5a946505523ce40069047034e0ad4826435d8356068c8268f390a5e1a2a154d04b02ca18347658181205a058c2ec835d065e0ce47ee82a90ede0a02306d04b0bb2050470380d3038e1ff48e9860d0ece381c82581410bb2034c0e387fd23a61fec3f381a7035606b479c8e6d20661d74040902929420a6c81c861b8a4e14c430d475d9c0e412c0a085d901a6071c3fe87dd0eba0cbc3b481a71e7231ac76547698c1a412c0a085d901a6071c3fe91d30ecf41343b38d871cd91d9e0d18f390a5e0c843b1c4972a39183682581410bb2034c0e387fd23a6411c23e94fb041639b40d581a30c191d76819904b0282176470380d3038e1ff43ee87fb23b63b2caa894b5001a3ce40d18e6d29064e5c7fe46ab95a23b2a2a0d1a30ff9148606d80cd208e3684736447788fa11c423b904b207e40e42a09274896b03340d88e6c8887173c82642cb8b9e0b220f5c49704c2098c814825d1fba095c7fe81d71d960b2c0f58283260e381c24e951d208d0b2e1308263205209747ee880b0fc23b2c19b947318d63dcc0d18f3883ef39e473f84771389027629081f70a4202720c2c3352b75023e04783f50ec5023e0478169865605a4926408f87ea023c8bd86ab0eba110c86782cb0309110e05983f504e64c4c047917b0d5605b4019844326ce12d20c2c3f5016609cc98988df22f609643558adb0656023c18680ed2826061422189d2837f09a417a81be8ec705949d7474f948a2dba3a1c49d22591cc61dc8cd08e5303ec1b281148e0f0b0cb84470386ca2c14a4147019cc20d8c72146fd8982) (ReplayFast.packedGroup 6 0x390c7188c6b0fc2202c01b813300a239ec0278e6100da01bc016823d03ae5c740f78b2d232236f42f88e7f08de54a473c408b88e21252038c04f009a390c380808b012e01c47184097804601bc197856d1cb2081404b82a71ce60cd4718409780de0cbc011856d1cb20814045804f009a1c0473082411c8604d40288e7b005a36f401a8e3102320cd43f68e73053a000c06a8d23107211bc742951f1cf1022e0268e4300a239ec2988e810a4e104a038d2eb023100fe19c8c6a800701c47d08003007e0aa47b9403f814a39b404b904700e23e840458e07007e474c3b18984812f022c01f91d30006412c0608f3900e23e8404b8f73027a186c30240978006412c23e80711f4217740458e0701a6030479c80a51cda06ac826852f0415022e001904b00e23e8404590470bba04da045c0a51cda022c29380032096030479c8531207e49d481c803f10ae54742328497084a182a045c08b0fe2224c001904b00e23e840608f390266025c7b98605208e276481c84790bb215a204bc0030239022e06081571e7100fe3f480972066030479c808b06ca3ff401f87fd0006412c0388fa1026602947368d59273a0b74171811b208e036ca6d411b89fa5472045c003209601c47d080c11e7204cc0528e6d01161c0c08d40978006412c0608f39014a39b40388fa1035206d47b982ab209900fe0388fa11c0e034c3fe8096800704fc0388fa114fa04fc0388fa101823ce409980a51cda000c6d0814f1d9640a40a59033007e1fa43ee934e8297029473680711f4206d4221413f814a39b409b8971208d04de0608f391d9603dc03888f11f4103060608eca822b14b410540c1814a39b40d8904d00e23e840608115026e412c2e981c8826f01c47d080030292148208ac0c100e25ad47d040c18ffa029473681a31ee601c41f78fa0815f0cbc3f38b390751029608a8f7300e23e84066815900e23e8408a8f73026e04fc79c81a7209a3b2c06087fd23a602943ee87fb23b60524819818d28be01c47d080cd00065214a4190471ffa03ac05740a5819a060470385cf010252840529039098a1da209fc0711f4204cc06681c50ff61f9c089813700063b2c07b94cf289a0cbc1ad9217054904de08a8f73023b01c409f40bb86b6107c05d808a822b01c47d080cd05c903060388fa1019a5ad204bd6b51d95022e09992fc80e3030479c8071209a067c0ca8f73034240cc04580971ffa0454825814d059504561b28e6d058e149c09b85310e5240fc3f787ed102e1f54a30805f043a18442354097809e025a05dc7e90fea17242be88c0812f000c65e408b80e241340608f39032a3dcc07d808b0176412a045c0c11e7201c482681951ee603ec0d09033033e39b40e180031ab2157c0a6808b099e03bc03e80af1ffa0b9c1638365128224fc6658937023a177c2a1853b0fb635442ad96b1052a1fbc457838f062225bc49a881710620ee4a7e8c670675022e001814b00e241340cf9047012e030479c8e6d207e022c238834f1d9501c600180712096053408a8e6d0096038403e411581823ce400181150a6640fc0a5c051197904560018cbd022a030479c8f7300a240fc262814b0fda055e4748eca82971f5443394bf29da139c3558e06822b3b2c0c88e6d0296411c2608097032640cc038904b029a030479c8003026203dc585903f00a232eca6c8e07297e1f4c3ef87eb073a0454814835b29ba5a020a5c193206606447368071209605342d280c11e72000c0778cbb015e01f481f8ffd05ce14cc1638365127e450c49b407181823ce429780711ee603ec05dc3af02ae1fa2038c0712052052c0c99033032239b40608f390a5e157c2d280031d960af482380ef00fa02bc37d8ffd05ce0b1c49f4071832640cc0608f3906c21372001c003018201c2001c0bb1ee6000c09fc2a91f41000e001815b22723ce2038cf3901763dcc038838f032605fc1528ecb030a40b205dc0bb027e3ce40adc07b021a3b2a09fc0bb2272000a05dc0bb092e01c411d904b028604fc79c80c11f42067470382df02b617643ff89f320722764823847d13cd06760608fa10f8a26120adc0c11f420b7c51d413f80e2412c09f8fa102b61f9c3fd85d90391056e038904b027e3e8407d838f18ea0d8c7fe8257246e17645d0413f81f6050c0ab87e9022e0e74297813e82af1f74a998eca827f0c0c81940bb80e201e40ab8fa1027e056c70380bb209a0674a8e90470baa1d0a0cecfa1010639b415a81ea817702ec0ad8e0702ae3e8411d951d0362411c79c8477293902ee0ab8fa102b6381c069803500e204fc11d802d232639b47d08079223e02ec3fe91d309e20a6c4c2415b93a20f2c823415780e203041968f3902b639b40cf819d20660e743f487dd0fea055c7038183205a31a47654157865a05440ab415b80e2030479c8135065a0e3c11d8079010a056c70381b9209a068481982a5073a0bbc3f487ed23a6113c27894f70537134482341b980f2597c0f5415b81823ce409a838f030640b476583352b760e7c15285810605000e038903f05363dcc0018fa101823ce407d842b0fd21fd40dc8e0702b6067c0d08e6d206602140c187312059056e81f829b1ee6000c7d0807101823ce407d842b0372381c3f487f5209a1604345819d2066060c0ad83b9205906e6038903f00063e8414d8f730182))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc001893b05ce25e429284050b62369484e91750562130c490828511b5007e4c9801f135e00842cc898b00474a6c2ce89748043265c347899300d6013c0118025009601bc1878207000601c449d894b05ce002c4bc8525080a11342d890911fe617cc18f401f932e01ac010802300de01cc187892f040e01c44a583ff2b7e02d400f4073ac1a2602038c92f03d214947f9404d92f201b403980510096003c0a5899f00960144097804d00e2264c26c8051213a012c007806b00de171c2108095061a000c8f390a680e75a34028804b00de055c4d3865900e625144a18637001e428485684bf127901ce037968d134e1964025899f00e6003c163807080e75a340398637139d01ce202804f009601ca0abc4050eb201ac027804b00de0b9c2ca8a9b0d921c7426d404d8096003c028804d27d23d5a0a5d089097e421a038c04b001e01440279015097e406a036c06d0ebe1e7c0a585c500da264c2cc898a80db26bc0a5806b009e0084012804b00de267c03687a32d1a1e244c0960d00e20c3c05a844b05ce24ec4e0897480db1e8cadf86a70296267c036806b009e012c026806f2d1a1e240ac8157076648540af960d061e0b9c49d85250451057e90a806f00da0ecc0358025004e113405984b1061e05dc5b7804f009a0dac0c18333045213644a7415b8d7e1b7a0abd361004601bc38a92fb18a1052e0a5815682b301b400d857a80e31a8438a802300de58340388c5082af012c028806d00d6013c037899312f226dcb4683171336269c4cf863709b207cc84d84c51cf9052e3b987a280e35834011802507fe4f4c03889cb262104fe35a9696827b0c1c5de8002826f006c11390490b9e3e6a09ac41902670594874411d8e1a1c2c0058ae082371c6465184988233187406ac307000503065568af107262e1a05dc28101824c241ef89af013a13bc06080bb1a822de205dc0c122824c2406a929b0afa2d9c2d8811902ce1e847bf90ab0772170c84481b3036a06847ae8e7f1f9202ec46082ad08461fe415c87d528c1046626980c116a503560608b2081871ad424284d5099503060608cd50b3a0a02060d3090cea0f7c04e40af8c021262055cabb0b320a02052c26d02f1027694d80b326d64d9c0b58208813715542ab85032d0e487204cc3df078d01c6a058627089500fe5d58ab307262bda016c0ab0131004e376837c801f003c73980711ce20134721806d00de00b46de801302fe38c472a809b026203dc88f94cf015e1fea009c04d1c86391c0168dbd00a239ec0278e61007e38c409884b51d0606840098e76807f391c0168dbd00e239c40268e4300da01bc72a809b026634940e2835b0ffa0ea43ee832f18d638c2016c00f1ce601c473880511cf6013c730804d1c8601b4035802300de00b40c081f5030638c47238e591caa00dc098823d007e030c24b8a7f1cf2023473f82ad011500fe1fd82a30752000c1ad882a801f014473d804f1cc201347218025007e395404e8e31001e0cbc63587e110b6030406a83e5199a396449782030166112c0528e7881ab00fc72a809d1c620134721800f065e31ac3f1884f02fa01ac03783e9050625bc925841d04f219dc00140c1801e1db44d740a5823207da007ce31009e39840268e43004601bc0608ccd1cb208149ba89af013a38c40278e61009a390c0608ccd1cb201bc0118205016625d401f8e55013a05f4718804f1cc2013472180c1199a396490a806f004608149ba80b301aa0f8c14f8003047e17c409880f71c8e014473d859b0216025c3ed87e11cf21fcc40788b32a3e02940af8e8500c2003c30993a505ee192a06ac95f129a16744aa40c19c6201c4738802305060e9c72c8339129502766de80711ce2014473d804f1cc20134721806d004638c406a8e59013a0304a8f8e850c263394ae1899a81830094060844d0016267a060ce31009a390c1978c6b0fc2013c73080d51cb201c47388349026200fc72a83df00a239ec037802d258e180c742824308ea348cadc8002813b36f401f8e5500d601bc060832f013a0a0c145830f000503060268e43009e398406a8e590182485204ece79009a390c6de8c6b0fc21f2404e811980a239ec0268e43026203dc6cb93a681ab0a3466640c19cf20134721813101ee014473d85f1012f4394085403f87be070c0c68097007e396490a806f004608140278e61053e000c11f80d91c62013472180511cf6029473c846f063102960288e7b009a390c3018ecd1d0900fe0268e430266014473d804f1cc201b40378039047a029473c80c11c62333401f82830fc202345968e7e8183013c730804d1c8636f41468ccd1c6102960278e61047a0134721813300a239ec016846f014a36f44f8828d2de50296718804f1cc2013472180511cf601b4035806f199a0a0c061849714fd025e0288e7b009e39840268e4300da01ac0378e31012e27c406c82ad0006030472c8ccd0506023405280c28183014473d804d1c8601b4010806f053e3fec04680a5892e29fc73c4097865e01347218e3118d61f8442d87dd006e04cc0e183df00e239c40288e7b009e3984011802d0c823a1404b8e59069202943db823f0006030473c80d50be2271a06ac04f1cc208fcaa480028183180c0f840a580a239ec036802500de329423784731cf23a049a98603269a14aa04bc32f009a) (ReplayFast.packedGroup 6 0x275c6ba413b854205ac219412781b60dba004c00907d50446129807080bb15246b8804900aa018c23a94e8801332d41ad8c5d0bce178c02e8d010012146428b83791ab60d4c0579157066e3474088821b03b634d4b4d8d7e8223204440787dd0ff6523c67681a70c9e35ea004cd6d024e35b4004811100ba340465a835b0bce178c6ad80af02761bb4379871b033a34d41c2821b10221f74a4781a519d906761ad912519b6347209dcd6d0012148a057cc5d0482093c1238d351afe34741bf8381015d002602e8d01029201542f285e1024e356c004823b00ce092c21e8d4910ae06d43fe883d1ae9002629f850700ba340465a803700aa17942f0813b087a215c42f87e5291e5544676800903461edc0668c8e827711bc2328d70824f044402e8d01196a0d6c2f385e50bc617841ba83771ad634d4093821b1022204c3ee88570fa6523caa8843d19da003403081a32906323a093c23f024e3522088ccb506b601542f385e50bc61784197835306ee34d408887db0fc2203c42d821b00ce10f202ecc5d00ba19b494a405d996a0d6c02a8c5d0bce178409d8d7f033a3524116885f00b635b428c851700ba0de468e86531ab60cdc0f7966f220908b61168cb4827704ec65a81db1ada016c42f822d8fca08b40c78cec845b015499d41db86b631742f385e30a32145c1bc8d5b049e086c69a837f0702126209dccb500aa20443ee818f021f4cec67640638bca178c29385491ae211d422e405d833a547c6ab825d0062076c0d482b3290d016e2f089c71ae2152494a405580aa340409c8cb480ab01540c7806280ab04ec6768cb50262334c07c805b00aa179c2f2805d065e065c64780850f4e1f6c08741ad832e323a02ec3ab00ba018e6698131196901761ad805d00c6179c2f1818f0332065c6768d6b191e02140d68d3504361f5ca4141ad86ee04ee6ad813b196905fe281882c820f13bc013822d020e1e840bf8b4f004e16745dd417f804e0bcc0bf81ad1226234c5a98691027e2d020d6c17f07b2009c5868b532a0e2d0c0058aa682ff05fc1ec80270b3a2c820bfc0270532238c15384df1b4a36a434982b9050606b484482a9090a0eb41db83bd20fa3dfc151817f053a06ac1e642a98b3a2d9a153c6b30d6a2da214cc2f3054d06b626f8dab004e0ae414182f305aa0b5c14e82a3053241f424181ad11c60a9e2bf956f0d662da20d6c4df1b4a1a4c3aa859d054e0eb41dd8f7f02fa06b41e642a78d661ad46054107845a009c17995ff084215c40838b5316ce0bcc5dd8693027e23844378597186a23e4b1c8c44820f009c2b882810b3a0f645a08691027e238c5a187b1001633542cc810715810a062ce8b4e845b2e7c5a483d9054e0a045ae82f30afe238c3d88b6f045a5aaa153c02717450a060138281054b2e7c14fc00b16dd0a7671088791cfd0a6e39f83270931099649593c504c90a5636c9192851b4874894855885171ad43238565235e239447188b9075a1b843a3422f8d8e08bc85e81f705e2118c0628174850b37c485e81f7286909e635893f08383036c25e8004837718fc0f4850e82871d4c24484a8827b1e8409e40e18f5a5112063c1c103760384063413382860fe48b8813308325bba0a1c3f902861dcc1e3414396ea009c0a18ad916e1050e0a18b6e84eb0c1c00182258a12285a0a1c14316da2dec50b8b5716ee1c2c2f896490d1e1d4c26c86b509121b34287826903d20c14b088aaa8287050c5b686b30ee62ddc3d187750c7e248446993df2c362d0a0a1c68f16da2ddc391870b0c7e050c43d88e5115a17dc1128aab03d2285a112c3f3063a0d420a1cb770e461a3c4bd897f142e0be417a82fb060a050c55583f3063a44741cb964a828718fc38587230d6607a49688c03099a143c45a814308fa4314b268224847b08f46a08b10847b2c5c2cb8b14845b1c443848ab900162ee2115c7192629088627d85b5005508260fc8d29045a0884abe42078dda542204ec12b0c124ac42c540278d524d841fb82092c1a2c4420092fb2c1a2dbc103802716da2dc45bb8aab013a2d5c5a1896b0a22258c5b588e514ba22e4b1b941515dd009eb06822b004e2d0a115d60d0453165c5b742278b5616dc5e3421d8d82102c3ba8b1e842f2bbc58881cb16ed081630c8b54804f23fc059960d0d5208149b380268413100417e4207ac1a2dd2102c0b3080245e4162936b2715080e0b3890683ef04ac96c41f58b5e43cc97a91a483e705240da41f187c2006208dc4450065003e007811a813b003c04e408f801e023a0f5c00f0d3505ce007817283af003c10b41c5801e0ec20dcc00f159d02b600780ac836b003c63b41a9801e53620cec00f1675064e00782ae830b003c65e4179801e17b20bbc00f120105d60078cb682d7003c602415f801e32ca0acc00f04e9055e0078c9c8297003c0ba412f801e326a03ec00f261501ce0078c9680e3003c648406f801e3232036c00f191501ae0078c888067003c0194051801e01f2027d4670d0d01360268c930cd501363038f0c809706fc42540258d2a06fa011d403182d0086359822a803f1a3c8c1400f801e01ac27a400f809a26dc036899f003e003c93089ae801f264c4cf80210b32003c4c540218e222604005894a801f01b4026899f0d22264c4db86b30ea2012c007806b00a2013c0378023061e)) (q (ReplayFast.packedGroup 6 0x1c60068d4900ba340406c800900aa317403384731ae210a499c938f272235ec2e9807d1a6a01c403d407da8b2188c0ef922909b501ee2f385e3014501e60068d4900ba340406c80550bce178c03c807b047601f46bf8b3d1a6a011c2398d7108524ce46bd85d3039a1fec40780a384320afc1608d6b035e323a03ec23b01b2015424080471a6a09546ad810310ca5202023c0d900aa179c2f18047191e06c40d78d7b1ad6174c15f821900e320540e64047808e179c2f182c10432203c40987af0fa6000405c4063810a1e9a02ecca901de063c676823b028a00346a485e70bc606640cb8d6b191e033c16194610fa6204c43282191a6a095459e8d5b020635fa006c5e70bc6003407880711ab601746808145195204bc37f823b1afe34d40318d7902062324407821b06be06646b5406380c64a5202ec00d00e2356c004805d196a01f46bc81f310d608ec12c8ced0146347203ec00d196a01542ec807d092e12ac63780d30cad01f600680f109e5017600680711ab6018c6bc85d900b9018e078814903e604bc37f823b04b235fc69a80631a3901c612f810e80bb0034293805d00be12046bf8121025d017e02a856880bb157c0068cb50a4e31744488889101a22ac32f81031afe04bc02e806708e602dc6b88d1d08524e3ca4394950945017665a81c3001a17942f1807d08ba017c0698d71016e31bc21482871a390036038805d001a149c6808d751af21774046c47d01b6082a03ecd791a0201549c3400d80e234046ba805d1af2177406d80550bce179465a8037011a323c021800d01ea03fc676808500f900360468c8f008632d401b80711a0235d402e8d790bba11f406d800d1ab6015461b805518ba4d1c3dd8d7f048e090468e86811a6902360388d011aea01746bc847d011a016203ec7a715a901760388d01001a356c6ba800900aa179c2f2814900ba35fc130883700fa323c074804318de00d404080c9025a03d40708cb48193179429385450a9235ec6b882e1276e531a02ec14901b6002402a85e70bca093c23f80c91a3a0964028818b01d2323c6378043006a4e4c040805d0f4e03d409640c9849e002401c805d10d633b465a80a3887e02da038c00d1ab6178c2f080a31af201c408882591a6a34740cc8197196a35ac6478337058e2012031c0390bc61784031805d024a21a2051c0ed028a00346ad8d7500aa11f437f80511a6a08ec1308259008e35fc68e81030072234403480d10359003612f800d057502366bc8d750bba036c0d881151af500366ba80ed01c603a46808c8f18de02340068d78811b020402a85e50bc60ad46bd81a70a8a33b41c58059a4ea35c2006c0e918de038c64780ed1a0203240a38d750012177465a86fd1af6492419781a723b233b2004c055001235e402c8d35001a051c1ba8d6b014635b4046823b048608fc6bf8d4900fa04bc07680e301d235d46808c8f18de17741638cfc811b32d401b800d00b234d402380091af20d6c02a85e70bc6086c40b808d04b603ac6a4810f1aea11f40ce87b8821f03c415d40eb801a023412d835b0bce178c02c8d350436203c3fd8cb5006e011c0048d7900aa550c6ba8ca90576340407596b718dd02361ad85e70bc6016469a821b1022201c0518d6d001a051c0048d790bc234740fd8283021e11f42408d751afe04bc1318d49011a0a24637410f86b6179c2f180591a6a086c40888070bc234740fd800d06e20d5c40c88d1102e32d401b80a31ada051c02380550f7203240dc8d7f0c960becafc8d48814732d40048d7908f200341ba8d6b00b234d41ad80550bce178c057885d10be205c3f2821f058e323c0d1810e801b016469a80091af20d6c2f385e31ab6090410d881110ae00346b6803188f202ba006cd5b00b234d4120835b0bce178c10d8811100e32d405b8d1d06a600246bc881911a2040c6bf87dd23a601546ab951f050600c4a4384970166042c637800d014502de2f385e1066e07ba044c4790879016602c83771ab60e041bf80091af20d6c65a8353011220ec46580b71ada040c6bf969b03fa3472081c5e30bc21d1412784810c9902de00491e300b1022665a8d5b18ba17843ee8807016e34740ec91250e3612640358cb51af254cc676818f0112063202cc3771ab600246bc835b00aa178c2f080591afe1d1412784810c9a234442183a2815f17942f0843c80b30ddc6ad838106fe0d6c62e85e70bc202bc09d838106fe3174378816b036a040c6a480af04ae0ddc6ad80091af20d6c02a804908e6076c6ba80dd024635b421693531a3a00e465a833700b1076e0048d7908e6012402a8ca91a0203640918d6d251210b49a9849709563474b808c6e82d7040c6a480af04ae00246bc80550bca178c293854d1ae20124239845d0cbe32d401b8d052a8634046548d74820704ac05783771ab60e041bf835b18ba179c2f08103027712643008d1d196a0cdc0f78807107607f2081c38106fe3174378810302d604ec0dac4691ae1067606d80d1035a34020b5c0c9023e2cf209dc0091af211cc02480af06ee356c02a8c5d0bce17840918d6d0d02347401c8cb50f6e0cdc3e64123801235e4239804900aa17942f0803b00d2217c21e40af86ee356c1bf8c5d015e091c12581031a3a35240ec868105a635b4091813b0cc1048e0048d7900aa17942938123025e) (q (ReplayFast.packedGroup 6 0x66c0d3818880a304e476b4029a0ae091c0148fe6808f174c23981148087037c278403b820e4e7201bc1bd210500a682b8d830482092c127900b205a00a48424031833e39ca014d69b18c21a02006c47308f241d421490728013109c2378438800f001c6698cb501ee00246bc8047075e1fa40038cd3234632d2004c009006e0632004c009191e00c46b8803718de001c6698055032233b40cf84b51af500262f285e7000e334c65a80f70192011401b8c6f01021ea43f487d10f4e00c46b8800900aa00ec474944d2846149c22a835b0572083411d82111a6a08c49ed80291a3a00341238d4903d6356a01dc00719a632d407b80c9008a00dc63780810196014a018c03718de001c6698cb501ee03240188d6d008a179c2f2842908ca149c01d8c8f0102472a01dc043006235b4214803718de0024a4c8d7b08ca149c07284f1092e00ea021c03718de00240698a031a0100ee65a800719a6015447483210fd20d348e98d012992017a01bc0311ada2764004c0c91aea002468080db006235b40038cd300aa179401b8d7b0baa32d407b81c70ff6197c3f3863300a243fa01bc03b035600da01dccb5000e334c07b80091a02323c6ba80311ada015441e87fb0cbe1f9c87f852700b211c401d40379aea001c6698ced01f600dc647808500b500de0048d01000e334c6768d7501b600c46b6803700fe020c63785db23d251bc29380591aea0024680805506b6036c0218d79000e334c022808b0476003459a8d49273a053c16a82d10b7900de0038cd301f601142f385e50f521ff40048d01000e334c6ba80db070500260038cd3008a01542f385e500ba33b407d800918de00d404187a70fb64cec65a4009996a00c46b680431af206a4073800719a6017467680fb1aea011402a85e70bca00dc035810b01c21f6c3f2807f1146018c29380091af61734299859f1ae2125c1b480b50daa07fa035c043056e35e2031c00728ce334a02ec05d000e334c65a80f71aea01541ae8191191d017e0c88cec80bb05f463740439aea010c65a405b81a200c46b6800719a6011402a85e70bca1ea402987e9097e045c028c05d1ae1010e0188d6d000e334c021805080a7179c2f291fe80a3001c669847d11d21fc444985d700bd011e0188d6d000e334c021c5270a620162018c0431af217842f280310111010e65a800719a6010c6ad814f0219010e65a8031000e334c2f285e1087a271c99b946708f635c41ad83630a4e35fc8898d34806300c465a403b8bca178c25f845a8063217c3f2800719a601549a7400d98ba092c11f824d048a356c69a8d7f1a3a51b40ec860129a218841a4806b093100260038cd3008a179c2f28195033e33b464780fb00c5001e65a8009031e33b40038d6d0076179c2f280f9032e323c02180850f4e2154018805b1af100260038d6d0076179c2f28d01196a00246bd81b1034e323c6768043019a021407c87a71509002600485cf1a0100260068ced0346323c0038d6d001235e423c8d0100aa02bc42b87fd059100360038d6d001235e423c8d01196a02bc53d948e80130524004800d196a04b407a80071ada01c402a85e1012d003668080071ada17942f185e10a4e15142a48d7b1ae211bc1e8886310a6215c3e988a70876125c0068ced008e323ca788d71097a54746ba4047819a18b2006c0071ada11bc2f183d110a6340402a81a326b6323a003c00d1a92011c6ba80dd00aa001c028818f034606940d38d01191e35ac6bd856b0586576ca9b4051800e35e40068d49008e35d406e805519da01446bd819b036206cc6808c8f1ad61774aed8c6480a333b40238d75000e35e423e800d1a920374004805518ba17440288d71085201d40cc81971ad6323c16184c12a6e127c3e987d9092e223443f8369115213ac38d86cf0ad235fc293846d0c3e014a03ac0511ae2011c6ba80071af217440068d011aea11f46a480dd00aa07343ff888d0ad20176293927480a3011c6ba80071af2174423e80550bca54f4296865f111215a2003c05119da001c65a4051808e35d40068d49001217940d380ff034a21ac0d18d7b128e35ac2938c8f1ae20b0ca6393b700e9001e01b80511a0205240068d49008e35d406e805500ba001c0428083191e31bc59a823b232611c49a18d7080bb03e40288d01006e011c6ba800900aa179c2f2805d191e06c46bd81270ff61e9c0248071a9be35c202ec0471aea00346a4805506f61c1c6bd81b31ad501460238d75001a352400485e70bca178c0c781990336065c6768d6b1af6323c1c582c3008602146b89537128e1f4407a80c90f51011e0068d49008e3404654818f047633b40cc81971ad6323c16180cf010a02e43e98809102601ec69a825504a2356c68e80b71969011e0238d7900a244cc0238d790a8a173c6bd4051996a01446b8800d1a9203640238d7900aa071c3fe87dd0ff6197c0a480090bca178ca32948f01ea33b409681a70346149c6bd8c8f098a1182028c047268635e2023c0c9008e35fc240800d1a92093403c805d1a0203640518d7108524ce46bd8465024201440728c8f00861d72023c05d1a0200346a4800918ba01c40238d3500fa35c406480a3049609146ad8d1d028e076462986210ce61a0a064c0371969028e02480d900aa464440096b5196901f6214938f272201f2023c23f008d) (ReplayFast.packedGroup 6 0x248c43a88b90f6603842b0874b0a360e641cd89610092141410b4049ac2e0b6c0b390e30b26081424184d30682012422a82950bbd038658981cb15e1037e5b781670f46359a00dc643003645da06ecd910bf9031639280c481b72c4c87985970c62459c10240d988320fe40b2958107ae19fc37c830a81a71c349fa92d0815f02bc02e8b14815f034c1418b95171e036c27680af01b2145440140db971e0f8418a8c1901b330945c940af8d322e340578b9325a222b447291af16b502be3188635015d034e0138a1a81a341b42c08f76819b2c6458f8aa303762842065c6b30aee1b42064c3070a2a000a062c63704f102fe37188950b1102e60b1802d818a00b205bc037214502d61fc8b1e815f4d945c840a396f62ddc5b58aab12fe285c58883c916e1025e9809360807722e441895cd2b1e00ea046d6ef163e2bf45dc86b32cda009c512408b9632072c57b4089921222dc3a4408784d209b45084085804e2894134826b14d24bb458f408384e20c941044073806601cc28940438086000a040cb9300ff002c55740118bc200443df40238d22008a03ec22516e901e635983e1062a1c340f486e50c7e01e446c850f073222ec07e84e509c63faa03dc48704d60c542f0870d0e461d4436593eb11b6161c8a94079862a126c13583e12c8901d61f080072d2501c6ab4808e80d74a14059843480cf296c35f914b0e4629a2032d0d90cc64f74535802713f9018e0678e2e80c311140548032806f00dc0fb90bd04ee09ec1938cb080bf05645b8405d82ca04ca02dc3252c79007623d801c809b01342ed8cac80b3111c351917f26f612e202ad41f008d014e2af89aa80a3100c9848004808f1194317404585b25a7c1e6404386aa2e1201dc70d0b8100de20d822e80630c6c14240298e1642e2008c8ad0661003e3aa8358801b18e432d4005801a004400780050052123c018800d01a2280c83e400d801e003432a80051e923b5c07b8131140652ec7d8400d8052003c84080051e923b5c07b8131008a149c298907502161f8401b9463001900de0028f491dae03dc098810b0fca224c007908100ce15bc01b8fb1266e08ec1ad83952552415a01bc0051e9252d476b400f800a3d2401b9083001e41f476b803b1f620534086403b81ee036c2ea9464806f003c83e80051e923b5c07b8131007600dc0c8817d1ce60d74709403b801e41f476b8f7900763ec406d83088077003c83e8f79000a3d2476b80f70262042c99b87db23b61fcc0cf81a11ce641c4042803b080e334201dc0d128c100de007907d000a3d2476b8b271f61003e0078189029a00147a4810d1dad003e00785270051003e01b81951dae3ec4007800515a23d2201bd083252a3b5c0028f491f62173c02194b480533b5c00294671e91002642b8008801b49d4839400580523b5c01b8fb1000a42040a08055001a011c73982c90f9e5192014c0370023003c7d84005800a44ca007c0db008641f2002c053210600dc7d880512102174c5b7851d00a6420c01b8fb100a242042e98527001a001424b800f20fa12ac0c6400f8282036c5404005800a41d4214854d0aa200dc7d880512102050402990830ba6149c0068d8306d2112438d8573020200a483e80db08fa2a042b48889002201640439307001e05e401986a5065200ec0f14059893a384a014c00520ea10a422483690e3600dc7d880512102050402990830ba6547473980110ff60b22008c053210600dc7d880512102174c0958e73019a001483a85510a4e00348ed88a525f202fc2df8f7905721dcc0d2817307b5001601b8fb100a242040a080532106174c293800d08e615a4444888b0cbe474c273845920e6004402c907d005200145d040299f62125c25585751c25001602c907d0a4e01448408473001a00dc7d8814100a6420c2e985691112197c22c842509ce41cc22f888f00520014066951d1ce500a611d863d0052043c8428003290e09147f340598a4e0034028908108e600dc7d8814100a6420c2e985691112197c22f8611111e21f406d81c109d608ec31d86592109014601b8fb100a200dc7d880532106016483e85d501b601742a490750a4e016c01b8fb100a6420c0d181271ef21ff43ee948f1dad016e00680371f6239cc4e688010591016601b8fb100b6010c01b8fb100a6420c2e7854920ea149c0a4805880bb152483a81490a4e00dc7d8805321060184032847120fa173c02c405b806e01447d84059801a00dc7d880532106071c3fd880123b622942dd85811ef206940d190711ce6273405f847505864214097902c808f068c01b8188801b00dc0c4800d00a6420c07f81a302ce39cc1f684c126f2508483e400d806e3ec402990830b9e2dbc09580532106140c02a8059001a4a1c2a98d4122524ae41d580f320ad003609581210a4e00dc7d8805921020034046907c801b3b5c01b8fb100a6420c02180470416519483a8481001a03e423390851ef2188c09781a503460594357907080b304ac76b80371f62014c841854900b241d473984bd034641f47bc89590087360c06c80d3019a40b47098e7300864e7425284ad0599015601b8fb100a6173c8414037831e3de401b908100a6420c0cb8e73010a3de476b80f92a661604a7f4037831e0154029819904fa057401b405980a6420c26294df20e901560a2857880a7)))) (q (q (ReplayFast.packedGroup 6 0x104024812b009e2ec49e38ba9187644a4a3d8b74809f1c341da801d07c200042e3802500820124100867104d60c5434a86e505ea20cc0628ba703ce1c548a4957f1bfa450a024c28315f62be434a83fd018901063998b73176200ee00d803a807f0f841358315076a1c34202841f077e212c42488d3106220d419f804f05062bec576869507fa04fa012d5ff0e720f8413583150d8a5534b078405077e212c424836714a2009457d403d800257fcb0b85c70076006c54f8a93278e165c54e803514e900ee06e91290d0900d686e918d22cd00ae20f86c92b4e27e40c98c5128d2088c4ad80b0803b00740138a1c803b0004386832f003a009c50a8a19142e158438b8d411436288c92e896b0b2e288450f8a130d8a1cdc86e95c900a9007600085c72bfe009cb0b8a1513fa288c50b8a1b0d6e136400d84890b52037404d86850256114c8948a0f098e101c1b388728003009c01a872300021c341978049007600fc020801d14222c542d58b110e2e00f40158b190d4202dc58d91a5123e22e43a3874b01b618c41c79149283e0792015c02b01a500f62af856116261d040958037051900ae31886350711007601a8041007e00ec013872300021c3418a801d143616ac50b802b143e178401e8a190ac213ec110800f2bd2288201ec503006e288431a803c8057009c00e80410002286c50b83c707be0c5401d803f08360cbc2f8802b09f213ec50c8c3b0b2e014a00ec035008200744bf87a316ea01e49308b70803b0004197801d219a02ba00ec71707c20c5401a8041007600fc00e802b09f213ec2cb852300a7132438b8757088e11045c080b902f100ae02080350b5600fc01d87230e1a00ac2cb8065105e23ec0298067169a00dc30c4067888e11045d380372ac5014e1e38717006a00ec01f841b0e46000438680530306060468889cb1aca0814ab9811f27a22e9a029c03b007e106c386805303ce582c5d38b4b26ca12ecb1584f480cb1d4486292af0f81014e38b8757067a0e3c4be8d1100b613a4102806d0d4e12e200ec3e104d60c5439187510e1a17840f4869900a61f0410a88b5103620bc96882932ae21e6c322839b0039014e1f0826b062a13e402988490b060f12029c8ad039d01060248027006a00045b78a1d171a2c5c1f087a3173e507493086b3145a2d2403d8b9a807f012401380350e4600fc50e8b170dea298a01fc03f009200d4391800100a6010458a821d14a9014eb138066808300fc01a8aa500ed00fe0248027123a436401f8a1d162e0f9c9ee403f809200d4000803f00821a2458a4041807e00d448f88b90e461c34020840b14ba014c52f859709f643cc30c834b0c62459c53240538e2e009c4fe850303c243345324041806a01240138a1114aa2c4436080870e2e010428181e1219a2c62020c04916220f1c1ef8027142225b401a891f1172248441091fb0e461c3458980db0ac21a342cb90f316321d2c23a8064807f00d448e90d9123e22e4490882123f60124013872300021c34020803f00a625b45088a5516262c4406d86c1010e1584346859721e60f1c58c874b08ea0f7c032c1e90d321914869839b2ae2109c8904053a1b2009c029404180822c5201fc035123a43640138723007e014e9ee8065142e02644dc403f806a247c45c8049004e1c8c3868a1116221c5c28181e1163249fc1a3403b8092092401a80df007e157c0248249006a000411982170e2e1584070921d086e140c1e383df004e1ab4391870d1242247c8fd88b921a6022c350927f00760f4a01fc049049200d400082330b56085c01386ad0e461d44386832f00a6038c2e580e51242247c48e88b90e8e18c407384d7091203a42f090cd007d03a6135965b075a16e434c9167007d039e35f860e81cb012401a80df0491038e01a804904921c8c386874b11f6431406fcaa50c1d014e391870d25b606dc48f85cb25690126000805c807b1c8c35c91a51242247c46288b90c2a1d1c2298052806b00045cc8ba50b2e2d543538b7b0f4646b2000c0df004e585c0b3817700022c8cb778a2916d21d54135803516aa1a7c01e86c30d7629b48868bb6807b12145c596ef0eae00f42c98493092205d45bd871709321cfc2a58bb6807b14145bd4035a3322dea000d61701be0b6c0bb8167004e1c343a8872301c600045898b5914320c5435f932b04d607c44908a5f221a2e0c2f1802b2b4213e48718b448003038c39180df0ea2585c16d817702ce009c38687570ac2039487185930b1e08142418493092205d401a83df00021b9c01e871709321cfc29e8921123e22e43a58399073601245878a1516c209ac34f969c8093585c16d853d12461ecc490887521c6081435f88f91332012201ecb57142e056c5884035ac520f1c01e86ed03a607440d0819b071900060b380e50b26120cb0b90e3040a037c2b080e306b61c8c16d8177004e1c3407386bf2656134c490891f124621b44108875110622e43d9921f0a6e1d2c2ef839907361b640248c4f007200d40008ce312d224a41e182ff051d039606f856101c61c8cb0b82db02ee059c38686f109f21c1437b85052c520f7c073932b01ca1c7c48f40e7961e0c544dc802b14b644345b040e58e461c34995891f123a220c29b8113070e101458883150dd1038e39180df2c2e0b6c0bb870d0c1e1afc9958921123e) (ReplayFast.packedGroup 6 0x9c00887730f46149c0bb8167045649846b380a316e9006601389fe802f000455840118022003c1ff816706da2dea008cd410002171404b8aaa801f2af4000c027000228945d0801d07c209ac5dc86950032079c0078291104623ac09f8b64801f0cbc0138019283e0004008801f1756003c93087850f12005c1ad83ab17420bcc30e82e705d2364c0cf81b126d6013200cc0010022007c5d5800f174200645bb90dd0b2e2d4200fc001003e2e540138a250d321c4c2f0801d04d61d5400b83130022003c5dc85c716ca2e1c24486b509f61cd49f5401f80221714007401d80022c7c05a8177172a2e842cb8b5128162dda00bc01100022bf400b8b1f016a0f5433c90c316ed005e0008afd0022005c930801d0c62473c0008011004a003a00ec0011772003c3c48027144a09ac1f0801d003e29a413281e72c1600965d085c5172a165c5a8844716ed007e38a86a10e76009c197801f233a016caa59149016e43ba00fc027000228945dc86950e2a1a84007832f016e2ecc35886d311c6207414881e72afa55fca3480b103620b9a00ec02700021c54350832f0c3a02dc0158b76802f00040138a2517422eac34c80170c624b4445688e5177246bc5b24017804e00045128bab03d21a6413583e1062a2bf44d28ba1002e4b4440188bb183222f4456824b10462394ab88bb90c3a0dcc9b284e3003e2eca00bc027000228945d5826b07c20c543aa801115fa003c4d28017078a2ee4049936514d2187435b84110b0a00662e28b94802f07a434c871304d60f8418a884b109247ec410883121a64894ab8879b068611ec12583728023000400785a5002e2ecc0088b1f062a009c51283e116ee2f040138a250e2e027c534803915fa00dc218401780022f0400785a5004e28944d089a50bc602140088b1f16ee469449085f91756005c5e08027144a2d942e48c1b0dde2d4200bc085004e28948cc8b6518362d42008c17700b9003e00b8027000228945d08085001e07445ca8d0f00322f040088717232a0f1c58f83df062a027c53480251766007457e80398812499486d88b0804b009c0008a25134226942f186b9234a24842fc8bab27a207b45a8401d806e42f42bc91b6803300045bb800101b22c7c0138a2517721a5400c8bb30e6e4d5c3629601080a29a402593dc80332e840138b651772136435a8a250d2a003c5ca84891a1e1d4c04286110bc600743378b8710ee42da00bc027000228945d0800f172a004400b8bb300322e1c5b28bb90b2e02245a880351755006600080171766004438b80271742003c5ca8d0f144a0cbc281801d232a2f041e38b1f0e561ae48d283df003259b40f08a6915fa2eac3a0841b025630ec2ae842902fd007601d8bb8802f004438b80011742003c5ca8d0f002e46545e083c7163e0f7c18a809f14d22e843d1808d222200dc02240179742009c39b928717725804183861d026d00460008b76801f059ca568b7680030cbc3868001001e009c09a8b17161e2c7435a84d9019a1c5458e80271622006c11e8b0d2b9243742238035283e004c06e86c5008d003e0128001003a09ac18a87550e1a00f434a800f0022005c5b78b5d173a350435a85e30c6e2e3429484890f7d005e000801d04d6009401e8695001e004404a870d0ac200e400b80491a822d5a024c5c50ac2497448c9613169900e6000801d04d6009401e8695001e00442b08951062a1d5427d859701ae0e845a68ba7006a2dca00bcb5b24ba2e42008cb7f16b22e0c31b91af16d623846a095cb16f9003e00e803d0d2a0094000828307c209ac18a87550e1a0cbc30886c50e6e00e40078b7f1306261c5ac8b7d0d6a13642d4848903760a2c5c095590c6246bc47188e121b20eb443783c50bca179c263815502a6005c22e400f8002007401e80390e6e1b1434a828307c209ac18a8755065e1c343af8727001e26444c68b5d171a1ad424485b309f6114400893eb02aa054c5cd85e50bce1ea43d595590ca21ff444f81850392168c24b84d509de342a01cc7370d8a1a541f0826b062a1714b0f969526ae10141df884b109206fc1b38a50801f003c00087370d8a007434a82830e1a0cbc5ad80af2ab218c49f7400f8ac21c9c00087370d8a18440128095003a1a5414183e1062a1d54386832f0b4e13ec00780d70cd217942f3866508a205540a980490a6a14e4229889d0c5e18c4a0f90f31a56240c01c88d30f5246bc368886309c6116a024c885110221d447d87470c6218a4aac84532d222d7a01ec0250002007414183150eaa0cbc3868b63170a2e7c3938561007a17145c9803f17621b1439b800f0bc22ea4aac8631120a17845d48b9f0a6a114c317941f16ea4374020c597169d003e27d85610e4e0c543aa870d11ba221c29a8453113a18c4007403f89f61c9c2f1926f134500f65cf8001003a2d8c0128b850b5a0cbc1f0826b062a1c3401f8bb108ae00f453395a708d60eac11a905e807f0c5436293572176101457d84b3077d00f636180a5172635045ba40258002007419787390b8e57fc012803f007a0e3c1c98041046a2ec4533841f0256469c4ae89950d7a1824103820f22ca157c30b8ba880830e3c2e395ff00762bbc20f809c807f2dbc01d8b9e807b000400e80252bfe00fc01e8a5c807f000400e85c7004a1ce4293828307c20ed4197870d007e)) (q (ReplayFast.packedGroup 6 0x2d0c00580db0089014e5758b0d04262d42023ca9126ce12ea022c0250ec9010e245805309b21ad443a88d3098e4a0c8d7404191da2db201ec089052d00ee1f180aa806717146a08167281e0042010c03900be285a007d569009a0084047800f07ea031c5a8400f801e0fd4010859b0b3a055c5c6400f87ea055c0074021804200340274021811e01dc047815f007a1a4c01d8b6f236a1014010809901950086391816907ea18c431f80850e3613fc9d084450066022c05880a900420bcc9ff403ba36a137c34983f5011e057c01e87230d6605a4202914b2d12032c490863111a655bc1798597007200ec38d84ff27fe4e84030403d80b601742cb8ba0801f023c00787090e1a0102007c2732aee00ac0478b430126028431f8631011e2d2c0b4871b007a13fc9d0800f023500f638d80930d66023c37c8323014601140208043072602843188637007a014c93b808d0eea011c2298921091202dc9f240a3811e2d1c0478599169102865fc84052369024e006808f16a900160568ab3011e024c04480ab0009024e3478ab90c7e02b406980b307be028492f85f7086e079c25d8a91099e0bcc32e88e30f62024a050c3df0d1e22b448880938eca0122011c6b10c6e008a03ec09325be01f204fc089001609d203ec0e70069015e39685b50e22207a015c0d90a1a03348cc85ff0b3a16e200ec3df0039009638880e4803f0ca4012400d803e00340bd80a3011203b200fc00d009a0224076801f0142038c183809f01d1007e04480ed02ae4a641fa807c801b0224b01800d009a015c04a82b9018202bc00182f5081e26d400f802b075641a4507400d857200342f4962100fb02bc0498003081e1664064850500f9020e3528082815702ec05540d38e12034a057c00d015d013606a804c812f171c04b404d97262dd4026919905022e7a079d4c50a0a1c649e083fb0a461404a3c40d5973e166402640b98172021c06a40f182e2075a077ca030dd502b686e81f9015a1e42076c00d22d103ae00d80770b2e0062074c089000500ae044802b0ac20462073c00b002903963848ab881c7002c04740ab81562aba070c70b0c6a07d206bc663123a0f8c33391ab21a1035604980c9060e035400140c78b36055c5ca40b98112007a01fc78f0035007e0b292d4801b007c39d87370e4200345d0803f0e1257dc2ff8b9d16ba035c5cf403f80360036006873b02f6019c2cc8af2801b003401f87390dee1be4376841902ca4b741ee827f018e44cc28f80b88183022408c400d807e1bdc00680b98b3a16645a1929916d9003639c86f70dda0034899851e801b1cec05c83f107561e043c687370e720034060823727024dc2060c6f902ca4b7205cc78d0df2597201fc16501721e3437c83d7007e005a05cc419003e1cec39c86f9230a0594afb80b925ba0f741d580cd002e09fc2b080c72266419a01fc73700aa1cec033801f07e20124386831302f600640288753007d007e39d87370e721be40708b83170e1c2400f8a1901c6297c20b83df0d3a244445c83f10182574c5c240e38e72007c15c802a803f1be41fa801e81c31ce4009402b811200aa06fc14b038903760a583270389036e66a807681b317fc066859909d903562cc840e8127024c06a406b8d6a47ec46985f70da257440f384cf05e601aa06bc6b5117d0006000813c81a7000408e40bb800202ea055c00101550336000862a818b00043a740b980025a8205bc0010a8d02d600083a4816300045fe40af80020582052c0010211028600080a081470004082409f800225ca04ec00103a9026e00085f4813300041e7409780024f62049c00124690236000921a8117000490c408980021e92043c0010f4102160008c4c810300045d6407b800226a203cc001144d01de0008b5280df00044d6406780022bfa032c00114d501760008bea80b70004623405580022ed2029c00117bd01460008b66809f00045e1404d80022eea025c001080501260008aba808f00045e6404580022f72021c001160501060008aca807b00045f3403b8002310a01ac00116f1009e03796a703ae0f742488493004b0cac019401d8002055c05d401b80022e8a00cc001172d005e0008bbe802b0004028401380022e22008c001122d003e0b6924c800300940008011001e0062008c011001600d45b74011801e009c0088a1a801f00040078aab2b7e2d0c5b780110601003e00080150026004438b802501021a540058aad1572003c00d921d086e2aa416786b5002e28dc1358ab315b2007200bc00115521ad424482cf002e1d4c3668ab3088e00ea012c011004a2e7c5c995bf008100563b9801500022dd467c83c6802b004c01e8011002a56fc005803996da08a45a140158002010c3b98039155a2aac55985ab0e2e0f1c55c801524d22b92021c773219900f65b7800b002d00e60088001155d00ae18380428027004c1528016802700040158013155500ae009802b006b56fc2cb8b42805756fc0088301168d004e000801101021c5c0008527004e00ac01c800f156e006c01e84a715720114559805921ba111c01a84650cfa507c009862e808b25ac554403d800200ee2cb8aa6807356fc005804080571dcc29385970c321e8ca0e402580022ada00fc41925250046b0b8001003e0044556800b16d5007e0089617170900760008aa28023) (q (ReplayFast.packedGroup 6 0xac40004005800e002c00b8165001a001400180090d222e6450d86b3001e2bcc39782eb155e1c4486b940724fa244c20283c123f65a9c0168d690a9e01b4379801f2b922e3c3a490d3172210dc03984f6801f001c00592df0171002e00380710005001e001800f000e02cc246816701de061a003c01101ce285c00780090016004407386b30006001c34883e52b661694a828b768017002c001800f1782004c94d956d099e10dc00a8a6d0d6e28dc5d7927316f50056001800f00264a6c26780b300162f0400485eb27fa4d9c3ce8bb707be008a009c00b0022039c5bd401180161e8a007c089001600145cc86b3000e00243488b950466004419783e3104e4af400a950514c2244c13788c511a646a40074011800a01fc062400f972210345ad400b80121a44003800f000a004403f92bd1226000c005898916b61ad40098a1b009623d403a8b8f09060162009c009000a01fc38880030d2202b45c78c2500d5004600780410011003eb098002800f2c440028b152332000a002c005000e2c5c008800f0112004c2d281652d6200ac1d580d080270044b58800f00120094001808f00261acc00386910c4a00fca03400f801e005e962809e8027003400896b12ddd00460068007174a001c14f8003011e00240038b7f007e015c55840078b320022002c0090b322d740098017076a002434886b509120014141804b000e5a4c48992bd1561001600c8013002e000c0048005143a02b45cd80110dae298a008c011000602b45cd85e100121a44aff8b7f09f6006c57a8735085d006e36480892c290016001800513fd00664768008802700242be8012802f00242be83b50076004e0058040802300242cc8b5d001200440098283054e1a4424485b7002e006400d96ab0562207c48583bd0dc2050a00dc0090afa1c3c388874d0016008200cc0190dba1b6c876858880335aac40f80bf1215005e0048011002e1a440098283076a15f4001803b0ec2002c0ac80212c5e01aa00bc5b70912226c4898921185e59f437186db0b120ee4b554013801216641da87a301ce2dba001c0030149004600485991749000e00896170012004c5bf859d0005004e0098003001216746a08ba48027002c00e872d0012000c2ce8ab1095e2d72004c0090ee60064b0980c500121dcc00680190112005c00580e7009202b43868081013a18fc0098067282a240c0358050802700243b9800d0032022407380ad0102025c0098017003625ac02840098112005c0278035003600bc49088d3006201f400493df000602b404e8026801300a42938035002e18c431b80088063005c0278029003600bc48f88b90a4e00d400580490e1a019c01595cd2ba618c4004c00900a900a600d8013002e00d400580490e1a013c2d79189123e22e401490f2805f2a94028400980160124009800922ce020400b863f00a21ad4386801b09b206ec51b850f00f210dc0f380b3008d002602886b50e7a022400b800301321a4c242801b09de42b46d28da90012013c2d88aa5124221d4469804311b6243c3638064801318c40178008805318c40148019005f459c040863f002d00a602886b50c62002c024807b00de1cb400b870d2c9e18fc32486471242247c48e808110da21d446988311172225c38d91670006026434984851272030c2bf80cf00521d2c4ef856326d201a48c887c7113e217c3f089c7094216842c68063281a0a24a9983448053005c31f80810112012403d839b00560e4403e87c705061a942c681dc804f46bc0284019809e006c0758009012a17146a080b50026000c48c805080130024100867d21f20292004c4ef0132006c01e80510b8e19f43c390f914960062001c00300660292001cb55009a00243b987a3014a0594013815f082a02448be800280132c34004840b00a601dc5a88b4914b21c240148037071e00e45a285990b5e277c5a388fb0eb64314018802e807300a402985ef014900a603b8b0d16a21c24391800908162964029803b00522d2403b85af103e013201bc077161a102c52c80530636029c5a285990b5e2d1c3ad8031169a1ae40708b4b248613846158a1280532d1401b82030149002603b8b0d00a6016c06b835b00ba00e45618ab9158e4b6c490891f23f6231445c80290ace0114562869704ce233c927816f24be002441d404580722c340298045168a1d0403b805b01ae2d0c38d80db15721c8c03b802517f6026c188850a805301145a28b43007201dc586805300b6035c02e8ac70d7202f45008ab925b6247c45c8723004a2b0c0148747158a18c438d93a109fe11143a080770b322b0406e850a807301145a280530bde00e40298077161a016c06b8045168a1dcc02f405d80ee2c34029805b01ae01145a287731686017402fc66d010e04ac094405d808a2d145a1850300ee2c34029805b01ae1dcc5618ab925b6248448e88d305da280455f804d0f4608e426c88c709de18c46d58ac5013613fc38d8083088a0a6c06f405b808a2d1402d82272c2e2f6a02dc045168a014c2d585b100b6080c5a3405b80a62c3403b803717962f1453785ef096e351c55f4045808a016c2d78bc680b72d0c03b8b0d01ae011455f80530a4e01dc586872d0ef224741768b49123e22e45a8870913be16641c7835307be0fec4238a2b02a203ca022c04d00ee1df448e87b10d22) (ReplayFast.packedGroup 1 0x4d0012000c003800d0016005c002848d241e055c9f980f1131e0f7c2d28405082a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35624 : (runProg 6 (evenMask 217) (s35624,get4 s35624 0) p35624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h74 h78 h79 h96 h100 h103 h110 h112 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35624 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,Z7582,(R u1 Z4 1)⟩,⟨Z905,Z5076,Z905,Z905⟩,⟨(R u78 Z1546 78),(R Z5738 u103 103),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2601,Z6823,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z176 1),Z3716,(R Z7762 u64 64),(R u1 Z176 1)⟩,⟨Z1070,(R Z5263 u103 103),Z1070,Z1070⟩,⟨(R u4 Z1838 4),Z6034,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z7030 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3861,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1209,(R (R Z5442 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u57 Z2102 57),Z6309,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),Z7182,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4432 u32 32) u42 42) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1387,(R (R Z5619 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u46 Z2299 46),Z6562,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3243,(R Z7397 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3531,Z7633,(R u65 Z24 65)⟩,⟨Z945,(R (R Z5122 u32 32) u96 96),Z945,Z945⟩,⟨(R u79 Z1599 79),(R (R Z5773 u42 42) u112 112),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2648,(R Z6873 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z251,Z3746,(R Z7832 u64 64),Z251⟩,⟨Z1115,Z5305,Z1115,Z1115⟩,⟨Z1947,Z6094,Z1947,Z1947⟩,⟨(R u117 Z2784 117),(R Z7070 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3884,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u121 Z1271 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u74 74),Z6366,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2999,Z7213,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z741 79),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1418,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1418,Z1418⟩,⟨(R u46 (R (R Z2371 u14 14) u42 42) 46),Z6662,(R u46 (R (R Z2371 u14 14) u42 42) 46),(R u46 (R (R Z2371 u14 14) u42 42) 46)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7433 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,Z7673,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R Z5155 u42 42),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1743,Z5823,Z1743,Z1743⟩,⟨Z2678,Z6915,Z2678,Z2678⟩⟩,⟨⟨(R Z307 u15 15),Z3786,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1135,Z5355,Z1135,Z1135⟩,⟨Z1986,(R Z6150 u74 74),Z1986,Z1986⟩,⟨(R u53 Z2821 53),(R Z7111 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4228 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1312,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1312,Z1312⟩,⟨Z2220,Z6438,Z2220,Z2220⟩,⟨(R u121 Z3041 121),(R Z7247 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4486 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1470,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1470,Z1470⟩,⟨Z2439,(R Z6733 u74 74),Z2439,Z2439⟩,⟨Z3359,(R Z7473 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,Z7720,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1791,Z5962,Z1791,Z1791⟩,⟨(R u53 Z2723 53),(R Z6970 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3826,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1172,Z5406,Z1172,Z1172⟩,⟨Z2046,(R Z6232 u64 64),Z2046,Z2046⟩,⟨(R u57 Z2920 57),(R Z7150 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4317 u32 32) u96 96),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1347,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1347,Z1347⟩,⟨Z2248,Z6506,Z2248,Z2248⟩,⟨(R u46 Z3177 46),Z7290,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4639 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1505,Z5693,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6767,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,Z7516,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7595,(R u1 Z9 1)⟩,⟨Z914,Z5083,Z914,Z914⟩,⟨Z1566,(R Z5746 u103 103),Z1566,Z1566⟩,⟨Z2608,Z6833,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z206 65),Z3725,(R Z7786 u64 64),(R u65 Z206 65)⟩,⟨Z1088,(R (R Z5270 u42 42) u112 112),Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z6050,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R Z7039 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3868,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1231 u120 120),(R Z5493 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2119 121),Z6322,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z7190,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z4439 u32 32) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1391,(R (R Z5623 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2321,Z6578,Z2321,Z2321⟩,⟨Z3247,(R Z7410 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R Z7642 u64 64),(R u65 Z29 65)⟩,⟨Z954,(R (R Z5126 u32 32) u96 96),Z954,Z954⟩,⟨(R u65 Z1689 65),(R Z5777 u42 42),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z6886 u74 74),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z262 78),Z3754,Z7840,(R u78 Z262 78)⟩,⟨Z1121,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1121,Z1121⟩,⟨Z1962,(R Z6106 u74 74),Z1962,Z1962⟩,⟨(R u117 Z2788 117),(R Z7079 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z535,(R (R Z4137 u32 32) u96 96),Z535,Z535⟩,⟨(R u121 Z1279 121),(R Z5528 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z6378,Z2191,Z2191⟩,⟨(R u57 Z3003 57),Z7225,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4461 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1441 u96 96),(R (R (R Z5639 u32 32) u96 96) u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2403,(R Z6671 u64 64),Z2403,Z2403⟩,⟨Z3319,(R Z7443 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,Z7679,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5195 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1760 u100 100),(R Z5838 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2684,Z6933,Z2684,Z2684⟩⟩,⟨⟨Z334,Z3793,Z334,Z334⟩,⟨Z1151,(R Z5360 u124 124),Z1151,Z1151⟩,⟨Z2000,Z6170,Z2000,Z2000⟩,⟨(R u117 Z2847 117),(R Z7116 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4262 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1316,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1316,Z1316⟩,⟨Z2224,Z6453,Z2224,Z2224⟩,⟨(R Z3074 u64 64),(R Z7256 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4522 u103 103),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1474,(R Z5657 u103 103),Z1474,Z1474⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6742 u74 74),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3376,(R Z7478 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3649,(R Z7726 u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1815 u100 100),Z5978,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u53 Z2731 53),Z6977,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3830,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1177,(R Z5424 u112 112),Z1177,Z1177⟩,⟨Z2053,Z6246,Z2053,Z2053⟩,⟨(R u57 Z2927 57),(R Z7156 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4369 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1364,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1364,Z1364⟩,⟨(R Z2264 u42 42),(R Z6529 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3199,(R Z7319 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z882,(R (R Z4658 u112 112) u120 120),Z882,Z882⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5703 u120 120),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6790,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,Z7537,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R Z7604 u64 64),(R u1 Z14 1)⟩,⟨Z922,(R (R Z5102 u32 32) u96 96),Z922,Z922⟩,⟨(R u79 Z1591 79),(R Z5762 u42 42),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2613,Z6842,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3730,(R Z7807 u64 64),(R u65 Z213 65)⟩,⟨Z1098,(R Z5285 u112 112),Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z6062,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),(R Z7047 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3876,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1235,(R (R (R Z5511 u32 32) u42 42) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6338,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z7196,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1396,(R (R Z5627 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2345 u110 110),Z6610,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3258,Z7417,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7658,(R u65 Z33 65)⟩,⟨Z964,(R Z5140 u103 103),Z964,Z964⟩,⟨(R u65 Z1700 65),(R (R Z5786 u42 42) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R (R Z6900 u64 64) u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z269 78),Z3762,(R Z7848 u64 64),(R u78 Z269 78)⟩,⟨Z1125,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1125,Z1125⟩,⟨(R Z1971 u110 110),(R Z6122 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2807 53),(R Z7089 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4175 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1290,(R (R Z5538 u103 103) u120 120),Z1290,Z1290⟩,⟨Z2198,(R Z6400 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z7232,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4465 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5643 u32 32) u96 96) u120 120),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2409,(R Z6705 u64 64),Z2409,Z2409⟩,⟨Z3331,(R Z7452 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,Z7688,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5209 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1764 u100 100),(R (R Z5848 u112 112) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2696,Z6943,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z3799,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1161,(R Z5368 u103 103),Z1161,Z1161⟩,⟨Z2031,Z6186,Z2031,Z2031⟩,⟨(R Z2880 u64 64),(R (R Z7127 u64 64) u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z599,(R Z4275 u42 42),Z599,Z599⟩,⟨Z1336,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1336,Z1336⟩,⟨Z2235,Z6470,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7266,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z4543 u103 103) u124 124),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1484,(R (R Z5665 u42 42) u112 112),Z1484,Z1484⟩,⟨Z2459,(R (R Z6747 u64 64) u74 74),Z2459,Z2459⟩,⟨Z3384,(R Z7487 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3682,(R Z7740 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),Z5250,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),Z5994,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z6991 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3837,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1181,(R (R Z5434 u32 32) u96 96),Z1181,Z1181⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z6262,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,⟨(R u121 Z2933 121),(R Z7161 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4411 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1370,(R (R (R Z5611 u32 32) u42 42) u96 96),Z1370,Z1370⟩,⟨Z2272,Z6541,Z2272,Z2272⟩,⟨(R Z3209 u110 110),Z7341,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z890,(R Z4699 u124 124),Z890,Z890⟩,⟨(R u78 Z1532 78),(R Z5719 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2560,Z6798,Z2560,Z2560⟩,⟨Z3430,Z7555,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7621,(R u65 Z20 65)⟩,⟨Z940,(R (R Z5118 u32 32) u96 96),Z940,Z940⟩,⟨(R u79 Z1595 79),(R (R Z5768 u42 42) u112 112),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2639,(R Z6862 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z225,Z3737,Z7820,Z225⟩,⟨Z1105,(R Z5296 u112 112),Z1105,Z1105⟩,⟨(R u46 Z1935 46),Z6077,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2760 53),(R Z7056 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z517,Z3880,Z517,Z517⟩,⟨(R u57 Z1250 57),(R (R Z5515 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2176,Z6350,Z2176,Z2176⟩,⟨(R u121 Z2979 121),(R Z7201 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4449 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1409,(R (R Z5631 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u46 Z2351 46),Z6630,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3263,Z7428,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3581,(R Z7666 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,(R (R Z5145 u103 103) u124 124),Z969,Z969⟩,⟨(R Z1734 u42 42),(R Z5801 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2672,Z6905,Z2672,Z2672⟩⟩,⟨⟨(R Z302 u15 15),Z3778,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1129,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z6138 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),(R (R Z7106 u64 64) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4202 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1305,(R Z5552 u112 112),Z1305,Z1305⟩,⟨Z2213,Z6418,Z2213,Z2213⟩,⟨(R u121 Z3037 121),(R Z7237 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4470 u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1450,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1450,Z1450⟩,⟨Z2418,Z6719,Z2418,Z2418⟩,⟨Z3352,Z7466,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3635,Z7699,(R u4 Z147 4)⟩,⟨(R u68 Z1008 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1787,(R Z5860 u124 124),Z1787,Z1787⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z6958 u64 64),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3805,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1165,(R (R Z5379 u42 42) u124 124),Z1165,Z1165⟩,⟨Z2038,Z6206,Z2038,Z2038⟩,⟨(R Z2885 u64 64),(R Z7139 u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4296,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1340 u74 74),(R (R (R Z5599 u32 32) u96 96) u103 103),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2239,(R Z6492 u64 64),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7280,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4579 u42 42) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1497,(R Z5670 u42 42),Z1497,Z1497⟩,⟨(R u46 Z2467 46),Z6753,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3390,Z7506,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3689,Z7756,(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R Z5259 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),Z6018,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z7015 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R (R Z5438 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R Z7170 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z640 79),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1377,(R (R (R Z5615 u32 32) u42 42) u96 96),Z1377,Z1377⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6549,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨(R Z3234 u64 64),(R Z7361 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z897,(R Z4722 u124 124),Z897,Z897⟩,⟨(R u78 Z1536 78),(R Z5730 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2585,(R Z6805 u64 64),Z2585,Z2585⟩,⟨Z3446,Z7572,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,Z7586,(R u1 Z5 1)⟩,⟨Z908,(R Z5077 u103 103),Z908,Z908⟩,⟨(R Z1548 u96 96),(R (R Z5740 u103 103) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2602,Z6824,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z180 1),Z3719,(R Z7767 u64 64),(R u1 Z180 1)⟩,⟨Z1076,(R (R Z5264 u103 103) u120 120),Z1076,Z1076⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z7035 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3862,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1211,Z5452,Z1211,Z1211⟩,⟨(R u121 Z2112 121),Z6310,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2943 121),Z7186,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4433 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1388,(R (R Z5620 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u46 Z2302 46),(R Z6568 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3244,Z7399,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,Z7637,(R u65 Z26 65)⟩,⟨Z948,(R (R (R Z5123 u32 32) u96 96) u120 120),Z948,Z948⟩,⟨(R Z1601 u96 96),(R Z5774 u42 42),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2649,(R Z6877 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R Z253 u14 14),Z3749,Z7834,(R Z253 u14 14)⟩,⟨Z1116,(R (R Z5327 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1951,(R Z6098 u64 64),Z1951,Z1951⟩,⟨(R u117 Z2785 117),(R Z7071 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z529,Z3885,Z529,Z529⟩,⟨(R u121 Z1274 121),(R (R Z5520 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6370,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u57 Z3000 57),Z7217,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1419 u32 32),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 (R (R Z2374 u14 14) u42 42) 46),Z6666,(R u46 (R (R Z2374 u14 14) u42 42) 46),(R u46 (R (R Z2374 u14 14) u42 42) 46)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7435,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3587,Z7675,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R Z5179 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,Z5826,Z1744,Z1744⟩,⟨Z2679,(R Z6916 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u79 Z315 79),Z3787,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1137,(R Z5356 u112 112),Z1137,Z1137⟩,⟨Z1990,(R Z6158 u74 74),Z1990,Z1990⟩,⟨(R u53 Z2822 53),(R Z7112 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4236,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1313,(R (R (R Z5588 u32 32) u42 42) u96 96),Z1313,Z1313⟩,⟨Z2221,Z6442,Z2221,Z2221⟩,⟨Z3067,Z7248,Z3067,Z3067⟩⟩,⟨⟨Z758,Z4490,Z758,Z758⟩,⟨Z1471,(R (R Z5652 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u79 Z2440 79),(R Z6734 u74 74),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3372,Z7474,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3644,Z7721,(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,Z5966,Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z6971,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3827,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1174,Z5407,Z1174,Z1174⟩,⟨Z2047,Z6234,Z2047,Z2047⟩,⟨(R u57 Z2921 57),(R Z7152 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4318 u32 32) u96 96),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1349,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1349,Z1349⟩,⟨Z2252,Z6509,Z2252,Z2252⟩,⟨(R u46 Z3178 46),(R Z7291 u64 64),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4650 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1507,(R Z5695 u124 124),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6781,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z7520,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R Z7596 u64 64),(R u1 Z11 1)⟩,⟨Z915,(R Z5085 u124 124),Z915,Z915⟩,⟨Z1568,(R Z5752 u103 103),Z1568,Z1568⟩,⟨Z2609,Z6836,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z3726,(R Z7795 u64 64),(R u65 Z207 65)⟩,⟨Z1090,(R Z5275 u42 42),Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z6054,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R Z7041 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3873,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5494,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2121 121),Z6325,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),Z7191,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z4440 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1392,(R (R Z5624 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2334,Z6594,Z2334,Z2334⟩,⟨Z3254,Z7411,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,Z7643,(R u65 Z30 65)⟩,⟨Z956,Z5130,Z956,Z956⟩,⟨(R u65 Z1692 65),(R (R Z5779 u42 42) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z6889 u74 74),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z263 78),Z3756,(R Z7841 u64 64),(R u78 Z263 78)⟩,⟨Z1122,(R (R (R Z5342 u32 32) u42 42) u96 96),Z1122,Z1122⟩,⟨Z1963,(R Z6110 u74 74),Z1963,Z1963⟩,⟨(R u117 Z2789 117),(R Z7080 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4138 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u121 Z1280 121),(R Z5534 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2193,Z6381,Z2193,Z2193⟩,⟨(R u57 Z3010 57),(R Z7226 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4462 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5640 u32 32) u96 96) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2404,(R Z6672 u64 64),Z2404,Z2404⟩,⟨Z3321,Z7447,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,(R Z7681 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R Z5198 u42 42),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1761 u100 100),(R (R Z5839 u112 112) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2689,Z6934,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z335 4),Z3794,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1157,Z5361,Z1157,Z1157⟩,⟨Z2001,Z6174,Z2001,Z2001⟩,⟨Z2872,(R (R Z7117 u64 64) u74 74),Z2872,Z2872⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4264 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1325,(R (R Z5592 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2225,Z6462,Z2225,Z2225⟩,⟨(R Z3075 u64 64),Z7259,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4524 u103 103),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1476,(R (R Z5660 u103 103) u124 124),Z1476,Z1476⟩,⟨(R u46 Z2455 46),(R Z6743 u74 74),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3378,Z7481,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3651,Z7730,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R Z5245 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5982,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u53 Z2732 53),Z6980,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3832,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1178,(R (R Z5431 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2055,Z6250,Z2055,Z2055⟩,⟨(R u57 Z2929 57),(R (R Z7157 u64 64) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4370 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1365,(R (R (R Z5608 u32 32) u42 42) u96 96),Z1365,Z1365⟩,⟨(R Z2266 u42 42),Z6533,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3205 u110 110),Z7330,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z885,Z4676,Z885,Z885⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5705 u124 124),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6791,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,Z7540,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z7616,(R u1 Z15 1)⟩,⟨Z928,(R (R Z5115 u32 32) u96 96),Z928,Z928⟩,⟨Z1592,(R Z5763 u42 42),Z1592,Z1592⟩,⟨Z2623,(R Z6847 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3732,(R Z7816 u64 64),(R u65 Z214 65)⟩,⟨Z1101,(R Z5288 u120 120),Z1101,Z1101⟩,⟨(R u117 Z1917 117),Z6066,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R Z7048 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5512 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6342,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),Z7197,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1398,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1398,Z1398⟩,⟨(R Z2346 u110 110),Z6618,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3259,Z7421,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R Z7659 u64 64),(R u65 Z34 65)⟩,⟨Z966,(R (R Z5141 u103 103) u112 112),Z966,Z966⟩,⟨(R u65 Z1703 65),(R (R Z5787 u42 42) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z6902,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z274 78),Z3763,(R Z7852 u64 64),(R u78 Z274 78)⟩,⟨Z1126,(R (R Z5346 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z1972 u110 110),(R Z6126 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2808 53),(R Z7093 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4182,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1299,(R Z5540 u103 103),Z1299,Z1299⟩,⟨Z2207,Z6402,Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z7233,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4466 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5644 u32 32) u96 96) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2412,(R Z6710 u64 64),Z2412,Z2412⟩,⟨Z3337,Z7455,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3620,Z7691,(R u4 Z144 4)⟩,⟨(R u68 Z1002 68),(R Z5215 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,(R Z5853 u120 120),Z1765,Z1765⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6944,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3800,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1162,(R (R Z5370 u103 103) u124 124),Z1162,Z1162⟩,⟨Z2032,Z6193,Z2032,Z2032⟩,⟨(R Z2881 u64 64),(R Z7131 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z618,(R Z4287 u112 112),Z618,Z618⟩,⟨(R Z1337 u74 74),(R (R Z5596 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2236,Z6471,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7272,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4546 u103 103),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1487,(R Z5666 u42 42),Z1487,Z1487⟩,⟨Z2461,Z6749,Z2461,Z2461⟩,⟨Z3385,(R Z7488 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3683,(R Z7747 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R Z5251 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),Z5998,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z7000 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z384,Z3839,Z384,Z384⟩,⟨Z1182,(R (R Z5435 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6266,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u121 Z2934 121),(R (R Z7162 u64 64) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4422 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1372,(R (R (R Z5612 u32 32) u42 42) u96 96),Z1372,Z1372⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6542,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3211,(R Z7342 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z891,Z4702,Z891,Z891⟩,⟨Z1533,(R Z5724 u103 103),Z1533,Z1533⟩,⟨Z2576,Z6800,Z2576,Z2576⟩,⟨Z3441,(R Z7556 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7622 u64 64),(R u65 Z21 65)⟩,⟨Z941,(R (R Z5119 u32 32) u96 96),Z941,Z941⟩,⟨(R u79 Z1596 79),(R (R Z5769 u42 42) u112 112),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2645,(R Z6868 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z228,Z3738,Z7821,Z228⟩,⟨Z1110,(R Z5297 u112 112),Z1110,Z1110⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R Z7066 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3881,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u121 Z1265 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u110 110),Z6358,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2980 121),Z7203,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4452 u32 32) u96 96),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1410,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1410,Z1410⟩,⟨(R u46 Z2356 46),Z6634,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7429,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3582,Z7667,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R Z5146 u103 103),Z970,Z970⟩,⟨Z1735,(R Z5804 u124 124),Z1735,Z1735⟩,⟨Z2673,Z6906,Z2673,Z2673⟩⟩,⟨⟨(R Z303 u15 15),Z3780,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1130,(R (R Z5350 u32 32) u96 96),Z1130,Z1130⟩,⟨(R Z1976 u110 110),(R Z6142 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2818 53),(R Z7107 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4204 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1309,(R Z5559 u112 112),Z1309,Z1309⟩,⟨Z2216,Z6422,Z2216,Z2216⟩,⟨(R u121 Z3038 121),Z7238,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4472 u103 103),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1455,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1455,Z1455⟩,⟨(R Z2423 u15 15),Z6725,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3353,Z7468,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3637,Z7703,(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1788,(R Z5866 u124 124),Z1788,Z1788⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z6964,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3806,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1166,(R Z5381 u42 42),Z1166,Z1166⟩,⟨Z2040,Z6210,Z2040,Z2040⟩,⟨(R u57 Z2914 57),(R Z7143 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4303 u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1341,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1341,Z1341⟩,⟨Z2240,Z6493,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7281,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4583 u42 42),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1498,(R Z5680 u112 112),Z1498,Z1498⟩,⟨(R u46 Z2469 46),Z6758,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3412,Z7510,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3691,Z7757,(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),(R Z5260 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1834 4),Z6022,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R Z7021 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1198,Z1198⟩,⟨(R u57 Z2095 57),Z6298,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),(R (R Z7171 u64 64) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z641 79),(R (R (R Z4429 u32 32) u42 42) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1378,(R (R (R Z5616 u32 32) u42 42) u96 96),Z1378,Z1378⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6557,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨(R Z3235 u64 64),Z7368,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z899,(R Z4727 u124 124),Z899,Z899⟩,⟨(R u78 Z1543 78),(R Z5731 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2598,Z6806,Z2598,Z2598⟩,⟨Z3469,Z7576,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,(R Z7587 u64 64),(R u1 Z7 1)⟩,⟨Z911,(R Z5078 u42 42),Z911,Z911⟩,⟨Z1553,(R Z5741 u103 103),Z1553,Z1553⟩,⟨Z2605,Z6827,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z186 1),Z3721,(R Z7768 u64 64),(R u1 Z186 1)⟩,⟨Z1078,(R Z5266 u103 103),Z1078,Z1078⟩,⟨(R u53 Z1874 53),Z6042,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),(R Z7036 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3863,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1229 u96 96),(R Z5456 u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2115 121),Z6314,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2944 121),(R Z7187 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R Z4434 u32 32) u96 96),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1389,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1389,Z1389⟩,⟨(R u46 Z2304 46),Z6570,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3245,Z7405,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,Z7640,(R u65 Z27 65)⟩,⟨Z950,(R (R (R Z5124 u32 32) u96 96) u124 124),Z950,Z950⟩,⟨Z1659,(R (R Z5775 u42 42) u120 120),Z1659,Z1659⟩,⟨Z2658,(R Z6882 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R Z254 u14 14),Z3750,Z7835,(R Z254 u14 14)⟩,⟨Z1118,(R Z5329 u103 103),Z1118,Z1118⟩,⟨Z1954,(R Z6100 u64 64),Z1954,Z1954⟩,⟨(R u117 Z2786 117),(R Z7076 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3886,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u121 Z1276 121),(R Z5521 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6374,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u57 Z3001 57),Z7220,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1420 u32 32),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2401,(R Z6669 u64 64),Z2401,Z2401⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7438,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,Z7676,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R Z5183 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1746,Z5830,Z1746,Z1746⟩,⟨Z2681,Z6926,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z321 79),Z3789,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1143,Z5357,Z1143,Z1143⟩,⟨Z1995,(R Z6162 u74 74),Z1995,Z1995⟩,⟨(R u117 Z2843 117),(R Z7113 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4240 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1314,(R (R Z5589 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2222,(R Z6448 u64 64),Z2222,Z2222⟩,⟨Z3072,Z7251,Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4502 u124 124),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1472,(R Z5655 u103 103),Z1472,Z1472⟩,⟨(R u79 Z2443 79),(R Z6736 u74 74),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3373,Z7476,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3645,(R Z7722 u64 64),(R u4 Z156 4)⟩,⟨Z1018,(R (R Z5241 u32 32) u96 96),Z1018,Z1018⟩,⟨(R (R Z1813 u100 100) u103 103),Z5970,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u53 Z2726 53),Z6973,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3828,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1175,(R Z5408 u120 120),Z1175,Z1175⟩,⟨Z2050,Z6238,Z2050,Z2050⟩,⟨(R u57 Z2922 57),(R Z7153 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4359 u124 124),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1358,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1358,Z1358⟩,⟨Z2259,Z6510,Z2259,Z2259⟩,⟨(R Z3180 u64 64),(R Z7292 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z859,(R Z4652 u112 112),Z859,Z859⟩,⟨Z1509,(R Z5699 u124 124),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6782,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,Z7525,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7599,(R u1 Z12 1)⟩,⟨Z916,Z5088,Z916,Z916⟩,⟨Z1571,(R Z5759 u42 42),Z1571,Z1571⟩,⟨Z2610,Z6837,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),Z3727,(R Z7796 u64 64),(R u65 Z208 65)⟩,⟨Z1093,Z5277,Z1093,Z1093⟩,⟨(R u117 Z1905 117),Z6058,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,(R Z7042 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R Z464 u42 42),Z3874,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5509 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z6326,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),Z7193,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R (R Z4441 u32 32) u96 96) u112 112),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1393,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z6602,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3256,Z7412,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7651 u64 64),(R u65 Z31 65)⟩,⟨Z958,(R Z5131 u112 112),Z958,Z958⟩,⟨(R u65 Z1694 65),(R (R Z5780 u42 42) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,(R Z6895 u74 74),Z2663,Z2663⟩⟩,⟨⟨Z264,Z3757,(R Z7842 u64 64),Z264⟩,⟨Z1123,(R (R Z5343 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1966,(R Z6114 u74 74),Z1966,Z1966⟩,⟨(R Z2805 u120 120),(R (R Z7081 u64 64) u74 74),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z543,(R (R Z4139 u32 32) u96 96),Z543,Z543⟩,⟨Z1282,(R (R Z5535 u103 103) u112 112),Z1282,Z1282⟩,⟨Z2194,Z6382,Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z7227,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4463 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5641 u32 32) u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2406,Z6682,Z2406,Z2406⟩,⟨Z3323,Z7448,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R Z7686 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),Z5202,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1762 u100 100),(R Z5841 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2690,Z6935,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z339 4),Z3795,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1158,(R Z5365 u103 103),Z1158,Z1158⟩,⟨Z2003,Z6178,Z2003,Z2003⟩,⟨Z2875,(R Z7122 u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z590 68),Z4268,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1329,(R (R Z5593 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2230,Z6466,Z2230,Z2230⟩,⟨(R Z3077 u64 64),Z7263,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4526 u103 103) u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1478,(R Z5661 u103 103),Z1478,Z1478⟩,⟨(R u46 Z2456 46),(R Z6745 u74 74),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3380,(R Z7482 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,(R Z7731 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R Z5246 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1817 u103 103),Z5986,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2735 53),(R Z6981 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3833,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1179,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1179,Z1179⟩,⟨Z2056,Z6253,Z2056,Z2056⟩,⟨(R u121 Z2930 121),(R Z7158 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4371 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1367,(R (R (R Z5609 u32 32) u42 42) u96 96),Z1367,Z1367⟩,⟨Z2267,Z6537,Z2267,Z2267⟩,⟨(R Z3207 u110 110),Z7332,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z887,(R Z4679 u120 120),Z887,Z887⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5715 u42 42) u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6792 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7544,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3503,(R Z7617 u64 64),(R u1 Z17 1)⟩,⟨Z935,(R (R (R Z5116 u32 32) u96 96) u103 103),Z935,Z935⟩,⟨(R u79 Z1593 79),(R (R Z5765 u42 42) u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2634,Z6854,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3733,(R Z7817 u64 64),(R u65 Z218 65)⟩,⟨Z1102,Z5290,Z1102,Z1102⟩,⟨(R Z1919 u103 103),Z6070,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2757 53),(R Z7051 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3878,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5513 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,(R Z6345 u64 64),Z2131,Z2131⟩,⟨(R u121 Z2977 121),Z7199,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4446 u32 32) u96 96),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1403,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1403,Z1403⟩,⟨Z2347,Z6622,Z2347,Z2347⟩,⟨Z3260,Z7423,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3575,Z7661,(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,(R Z5142 u103 103),Z967,Z967⟩,⟨Z1706,Z5794,Z1706,Z1706⟩,⟨Z2668,Z6903,Z2668,Z2668⟩⟩,⟨⟨Z277,Z3775,Z277,Z277⟩,⟨Z1127,(R (R Z5347 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1973,(R Z6129 u74 74),Z1973,Z1973⟩,⟨(R u53 Z2809 53),(R Z7101 u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4192,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1300,(R (R Z5544 u42 42) u112 112),Z1300,Z1300⟩,⟨Z2210,Z6409,Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z7235,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4467 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1447,(R (R Z5645 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2413,Z6714,Z2413,Z2413⟩,⟨Z3341,(R Z7460 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3632,Z7695,(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1770,(R Z5854 u124 124),Z1770,Z1770⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z6945 u64 64),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3801,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1163,(R Z5371 u103 103),Z1163,Z1163⟩,⟨Z2033,Z6194,Z2033,Z2033⟩,⟨(R Z2883 u64 64),(R Z7135 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z619,(R Z4288 u112 112),Z619,Z619⟩,⟨(R Z1338 u74 74),(R (R Z5597 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2237,Z6482,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7276,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z811,(R Z4548 u103 103),Z811,Z811⟩,⟨Z1495,(R Z5667 u42 42),Z1495,Z1495⟩,⟨Z2463,Z6750,Z2463,Z2463⟩,⟨Z3386,Z7501,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,(R Z7753 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R Z5254 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),Z6002,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z7007,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z3840,Z387,Z387⟩,⟨Z1186,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1186,Z1186⟩,⟨(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),Z6270,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2936 121),(R Z7165 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4424 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1373,(R (R (R (R Z5613 u32 32) u42 42) u96 96) u120 120),Z1373,Z1373⟩,⟨(R (R Z2290 u100 100) u112 112),Z6545,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨(R Z3232 u64 64),Z7351,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z892,Z4704,Z892,Z892⟩,⟨(R u78 Z1534 78),(R Z5726 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2581,Z6803,Z2581,Z2581⟩,⟨Z3443,(R Z7566 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7630,(R u65 Z22 65)⟩,⟨Z942,(R (R (R Z5120 u32 32) u96 96) u112 112),Z942,Z942⟩,⟨Z1597,(R (R (R Z5771 u42 42) u112 112) u124 124),Z1597,Z1597⟩,⟨Z2646,Z6871,Z2646,Z2646⟩⟩,⟨⟨(R Z249 u14 14),Z3741,(R Z7822 u64 64),(R Z249 u14 14)⟩,⟨Z1113,(R Z5299 u120 120),Z1113,Z1113⟩,⟨(R u46 Z1939 46),Z6082,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2762 53),(R (R Z7067 u64 64) u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z519 u15 15),Z3882,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u121 Z1268 121),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6361,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u121 Z2981 121),Z7204,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1415 u32 32),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2362 46),Z6642,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7431,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3583,Z7671,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z5149 u42 42),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1736 u42 42),(R Z5821 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2675,Z6910,Z2675,Z2675⟩⟩,⟨⟨Z304,Z3783,Z304,Z304⟩,⟨Z1132,(R (R Z5351 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1982,(R Z6145 u74 74),Z1982,Z1982⟩,⟨(R u53 Z2819 53),(R Z7108 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4212 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1310,(R (R Z5568 u112 112) u120 120),Z1310,Z1310⟩,⟨Z2217,Z6425,Z2217,Z2217⟩,⟨(R u121 Z3039 121),Z7242,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z755 79),Z4482,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1461,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1461,Z1461⟩,⟨(R Z2425 u15 15),(R Z6730 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3355,Z7469,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3639,(R Z7704 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5237 u32 32) u42 42) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1789,Z5914,Z1789,Z1789⟩,⟨(R u53 Z2721 53),Z6965,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3808,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1167,(R Z5390 u112 112),Z1167,Z1167⟩,⟨Z2042,Z6226,Z2042,Z2042⟩,⟨(R u57 Z2917 57),(R (R Z7144 u64 64) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4306,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1344,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1344,Z1344⟩,⟨Z2241,Z6494,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4622 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1499,Z5685,Z1499,Z1499⟩,⟨Z2472,Z6762,Z2472,Z2472⟩,⟨Z3413,(R Z7511 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3692,(R Z7758 u64 64),(R (R u68 Z174 68) u100 100)⟩,⟨(R u117 Z1067 117),(R (R Z5261 u103 103) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),(R Z6028 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z7025,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3859,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1203 u32 32),(R (R (R Z5440 u32 32) u96 96) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2099 57),Z6302,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),(R (R Z7172 u64 64) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4430 u32 32) u42 42) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1379,(R (R Z5617 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2295,Z6558,Z2295,Z2295⟩,⟨Z3237,(R Z7382 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z901,(R (R Z5060 u32 32) u96 96),Z901,Z901⟩,⟨Z1544,(R (R Z5736 u103 103) u112 112),Z1544,Z1544⟩,⟨Z2599,Z6821,Z2599,Z2599⟩,⟨Z3470,(R Z7577 u64 64),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z7588,(R u1 Z8 1)⟩,⟨Z913,Z5082,Z913,Z913⟩,⟨Z1564,(R Z5745 u103 103),Z1564,Z1564⟩,⟨Z2607,(R Z6828 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z202 65),Z3722,(R Z7781 u64 64),(R u65 Z202 65)⟩,⟨Z1087,(R Z5269 u42 42),Z1087,Z1087⟩,⟨(R u53 Z1879 53),Z6046,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R Z7038 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3866,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5466 u42 42) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2117 121),Z6318,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2945 121),Z7189,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z4435 u32 32) u96 96),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1390,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1390,Z1390⟩,⟨Z2308,Z6577,Z2308,Z2308⟩,⟨Z3246,Z7409,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7641,(R u65 Z28 65)⟩,⟨Z952,(R (R Z5125 u32 32) u96 96),Z952,Z952⟩,⟨(R u1 Z1663 1),(R (R Z5776 u42 42) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z6883 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z256 78),Z3753,(R Z7836 u64 64),(R u78 Z256 78)⟩,⟨Z1119,(R (R Z5340 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1957,(R Z6102 u74 74),Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R Z7077 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z532 79),(R Z3935 u42 42),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u121 Z1277 121),(R Z5525 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6377,Z2189,Z2189⟩,⟨(R u57 Z3002 57),Z7221,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1422,(R (R Z5638 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2402,(R Z6670 u64 64),Z2402,Z2402⟩,⟨Z3317,Z7442,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,(R Z7677 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R Z5184 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1755,(R Z5835 u124 124),Z1755,Z1755⟩,⟨Z2683,(R Z6931 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R Z330 u103 103),Z3792,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1146,Z5358,Z1146,Z1146⟩,⟨Z1998,(R (R Z6168 u64 64) u74 74),Z1998,Z1998⟩,⟨(R u117 Z2845 117),(R Z7115 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4243 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1315,(R (R Z5590 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,⟨(R Z3073 u64 64),Z7255,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4506,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1473,(R (R Z5656 u103 103) u112 112),Z1473,Z1473⟩,⟨(R u79 Z2446 79),(R Z6741 u74 74),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3375,Z7477,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3647,Z7724,(R u4 Z157 4)⟩,⟨Z1023,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1023,Z1023⟩,⟨(R (R Z1814 u100 100) u103 103),Z5974,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u53 Z2729 53),Z6976,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3829,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1176,(R (R Z5418 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2052,Z6242,Z2052,Z2052⟩,⟨(R u57 Z2926 57),(R Z7155 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4362,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1363,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1363,Z1363⟩,⟨Z2261,Z6526,Z2261,Z2261⟩,⟨Z3197,(R Z7306 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z864,(R Z4656 u112 112),Z864,Z864⟩,⟨Z1518,Z5700,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6787,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3422,(R Z7530 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,Z7603,(R u1 Z13 1)⟩,⟨Z917,(R (R Z5089 u32 32) u96 96),Z917,Z917⟩,⟨Z1590,(R (R Z5761 u42 42) u112 112),Z1590,Z1590⟩,⟨Z2611,(R Z6838 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z3729,Z7806,(R u65 Z212 65)⟩,⟨Z1097,Z5283,Z1097,Z1097⟩,⟨(R u117 Z1907 117),Z6061,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R Z7046 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3875,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5510 u32 32) u96 96) u103 103),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z6330,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z7195,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1394,(R (R Z5626 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2344 u110 110),Z6606,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3257,Z7414,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7654,(R u65 Z32 65)⟩,⟨Z961,(R Z5135 u124 124),Z961,Z961⟩,⟨(R u65 Z1698 65),(R (R (R Z5783 u42 42) u120 120) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z6899 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z268 78),Z3760,(R Z7847 u64 64),(R u78 Z268 78)⟩,⟨Z1124,(R (R Z5344 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1969,(R Z6118 u74 74),Z1969,Z1969⟩,⟨Z2806,(R Z7083 u74 74),Z2806,Z2806⟩⟩,⟨⟨Z546,(R (R Z4140 u32 32) u96 96),Z546,Z546⟩,⟨Z1288,(R Z5536 u103 103),Z1288,Z1288⟩,⟨Z2196,Z6394,Z2196,Z2196⟩,⟨(R u57 Z3012 57),Z7230,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4464 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1444 u124 124),(R (R Z5642 u32 32) u96 96),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2407,Z6702,Z2407,Z2407⟩,⟨Z3327,Z7450,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3603,(R Z7687 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R Z5205 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1763,(R (R Z5843 u112 112) u120 120),Z1763,Z1763⟩,⟨Z2691,Z6940,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z340 4),Z3797,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1160,(R Z5367 u103 103),Z1160,Z1160⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨Z2878,(R Z7126 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z592 68),(R Z4272 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1335 u74 74),(R (R (R Z5594 u32 32) u96 96) u120 120),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2233,Z6469,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7264 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4536 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1479,(R Z5664 u42 42),Z1479,Z1479⟩,⟨(R u46 Z2458 46),(R Z6746 u74 74),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3382,Z7486,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3680,(R Z7732 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R Z5247 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1822 4),Z5989,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6990,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3835,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1180,(R (R (R Z5433 u32 32) u42 42) u96 96),Z1180,Z1180⟩,⟨(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),Z6254,(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2932 121),(R Z7160 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4372 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1368,(R (R (R (R Z5610 u32 32) u42 42) u96 96) u112 112),Z1368,Z1368⟩,⟨(R Z2268 u42 42),Z6538,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3208 u110 110),Z7337,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z888,(R Z4695 u120 120),Z888,Z888⟩,⟨Z1531,(R Z5717 u103 103),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6794,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,Z7554,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7620,(R u1 Z18 1)⟩,⟨Z938,(R (R (R Z5117 u32 32) u42 42) u96 96),Z938,Z938⟩,⟨Z1594,(R Z5766 u42 42),Z1594,Z1594⟩,⟨Z2635,(R Z6855 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3735,Z7818,(R u65 Z219 65)⟩,⟨Z1103,(R (R Z5294 u112 112) u120 120),Z1103,Z1103⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3879,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u57 Z1248 57),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,(R Z6348 u64 64),Z2164,Z2164⟩,⟨(R u121 Z2978 121),Z7200,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4448 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1404,(R (R Z5630 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u46 Z2350 46),(R Z6626 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3261,Z7426,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3579,Z7665,(R u4 (R u1 Z37 1) 4)⟩,⟨Z968,(R Z5143 u103 103),Z968,Z968⟩,⟨Z1712,Z5795,Z1712,Z1712⟩,⟨Z2671,Z6904,Z2671,Z2671⟩⟩,⟨⟨Z281,Z3776,Z281,Z281⟩,⟨Z1128,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1128,Z1128⟩,⟨(R Z1974 u110 110),(R Z6130 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2810 53),(R Z7105 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4196,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1302,Z5551,Z1302,Z1302⟩,⟨Z2212,Z6410,Z2212,Z2212⟩,⟨(R u121 Z3036 121),Z7236,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4468 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1449,(R (R Z5646 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2415,Z6716,Z2415,Z2415⟩,⟨Z3351,Z7462,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3633,(R Z7696 u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1006 68),(R Z5228 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1782,Z5855,Z1782,Z1782⟩,⟨(R (R Z2716 u100 100) u124 124),Z6957,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3803,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1164,(R Z5376 u42 42),Z1164,Z1164⟩,⟨Z2036,Z6202,Z2036,Z2036⟩,⟨(R Z2884 u64 64),(R (R Z7136 u64 64) u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4291,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1339 u74 74),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u103 103),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2238,Z6486,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7277 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4567 u42 42),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1496,(R (R Z5669 u42 42) u124 124),Z1496,Z1496⟩,⟨(R u46 Z2465 46),Z6752,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3388,Z7502,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3686,Z7754,(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),Z5256,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),Z6006,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R Z7008 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3841,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1192,(R (R Z5437 u32 32) u96 96),Z1192,Z1192⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6286,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2937 121),(R (R Z7166 u64 64) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1375,(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),Z1375,Z1375⟩,⟨(R (R Z2292 u100 100) u124 124),Z6546,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R Z3233 u64 64),(R Z7352 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z895,(R Z4714 u120 120),Z895,Z895⟩,⟨Z1535,(R (R Z5729 u103 103) u124 124),Z1535,Z1535⟩,⟨Z2582,Z6804,Z2582,Z2582⟩,⟨Z3445,Z7567,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R Z7632 u64 64),(R u65 Z23 65)⟩,⟨Z943,(R (R Z5121 u32 32) u96 96),Z943,Z943⟩,⟨(R u79 Z1598 79),(R (R Z5772 u42 42) u112 112),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2647,Z6872,Z2647,Z2647⟩⟩,⟨⟨(R Z250 u14 14),Z3745,(R Z7831 u64 64),(R Z250 u14 14)⟩,⟨Z1114,(R Z5303 u120 120),Z1114,Z1114⟩,⟨(R u46 Z1942 46),Z6090,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2763 53),(R Z7068 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3883,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u121 Z1270 121),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6362,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u121 Z2982 121),Z7209,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1417 u32 32),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z6646,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7432,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R Z7672 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5150 u42 42) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1738 u42 42),(R Z5822 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2677,Z6911,Z2677,Z2677⟩⟩,⟨⟨(R Z306 u15 15),Z3784,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1134,(R Z5352 u103 103),Z1134,Z1134⟩,⟨Z1984,(R Z6146 u74 74),Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R Z7110 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4220,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1311,(R Z5571 u112 112),Z1311,Z1311⟩,⟨Z2219,Z6426,Z2219,Z2219⟩,⟨(R u121 Z3040 121),Z7246,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z756 79),Z4484,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1469,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1469,Z1469⟩,⟨(R Z2426 u15 15),(R Z6731 u74 74),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3357,Z7472,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,Z7715,(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1790,(R Z5958 u74 74),Z1790,Z1790⟩,⟨(R u53 Z2722 53),Z6969,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3823,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1169,(R Z5401 u112 112),Z1169,Z1169⟩,⟨Z2044,(R Z6229 u64 64),Z2044,Z2044⟩,⟨(R u57 Z2918 57),(R Z7146 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4308,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1346,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1346,Z1346⟩,⟨Z2242,Z6502,Z2242,Z2242⟩,⟨Z3158,(R Z7286 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z849 65),Z4632,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1500,(R Z5691 u112 112),Z1500,Z1500⟩,⟨(R Z2479 u64 64),(R Z6763 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3415,Z7512,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z175,Z3696,Z7760,Z175⟩,⟨(R u117 Z1069 117),(R Z5262 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),(R Z6030 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z7026 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3860,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u32 32),(R (R Z5441 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2100 57),Z6306,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z7176,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4431 u32 32) u42 42) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1381,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1381,Z1381⟩,⟨(R u46 Z2296 46),Z6561,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3242,(R Z7387 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z903,(R (R Z5075 u32 32) u96 96),Z903,Z903⟩,⟨(R u78 Z1545 78),(R (R Z5737 u103 103) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2600,Z6822,Z2600,Z2600⟩,⟨Z3471,Z7578,Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35624 ok35624)
