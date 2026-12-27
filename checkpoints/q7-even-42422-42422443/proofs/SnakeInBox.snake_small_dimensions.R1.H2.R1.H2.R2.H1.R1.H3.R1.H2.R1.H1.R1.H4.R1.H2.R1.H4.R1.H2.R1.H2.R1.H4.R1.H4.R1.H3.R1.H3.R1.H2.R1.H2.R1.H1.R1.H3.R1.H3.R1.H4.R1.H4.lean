import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31488 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8043699245025388494892) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 846753702403866636) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1153024868766679062) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812062219) (lf 94566053412871) (lf 1812062219) (lf 1812062219)) (node (lf 417811) (lf 1080962874132316212) (lf 417811) (lf 417811)) (node (lf 16174948553) (lf 124807186710560) (lf 16174948553) (lf 16174948553)) (node (lf 8121131061) (lf 1153024869840420902) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 1080976069681348684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 1135007169977974838) (lf 3825639449) (lf 3825639449)) (node (lf 17114587343) (lf 1044959920737026108) (lf 17114587343) (lf 17114587343)) (node (lf 3293443) (lf 1153049061244076102) (lf 3293443) (lf 3293443))) (node (node (lf 87650737709102135901454371) (lf 1144034161180262490) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13624713411) (lf 1144027563506466894) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 828740400520101902) (lf 62129454227529) (lf 62129454227529)) (lf 3359031))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 8412697176895033917484) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 1022420479036063758) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992464) (lf 828759092217905184) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758505101) (lf 98965106901044) (lf 13758505101) (lf 13758505101)) (node (lf 101716973740197) (lf 1035926878395613236) (lf 101716973740197) (lf 101716973740197)) (node (lf 729157) (lf 1022421580024102948) (lf 729157) (lf 729157)) (node (lf 8523800663) (lf 1153030368069730352) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 1026933973664432206) (lf 3825475609) (lf 3825475609)) (node (lf 3422904347) (lf 1135019264605601868) (lf 3422904347) (lf 3422904347)) (node (lf 827491) (lf 1044959921273897028) (lf 827491) (lf 827491)) (lf 3211535)) (node (node (lf 99517413531813) (lf 1080990363332509798) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1135039055815114838) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1153029266276384782) (lf 909421) (lf 909421)) (lf 3178821))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 16040583345) (lf 9298239971626505338924) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929432590) (lf 1022425976996937748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818464107209818288) (lf 999902477677985824) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214731789) (lf 1135006071204577332) (lf 2214731789) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 9371864823832450269238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1022418282294476848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 8191246182614638837816) (lf 2089211) (lf 2089211))) (node (node (lf 1794203) (lf 125351037157383) (lf 1794203) (lf 1794203)) (node (lf 68723570810925) (lf 9371981929517390020684) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705812644005) (lf 639588115048153100) (lf 134705812644005) (lf 134705812644005)) (lf 3244315)) (node (node (lf 15503646887) (lf 1144046255204073477) (lf 15503646887) (lf 15503646887)) (node (lf 5436416071) (lf 9372026973210245202010) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 6789140490831622602772) (lf 1958115) (lf 1958115)) (lf 3490127))) (node (node (node (lf 1384583) (lf 819749699107340332) (lf 1384583) (lf 1384583)) (node (lf 7583703081) (lf 8412634130898297126964) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 1022435872735952918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007219) (lf 140753058463776) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1144014369366392837) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 8412697182392592056374) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020317460381850) (lf 1022435875017654328) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1720444884026638398) (lf 1153035866567475262) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14966546583) (lf 1035947767908483077) (lf 14966546583) (lf 14966546583)) (node (lf 4228358193) (lf 981897976518230094) (lf 4228358193) (lf 4228358193)) (node (lf 135805324288167) (lf 8560136003903971360780) (lf 135805324288167) (lf 135805324288167)) (lf 3227943)) (node (node (lf 15637749927) (lf 8043591158634331406380) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 1144040757646000230) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 1153035863748902932) (lf 8389501005) (lf 8389501005)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3441003) (lf 548875) (lf 548875)) (node (lf 33538124849165) (lf 9298077842039919706156) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436448843) (lf 1022431474018287628) (lf 5436448843) (lf 5436448843)) (node (lf 16175194343) (lf 7969930271034297679894) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 1135001672419213319) (lf 11476770955) (lf 11476770955)) (node (lf 12282388643) (lf 8412697181293080428596) (lf 12282388643) (lf 12282388643)) (node (lf 712787) (lf 124807857881120) (lf 712787) (lf 712787)) (node (lf 958565) (lf 7674674293757002055728) (lf 958565) (lf 958565))) (node (node (lf 84023517546404981246148614) (lf 112159246712908) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974313) (lf 8043708269816829296716) (lf 101717107974313) (lf 101717107974313)) (node (lf 14967070927) (lf 1022424880303865918) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 11476983971) (lf 1080989263820882020) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 119854821228630) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 1153011674090078222) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 9298140892434703007788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936861435992506508) (lf 1022435872199081998) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419363561) (lf 999895880608120864) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1171471) (lf 981883683873701940) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 9298239976024551850036) (lf 103916265447589) (lf 103916265447589)) (node (lf 958533) (lf 1022439172210409508) (lf 958533) (lf 958533)) (node (lf 7986667575) (lf 1153049059767681072) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 1080977169192976462) (lf 12416393367) (lf 12416393367)) (node (lf 1414163271698956314) (lf 8855419052257054507084) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195)) (lf 3178773)) (node (node (lf 8412490009117514285188) (lf 126452763656294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 1144052852273938518) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 1153043559927758862) (lf 909411) (lf 909411)) (lf 3342661))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 16040583311) (lf 9372080991117006307372) (lf 16040583311) (lf 16040583311)) (node (lf 122609573945543) (lf 1044959918052671508) (lf 122609573945543) (lf 122609573945543)) (node (lf 958515) (lf 972881979022753824) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 927841587856785462) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 8486430115492035936310) (lf 34638441930775) (lf 34638441930775)) (node (lf 8120901705) (lf 1022425978875985968) (lf 8120901705) (lf 8120901705)) (node (lf 141304224719037) (lf 1153049060304551992) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111115) (lf 131950321729622) (lf 14698111115) (lf 14698111115)) (node (lf 16980091053) (lf 1135019264605880396) (lf 16980091053) (lf 16980091053)) (node (lf 9003074085041039229092) (lf 8191020978444014092300) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244321)) (node (node (lf 3288670247) (lf 138547391594616) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1035953266674679908) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 7231952420594004721684) (lf 1859755) (lf 1859755)) (lf 3260753))) (node (node (node (lf 1384581) (lf 94566926172204) (lf 1384581) (lf 1384581)) (node (lf 11879686289) (lf 9298077846437966217268) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434569) (lf 1022407285701640218) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 6936804524210208047140) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 927853682350473292) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9298140897932261146678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389353549) (lf 140752723574840) (lf 8389353549) (lf 8389353549)) (node (lf 9445881521099733975230) (lf 7674737355146901635140) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12819030159) (lf 1080983766262743130) (lf 12819030159) (lf 12819030159)) (node (lf 4228259873) (lf 8855464089352839921742) (lf 4228259873) (lf 4228259873)) (node (lf 9076870068535266394278) (lf 1153029266142167052) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391789)) (node (node (lf 12416589993) (lf 810742498980167724) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 891795194289324054) (lf 16980517101) (lf 16980517101)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 9298086849239174463532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 1022398488803180558) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 1153022670011826202) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1144008871808172039) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 9298140896832749518900) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 124809468690464) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 7010609521500759752752) (lf 16980549813) (lf 16980549813))) (node (node (lf 819738705199775878) (lf 1135019265344110668) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717040857240) (lf 927853681478058060) (lf 101717040857240) (lf 101717040857240)) (node (lf 17248805081) (lf 1044959920871243838) (lf 17248805081) (lf 17248805081)) (lf 3227913)) (node (node (lf 55528894308389) (lf 125353386246244) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 125352379449430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 1153018271159943182) (lf 132506789388489) (lf 132506789388489)) (lf 3522875))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (node (lf 8707709976289488437388) (lf 1026915281094344748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027648652) (lf 140754333843470) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057660081) (lf 882806686598234144) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187983) (lf 1080962875541815348) (lf 1187983) (lf 1187983)) (node (lf 134702591025317) (lf 9372080995515052818484) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721031) (lf 846767996055027750) (lf 52232775721031) (lf 52232775721031)) (node (lf 139654554501302) (lf 8560136028093227171896) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 14564139161) (lf 1135020364721520718) (lf 14564139161) (lf 14564139161)) (node (lf 499757) (lf 8486529206778466173004) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 1044959922079203408) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 1368103) (lf 1135033558995271782) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 9298185953719744233562) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 693635708623208468) (lf 811051) (lf 811051)) (lf 3260743))) (node (node (node (lf 204817) (lf 3506559) (lf 204817) (lf 204817)) (node (lf 1071961176731369614) (lf 8043600170231632674868) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967695) (lf 124804636344342) (lf 131405666967695) (lf 131405666967695)) (node (lf 811091) (lf 972885277557686304) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 1080963975053443126) (lf 14026940559) (lf 14026940559)) (node (lf 65425170161703) (lf 9371873831031705026614) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 140752723509296) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 1153030368875036732) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684796045) (lf 9060679766) (lf 12684796045) (lf 12684796045)) (node (lf 1040447) (lf 1026933971449725006) (lf 1040447) (lf 1040447)) (node (lf 1892455) (lf 936825693675978764) (lf 1892455) (lf 1892455)) (lf 3424547)) (node (node (lf 3825541157) (lf 1144052852273938437) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 9298240002412830916708) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 1153024868632461332) (lf 1941613) (lf 1941613)) (lf 3408215))) (node (node (node (lf 1646737) (lf 1035922479140667397) (lf 1646737) (lf 1646737)) (node (lf 132503030833297) (lf 8412643138097551884340) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448525) (lf 1022424877887946778) (lf 14027448525) (lf 14027448525)) (node (lf 1859795) (lf 7010609514903689986084) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 981896877879017548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1026920778652483638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938767) (lf 1022424880169648188) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249067261) (lf 8191291225207982391364) (lf 17249067261) (lf 17249067261))) (node (node (lf 104463940632718) (lf 119855828107354) (lf 104463940632718) (lf 104463940632718)) (node (lf 3825606689) (lf 8855473096552094679118) (lf 3825606689) (lf 3825606689)) (node (lf 1908841) (lf 666610812324053006) (lf 1908841) (lf 1908841)) (lf 3244337)) (node (node (lf 368683) (lf 8043600165833586163756) (lf 368683) (lf 368683)) (node (lf 6107553867) (lf 1022398488668962828) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 6936723451720333836310) (lf 15906676941) (lf 15906676941)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 1080958476085805100) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 1022408384407977998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2089199) (lf 1153049058291286042) (lf 2089199) (lf 2089199))) (node (node (lf 9887797121270329483268) (lf 918833288956182580) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93089501971846011145191444) (lf 1026919679140855860) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973368853) (lf 1022408385884373028) (lf 5973368853) (lf 5973368853)) (node (lf 8121147495) (lf 1153024870511509552) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 113258623844430) (lf 3825410071) (lf 3825410071)) (node (lf 4228358171) (lf 1026932871938097228) (lf 4228358171) (lf 4228358171)) (node (lf 17181688024) (lf 1022425980218163268) (lf 17181688024) (lf 17181688024)) (lf 3195149)) (node (node (lf 88255274414891845003001860) (lf 1144039658604183652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 126451891093590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 1153025967741452302) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440961))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 12819243175) (lf 1035922480349102124) (lf 12819243175) (lf 12819243175)) (node (lf 52232238784527) (lf 1022418280415428628) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419117745) (lf 999900278654697504) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1140973581) (lf 98965107179572) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 8412634131997808754742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 1022425978204897318) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164280) (lf 7969876246530466807864) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107127819) (lf 1144027564110495822) (lf 6107127819) (lf 6107127819)) (node (lf 8389107757) (lf 9371972922318135263308) (lf 8389107757) (lf 8389107757)) (node (lf 107598678076773038304280612) (lf 140752723837016) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277079)) (node (node (lf 10847144912192706764806) (lf 131950321795184) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1035941177416278150) (lf 9298194960918998990938) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941731) (lf 891794094777696276) (lf 1941731) (lf 1941731)) (lf 3457357))) (node (node (node (lf 598057) (lf 131950455947269) (lf 598057) (lf 598057)) (node (lf 3288703017) (lf 9297978767246163886132) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 846759199962005526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 140751447654432) (lf 2023669) (lf 2023669))) (node (node (lf 936845489248256140) (lf 1135007169977434117) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107957911) (lf 1080963973643943990) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 855785090914435128) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 69826975096895) (lf 1153043563014766652) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12617728140) (lf 138547525812310) (lf 12617728140) (lf 12617728140)) (node (lf 17114325175) (lf 1144027563506188366) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798886) (lf 7674638245168773726220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260709)) (node (node (lf 7046897705) (lf 6715425585324827770924) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 9372081021903331885156) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 8191237155624174780436) (lf 7584194605) (lf 7584194605)) (lf 3277145))) (node (node (node (lf 7379454317793767374980) (lf 1080958477495304236) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 434227) (lf 9298086853637220974644) (lf 434227) (lf 434227)) (node (lf 132505178595473) (lf 124806381305888) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 1153018272770555942) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 1026932874287022156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772813353) (lf 9298194941127789690934) (lf 31339772813353) (lf 31339772813353)) (node (lf 1576329145188302926) (lf 972880880249536572) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3162371) (lf 8560262135479863541828) (lf 3162371) (lf 3162371))) (node (node (lf 122058542596238) (lf 1135026961925505114) (lf 122058542596238) (lf 122058542596238)) (node (lf 1441185969377509408) (lf 1080977168320561230) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454243913) (lf 7969669057857863204878) (lf 62129454243913) (lf 62129454243913)) (lf 3391797)) (node (node (lf 11611234467) (lf 9297978762848117375020) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 1022407284762116108) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 7674674279463350894614) (lf 15906480301) (lf 15906480301)) (lf 3408231))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 33538393350181) (lf 8412634126500250615852) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 1022421578413490188) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 1153025968278323222) (lf 8523735143) (lf 8523735143))) (node (node (lf 5033385995) (lf 94567060668460) (lf 5033385995) (lf 5033385995)) (node (lf 12282405043) (lf 98964100268084) (lf 12282405043) (lf 12282405043)) (node (lf 16174948497) (lf 124807320944672) (lf 16174948497) (lf 16174948497)) (node (lf 8389566565) (lf 1153035864956862502) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 1080976068271767559) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 1144014369366933558) (lf 8120639541) (lf 8120639541)) (node (lf 1827023) (lf 140750105632828) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 1153049061915164752) (lf 3326211) (lf 3326211))) (node (node (lf 11208532131) (lf 1035953265466703877) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 9372081009808703979598) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 855761998686978062) (lf 62129454227497) (lf 62129454227497)) (lf 3408183))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 8486484153190006341676) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1022424877082640398) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 846773490995822624) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112711552868493) (lf 981883680853491717) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 9298194940028278063156) (lf 101716973740181) (lf 101716973740181)) (node (lf 958553) (lf 1022424878559035428) (lf 958553) (lf 958553)) (node (lf 8523800631) (lf 1153035865627951152) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972959257) (lf 1026933973798649934) (lf 5972959257) (lf 5972959257)) (node (lf 1414164371881738282) (lf 1144026463994560588) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 843875) (lf 140752723673156) (lf 843875) (lf 843875)) (lf 3244303)) (node (node (lf 125905692598437) (lf 1080990361923141639) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 1144046255204073558) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 1153030365788028942) (lf 893027) (lf 893027)) (lf 3195205))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 16040468623) (lf 9372026947921477763116) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644899552838074382) (lf 1022431474555158548) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464106941382832) (lf 140750105313312) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3288473613) (lf 1144013270325116980) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 927841584568451126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 846773493613166640) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 1153035866164822072) (lf 2056411) (lf 2056411))) (node (node (lf 14698111123) (lf 125353386082390) (lf 14698111123) (lf 14698111123)) (node (lf 12685058221) (lf 1080976068808933452) (lf 12685058221) (lf 12685058221)) (node (lf 128108474179749) (lf 7674485122781442850828) (lf 128108474179749) (lf 128108474179749)) (lf 3277083)) (node (node (lf 8486322021408760414342) (lf 1144046255673950320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 1135026961187274842) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 7231862348601457147924) (lf 1958091) (lf 1958091)) (lf 3178833))) (node (node (node (lf 1646727) (lf 819749699241558060) (lf 1646727) (lf 1646727)) (node (lf 7583703057) (lf 8486421107193269551156) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 1044959918186889238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 6789194542823244169252) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 1144014369836744758) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8486484158687564480566) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1044936275599843384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884494345342271550) (lf 8191327250706466537534) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12819062927) (lf 1035947769988956250) (lf 12819062927) (lf 12819062927)) (node (lf 4228358177) (lf 9298140911126400680014) (lf 4228358177) (lf 4228358177)) (node (lf 128108608413863) (lf 1153024868095590412) (lf 128108608413863) (lf 128108608413863)) (lf 3309863)) (node (node (lf 11879653541) (lf 8412526040109193527340) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 9372081023002843512934) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 1153040261795479572) (lf 8389500973) (lf 8389500973)) (lf 3244381)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 90671650296583557193433100) (lf 9371864818334892130348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 1022435872064864268) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114734831) (lf 1153035863883120662) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 1135001673158066220) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 8486484157588052852788) (lf 12282388627) (lf 12282388627)) (node (lf 745555) (lf 124808529051680) (lf 745555) (lf 745555)) (node (lf 7852564533) (lf 8191183127821809025072) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777044238889312262) (lf 1135019264605519877) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107974297) (lf 8412643151291691417676) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587355) (lf 1022425979815510078) (lf 17114587355) (lf 17114587355)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 1080989263955099748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778560579) (lf 1135026961187029078) (lf 6778560579) (lf 6778560579)) (node (lf 132506789404901) (lf 7674593210272011567118) (lf 132506789404901) (lf 132506789404901)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 9371927868729675431980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1022439170734014478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192074449) (lf 140749299908640) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1215980696489771014) (lf 1026919680013271092) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 103916265447573) (lf 9372026952319524274228) (lf 103916265447573) (lf 103916265447573)) (node (lf 565269) (lf 1044959919126413348) (lf 565269) (lf 565269)) (node (lf 17114783975) (lf 7010609525898806263864) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 1080977169327194190) (lf 14563877015) (lf 14563877015)) (node (lf 1414164371210584090) (lf 981896877006602316) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1892579) (lf 140752723689542) (lf 1892579) (lf 1892579)) (lf 3195157)) (node (node (lf 8412526037914533249156) (lf 126452897874022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 8486529214475047567450) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 1153049057485979662) (lf 909387) (lf 909387)) (lf 3162439))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 855780697633505422) (lf 7527091336166825705524) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967751) (lf 140752723279892) (lf 131405666967751) (lf 131405666967751)) (node (lf 974947) (lf 999903577189629984) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 981884783251111990) (lf 5436219409) (lf 5436219409)) (node (lf 65425170178103) (lf 8855364996966898057270) (lf 65425170178103) (lf 65425170178103)) (node (lf 8120901657) (lf 1022431476434206768) (lf 8120901657) (lf 8120901657)) (node (lf 141304224653501) (lf 7969849227131725791292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10403094669) (lf 131950455947350) (lf 10403094669) (lf 10403094669)) (node (lf 138551150149804) (lf 1144026463994839116) (lf 138551150149804) (lf 138551150149804)) (node (lf 8707908163813707907236) (lf 6124994649384040972300) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277089)) (node (node (lf 3825541159) (lf 138547525812344) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 9298194966416557129828) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 7969822183543728963604) (lf 2056395) (lf 2056395)) (lf 3342673))) (node (node (node (lf 1646725) (lf 94567060389932) (lf 1646725) (lf 1646725)) (node (lf 16174686381) (lf 9371864822732938641460) (lf 16174686381) (lf 16174686381)) (node (lf 12396576851988690042896) (lf 1022418280818081818) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 7231952429390097743908) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 927853682484691020) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 9371927874227233570870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1024077) (lf 855787289937690684) (lf 1024077) (lf 1024077)) (node (lf 9445881521099197104318) (lf 8191246189211708604484) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966513807) (lf 1080983764853276679) (lf 14966513807) (lf 14966513807)) (node (lf 4094107697) (lf 1026933972792016974) (lf 4094107697) (lf 4094107697)) (node (lf 8781695141208057757862) (lf 1153030365653811212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440941)) (node (node (lf 15637815465) (lf 9297969755648862617644) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 1144052852273938552) (lf 5302231115) (lf 5302231115)) (node (lf 16175177933) (lf 936831191234117654) (lf 16175177933) (lf 16175177933)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307602444) (lf 9371873825534146887724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7315529805) (lf 1022399588314824718) (lf 7315529805) (lf 7315529805)) (node (lf 16040911055) (lf 1153024869035114522) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652990688889487364) (lf 1144008872412823596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286613) (lf 9371927873127721943092) (lf 33538930286613) (lf 33538930286613)) (node (lf 119860928987282) (lf 127558583386144) (lf 119860928987282) (lf 119860928987282)) (node (lf 16443547829) (lf 7969840213335401267248) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 1144026463994478597) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 9298086866831360507980) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17248805073) (lf 140750239850558) (lf 17248805073) (lf 17248805073)) (lf 3260681)) (node (node (lf 55528894341157) (lf 1135032459349426276) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 1135032458745249878) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388457) (lf 7674674275065304383502) (lf 132506789388457) (lf 132506789388457)) (lf 3350935))) (node (node (node (lf 565253) (lf 3506553) (lf 565253) (lf 565253)) (node (lf 11879669927) (lf 9298185928430976794668) (lf 11879669927) (lf 11879669927)) (node (lf 1695823) (lf 1022401787740766228) (lf 1695823) (lf 1695823)) (node (lf 141303419314385) (lf 891813885987192864) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171595) (lf 1080962875676033076) (lf 1171595) (lf 1171595)) (node (lf 134702591025301) (lf 7600977392753112088630) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775720983) (lf 1022420480646676518) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440295481) (lf 1153024871048380472) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 972878684850667668) (lf 1135020364117164039) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1024061) (lf 8855464088253328293964) (lf 1024061) (lf 1024061)) (node (lf 64328477483045) (lf 140752723771472) (lf 64328477483045) (lf 64328477483045)) (lf 3162391)) (node (node (lf 10846928731713944436742) (lf 1144040757645852677) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 927851487757353094) (lf 9371972930014716657754) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 614443) (lf 828743699054985236) (lf 614443) (lf 614443)) (lf 3293511))) (node (node (node (lf 335889) (lf 3539327) (lf 335889) (lf 335889)) (node (lf 1071961176731336846) (lf 8412535051706494795828) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122609439695047) (lf 1022407285433204758) (lf 122609439695047) (lf 122609439695047)) (node (lf 811059) (lf 140750642249760) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 1080963975187660854) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 981884780365398070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087579) (lf 140754334122032) (lf 6376087579) (lf 6376087579)) (node (lf 1153060609606910140) (lf 8560226102284798001212) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103364428988556) (lf 138546787303429) (lf 103364428988556) (lf 103364428988556)) (node (lf 8523341879) (lf 1080977167783477326) (lf 8523341879) (lf 8523341879)) (node (lf 65427989127207) (lf 140746883858444) (lf 65427989127207) (lf 65427989127207)) (lf 3178789)) (node (node (lf 7046766629) (lf 1144052852743716988) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 9372026978707803340900) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 8191210134026410508308) (lf 7584194661) (lf 7584194661)) (lf 3424599))) (node (node (node (lf 1384601) (lf 1035922481221517356) (lf 1384601) (lf 1384601)) (node (lf 1080961228892078224) (lf 8486430114392524308532) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 1022435873004388378) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 1153024869706203172) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 981896878013235276) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9298185933928534933558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 891816086956720188) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067249) (lf 8560226106682844512324) (lf 17249067249) (lf 17249067249))) (node (node (lf 122056126677134) (lf 1135026961187028997) (lf 122056126677134) (lf 122056126677134)) (node (lf 1441185969646010416) (lf 1035941172046774350) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454243941) (lf 1153002877996924942) (lf 62129454243941) (lf 62129454243941)) (lf 3260721)) (node (node (lf 352291) (lf 8412535047308448284716) (lf 352291) (lf 352291)) (node (lf 6107521035) (lf 1022399588180606988) (lf 6107521035) (lf 6107521035)) (node (lf 15906676909) (lf 1153018271696814102) (lf 15906676909) (lf 15906676909)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 94566053756972) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1022413881966198798) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958095) (lf 891802890870751264) (lf 1958095) (lf 1958095))) (node (node (lf 11610988683) (lf 927840488210939956) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337380) (lf 9298185932829023305780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 680005) (lf 1022418281489170468) (lf 680005) (lf 680005)) (node (lf 8121147479) (lf 1153025970023153712) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 113258758062158) (lf 5972893719) (lf 5972893719)) (node (lf 4093992987) (lf 1035940071327055948) (lf 4093992987) (lf 4093992987)) (node (lf 17181688016) (lf 1022431477776384068) (lf 17181688016) (lf 17181688016)) (lf 3244301)) (node (node (lf 99517413499043) (lf 1144039658134208519) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026930679425286276) (lf 1135033558256894038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 7305793436785970806798) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473729))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 11879637135) (lf 9298194935630231552044) (lf 11879637135) (lf 11879637135)) (node (lf 52232104501263) (lf 846758100450377748) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818464107210014928) (lf 140749836845088) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214731791) (lf 1135006070465789957) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 8855355989767643299894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 1022435873809694758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466033208) (lf 8560172056890246201400) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1270064574753816586) (lf 119855693643862) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4094074925) (lf 8855473095452583051340) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076771388835266596) (lf 1044959923018727518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293463)) (node (node (lf 12282306727) (lf 131950456012912) (lf 12282306727) (lf 12282306727)) (node (lf 1035941177349128326) (lf 9371981937213971415130) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056429) (lf 936830091722489876) (lf 2056429) (lf 2056429)) (lf 3359055))) (node (node (node (lf 79791760605869320014184452) (lf 138547525812229) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288702993) (lf 9371765743541136310324) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 1022420479572934678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056437) (lf 1044953867785797664) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 1135007170581987382) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 100063611895862) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868874) (lf 1022421581366280248) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1720444884563640414) (lf 1153049060572987452) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12617678988) (lf 139646903238742) (lf 12617678988) (lf 12617678988)) (node (lf 17114325175) (lf 8412697195586731589710) (lf 17114325175) (lf 17114325175)) (node (lf 108203214755541699262988326) (lf 1153018271025725452) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309861)) (node (node (lf 11342766245) (lf 7527082324569524437036) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 9298240003512342544486) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 1153029266679037972) (lf 8389501029) (lf 8389501029)) (lf 3391835))) (node (node (node (lf 1138699) (lf 1080958476085460999) (lf 1138699) (lf 1138699)) (node (lf 450611) (lf 9371873829932193398836) (lf 450611) (lf 450611)) (node (lf 14027432137) (lf 101161713991712) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 6936804525309719674918) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268876947) (lf 1035940071326973957) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136309) (lf 9371981917422762115126) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967070927) (lf 1022435875286089788) (lf 14967070927) (lf 14967070927)) (node (lf 3195139) (lf 1153040265016705092) (lf 3195139) (lf 3195139))) (node (node (lf 999903581216882830) (lf 1144034160575987717) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1441184869865881632) (lf 9298239990318203011150) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66527500755017) (lf 1153003977508569102) (lf 66527500755017) (lf 66527500755017)) (lf 3424565)) (node (node (lf 11611234443) (lf 9371765739143089799212) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1022408384273760268) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 7969822184643240591382) (lf 1957999) (lf 1957999)) (lf 3424615))))) (node (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 8855355984270085161004) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 1022424876948422668) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 1153029266813255702) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 1135001672419213317) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 1135006070466068532) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 138001460477984) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1024117) (lf 6936804530807277813808) (lf 1024117) (lf 1024117))) (node (node (lf 10256632912558071889926) (lf 112159112495180) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8120639529) (lf 9372080996614564446262) (lf 8120639529) (lf 8120639529)) (node (lf 2089183) (lf 140752723607612) (lf 2089183) (lf 2089183)) (lf 3416479)) (node (node (lf 11476967587) (lf 1035953267547095140) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1035947767908483158) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 936826793187606542) (lf 66527500738633) (lf 66527500738633)) (lf 3424567))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 8855419034664868462636) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1022425976594284558) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 855780690384781344) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758734477) (lf 981883683739484212) (lf 13758734477) (lf 13758734477)) (node (lf 103915996995749) (lf 9371981916323250487348) (lf 103915996995749) (lf 103915996995749)) (node (lf 729109) (lf 1022425978070679588) (lf 729109) (lf 729109)) (node (lf 7986798679) (lf 1153040263674527792) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 1035941172919189582) (lf 5973155865) (lf 5973155865)) (node (lf 1414164371881738266) (lf 8412697194487219961932) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 811075) (lf 1022435875957178438) (lf 811075) (lf 811075)) (lf 3260687)) (node (node (lf 125906229502117) (lf 1080990363466727526) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 138546787582038) (lf 56630151028807) (lf 56630151028807)) (node (lf 893003) (lf 1153035863346249742) (lf 893003) (lf 893003)) (lf 3227973))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 12819193999) (lf 1135001672419835948) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300615) (lf 1022435872601735188) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818463007429755056) (lf 891817184522125344) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5435957261) (lf 1144013270459334708) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 8043708257722201391158) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1022420481317765168) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 8191327247407931654200) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 126452763508822) (lf 14698111115) (lf 14698111115)) (node (lf 139100905971885) (lf 9298239989218691383372) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705543946405) (lf 1152999579327774732) (lf 134705543946405) (lf 134705543946405)) (lf 3178785)) (node (node (lf 1384489) (lf 1144046255204073479) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1144034160576233562) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 6936768486617095995412) (lf 1958059) (lf 1958059)) (lf 3211601))) (node (node (node (lf 1187973) (lf 918828890909671468) (lf 1187973) (lf 1187973)) (node (lf 11216124826914660876304) (lf 8855355988668131672116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1712209) (lf 140752723296278) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8560081973902582349860) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1144014369366392839) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8855419040162426601526) (lf 105015642742935) (lf 105015642742935)) (node (lf 745549) (lf 1044959920468590648) (lf 745549) (lf 745549)) (node (lf 9445881521099734106334) (lf 8560262132181328658494) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966546575) (lf 1035947770123173978) (lf 14966546575) (lf 14966546575)) (node (lf 4228325425) (lf 9371927887421373104206) (lf 4228325425) (lf 4228325425)) (node (lf 135805189808295) (lf 7969876222341210996748) (lf 135805189808295) (lf 135805189808295)) (lf 3326247)) (node (node (lf 12416524453) (lf 8486313016404165951532) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 1135039055815180400) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 828744798566613014) (lf 7315497005) (lf 7315497005)) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 8043708252224643252268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996941) (lf 1022439170599796748) (lf 5167996941) (lf 5167996941)) (node (lf 16175194319) (lf 846761396367786010) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403045515) (lf 1144008871808172037) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 8855419039062914973748) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 118753900298272) (lf 6107619411) (lf 6107619411)) (node (lf 958517) (lf 8560118009296671146032) (lf 958517) (lf 958517))) (node (node (lf 12282175639) (lf 1135019265209892940) (lf 12282175639) (lf 12282175639)) (node (lf 833265998702641304) (lf 8486430127586663841868) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17114587343) (lf 1022431477373730878) (lf 17114587343) (lf 17114587343)) (lf 3178761)) (node (node (lf 1351717) (lf 125353252028516) (lf 1351717) (lf 1351717)) (node (lf 6778593349) (lf 1144034160575987798) (lf 6778593349) (lf 6778593349)) (node (lf 132506789404873) (lf 1153012773601722382) (lf 132506789404873) (lf 132506789404873)) (lf 3473723))) (node (node (node (lf 106501) (lf 3424633) (lf 106501) (lf 106501)) (node (lf 8707709976289488486540) (lf 8486529189186280128556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697804) (lf 1044959917650018318) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507191877809) (lf 846777889042399264) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593089371192508422) (lf 1035926877187244037) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702859493557) (lf 1135006070466347060) (lf 134702859493557) (lf 134702859493557)) (node (lf 958485) (lf 140752723410980) (lf 958485) (lf 958485)) (node (lf 17114783927) (lf 7231970454783723536440) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393365) (lf 113258624122958) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 9298140910026889052236) (lf 1548349) (lf 1548349)) (node (lf 1859779) (lf 1022435876628267088) (lf 1859779) (lf 1859779)) (lf 3277077)) (node (node (lf 8412526040113556504708) (lf 1135033558256893957) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8855464095949909688410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 675621310113693716) (lf 909355) (lf 909355)) (lf 3211591))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 1071961176731369638) (lf 7600878312461798129716) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858267791) (lf 140754333892628) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 140750239547424) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 1026920779524898870) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 927841586850152502) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900403601495359512) (lf 1022435874480783408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609606975724) (lf 1153025970828460092) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12684845205) (lf 8053768197) (lf 12684845205) (lf 12684845205)) (node (lf 1564735) (lf 9372081008709192351820) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 1153003977374351372) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326241)) (node (node (lf 7046766631) (lf 139646903238776) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 9371981942711529554020) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 1153022669609173012) (lf 1663147) (lf 1663147)) (lf 3424597))) (node (node (node (lf 1253521) (lf 981879285827190828) (lf 1253521) (lf 1253521)) (node (lf 16174686377) (lf 927840485056823348) (lf 16174686377) (lf 16174686377)) (node (lf 12396716465226540187664) (lf 846761398985261082) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056403) (lf 8560118002699601379364) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 112159112216652) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 191323345469516) (lf 1022421581634715708) (lf 191323345469516) (lf 191323345469516)) (node (lf 9408965512754617893054) (lf 8560181070686570725444) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841495) (lf 1080983766396960858) (lf 14966841495) (lf 14966841495)) (node (lf 4094107681) (lf 9298185947122674466894) (lf 4094107681) (lf 4094107681)) (node (lf 9076843046387410583718) (lf 1153035863212032012) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457325)) (node (node (lf 15637881001) (lf 9371756731943835041836) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 138001326563388) (lf 6107537483) (lf 6107537483)) (node (lf 16175177901) (lf 972859988789952534) (lf 16175177901) (lf 16175177901)) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 981879282807259180) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448781) (lf 124804099473422) (lf 5436448781) (lf 5436448781)) (node (lf 1958119) (lf 1153029267081691162) (lf 1958119) (lf 1958119))) (node (node (lf 9887797105876965343236) (lf 819754097153851444) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 8486529193584326639668) (lf 31339638464533) (lf 31339638464533)) (node (lf 729171) (lf 17180680224) (lf 729171) (lf 729171)) (node (lf 2023543) (lf 8191201142220318539824) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 1144026464464650316) (lf 1677910037) (lf 1677910037)) (node (lf 101717040758936) (lf 9371873843126332932172) (lf 101717040758936) (lf 101717040758936)) (node (lf 17248755921) (lf 140752723623998) (lf 17248755921) (lf 17248755921)) (lf 3293449)) (node (node (lf 88253503491431971867082756) (lf 1135032459483644004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 1144039658134208598) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110461640) (lf 1153022669206519822) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375425))) (node (node (node (lf 1155205) (lf 3539321) (lf 1155205) (lf 1155205)) (node (lf 12819243179) (lf 9371972904725949218860) (lf 12819243179) (lf 12819243179)) (node (lf 52232238784583) (lf 1022407285298987028) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419314353) (lf 936849882931986464) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1695887) (lf 98964972961844) (lf 1695887) (lf 1695887)) (node (lf 103915996881045) (lf 918834385313693750) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1022421580158320678) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 1153025970560024632) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 1135020364855738446) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1026932873280389196) (lf 4094074925) (lf 4094074925)) (node (lf 57731139018789) (lf 1022439175700070488) (lf 57731139018789) (lf 57731139018789)) (lf 3211543)) (node (node (lf 10847144904496058220550) (lf 1144040758115811430) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 8855473103149164445786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164704931299370) (lf 846758097832902676) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3342663))) (node (node (node (lf 598033) (lf 113258757996549) (lf 598033) (lf 598033)) (node (lf 1071961176328683662) (lf 8855256909476329340980) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 113813078204559) (lf 1022408384944848918) (lf 113813078204559) (lf 113813078204559)) (node (lf 679987) (lf 972886377069330464) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 100064484589622) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 1026920777310191670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586587) (lf 846777891659677752) (lf 6107586587) (lf 6107586587)) (node (lf 1139548161054703804) (lf 1153035866433257532) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10335977612) (lf 138547391594582) (lf 10335977612) (lf 10335977612)) (node (lf 8523341879) (lf 113257751429198) (lf 8523341879) (lf 8523341879)) (node (lf 57731273252903) (lf 1153011673955860492) (lf 57731273252903) (lf 57731273252903)) (lf 3195173)) (node (node (lf 3825606697) (lf 1144052852273938439) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1135032458745413732) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1153025968144105492) (lf 8389533805) (lf 8389533805)) (lf 3473751))) (node (node (node (lf 1646745) (lf 1035922481355735084) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 8855364995867386429492) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 1044959918455324698) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 6789194543922755797030) (lf 1728691) (lf 1728691))) (node (node (lf 3556941843) (lf 1026932874152804428) (lf 3556941843) (lf 3556941843)) (node (lf 1515577) (lf 9371972910223507357750) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 936852083230507068) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249050865) (lf 1153035866970128452) (lf 17249050865) (lf 17249050865))) (node (node (lf 122058542629014) (lf 1135026961791287386) (lf 122058542629014) (lf 122058542629014)) (node (lf 1441185969646010400) (lf 9298194954321929224270) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66527500755045) (lf 675618011578810382) (lf 66527500755045) (lf 66527500755045)) (lf 3309873)) (node (node (lf 352267) (lf 8855256905078282829868) (lf 352267) (lf 352267)) (node (lf 13893214411) (lf 1022401787203895308) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 6936804516513626652694) (lf 16980484301) (lf 16980484301)) (lf 3539301)))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 1135001672419557420) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1022418280012775438) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 140748494503968) (lf 1974385) (lf 1974385))) (node (node (lf 13758472331) (lf 927840488345157684) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 9371972909123995729972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 679957) (lf 846766896543399972) (lf 679957) (lf 679957)) (node (lf 8121147447) (lf 7674728336952530599984) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 981897977390645326) (lf 2214797333) (lf 2214797333)) (node (lf 4228276267) (lf 1080976068271849548) (lf 4228276267) (lf 4228276267)) (node (lf 140752388292816) (lf 1022435875822960708) (lf 140752388292816) (lf 140752388292816)) (lf 3326221)) (node (node (lf 125905692565667) (lf 1144039658738401380) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 1144040757645852758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080992019110232232) (lf 7674728318260832927758) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 16040468647) (lf 9371981911925203976236) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 1022420479438716948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107210014896) (lf 855787287454646304) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473615) (lf 1135006071070359604) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 918834387595395126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1044959919260631078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496542763149099064) (lf 1153029269094957112) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269907) (lf 119855827861590) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 1035940072535146572) (lf 8389107765) (lf 8389107765)) (node (lf 130307766132933) (lf 140752387334238) (lf 130307766132933) (lf 130307766132933)) (lf 3326231)) (node (node (lf 12282290339) (lf 1135039056419192944) (lf 12282290339) (lf 12282290339)) (node (lf 1646665) (lf 1080983765390327898) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 972858889278324756) (lf 1941707) (lf 1941707)) (lf 3408207))) (node (node (node (lf 1187975) (lf 810742499852582956) (lf 1187975) (lf 1187975)) (node (lf 7583703085) (lf 918833285802065972) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 1022424877619511318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 140751984590880) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1135007169977434119) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 1135007169977696310) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868826) (lf 1022424879901212728) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1720444884563640382) (lf 8191237178713918963774) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403111055) (lf 139647037456470) (lf 10403111055) (lf 10403111055)) (node (lf 2089151) (lf 8486484171881704013902) (lf 2089151) (lf 2089151)) (node (lf 108203214782563297027211302) (lf 7231952416195958210572) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162407)) (node (node (lf 11879653543) (lf 7600869300864496861228) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 9372026979807314968678) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 8560181044298291658772) (lf 7315693645) (lf 7315693645)) (lf 3440987))) (node (node (node (lf 1006739467) (lf 94566053412869) (lf 1006739467) (lf 1006739467)) (node (lf 3691405347) (lf 981883680853770292) (lf 3691405347) (lf 3691405347)) (node (lf 16174948557) (lf 124806918242336) (lf 16174948557) (lf 16174948557)) (node (lf 8121131109) (lf 8560118003799113007142) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147925139) (lf 1035940073407561804) (lf 12147925139) (lf 12147925139)) (node (lf 8120639543) (lf 9298239977124063477814) (lf 8120639543) (lf 8120639543)) (node (lf 17114587355) (lf 999902478013808700) (lf 17114587355) (lf 17114587355)) (node (lf 3227907) (lf 1153043563551637572) (lf 3227907) (lf 3227907))) (node (node (lf 158331889188880) (lf 1144034161046044762) (lf 158331889188880) (lf 158331889188880)) (node (lf 4765294659) (lf 9372026966613175435342) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 1153006176531857422) (lf 66527500754985) (lf 66527500754985)) (lf 3473717)) (node (node (lf 1400995) (lf 7600977387255553949740) (lf 1400995) (lf 1400995)) (node (lf 13893198019) (lf 1022413881831981068) (lf 13893198019) (lf 13893198019)) (node (lf 7584211047) (lf 8191183113528157863958) (lf 7584211047) (lf 7584211047)) (lf 3457383))))) (node (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 33538393350157) (lf 918828890037256236) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 1022425976460066828) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 7969885235038023893014) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403029131) (lf 1135001673023848492) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 1144013269855027252) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 124807723647008) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 7010591507102250238000) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 112158239719431) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639513) (lf 927853679196356684) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612367) (lf 140754334220348) (lf 140202699612367) (lf 140202699612367)) (lf 3514795)) (node (node (lf 12013838499) (lf 1035953267681312868) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1080983764853276758) (lf 14161600707) (lf 14161600707)) (node (lf 108807456308923179341512744) (lf 140747018076174) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 981879284820557868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697860) (lf 1022431474152505358) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312604388730732592) (lf 936845484885409824) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7527046280383705464964) (lf 981883680853491719) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 1080962874669400116) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973254165) (lf 1022431475628900388) (lf 5973254165) (lf 5973254165)) (node (lf 7986798647) (lf 1153043562209460272) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893333) (lf 1035941173053407310) (lf 10268893333) (lf 10268893333)) (node (lf 1414164371881672730) (lf 8486484170782192386124) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 811043) (lf 1022439174492110918) (lf 811043) (lf 811043)) (lf 3293455)) (node (node (lf 6641602578041397330052) (lf 126451891093509) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630151012419) (lf 139646433427542) (lf 56630151012419) (lf 56630151012419)) (node (lf 892971) (lf 1153040261392826382) (lf 892971) (lf 892971)) (lf 3293509))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 12819161231) (lf 1144008871808794668) (lf 12819161231) (lf 12819161231)) (node (lf 114912858300559) (lf 1022439171136667668) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 936853181466918944) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 918834388467810358) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 8412643139197063512118) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882121) (lf 1022424879364341808) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711436585663037500) (lf 1153043562746331192) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14698111123) (lf 126452897726550) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 9372026965513663807564) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229124) (lf 7969660049559096819724) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211553)) (node (node (lf 2751782949) (lf 1144046255808168048) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 9372081016405773746266) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 1153018271562596372) (lf 1859787) (lf 1859787)) (lf 3244369))) (node (node (node (lf 1253509) (lf 927836090298646572) (lf 1253509) (lf 1253509)) (node (lf 11879686313) (lf 918833288083767348) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434573) (lf 124804904779802) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 1153018272636338212) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1144014369970962486) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 981884782378696758) (lf 135801968320663) (lf 135801968320663)) (node (lf 1024091) (lf 140749837197368) (lf 1024091) (lf 1024091)) (node (lf 9445881521099734106302) (lf 1153040264614051902) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966841499) (lf 1080983764853276677) (lf 14966841499) (lf 14966841499)) (node (lf 4228325409) (lf 8486529207877977800782) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394310) (lf 8191237151226128269324) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375405)) (node (node (lf 15637749925) (lf 8855247897879028072492) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 1144046255204139120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177957) (lf 855766396733489174) (lf 16175177957) (lf 16175177957)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 927836089292013612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448837) (lf 1044959917515800588) (lf 5436448837) (lf 5436448837)) (node (lf 1974511) (lf 1153018271965249562) (lf 1974511) (lf 1974511))) (node (node (lf 7453250302387237781643) (lf 1144008872278605868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 981883682867068980) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 124809065988128) (lf 14698569923) (lf 14698569923)) (node (lf 16980549861) (lf 1153022671488221232) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159251) (lf 1135019264605519879) (lf 12282159251) (lf 12282159251)) (node (lf 101717040857256) (lf 8855365009061525962828) (lf 101717040857256) (lf 101717040857256)) (node (lf 14967054545) (lf 1022435875420307518) (lf 14967054545) (lf 14967054545)) (lf 3211529)) (node (node (lf 29140078370853) (lf 125352379449351) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778626117) (lf 1035953265466703958) (lf 6778626117) (lf 6778626117)) (node (lf 132506789404841) (lf 7674638246268285353998) (lf 132506789404841) (lf 132506789404841)) (lf 3506491))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 8707709974640019669132) (lf 8855464070661142249516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 140752723230734) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419347177) (lf 855785088431357984) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1216014781417381894) (lf 1035926879402246196) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 101716973625493) (lf 1144013269855305780) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063285182484) (lf 1022418281623388198) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16577781943) (lf 8191201146618365050936) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877013) (lf 113258758340686) (lf 14563877013) (lf 14563877013)) (node (lf 499765) (lf 9371927886321861476428) (lf 499765) (lf 499765)) (node (lf 1859747) (lf 1022439175163199568) (lf 1859747) (lf 1859747)) (lf 3293461)) (node (node (lf 8412526040113757855876) (lf 1135033558256893959) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821732469624815622) (lf 1026940569861783642) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 6789077440436839301140) (lf 811083) (lf 811083)) (lf 3227975))) (node (node (node (lf 139271) (lf 3473791) (lf 139271) (lf 139271)) (node (lf 1071953479747289230) (lf 819754093999734836) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609573945487) (lf 1022401787874983958) (lf 122609573945487) (lf 122609573945487)) (node (lf 974899) (lf 936856480001851424) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 1026920779659116598) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 9298086854736732602422) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564262040) (lf 1044959919931719728) (lf 14564262040) (lf 14564262040)) (node (lf 9445872513900345131196) (lf 1153029269363392572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684845197) (lf 8926462038) (lf 12684845197) (lf 12684845197)) (node (lf 516151) (lf 981897974504931406) (lf 516151) (lf 516151)) (node (lf 9003074083391570215076) (lf 882782497342226444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359011)) (node (node (lf 3288670245) (lf 139647037456504) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 1080989262948466788) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023323630321834) (lf 7010609506107596963860) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359063))) (node (node (node (lf 1384593) (lf 1026915281966759980) (lf 1384593) (lf 1384593)) (node (lf 16174686353) (lf 8043708256622689763380) (lf 16174686353) (lf 16174686353)) (node (lf 12396716465226405969936) (lf 1022420479841370138) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056371) (lf 1153022670682914852) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 112159246434380) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 8855464076158700388406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 882808887701962812) (lf 1826911) (lf 1826911)) (node (lf 141304359002353) (lf 7969930296323065118788) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14966841487) (lf 119855693889626) (lf 14966841487) (lf 14966841487)) (node (lf 4094042145) (lf 9371972923417646891086) (lf 4094042145) (lf 4094042145)) (node (lf 9076870067985174806694) (lf 1153040261258608652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522861)) (node (node (lf 1400875) (lf 7527091331768779194412) (lf 1400875) (lf 1400875)) (node (lf 5302214723) (lf 1022395190134030348) (lf 5302214723) (lf 5302214723)) (node (lf 16980484325) (lf 140747554947094) (lf 16980484325) (lf 16980484325)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 1026915279752052780) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167947789) (lf 1022407284896333838) (lf 5167947789) (lf 5167947789)) (node (lf 17114718415) (lf 1153035864151556122) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 819754097288069172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 8855464075059188760628) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973368901) (lf 17181728800) (lf 5973368901) (lf 5973368901)) (node (lf 8523817079) (lf 8560136023695180660784) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797335) (lf 1144026463994478599) (lf 2214797335) (lf 2214797335)) (node (lf 101716906541208) (lf 981896874993303628) (lf 101716906541208) (lf 101716906541208)) (node (lf 14899937488) (lf 140754334236734) (lf 14899937488) (lf 14899937488)) (lf 3326217)) (node (node (lf 88255274378863047984037892) (lf 1144039658134208517) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 918844288368394372) (lf 1080990361923141718) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110461608) (lf 1153024868229808142) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408193))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 11879669903) (lf 8855473077860397006892) (lf 11879669903) (lf 11879669903)) (node (lf 44535523106831) (lf 1022408384810631188) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789224625) (lf 972878680487821344) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 98964099989511) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 8043699250522946633782) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641470487) (lf 1022424878693253158) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872496543863466164312) (lf 7674728341350577111096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6107127827) (lf 1144027563976278094) (lf 6107127827) (lf 6107127827)) (node (lf 8389107765) (lf 9298185946023162839116) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076773038304280644) (lf 1044959922616074328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227927)) (node (node (lf 88859811120682653817520134) (lf 1144040758250029158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035937878814244998) (lf 1035947769116541018) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958125) (lf 882786895388737556) (lf 1958125) (lf 1958125)) (lf 3375437))) (node (node (node (lf 335897) (lf 126452897726469) (lf 335897) (lf 335897)) (node (lf 1450033) (lf 819754096281436212) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 828744801452490774) (lf 122609439662223) (lf 122609439662223)) (node (lf 13651122103079349665842) (lf 140750776483872) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027202705) (lf 100064618807350) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407757334) (lf 1035927976699150390) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6107521051) (lf 1022420481854636088) (lf 6107521051) (lf 6107521051)) (node (lf 2089087) (lf 1153040264479834172) (lf 2089087) (lf 2089087))) (node (node (lf 12617728148) (lf 138546787303431) (lf 12617728148) (lf 12617728148)) (node (lf 1564855) (lf 1135020364117229646) (lf 1564855) (lf 1564855)) (node (lf 108203214782563847118798918) (lf 7231916387398939181068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227941)) (node (node (lf 7046832169) (lf 1144052852877934716) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1144039658134372452) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 7674728321559367811092) (lf 7584194637) (lf 7584194637)) (lf 3490135))) (node (node (node (lf 1646761) (lf 1080958476085460997) (lf 1646761) (lf 1646761)) (node (lf 3691421747) (lf 927840487338524724) (lf 3691421747) (lf 3691421747)) (node (lf 16174948559) (lf 124805575901216) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056518695862450) (lf 8560081975002093977638) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3556974613) (lf 1026932871938015239) (lf 3556974613) (lf 3556974613)) (node (lf 3825655861) (lf 1035927977907241014) (lf 3825655861) (lf 3825655861)) (node (lf 69825364418639) (lf 1022431477239513148) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304291885296) (lf 8191327254005001420868) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 122058542629006) (lf 1135026961187028999) (lf 122058542629006) (lf 122058542629006)) (node (lf 1441185969645944864) (lf 9371981930616901648462) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66528037642343) (lf 6789077437138304417806) (lf 66528037642343) (lf 66528037642343)) (lf 3375413)) (node (node (lf 1417387) (lf 819749698234925100) (lf 1417387) (lf 1417387)) (node (lf 13758980291) (lf 124803965255692) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 7305739397988488773654) (lf 16980484269) (lf 16980484269)) (lf 3359079)))) (node (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 1144008871808516140) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 846754801915494414) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 972868784883023904) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11611021453) (lf 98964972683316) (lf 11611021453) (lf 11611021453)) (node (lf 93091568025196665124454420) (lf 8855473082258443518004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5570600981) (lf 1022420480512458788) (lf 5570600981) (lf 5570600981)) (node (lf 8523800679) (lf 1153029268558086192) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 981897977524863054) (lf 3825410069) (lf 3825410069)) (node (lf 4228276251) (lf 112158239801420) (lf 4228276251) (lf 4228276251)) (node (lf 17181638864) (lf 1022439174357893188) (lf 17181638864) (lf 17181638864)) (lf 3162383)) (node (node (lf 125906229436579) (lf 1080990361923141637) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649892996) (lf 131949449314390) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992018976014504) (lf 8191237152325639897102) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3547567))) (node (node (node (lf 122887) (lf 3416479) (lf 122887) (lf 122887)) (node (lf 12819243151) (lf 1080958476622889004) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465358) (lf 1022424877485293588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8892402629997261095088) (lf 972880879511109664) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957263) (lf 1135006070465789959) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 9298077847537477845046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 140752723427366) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072827) (lf 7969885253729721565240) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 125353251864662) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 9298194953222417596492) (lf 8389107757) (lf 8389107757)) (node (lf 134705812644037) (lf 140753059471464) (lf 134705812644037) (lf 134705812644037)) (lf 3162395)) (node (node (lf 15503515811) (lf 1135039056553410672) (lf 15503515811) (lf 15503515811)) (node (lf 4899528773) (lf 9298239996915272777818) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 140747420729364) (lf 1941675) (lf 1941675)) (lf 3457359))) (node (node (node (lf 1253511) (lf 810742499986800684) (lf 1253511) (lf 1253511)) (node (lf 62125695672337) (lf 8043699249423435006004) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297806) (lf 1022425977131155478) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007251) (lf 140752387293216) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1135007170716205110) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 1144014369366655030) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331803290) (lf 1022431476971077688) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1720444884563509310) (lf 1153030369009254462) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12819062935) (lf 1026940570734198874) (lf 12819062935) (lf 12819062935)) (node (lf 4228358201) (lf 8855419053356566134862) (lf 4228358201) (lf 4228358201)) (node (lf 131407277777095) (lf 7674674273965792755724) (lf 131407277777095) (lf 131407277777095)) (lf 3211559)) (node (node (lf 12416524455) (lf 810742496698466348) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1135033558257041510) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 7969930269934786052116) (lf 7315693613) (lf 7315693613)) (lf 3490139))) (node (node (node (lf 1812045835) (lf 94566926450732) (lf 1812045835) (lf 1812045835)) (node (lf 417827) (lf 1026919677798563892) (lf 417827) (lf 417827)) (node (lf 14027432081) (lf 103360737280032) (lf 14027432081) (lf 14027432081)) (node (lf 991349) (lf 7010609516003201613862) (lf 991349) (lf 991349))) (node (node (lf 12147957909) (lf 1035940073541779532) (lf 12147957909) (lf 12147957909)) (node (lf 3825639465) (lf 9372026953419035902006) (lf 3825639465) (lf 3825639465)) (node (lf 1827035) (lf 1044938474623098940) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 1153035867104346182) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 1144034160575987719) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1135020364117508174) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 792711602964267022) (lf 66528037642341) (lf 66528037642341)) (lf 3522869)) (node (node (lf 1400971) (lf 918828887755554860) (lf 1400971) (lf 1400971)) (node (lf 14698537163) (lf 1022418279878557708) (lf 14698537163) (lf 14698537163)) (node (lf 8523751535) (lf 7010609507207108591638) (lf 8523751535) (lf 8523751535)) (lf 3260777))))))
set_option maxRecDepth 524288 in
private def p31488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142c55685f514ce0fb42fb89e903e217bc54c85210bd22a9c2e88fa1155e1ef42068a770c02119c2da86211f222012206c5d10a162ab42f48aa70bde2a6429085f713d207c42fa8a6707da3e84557850d08191ef620684ef0a162ab42fa8a6707da17dc4f481f10bde2a6429085e9154e17442dc85b70ae215cc55086ab0ace0e843de850114ed1ef630084670b6a1ef421e440d9506142c55685f514ce0fb42fb89e903e217bc54c85210bd22a9c20685d10b7616dc7d08aaf0dca3e6c355878d154220642fe8fd49f4317fc27986a11f553e6e2858aad0bee27a40f8840d0b7616dc37586e5069a1ab452b827b1eff0cc41914f2f81ae01e2423c79f0f21142e28589e90bf21b623fec8190ff9142e2e883391fda142a36cc4eb14cd142e19c87870db22a3c2858aaf108e3cbc284900315063e6453b4f2f8db23c567fb8a8e90170d547bf450b83e2142c78a8ff514ad1b663c381f1067210342dd85b70db22abc28286eb1fea0d347bf8a568db307c42df880b069a0d5452b86d90c0e3f9405a8a768db320141a688470fee17442df85b709d2299c2f885eb15322a9c29085b507e229dc05a8fc104aa1b640d881c11f422a82405c1f106721e1c191864f108e3cbc36f440d881a2a3c4058aa70bd617a47d28a6690173edc557880b081a2a3c797c4f31505202e7db8aaf0bfe3cbc2e88847109220ec4058a670bf217d47cd89e906722ab2405c84f1032202c7db8aaf0bfe103454785d107da13a455685ef0bee2a644f4852103e216d2804c8470f0e401e36e90058c9e0c8a801c6070a1229da7ffc3510db910367db8aaf0ba22a0c350840d155a13ac53385f90bd627a455383390bfe3e6c41d8849108e1b6c2778ff6881b3edc55785d10bde17a42fa85f715322a9c53389e90a4217fc0f883510662097436e8847109e212440c87671016083c20685b49f6f3edc7ff8a8e9fdb21247f650019e8220ea7ffc50b1fed3ff63118ffb84ae093278ac27b0b7a16ec2db8f15064604d41a684e31ff3199c3764ff78b7a16ec0a084de9feb16ec2db835b1e093fce1a78f7e9f6f17442dd85b70de61bc45538aad066613a453385f91f3627a41a58843107609740f8881910921db43c3820f012214140ac8135064e3c541a68fb68f7721243dd4f838a463e0a7f8c69f0c061b6a7f7c5c70ce213827f6c83b1e653fae1d485569fd3165c7f3c1e9062d3f962fd860304aa07045504fe388e611727f0c3f5084d201e1ef80788e7f1d1441b873e8e271c4c02d47bd900e20fc3de4fdf891a12f27eec5630b353f6e08680788e171c2c3b34fd98bd618ea7ebc5ff0db53f5640585b48c17182c3724fd38c1e09327e8c6d10cbe136a41ec6a10dbd1c16382883c9f9f119c3124fcd88fa10b27e5c4e514cd3f26385883b0d8d3f1e05a845e9f8b1b1437b4fc38bf202941164fc18db61a845414fbf8c0e1b827dec60b0dd53eee41e883f0f2d3ee635186de9f6f3c1452b4fb588020ff40144fb39f0a3ec634f86030db93ebe0f5859a8abb148c2ae4fad86b21b9a7d5cf1b0db51f7e38588050b691c1e38387de9f5320fc3ed4fa787f60fdc0144f3b9e761f6a7d2c4e915593e8e12e86229f4315cc2ac4f9f8ff621327cec52d0a5e00a27cdc5f51e662ab27ccc6a109ee1b6a3dcc8190f713e5e2fa86d29f2b20f441f88129f273c3c4084f91909220427c7c5ff0db93e362738aac9f1709743124f898a521a3c2f785489f0f02941154f859ef2211a3fdc82f0ff50c4618885b49f070ea42ae47d58ffa20643ea4f81814a08ba7bfc27b06453df624484ba9ef704c418b4f79909220ea7bbc0e302011c4e40787129eeb0dfc1da4f738076022c20f80a69ee300e40ed818303550b0e16e830c85730ae433082c281d320e43a340e781d2039c33b4f6f85060bb2784c6af1e113db601b812d00f13d662b183d91eb13dae0c181a89ed301341c283f507653d9e0ee81db0451114e229838507653d961e983d5084d3d8e09883e51ebd3d861fa85ce9eaf07dc7ab4225806a089421280a69eb3012c7ac4f5f8096077c03c4e0d9ebe36c40a88e0c9ebf052c0a78db49ebb07dc2fc8f5b87f2173a7acc1c3004e0eda7abc615049d3d5602683d900f13d4e7308f518c3e39627a7c21f04e51d5641c87549e9b076c02581830385000e00480030002016c1d5870d0f5720dc3d54f4b88f601e27a4c3e300f13d1e41d870b0f0e207419185b10cad3d162d185a70cae0c8c7a1c821105e1e2a794c6c309f63ca20a4c61b08c5051e0a3814900513d0642487869e7f09ec351832b1e7b3c9436e4f3b8e0a212a785cf0b09c53ce605a82509e3f148434585df1e3d3cde0ba823f02e5151e29485469e6b063412b820c9e671a143634f318d860fe42704f2f86a21b82796c6a10c0e1b6a795c85306ee1c26384879c9e530ffc26d4f218d0e178c1a086c68f133c84385883b1e3a1e24382884b1e4f1b7c37086470b421b1a78ec3250c923c72792c84b1e4720fc3c44f218f0e211c192864f0dbd3c7e0c9853a9e3b0c9c2d386c69e3716d478cc84b062320fc403430f862201cc1874f178cf617843634f1584f60ca2789c68106061aea788c7951e1f21244234f0d8e0e2142785c48f092200a2784c52b0c2a07042b74f07870a0eea782c6ad0dd9165e036807304e516562ca80770b2d) (ReplayFast.packedGroup 6 0x205a7eac6fb0e413f4608487330e053eb62de86cc9f0311c41fa84588dd718643754f4f87fe136a79fc5f50d993c360f181ae9e1707ac2cc4849871e14da41fc1eb0b39185e30b86e49073142c25d445b8b86116a41bc37f076d20be2ba86b6905b131435b47d38d861f4a413c1e506251f5629187d4904b1b0c78548238d4a3faa40ec6c31fa120661aa8f3e902f148c786480f8d823eb238cc0410e3120362919026858704a416147ff8bf23e023fbc0d31e9d156e291855a8a6f148429b40f9805e03e22abc5230aad065e0188196833300c40cc4195806206521c8c0330721025e0168096812700b40494095805a025204cc02d013104260208108820f0104083410b8082042a082c041020902ae01f80aa815b00fc05641b5808606d20dbc043036d06ce02181b28373010c0dc43ad808a0eb21d7c045075d0eae02283aa8ab3148c2ac4769907e1da23f7c83f0fdd1d3e424874e8e2b212438a47eb90921fda3e7c8490f9d1e0642487808dff203c37f4759901e1d623e4c80f0ffd1dce40787728e4b203c39247b1901e1f223d7c80f0f611bf641386fc8f4b209c3d24761904e1d8239bc8270e6d1e7e41387ae8eff1e7c3bf476f8f3e1dba3ebc7eb0fad202640c8fd49007206440b4181905e06023f8c82f10591dee417877a8f9b20bc3e647a9905e1fc23c9c7930f5120063c988028f971e4c3e547b58f261ed23f4c7e910011dd63f487748ec71fa43b1475b8fd21d6a37dc8390df51e8e41c87a28df320dc37c47e5906e1f923aec8370eb9195e41286568ea3208c32b474f903a195a2dac80d0b691c5e40485b483031d440c047158e9e060202dc71700b51c3e38a805a8e1b1c3c02d47038e1a016a006c70300191bfe37f800c8e031c0400646fd8dfa003237dc6fb001940f60c6853a8fb7212c41f87db09b114e629085388a77148429d4445809a1112816c52b205936e62398db8a06f17ac81e4fbd8bd6411a78ac04d1e293e6e0fb8f9a9f331b047de460b8d82182a7bbc0371eed3dd60268f749f2f1afc7cb4f6b8c0e3e62229c04d08a5076e0ed8f6a9eb307847ac422581aa08920e1c04b03850ede02683b6877701341dd43b5809a0ed21d9c04d07650ee602683b89e0f013478346e98d821ba2373c6c10dcd1bae36086ea8dcb1b0437246ed8d821bb2782c6c11e0906a601c81a889bf1b0c26f44dd8d861372271c6c309c5136e36184da89c31b0c27046d18d7e1b420c5c52f031515be295856e8223012408840a7806a029a080c0370201152629485488a9b14a42a6456d8a5615b22b5c52b0ad515a629585688acf14ac2b341a78072069a0d7c039035d06ae01c81aa835b00e40d6439980760e621cbc03b072d0e7601d839c873700ec1cd439f80760e7a2a5c5290a95153e294854e8dab1afc36a46d38d7e1b4a367c6bf0d9d1b3635f86cc9c8f00e47234fef8bda40da6aac6c31fdd080e10382031aa91be637c800ca0bb0edc29683870ced416e2e485c7011e3e7282cc2eb02da0bba82bce431d660dc474c4493803a124a82ac15b02ae021c0534f0d8c0615623e0c607087e1b8c78687c0888b11141c283b4a0a7177c0c9820ca0a314842918bca9cbf3b1c1b88e5e9b771a7c3508b9a861b04c41864db98c1a0fd422f4d719b7635c421b8db89c8f018400c81aa9b0739146c184371c8d40f630684730c811e463c8879f20791e1e78787ec8e171c2c3c3504f89560a7a826c6830bb61b1a825c77d0edb20643b650499ce6374414a8eb2a08f00d401d847d08614116306847708c1410e30684770c814026304863c9ef31b1c7bc90088f7f20643df504189e61b6a7e4cfc90f0d3ece7d986c6a07f09e414d503d90a63ec281dc29b0fe71fcc40c877ca07307c41988ff2a06f00d401c826b03ee08aa81ac7f1105e1daa819c27705ee0b4a3cec79d0b6a1e7c4064821905e121c4104f439e86195a818c1c7197940be307863ca05b18242b4502b9e821e52814c8190fe51476281851c815f00fc05750278c06155a388c8270e22016a3a6c7cb02fa1e4c3a64fed80b63fb40ca50258d06176c29082bf057a063419685390d8e408e3f8882f1081408609480788e6720dc399481f907e207c32b501f82fa403680687368e5720e4395471981ba041a074c0e90e3140762418078a037011c025824ea0330d3c582501784f209ec52c501585aa21343c2c82f0f09404e3459011905e208641086568ef320fc3bc500f8e8a1c7e41b871ea01b209c3a44fa5a01a3e945c5500d89e613dc5b147d58d4a12ec3ea8556a01713945a647c58f8a400e41c87189ff3027c1164b5189e613d45a84ff580b6065c7f6c7550e1d3f9613880788eaf209c3ab4fc19332267403c4fb781a201e2788cf1106e53eae09880789f4b13d45ab4fa183e20ce41934f9b84d63e4630782509e33046409284bc9e2b0e1c1d948058d86137c26e85c31ff11f4e7f784e10b9e124424781fb0f7b07e401447b786aa3ee2285c82f0fa510362858aad0bea299c2068a8f0f6e0fac53b84fb0f791ede2858aad0bee27a40f885ef153214842fa8a670bd22a9c2e88f1514ee180423385b5100a21243f687b710221894344838f0a76081420c4f15881a2a3c2858aad0bee27a40f885ef153214842f48aa70ba21ef42778507155e17fc2da8f191f811ef678a840d9506)) (q (ReplayFast.packedGroup 6 0x36646d388b700ea0f4c0888da101c6129c6b948b79b32369c0228da3008636347ac8dab116e044409384a51ae522de077802501c635cc2a286930736129c6d0454581de010c6c683131b2a1ad445b84a7052a36846c485450735366602285651b4503be0228da301de1596095851d87ae133a077cd870086363428e80ef05ca0b7c6cc83671b2903be0228da3185e30c40218d8d0aca03bc6ca837106ce364411c8d98a38b36441b88d9492831d1c2a6c72b01f103be094831302220a1c07786768a3b369c0218d8d008a368c6188c2f106e368428e8f4d1eb236242a68dab0a6a2504262898e8a3b012417382e30cee41741c383d50a3a0eea8e1c1df03853dde0938f76a383153c0f38546a37f17c41c9854ea37b17e4117515f8cfa457a0bdc049008e05ea8ddc3f909bd429e24684d89f730d4c7dc82fd214e21328dcc6a30db945568aa8828a36f1c943a146459f0a1b6a321c6450b6e190a8dac5eb08fa18ea8d9c523104546c68418f951f4546be83386b6a35b09dc354874ea0df1804291857720dd46ae83386baa0831a8482051a98e0a1b1a8d3c57f0d6d46967878ff0a2c3177c181819322c1468e1a986dca34315cc2fe8fa2a33f1adc3f58556a33b1b748cdc5ad064546663bd87f120220a7424c86baa32f1ae48cac7f11029464e12e820ca07f0c0c81f4fa38bb23e8a8c8c5b10642207a8c7c8090ea1463687186dca31714048435189860609e440f882b0d71461e8838277213d1b9627e86e4a30b079c0d7518387be0e7a8c0c6f51e7d45fe2ff8351222945f61a881f1222145ee1d48f6b09ee213c3df843ca2f30ea43ea517785fa0d3c81c902ba0560dca8bac2830ced45ce0c6854ea2e307c4191516f83da0c528a8c5ff0d2e15fc8a886dc9fc311c47f05069909e213481487f10a721ae40c69068a2db19a415d5159a2b2213a8b5c1a50be608a28b4c18d0c4614e48b3c7ef10254596419884ca2c715fc8b0c53922ba1ae28afc57f0a6d45763f7882aa19340a4864515b850e03f415e51599006188a8abc1031edd455678786daa2a73e4c36d503d871240f2855c5f3215545467c98620832b0a540ca40ed822203bc0768676886318541264429886216f4214474d81921d34235514f8aaa06d27b0c74902f90c4e09481df05be0c4a29ec39b072e17c47b044218a7a10841cc514d8b7e1734216514b855e04028a4c6930a9d11863da873c88b7116c23051478c221bb23bac70f0eea09922bcc1cd008600c40bf8579036a1d743a987030b02065a899d1330ea5439603b90e48017041400581b2a28b0f641dc51438b6e170c21650bb8bf242ea375c35d0dd53fd63ca83748af300c42bc85731fe945061e28710a27f175489ec687067a1b1a89dc6af0c2a07042b451398b7a173411451378bee44d634886d485e3107421285ce85d30bc433482e8a2671d740da5101819a4402893d127072d44c60c381aaa25f15040d5512d81f2001404942e185c20b6433b512b8a860e6a894c44d07651f9e39287e6a24f11c41d95125800a0252891c199224306dc88fc75d0ea51cbe3ad872ea23b0b340bf81b6a23701f488d4721a0061c8288dc0ad22361c823a0c0e10276041c39b8740a237400c04a50079e1e3d0480351198f2e1e547918f0f200d445e339866505dd445688988090f1a213c80351138c96194c888c6dd221f3c94191510d87fe1424271510b83c606aa884c1e50351441e13b82f70535201e01d8806a20b150c1cf5103866227aa880c085014d43fe1fa908490671fc435c47d78fae20ca86ec33321b943f62d086dca1f71d3c41450f9a04614da87bc0e10209389e05e80bb1c4d43d609682ab062d43ce04080ac9aff032405f8d7e9b8700bc01980311b8543c61e68d30a1df04b41604d259a4a32ec2aa8d36a1db178c79950eb8cfe1a3455750e98d3e3ec47cf880ca1cf03c401450e580ea0c5241bc3d3106d438e3f8884ca1c305fc0ca50df843606a286ec3311439436e29683b6a1b3122440f50d78742130286ac0f90e561cd2869c5dd2169434613c832f0649433e34b86dea19b070417950cb85ee09dc16a50c9831a14e2863c3e50b3d43160c9868b0a71430e2d9832aa1831a44367480f8d5a186440750bf83ee08b285ec1f704a142ee0fb85cea173030404c50b783260a6a854c5e1215142d61c7853aa167069416050b185fa1aea773c6931dcd42be351869d17cd42b626284bca15706942a450a98bc62812353c5230d4e4042853c7f10d7542963a7883aa1471c4439150a184f60c9284fc77f0cad42762b88548a13716a436d5073891241ca84cc1a50be6153a84bc3f9210942562fb909386921b52848c33103e20c9a847c7f10f1542360cd8228a1170fe426d508987060e5a843c6ab0c221b92842c5f9014a10b2841c5e321030cfc363479f8f3e1f1a83fc5a10db541f62b883a10acd3e167c286c6a0f7061c0d3507986fe0eca83bc6c720020c9283ac3e50acd41ce26284baa0e317bc34786cca0df208c836c6b70fd71fac4144def9cba395c25a8dee872b17c41ca8546a0d7207c425506985ea0aea833c705105541960f68598a0c719f42ba86b8a0c307b42ce505f8e1e396e3b181b29c3f387c2aa8e5a9cbf397c75350478aea21262ee8848a04f11c428d4ee7834a0aea701ce03096a3b9a7f5c1d90396) (ReplayFast.packedGroup 6 0x11461e58450a46f046c91b5211838e4842916c12d245948a617a9228a23702e488d514f839a453a0cac1d10329418e34c90628303149c0c047158a4e1c52411c60510453f762f88fdca4e7079c93952b583ce4ad2210c3e30841112e1ec844aa5a30d1c89a512f83ce44ba926c1e524990c360f6830ca48f0f7c923527183c249c2870c1c721c1457e2e9915ea59f17bc7ee514b825a452a8d9c6052365437e0f190de9c4f02fc7134d7f819635fa7f5c69f1fd542a62ea90a8902f1a7c40b4719822a1c62406c69f10191fde0f487f681df00fc0774d9987a63662956c3dd23b5451e3559146a1331a4c84c507987a641e2222c3d508893dd61e98f7483b700e40ed4f3d8c3602d412a480b86aa3cf440550bb83e20d54191503f8a463c6c7d84287850e4ab23e9c2fd0d711ef6340903e828b42ec20f822a8287029429483f90fa610bc2e78143028a0e4c3de50bf84d642fa966c3490dde1b4a965c3490da54b267a08322872b16441ca41fb8d2606943ff91bf03f607e4014828701fa0b02860c345218144462d085a722214b1e357856e9f5707a47d552c58c2a15aa961c1eb0b3d4b0640f878305a54afe16f8110a57b0f8426752bb8bea1b52939c3df24e54ae60e68535256f05fc0cb510587be441295ac54303554ace0ec81250e214ac62f6863ea52317142e68462873300ec06a842300f2006c1cc47738ee61d2a7a4c0d52521157e0f58f488897157c22583b4a55f108c93252ad850a00a2955c02703514aa60ed81831f4e42ea953c61906ba1b9a8bbc33d0606413483390628c970cc48bb453d87aa0ed2129c53d072d092e12985c5049516d632585b4a54b148c2fe87dea5472c0c7848be0a5432f5c4c7c5ef131d4a7e42986e0a53b212c94dcf23214114f68a6853ca53340a429d506f8d4a131483752978cf619123eccf0f1ed513363ec84cc9ed3116c41b92651ed2184c22f5295872e49941c08458a4c7400c93152938bce1522948c423014d4a3e388872301554a3620a928b80fa02e404a4e5b9cb61cea944c17f03654a1e01983c70e25004600b8011025e4a161f08078a5070f5c03c52438102490a940c0e9012944a61ea9128a4ff0f6c2118396a4fb1c4c93dc74b02f908c62038396844f089c2df8230a4f300941d9527788c20eba93ac6af0b3549ce2a1859aa4e3158c0e14941928205f2937c131228149b61ef839aa4d70f74267526982620f94267526780fa02aa932c37f07a60e5a3f3c0bf0872134c05687e709f1498e03f8094a4c3045c80f8106a4bf07b403c525d80fa496e05c80aca4b304c418a525787ae0eca92ac4b907553d560f38f548dd31ab4374514183da0c5a158c0452281003e007801500f10a8615882a10ced494e1e0843508d544b6801912ca4a3105c04a524f87020e62926c2a10355492e0f6859aa493040415182b30ced022e21191048113022404585cea48f150c1cc5245887202b2895c3df2255490e21b80aca48301bc03b80a700420e5a228c37d0aaa0eb2223c44708a2173a91fc69b091219fc35d88290f9e12fa91ec67b0d8d48ee1a881f1200d48e6351835305ee3c4436e5137868a44da121d00b178d08de11b82430b9d48de25a81068427037c14a80f8812f081404b420b8416169c10945418a823dc291ac07300ee0e6c0128100a467045c070901f020948c60e3817f033148be0f681e50a91115e1e9845720f148b615983169e93035c7a4522b810202aa914d22506ce33b2913c4b518c51fbe3f787f8998b489c662837119ad489e1b6836f198148961b6836319b5488e0468f9ca44301240259116a43f02cc0474c39a40e326c66b82971871487605d8c26a43708fc82d50938bee197484952198526047c07c5217822a03740825215847e308a909c52b24260e3c5a18b3d8ae62cf2909c57f0aea0e3c59d52038a5214ac54a8a990aee2a5a818d2031a420f1c6984c99993240c46555211852e4382907c6350b294836091811d1889482e01c8035045d482603f8092a3df14a4297910a954347bc5505207a40e30f41488c34a40f0a4c14a8c9ea1df0c3c87783149933074c0e68c98a40b00cc0188ca2a4070f3c1e58d1a9fdb05fc7f65201a1c63ec28ffc0c101923022896c72b225947f60178033187d47ee15791caa3f30f5c86d51f78c6e41928fac8090f1a0ca28f9c06f00da0c5a8f8c07500ee0c5a8a8c5d322a147be2b98aa6a3db024c074c0e902f9472e294852f239547ae7a08776a3d331ac63482951865479e08b8106a3cb34fc8f1cd390d6a33a28f0c3e50b35477e294852f03ce06aa8eecd23094e34e28edc5290a5a0e6a86dc52b21b547667918322a3af0bd41b950ab806e42aa8eaccab18920a5467251d3909647467918324a39f33941b88ccea39b1d7438151cb83ca06aa8e4cc9719d20dc466851c784d618f2855c0e5010e3e727eec349131f1a3c36a48b78bfe1a5c36e45458d2642aa077c04101de35ea29fc12b022103be0218d8d008a368c07788b705be365429f86930aca369c4c783d907a636ac2a28da0931f1a4c0218d8d008a368c6cc8da11fba36ac2a2c98f1b12129c15b8d728a7f01146d1853f0aca369a29fcf771ae601146d184a71b420f4c7bb8d7301de01146d1837f1b3214fc2a28daa9fbb07847ee498f8d6a14d44c74d9986fe0e6a45bc0451b46))) (q (q (ReplayFast.packedGroup 6 0x12243c585791fe51b0633f85230bfa15dc9a19339036220c4415824d1e7a200c99d881f04ae4ecc31184892116175c59041458a0a1bcc378883f1e0a2f9428286c1160209ec30c81f706ba451c3768bdf028a1a5429185fd17aa2e9434485d30ae61224353881f102a1fe431193570ab120fe28286f30de21b0433f861903ee3c141ae91470dda1a540a29051107e2f4457e8bdb174215d413d848921f61f4a41fc67f1d720d3c57c932d15e617f47fe8acf06ca02d47499399157d051684c8545107e051275cc67f0b2a3b945798bcb1d720bf49a181b11e793b9633f857f1dca0bf49c08ffd09122e6a772cadd265a13145678ee5016a14540bc856508b53ff62fe857f0ba6418c9a188310362200c7fe53bd83620bd417553bb828220129d7c0a526aa4eba97cc5230d324cea8c8c28525f1461e1a7832f276e0dcc13182790cfe4eea2bcc34f065e4edc1b98263277a1a7413c867f0b62464432b91870f0620ac3bf8578a77b0cbc13c867f069e4edc85083730f16098c9ddc77b0f0a1fc43de8579853a03dc2bc47dd8fba1f848088847277316c419553b78d3a0cbc13c83030f321e5c8cc8f230b623fca8ccc67f23314ed625386bc8af31a743e9857920654ece5b18b8b20de2ee29d8c34326254d561a180ff27093ae65e5935516d9372e75c8dcaa75f17e42e29143237a482c0d0847ea5f307e497c480589fa2012749c3f51d250e061c193a2828b07dc1c085f903ee14a484c81a502890e0629485f321320e049d153ad84ba192a9d5c1fd037e062a9d4c039006a089a9d3c67f071e4c248aed15d22bd3c1630c83591e094e06290827b2701102e2058624a15b1a6c85653a588f60e6a9d1d0990a8a0f7c1cb53a18bae174c59b539f87ea10b29cec57f1f454e6e1988a28a1671a4c8595399871e4dfa9cbc69d0d322c149cad13b17c53d6e2f58f5aa727129435d538d8ae2162c9c6539199aa461a9c7c0d3014d4e3635c869917c54e2e2628ba8a7132f64304857517c54e1e0cd822e9d7312942558eb89b9737242508dcaa70b02940ad4fcf8c023f3a99bd337155a0bdc580533785fa4cda749c47108bd37166e28e92a7072f945e8857517b5458e2bf8bde9d0f174c8b14e2f9d563a1c1b78e2ea7031a7487d9308a6ff174c2bf915f26fb459c311537b87ea3f1a1c0c3810b9d4de62db93778b86109a9bac38107394dce0f48314a6e32f142728b4aa6df1c2441a536d97664dae2728b38a6d30c0c984827710561de414e4dc5894a37129b3c381072d4d9602d87cb08d54d8e549830317894d8634d84c50d754d7e2b8818d0a914d769a68aaf05ee2c0a9adc12f02014d662bf934ea0eb133c28e9074a6af06c47fd532f83b6093412a81e3265d4d565ea906f17254d4e2b98be288630704218535183d609ca866c6af219940f65558a4317a62f742ba91609d8b40f426d4ebf9d8a37ec25c8ebea69f15dc5e6534d86060bf452d534b8092011c0bc534981ae09ca995cbc5170213c45d34e89a6562a1c50f8b2316b20c0c12e84671d114cae2fe8577098a41bc35b932b14251f5e2628489097a1f5c35b53478b3a15229a2d1c100ee0f7c0d38548a6871a642fe85770ab21fac35c53418bb2083a99fc429085a00ec7d3533d9f4646543e9533b8916207a99cc7d30d724cde1818a58907f0f7c41f53358bfa2c044fc8add0cfe15dc2ec84c50c464cce8ca86b6a6630c5415f532f819e09ca996cafd16022be456e906f8cfe41ba995d1951f454ca628180b502ed47062a791c1034d3f1e30d8fc6a64f0d4c8dc53259f464c8e3ef8810a19315fc33e85d322b222dc12b884f219208a2990c1ed263f0f642cf531d8bda19028b6c65922d94c6e2f6863f0a264c66981908d83f2423298bc28303364c3298ac1c10d5e44ec175857105ea1ae2989c0a502b14c462b8818d26154c3e3518f0f1e821b742d68ff2a61b07f40de818a88a744ec78483d91e2a114c2705077a09a20ec7a08f0f0d06176c83b83270c9e16b436e530b8bb61a0c29c53098afe1f4a983c4ff26054c162f6847d014a1ffc216819b1f4d4c0e980814709ba137c248840500514c06247840309b54bfe1fc80a50bf210ba3e9c69d0fa54bf601c8069006e019c18a82b8a5f743bc15d52f98336062a81ec6710b9d3d2e23e80a5229a10a481e87fe88ff11fc7a552f7880610140a3802901fa055a97ad1590d2e0dac979c57f22cb459445b51598bfe174c45b857f22b14bc6197819322e247ac3de52ef865e174c974870b22e14bb62ff833b04ba48e2975c2f7069e3aaa974c19303e2464a973c615227607042b88ffca5cb0ccc363883b1e820d443518ff30b5a3e12964c83b0b5a4b22971c1f70bda173a970cf0922764b7e1ec83b2a5bb11c487f510b8bf246f4885822ca5b713f440ec6d30b7a20728cbd1970c454b663b788449f0b3e1436e501d890240728b8c279066a45c296bc6ff0e8604ea96ac2fb0d3a1ae2045c3e10115492609692489f731a5c7dc512787aa449a8b0c68b22c14176026905c90171a8c40541fb868607ea959c3d1256548ee198923aa4c3038493047e781021f9a94bc697252d48fe262923ea5a7045c0be517b8c0e45ea889c5a9222542ee13d90baa37317fc8dc52cd8bd24b321ccc3db0731084e08f8212a48702fc92140978186025a922c0bf2489) (ReplayFast.packedGroup 6 0x14c41978279060609748b3840704c219fc44684ed0fc6287c3ab84890d361ae44158779103e1ef42938196911b09744468a1307ea11c4216814f0af1224633f9320911b0cbc13c830304ba459c446889104c6098412b867f0c020fc499e86bd0d72132426584a50d321c0c14e8a3d0e3e1df43bb8f090f7e3d041d090d909a648ac221533d87e20cbc13c8257106220ac3df8f2325f228f478481c107420d5c218824b03de02a419484d308854be633f92f8a2bb0cbc13c830322ce28d4830c67f20c20a7425284ab22ba1af2830c67f20c148d62fa8349259e02947e182270b9a07e42179385246a06aa99cc5710aee44ec5a053358c023ac2996d06f15494c863bd87f1263f0a7425286bca0c31df43bf9029106a457c25086bc9da7186c1ff85ce9d130e3c8af4e4784ba206c24d81451c8e282c74484e514553a2612e89ed065e09e4181861d0dee459c50582570cfe4c8451a868f0bde3b4c744818d05361dfc41a931e9d13187437b825d1416459c4f68303264228d42f7868f04ae19fc2a4854f24ca0f7c7848397211228f49808f290d32144c7444ed393da09e444991f123e648bc7b68ed3031a069c14d801f0eee1dfc0538f41106a055435c813521b13b4e2a4854f1da64182990c67f071e457c8148831263f287c34d86b89c8f051430e86f70bee095c1a481f7045a027c40d92cf04523dc436a86610cb2126c9d48e4706ae0baa975c32f0f79465653584e51525391e7b88e470cc219648f881e500f204a41ab82f29037051430e86f7230e206a815c39b085120fe0e082ea9037051424d902b107e187437b834710353b4e9328f089ac304d426f4d5f8d5e0704177481b85061a4430e86d5131e16dc2df8d6105760634954932f069a1b542e885bd131e19fc6af833103e23fec1068b3926da1d9c3b78f4110360c9c313813508ce137c27d8b6e9d2f15fc7fd4d61931e1a4430e82f506124aa495d861d0b2a357c1988e9704e6035c0698ed31ac2105459c919516814aee89d93211e1146568d0919520c54aa62b8913b26b1461e2fa92d0a2db0e2451a8d9922be3c248148a3d1062418a8b3c5710aee44ec51e50d98c9e1a641928329147a0d340f78430a057051412e861d0dee1a4489b83471abf19fc95d898f141628d42bf838f22be40a44188a1f105b1a6c4164d5d9abe103c6ae4ffd828205527fdc5d90a721fd43d4876f102a083475dc5ad0c453a1e2ec81930afe3a1c29c864f20753ac623386209cd318042bf85d3071e119c8af91670c4116d60fb8fc28af30d5c994449b828a187437b849b0af227ec12e8e691d624d3452d8eb9069a16d475d4ee589fe315e0a091ba8b6b187437b86c90d9609749a68a5b1d720d3413c81f106623b94194813526522b4430085b507e22bac3cec4ff237516d60f88a5b04f20cc49a68ee5065204d4187825d0bb21e742da92e9041a4d0457a818d012203042a48155246615c47bb8c57264916d633f876b0ede1dec3f885b518f74e4c14e479d86f631ec3ce4ee584f209740f885d9066219fc3c6878b0eda1dec3f892e9041a0a7457a818d094a15242b886bc9d772b0475684e515d53ab627f81411d593ae6198902b22e13ac630e86f7068e39a64fd825d06623ae495d898f0d222bd49a6830f14b6064c2bf8eb1230a39a275cc1f1158217644c78af50afe338e1c7915f0fea1ea43b78cd9902a4d0420a86268af3126c0a282fd19c6336419693ad13da461c3c58ff30af2122450f4ead82ea05dc7bb8e93a202055266ccce30936051430e86f70cfe336434793ad13da28d41979381093a4da2671c49b028a187437b8691068e336695d93ad131e282c9d38a348937051430e86f719b24d3424d8a5b065e0d240fb88e711c60c3c30e92cf15ea15fc75885950c2a338c57a8ac123060e3c7564ce3a59e424c35f93130ffe3f0c09e81e325521b0224dc1450c3a1bdc1a48cd9061e05149a6861d0dee07dc1a7827b0bee4b3c749818d0ffe08a424d8eab065e2a749d38a6a8937099c96781f70d3a424c2fb86bf0c3a19fc11c82410b9e1b049ba93590b2a1f4c6718ebb1056126c40f4e938d3a19fc7438a9d065e1ef49c8877f092a20d435d4cd9828a20fe30e91370ded1b062fb92cf0daa19642b4931f0add051637886f30a0a0514360834b107e3c14556832f061e2c041ae92ea907f3364782834b061e18641ae91470dda1a5441f8aa315f20cbc97546c18a0a1b045f28f05148a09740f885d906622c041a790390f1a3d043b68795041a0dcc0c682f50c320d7437686590cd245b415f814d01fa03fc08881748d8314143608cd999b23c1457e4cd9948219fc17e869d20721e2c3f886bb098a2e82360c5051e0a141430c835d228e1bb434a883f14760974360483f907e27e412e9334907f15dc2fe85230cfe09ec99e87d3143a436441546c19476192c57c41458a0a1bc40a286c11e0a20fa5e8c6a5202120fe556832f04f21a34187933716020d3c30c81f706ba451c3768cd917be1a545d284890d4e4b043cc81b11ff60dca360c6f10de6051428286c11e0a20fa554d1990f1520fe554832f04f20c0c33f830f15fa0d3c34e93b706e6095c30c81f706ba093466c81b1258212245d046c18a0a3c1437881450402141499b90170c3207dc1ae91470dda199c34a86c115462be45cd832f230e)) (q (ReplayFast.packedGroup 6 0x1bdc181860f065e2d344eb89d30cfe17b40fb8ec515522e0c5ec852925c6100c1cb85710b161c5c9c68be3069a20c434c8605049a1ff40d885588ed30cbc181834f276e0dca328c145201506963268145169a194437b89d713a60694524833103e217947738bd90bce1a4c3b48635227615245f1818d0a4608343b384e5178e1b0c7628b8307d61f7a3b4c1450ca23b9c5ec86f70bce183c4eb89d309ca2f1c3618ec521662e0c2b8858b07d62f8c291860510122dda38bc37326de4e320d2c64d028a2d3432886f704d60692328c145160a192c52486f70cfe09ac3b484e5178d19360a2849b0ff21e6c3c086f518f62d1c4e189c70d7e0cbc13c830304ae42bc52181f10bca466c5e9868f0bde48bc5e08ec516fa0fac32685711d5a45c4448878a8c9b0cbc13c83030cfe44ec84f8bdd0c9a194438b522f89ca2d1a8ecc18d0f79427e1978279227615245ee818d0a461a6484f87bca3371794197867f03260e3c3de87f30a7542be197867f0bee0d249678bd3071e17740fb9167045214dc0c687f50efe1ef263dcb47065e09e41818aff215e31ec3c590392336290a63dc67f0ef61fc463d519b8bee0d2427286d51782436632f881b828213fc26e47818f0205145a686f713ae274c24d87f90f360cbc13c83030cfe206c52481f10bca3b9c5ec85e720162f1c3618ec517060fac86c858b271a2f8c41891958a46181440450d9a72e44ec5f185230e2f18148cc871690371e040a28b4d0dee275c4e9849b0ff21e6c18182570cfe17b43078aa917b214a440d8bc70d863b149718b8308060e5c2b8858b271a2f8c41887fd21b1206e0a286f704f20c0c33f881b0b164e3475dcbe325f220aa40dc14504f20c0c89d8be325f220ac40d4aa9860619fc1c785dd09da3aec29b4781828a126c3fc879b0f022c1434e830f065e09e41818a49069640e466a8aa88f03051437b849b0ff21e6c3078b05069e0cbc18193b706ea031c34e8b4d13ae274c13c82570cfe17b40fb919517b214a42728bc70d863b142e78b8308060e5c2b8858b271a2f8c418882b10521ff43c091b305aa498494d43978bda4ac4289848126060e5c0ce854aa32b1a7413c83030cfe148441acba9091243ec3f147f9828a126c33f88350ff21bd489b8347168e290c4c785e522db2f4c1c791670a6e40a4418882d1745459e2b8857522762f723fcc83504ae05144e989d70dee2d3430781a5149207c42f284e5178e1b0c7738bd90bce3b145c183eb216615c42c58be30a46181418887f921b346cc5d450b38d26179c2a4863f033e144c9814ee78cfe0e3c276853720522dda3efc6050fbd13b62b88575272906964eb82830cfe17b41a181f7013e08a45ec818d071e177429d9029106213945e384ed03493aee814883110352dde41881a5905a2ea204fc3430d2642642a281a521663b9c91783df044e027c7b64835828a126c41a86f5226e2bfc52182fd2072284e3c5888d8fe21f8c5d1483584ae051433f8b4d160a0bf42728bc70ed2292481c878b0fe2206e3f18ba88ed30d3c3b4479b95621bd4555476984f61a7417e86f713ae274c27687d310521e0416981b123224c1a276c34313ae274c2b8854527124c6a24dc81b0936051427687690c3a1bdc2fa84070cfe20d4446830304f20cbc86c868f2382459c3cd834d142617640f88b770ef61fc414e87e30d721af407b869909923aec09a83290f1a3d0440187951f46189c1bd86010e993aee99492e117392dde0f8878b102a0ca47d181350bfa180499492e116ed284e1818279065e459c3cd834d238246543c58ebb0b4e0ca409a93291426287c970906f14793aee40a8ebb22d9465618187f10fc6287a8b6c78b102a0ca431181350c024ca4509479b86e61e6c3cb85a723b1459e2b891670a9217640c68ce2a1b30cbc13c83030cfe4aa486c8eb91d0e0d348b687f1232945b60f8878b102a0ca47d181350c024ca45b750d9a55219fc8b68a351fc2174c50986010c464dfc40a877b0fe24ed414e488d8c3a1bdc41a85f5111a27b419881f1233643628e0c027072647028cdc5d90eda200c1078fa30c4e02443008465085a0fd453d428b851600a286cc831150e20b633f882c906b19fc1a492cf25ba07dc95487ff031a43641818279065e1ef4830877f106a46563f18b94a1b32a7453d85d30a7218049be4ce383e20cbc106904b0f7933669998fa28ed313b440d849b028a33643b4479b86e61e6c3cb88031e46466c3114cd98c3a1bdc671832f04f20c0c86c8cd9232a22443cc8ead06e54656181916722e73ae4756c34d1d59436619782790606282c99c81f11d7222441a6878b102a0ca47d181350c024ca458a4cd984f2175c2728a2b21b207c4448876b19b1338e197827906061afc2fb8349259e07dc90592a920c2224459c936d133a20542eb8ec50c4618045b7476989da206c24d8145118a230c30e86f70d7e4c844f6833103e2338c3b48a7b232a3b1630d83ff09f64c0c0fe8ec48ed329ac2eb888d0c0239a41f593250c462a7429188130d1e2a943b48f09041a49948b94ce394d6175c44685ef19c62a72990ca6b0bee0d2496786d5153a197c7348a7b1e5246528aec6af0ad943662b885771c8f44ec5dd488d8ae215dc89d8aa48fc719fc9b044ed828a187437b8e470bea097412b881b093648d44f6915d131e) (ReplayFast.packedGroup 6 0x2faa0a1c3f90d8617e405292ff210a144c23d908b26064c041cd867503f206740a1822b047a062a1cac121079e1d3218fc52317a1094e0a28003072a2abc13c90eb17ce0c7c5f587170f321e6c52381f104a60d343138ba7091213b43ce8bc48c4f07c42ec832f04f227344e78135027e04f4194878d0eda4ba41068bd7031a1a3c8df86c1005113b652385d90bea4ca45d38b810c020fc42768bd70d1e47049708be10a461a948c744ed8bb21484276932484a7291c0f885d9155e0cbc2fa86bf22e24bbc3c68bd70eda200c294868f041a4d048e0818d012215242a7857107be188c31385fb0c0211941298b808f3743ac2fa8fdd25ba02941a481f717ae2e0411785d309da18048b4471784ae097491a8a46872b05140018be7063e461c5f5431f828a000c1ca831f155e0cbc13c8b4b0bae43ac4e689cf0d7e1c5c3cc879b0f7a2f5c2f792cf1d8a291c5c081f10c02119c31288131e463ab419147bd8a6213b4424849b0fda16b42fe86011e822f845c083230d5e070495d8f29069a19d4175479b800605149b84799828a000c557832f04f243ac9ae8b03069e0dcc75c87990f2e291c3bd8f2306920a74328877981e604d40ab4717828a000c19782790bae27344e786bf04ae097452385f7259e0d240fb822917ae06341c7853b0fda1fd43d48f410efe2054272910705362f1458183651d8a13b41918b810b5a3ac2360c28926191af61ff84fb09bd193e1ff8fc689371a242eb937d10910e561ca814500060c7c3488347254244dc4e789cd131e1b5452385b70b7e126c1a6834f265e2c0c141930d260e4dc224dc3310d1214845a58ba70912126c581828309da21247fd87f5031a1c248eb82ba89db15c42b9913b17c1126e13d90390d523d0a1cac25d0006051418f9137148d0c7e0a286f6834b06f498340d986ae4332001c1a5000617d437a814509364b443cd8303065e0e543b48aff01b215c42768a431d720d344468a4303e209e42fa876b0f16414c1948bd3026a1a3c8e0932917464b845be87e317ba0c7c41844ed8bea4b4437a8fdd246a02940fb83492216165413381bd0c2a1b0206cc32f060617d496880d922763f7405281f706922f745e9822f20c6063441587790f790e562fa92d10dea095c91a8a43072a1bd42fa92d104ae48d452180d90ae207c41978303069a0da47728bc1091609e433f88910f160ca409a84d317461a6c26287e30fae20ac081881f02ea144464643958606284c8b840d9948619fc06c834f15fe44ec5ee8699207a1a3c84f84891745036619792f122e22f4c3c5868f0ef647642a44003828a126c001879b01b21da458283030dee183c13c8717034a11f44eb867f072a18d49cb913b17c6148c41a43958bd618fc099834b1d0a47c48f9914103da3db40988dc481b3051424d80030f361c5c0d286f708fa17ac30782570c7e0c0c4eb867f026629241a5839506d2036471691f1228207b47b681311b6a129471f439586064bc48b88bd90f161fc49c64133814a42148a6842904560fdc8954003828a000c37b864f04d629243258b0503e21c5c0d2847d0cfe04cc5ec84ed09922dda099c1450dee193c001826b1492192c582826f04da06944eb89d30d260e5403c830b01fe0d5c086813305d2144411d81788c9f051437b80030e2e069423e8781149207c423e85eb0c1e18fc2b8867f175220b441887fd09922f642c58be323662e0c1fa85031f8d156e08681328993177c814876d1b62083c1c480910851000e38b81a5028a1bdc3fc8a490cfe11f42f582570c1e18fc2b88aa9160a275c4e980030d860fe4762842717522e0c83c882d1e1220c45f1831f8ffa46ca001c67f08fa17ac12b860f0c7e15c45548b0500060da41b280d9069a2f1c141857108fa19fc264831f09a62ea434d882d0fae20ac08192f9219a2f8a264c57103e2275c4e9867f0992156c5ec8db10fda40a47a088310652193c35c455b85061a4c1ca858b0b2601e418580ff1c6249cc15f40d9814202c406c44c9871212ac706842880072f1c245867f08fa17ac12b860f0c7e15c45548b050506000c09a84d306ae4ca45d48b830d3620b43eb883102061ff486691b317c5000e33f85eb04ae183c31f857115522c1412c825b03e20a344e889d5080e0c9c3c6878b20521db43fe87f1105a31ec35e8db117b2162c9c68be3060e148c34c86b72022132413f87030e1e1c343ae875b200606cc0cc85590ab616843028211000602526d8c5df0a6d1af633f8389094212ac21486bd029e05441b88db098f71e2c3f882830ae217ac4eb89d30cfe31ec5ec8693271a0bd415d915b033e150c7d3842698f71e2c3f8878d20520a0c33f85df0a6e14e41c484a1031a109c35e930d1f4e0bd407e82b8955340e484787d28ff3095c23e8781868602948a68fc28e2f06940a286f708fa275c4e9849b065a0cbc198879b149202948a693b1027a4c12328c34f214119360bb817501623f6a0d2c145093619340d286f50ca21e6c3b48aff06060cbc13c8b470cfe1c5c9678bd3071e17748b385370fea40a43bf8831263d1c5e1818a431d723ab49178bc08ca31bd489b8a430c962bfc5a391371486179433f8347131e45b20d2c145093606943cd83030c9a1bdc3288bc70f0209ac38b4781a2e6292238bc1450ca22f1c361849b0c9a06943cd8769160a)))) (q (q (q (ReplayFast.packedGroup 6 0x15d440b47df8a461f7a2aec6030ab94bfe83c842ea0fb1a6c26284890a161fc425d907d10594be619c90eca14b09e4852913c8517069c9a2934685130a2414552e3817605f23c4c3510f114b5e8c1839f07b618fa954c5cd080610149058028a54748ec3b346ef8bd21bbc36645e58bca4a8a329c6ef20e10a96152867686233c8c3298310a54b00e401b82c0a547181c1f59114a543178c972529b9e8245c2744c8b70f0e3a22940c1170e2d466634c9198a46b1834239863ea45f444497246178912185a7c5c5d91f15185e30b91479e46451a8f9c357262947c62ff85d51f0947662bf915f23af128435b51cd8d86183c7ae51c186a21a5c1818279065e444c8cc91bf8f1646fa32bd1130cae404442391bf909a4672889c5b122251fae2ba90630fd6205a8cdced71d9e129c6e8518f8bc60cfc7c251738c1e4b8a8b6c52307e21f7a30bc82b0fc5141e2838616a2d3466442051678cb24a9a8abc7f110591ab61ad86ad0dcd42c6244869b2161451e329881ea283162c31f50b18fe2142c26290b0a21712246e250ff868642ba87dc489098a1a6c858d0b10fc543ae2f58473273d42c617a915709790fbe1f792d6885711cc1fa842aa15f09ac2da506182064182856c47321fd427e1ed839ea0c30bd47b7462781ba0454313503d945e15d451b4fa1866227820a2c30302893ab62bf90609d0f09ec34e90fb0265336608182f5247d2c5614180ff06160af24aec69b21f620b2411c3dd073d1de62fe85770d3233620d2c03b0072153a0a2c33b1d0d050e30c814482671a74858400380061a140a186f3026606943bc8ba7091211f42f583f9085a02445d38427139a273c36180a5148e0cfc2f1908310861db43fe860f1d8a2e0483c8dc503e24a8c1078ead23651de60018143034a1bcc2758b4a834b04cc0a186f3000606943cc877908fa17ac1fc842d084e3ef419986c30d0a0274307882310821fc40a08f311aaa19d4333848f09223d6c0fe80290092012c473895d05de0bd43f148238c1e1b0c841904d112628d429483931eb607f40a3802909223cc23ccc47d212d1de626884cb869e07d21cbc4ff2115069609981430de61e641cb82f505fa132c560817b89fe1374333867514260d5c0bd81a505d5132e2758002872f04cc3cc86bd00060ccc26881430de61a141cb87791086210426587f10fc6287c5918b5915be07c42f183eb08a646545ce43978286183c09987990d7a355400183330d861bcc7f781f704d64b8c80d84031f423c5c91e904d16462c542d18b390fc60e5c41885710b161ff44118b409f4304cc36187991aaa050c30792e3080607dc135901b1fde1af426886f300061a1442084cb0fe21f8c56f8453173a1a6483186b9172a15c41cb4f35891242b23ccc14102651e060de824c8ef3420c78b8a0a8267050c37987991f4211f400183330d0a1b143c09363152609e4099834b145607c4841884110761dec7a0829d0ef20ca2099c60f0bd609ac099863e8f033e840a186f30f322f1423e800306661a14857884310821db43f884cb15d61e0451581f10bc6427c3078571207a2ecc3498f34a1671adc25085368f0309ac3c050af92fa2604841904d145607ec5d944cb869e132a84fc82d171940f62b885751c8d3fee1ab84309fbb162c89d4f358bce18fc2a4cf350a913f6e04881588eff1dfc4224fa182861bcc71f80029e8f04a47f34ee78a8a18d404f4eb183ae49f2756c57104ae18fa71fc4eb09ce2cba0a1c0030d8a050c37b4e31885a38369d2842e9b8b0ccc1a7827b0d523d147a386c69b6b171c33b4c8d86ae4b9a63dc1c117750c76281831c97a303cc0aa4b7d8a26421218fc489063d114e97084532601194e2d8865306452dde0c6825704552bde08181b105e526e61e789b895c714d41c84a13806a00dc0aa49bb879e49f24dcc0c50f7b1ef404a49418ae20e242a346a7879e11aa18ec47126f50b5e1b98377079e0764064812124f9050e00182d7028614141a784eb09ce3c1418e41438a0a1a9c4dd89b90d0a13ac2738b43177a46ec0a18135147e3e84448d00121051a9e28284e71e0a1a9a446c3eb101120161ae93ba8d4f13ac18e81f586661a1435381f50b4e48f2353c3330d0a0bf434e827b1fe607d43c5923d0fe23d1424a86ba863b2b9462b8aba85af000c19982d70d4e0d3c28286850baa1b1c41d88411e0a0d348a385d50d0a2bdc30c86ed0cce2b6c244831f063a4a941f484e709b62b9a353c5051e0a141434283330baa1b1c41d8f4110820d7427391470ef60ccc34284eb112209ec81c8651026a20145db8a27111a1a9a448c8d511ae2b9c55e91bb028604d47d089f6911b121c24e84dd16564ec454782f7053920d635b849722bd132e199868503e90b5e16b84ca8ff3012c026856e8997000c1ae86850666175436388410fe21e1441d8f41108a1c2426587d785fa1a7413d834f0ca21f8c1ba837305aa098c93044cb89ce14148a393bb15c62b4c2bb882c83eb20ec7a088410fe21e1417e869d04f619447f987e30d760b540fa84cb0e811f1617e87e28f7b1f1423542d78a0a3c1213ec2d505ae09f402191cd03691e76807817c8f371d140be479989ce000a38bc07f01824a02313d0d5020913b606f811d128111ee3e387a50721094e2bb86990d7105161ae86ec8007051400182530dea) (ReplayFast.packedGroup 6 0xc9617e819d058a0cac16ac19d0006122c1a782fd0cfe1a7413d8617228e1e0c3cb882b05aa0dd41b98133018e130c93087dd064a1e2c28c901109de16bc26c432b80060cb41954495892a276c50c83ff09f60674001834f05fa19fc13d84cb0d7a136c09a84870cce141c5d487e3098a20ac7438f23277128664ed8495069e07d40ce80030cfe2f1c8c58b8b1772122426285231d0d276e273819d000612541a7867f0d3a09ec4ed8501231628644158f23267616c49b08d3c94330bf433f87e30fa62e842bb8b9a93b7139c0ce849517d24eb452492dd20151f5e51590c1152512561a782fd0cfe067434e827b0006125427d83ff1e5220748389375090e199c19685b7228e1b9430b882b172a4c245d146178cfe185a24ac4950f8b067400182c505fa17ec1969071069e09ec1a483470f8a4eb45108ead13c11f165d68a2526ae2a322fdc6d30da217dc348830f1d660cbc7d0449589160674001834f05fa19fc34e827b058a0cac196914710561f8c09984c30a32147c272850108e22c8a195cf970da61b442fb8691061e3acc272832f0662276a0cec4950bf63c5433f83550d3a067436e85a90b5a09ec9b1832a896f2c748c38a8086570cac1aa819d116e470454685fb092a263c89b82fd06560d540ce87b7116e1a7413d8bad144a19f481c83310f16195c3c282d5096e2e1a195c19d0f6e13bc1aa869d0dba16b433f87c507fe0caa3e2d1c10cfe17ec0ce87b709de0d5434e86dd0c0e16b424a827b103a263c19586f514e216f489a45fb8f8a286433f83550d3a06743db88b704f63e946b085fb0fae122c27990dd0cad35865df84f3174117ee13d8355033a1edc7d8869d0dba16a450c867f1f4a11dc17e85fb0b4212546b085ed0cfe1a740fb826b04524ac48a0818d0ae21f4c418882b20524cec29c8bb09ac30d5413d8bb9091607dc13592c103624f3250cc7c5238219fc0ce87b709de0d5434e86dd0c0e16b445b849504f60cac2de83ff16f629e450c8a110662195c2448b56943324c449a8a1384d64c62195cd6106551f5e0ce87b709de0d5434e86dd0bf622dc51490390f161e149e842d384d64ac20cec84d0f0a0d5413d869d05fa0b4c0d8884b1e4640e4509819d0fe2125433f91c10fa615c44c787d70cb21a444f18f370aea40b44f247d7833a21343f884950da21bd44c782fd0fc619fc4258f232072284c42987090f0a0d543eb8a1725ea286279bc9e72612278a78ac5e90dea1b4a509c19d226e19fc42687f110961a7413d8a1305fa3c548e0933b0fc6148453f4f15833a12544c74a13909a1fc417e8a1323821f8c53e4a9b865e0a6a509c19d0bee125486c86d4833b06743e2c333279d06764258f23109a1fc413d819d0f8a0bf481c87e3109a1fc4425869d143a19fc99d87d30a4215c49db47c5909a1fc417e87e323822a12247cf231f52430a0cec84d0fe206743e28b8a833b21343c283550d3a09ec17e82d5033a040c24a814110363b9427f8a1302b212442478f3709be05cc2de8405008e44048468028833b1b5c1aa849527821bdc3c2827b0d3a0bf416981b105aa040c307814110363b9427f86bd1426056424386670922123c0ab8f3709be05cc08085bd0b9a1014023910100ea08a40148f15033a15bc82890110cfa1a0454d51c78bda183c8e353db8c1a11728a0c6092281430e86184d8911b1784446538d8d221b429abc67d04f60bec0c99171066a4e343c552d589861462410c68125a920660f885d910110cae1aa827b065620649ab878b0b5220828d3c67d234d4f663f891be94e329d441a8a70a7af11dc281851aa7ab17ac23e937787ca0f749bb91b4a18317dc86053cd8c364f329e8c69d04f62efc17e864b016a11dc169825708be06c49e853d383ee183c135824c8f1f211c429878f0e0e123427986e30b5613629e8c5cd049d4f3e34e867b245d44ce0bf913303314f3605a824ea79741c436685e9152d1f5e3eb8a18a3a304d48e853c9826a137224ac32d0cfe0d5434e827b0cae46fc3f8867f092a04ca9e3c60714e94f1630384f50dc53eb626e84df0cbe3eb29e1c60709ee1b8a917c27b06aa48ba9e0c4ff0282087428c812f02ad4efe10e81310a314ede2a28b92843b146495e851a842b085410e85cea76b03949ad53b38c1215aa9d4c47d0a354e9e04e83fb08590e4e2f88fa7072600a29d2c82d16454e7e093811087270e4c2135397a2223e129bad3750d994e562449010a3b319fc8ec5381802e4e029c9c5ed0c794c6e304931aa723040403981aaa71b1dec14d53898c1241f29c0c05f02014df60f48f6ca6f701240238170a63f4c7c45b53758cbe136a9abc35504f6136c27084ef026a4d5c36f4835906a22da9b8c1410d794db60948110a637179c98d536983ee45aa9b1c48b26764044425878b0f6e4d86269832aa6b307c419c92f920020c8a823c67f208d4d5e792832a9faf1a5c7eb534d9e7641029a3c5ff2081257633f848912b94d1629585951a7d4d0e81a9052a67b3ddc17451eb84f207c40c9832923d60a7a99cc60926671abc83e4941898a122433f87cd0fe212bc4a0882c906b15fc29086970cfe213c42690290fe220d4808532581520952990cf410fd94c7e4258f2322e14c6e2c5863ca61b15c42ac4839907221322a3c5e70a8d4c162f6822aa33b3c3c7a0919c902f)) (q (ReplayFast.packedGroup 6 0xa843738bd685431a4c0dd835106b60ccc3e28af10cf2197432d835705421a7c3018fb3231e17542f08a3109ce2f3c59a917307f22eba150c1bb0d260a3432f865d0cb619645e4883f03820ab41508e7f1f4239c23ffc6a3245d1f1634981bb06b619e44488a310cba264427584e7166a3d3c5d746e78d2606ec1ad865f09d62cd427387c5175d156642087f110861ff434c86790cc219642ac93bd0d7106ee0dd86151e3a1a5c34986790cc2196437384ef0ffe210441d87f120fa3c3c36f834d262a3cc23ffc35b1e3a1a5c37384ef09ce0d4419986df247a212c2d08f230ffd1b9e0dd8f1d0d2e0d6c37390b106a20ccc91e85a10dba3c7433c81bb0dce1a5c3309075109942c634b86790cc2210483ac7f123e51b9e1ad869309ce197c27591d121161b9a7adc4f720fa213278ec1bb1e3a3d6c0019086a0c30f640f3859e9eb7141478e4f3183362b5278ec69323460d5c78e483f8cc2196441f4f29a19a15947844f1d837618540dd869323463c7433090cc9e3b1a4c5ca84c5234606ec1ad86610cb20434001833320ea3b5c156883e97270114021855c91f30dac31146e783362b8215bc0a50bf229c20ddc2b70dce06ec001880e837723e430781ba91f30adc0018693179a0d6c5e985950aee2e4c51a833306863b6a0ddc2b70d26000c5e686e711f206ec51a8b9386b619e4841883b0bc61a4c32f81f110362ecc8b68b6f063a4daa0ddd3d30bda09ac0dd863d0c820f8c2cd46e791f20adc34991a3056e196430c80030dcd23e615b869306ae0d748d147ff86b64be427586970d2619e432f8f851e3a175409a87ff23a22c9447c88f51406138498b834325ed1ffe7988a2121fe2eb215bc35117260d6c349865f1e52212c38284eb25f2206c5928a2103ee0d0c3ff82b727093d3e1a18f5a9e531a5c32f8fb10dba1b7c5d5860709de3d3c5b34b9389ce0d6a59bc6790cb2142c3f884bd20c21aea1adc6930d222f5459b8bd9000614141ad8b92966f1a4c3488bd5166e0d5c5c9c19b15e52cde349869117aa197c5c9860716da2cdc7948bb0966f139418e8b3697271a4434986970cf2197c32c8b93098a49347dc86db15e642c4426524d89e6206c5d851d9909e213481487f1226545ae2e9857f22d51f663ec8828a3a3066c55c51a383362bd28c5c61d0ded45ae311937f102a12843f891a6a2831b5c00151358aee15cc5ea51338d2e47627add3af1eb5441e1eb83b69ff317b47fc50d386060dca862c47d0851430e1f1925ea1830c0c34086b88dd30ffc0a4432584ba0c921adc35b0dd142d634b86daa1431a8c8d14fed905a438c8204737838e3fb2005c7370ec2002a807c0bb25a6403c915508d9d4a371c2538e9ea0d31a043bd87f1220e4d7c4104eb586d23ad2828c0d304e540ee2f5847d0c7d40be0018f3ea05b0fd423984269fb311cc3068fd88a93179c98d858b0a91284e2f58a12a017206c5e34891912240e27e7c1f704d60d0c8b54fad87da20227d0c1c722653e6629493449ebb1a2485a4ae387962b8a7adc6c31eb93b4e3618ed29e6f1b0c7ad4ebb8bce4502756c6a127853a1e34490d28abb1a7c2ae442b8bd610aa424c689109139a62ea93a08c9f14243274d618bbe431227ec6f109f9061e0c3924c9a7b19f48344ba38bbe43140c9903a8dcb17ac30780a504d607dc115842924e64ac227ec4fd17461b349ba86590b861b925d1c4fd0b6e16f4372866709b52d660a084ff1f592aa62fb92ca94e311f4216842922860fdc93691b49433183c8da4a1388fa19024edc47308b11f7628293a88faf119421647c589fa422a3c1c5a322791da6833882c8e1717a496844cb80ea132a380c5770aea2a5a325c347271912fe0228041097d185e2f781a48b5f12846ed45078e160c8a0a4c0b50291132e0368484892b17f4310432b814a089a16ac7e90e0107d60a08172833707d4282819b03ea0674001835d1f3107d60fa832b033a000c33f849483eb132c19582d5069e06740fa8bc689970cac0ce80030cfe132c24ac4ff0929132e0cd85e9033a000c33f84cb04ae141c5548571205d141e19582d5033a000c17e82c50a0d132e19582d5033a000c32587690fad0cae0ce819b065a0cbc199833106562ac44e989d7149217b42658bc709fe284a265c19b0cfe067413d848b09962f64290938b1d0d132e33f85450ae2162c75d87d28657000c1954495869e1a7413d87831e46451c85084872791066e0ce80030336123e28286ea864b175c7e7419b891e13441928495069e0bf40ce869d04f6132c5f48b83275a292427f819b0c2e2ea20cdc32d065e2ac44eb89d326024c0c0fc819b0ffe2d349d18e6917b1123e192819d091e132c5e3448f864a1bdc1a782fd0cfe067413d84e709160b541968331149216bc2778ba90fc620ac272848f169a17ee09a93128b5f0d3c13d8519098604cc743882b0b6234f47919360864b0c941a782fd0cfe067413d82c5000616bc2fd87c509fa3eb48e887828f8b0c943e2478390564b5409945fb865a4b6c2fd45af833a000c24a834f05fa19fc34e827b0656185c2d790710f063c8c8a390a1090e04d47988b9517462d647348b228f07000c33f882b0266130c27f85188b5f0bf40ce832500060cac1628bc1275a141e3eb8a2b051a0c3c1a48eb286570cb419783310da61b442fb869113d9) (ReplayFast.packedGroup 6 0x17ac23e83f9084d06ee34882ad037608cc5a08b4c84670ab40dd86911636000c5a78b050d2619847e193d5099e01cc50c81310256357c2cd41bb970a06ec2ed880d055a08cc32f839709ce0ccc91e876917192e1619981bb0bb62034156823309d648f442087f127492d3e0cd823296370ab458d8b4f09d62c8c32f839709ce2e325a7cb1b055a1a445d44b1b855a08cc348865f16822c6c5a78db90cbe1a4411982ad16822c6c5a784e7072e2e060cd8aea969f06ec32f869104660ab45a0880d105a20ac3828b4f0d36131433c8b8517020c745f18b830bfa0ea48cf4b859e3a06ea5a7cbe9168e139c1cb8bc096830ab4348865f09d62d3a406cb85037608cc2ba82ad1e6220342758b40901b3cc440684eb1709402e2e684269e63402c0dd8233170a15fc1568f3109ce2f02805d00b055a15c430480032369402e7988b85037608cc2ba82ad09ce2eea7b7c69b20e536e60cd8b04970b1a440dd8233055a15fc5f485710aea2f8c304865f000646d45a68b4f89ca402a59bc12b2579203632f82ad101a1a4458dcb4d09ce206c597480d855a000c28290868fdf411c3f7880c90630e3c34b85ff0afe457c9cc87ed20523c3c41886dd06ca1ae2156d0d905591e1e3c38fb0901b15d44064817833a2b121fec19d15d10ab640b84e707fa0ab411988170376176c34b8679169e1fae303840186660d447c242ad8466067459b84f309ee2b141ab81bb102e176c33c833306a23ecc8268b5d108640a415643fd8466205c0ce8b3709de06ec33c861b016a43546dc83fd098a13cc23b8fc71ce20e8483684eb156e2c9c1ab81c105410ff659b84ef016a43546dc84330466205c0dd819d0cb211dc7e38e7107fa13ac92f43fd809a10041fe861b06ae0a840d881bd03820edc0358029021e3dbc17a87eb170a139458d50d58466205c0ce81bb0cf20c7486a8333209a210c81491a7046606ec56c8b1d1702411c5cb50d5902e2cdc2798351066608cc40b81bb0bb6067434b8679209a3e1442086030bfe1fc45da924d15c9205e59b8691102e3e9459b84f30d220c7486a4f2986ae3ca2836c69720d9467e2ba919e902f1a44119819d15d219841a88357102e2ee441f8f09219a0bd41d08103247e2e2a900c35324021f4a92fcac3063a2ad28d3c5db0d2e17fc2bf9077209a45ac1b092f4a0ef17fc34b8843108220ec40187f11e1e188c35c8365116d41b62ba906d1019205e40b8fb091f3200c47c4fa18422030c1064b37846606ec8028233033a08cc34b81bb0d22196459b907724be3e8457e91a7109a3b2a92fc4c515b941de59b823303761a442ba8ff1109a1fc44168adc966f08cc34b8351219e21343f8924d20ee1a445cd823306a2433c426869706ae2cda83bc35720ed493633c866123e547460ce8acea34f2be49c48adca2db067457c47878f0e411a802c697200943562728b209593067456450b38bb61a5c2ba8ff1109e213481487f1216541de7f88817909a1fc43fd82330376198432c8817277a418a59bc233098a122459b50058666413441d8f0f1d953e8634b8fd721c6469a79bd13b15b93b2e1a886de8cb72d847b58b8886b70d446e742b387ea183423e85eb08b236647f042339f42196c11982b306b5373e37086df0b5a4012159c65b0376176c33c92e5056611562738ae68567196c0dd8333209a210c81483510bb619e47d983570376196c2ed84e7176e0ab60dd86790cc244ec2b88537107e3ca415682b31d96129c6e742a18b9a115412a42338cb60ccc0dd865f04660d4483b904d026a20ec78784dd09de13ec41e8fbf16a908ce150860f1f421a4c32e8659000643545a585eb08fa0fe48da8a131e6e109c0f582331b320f7c89cc56f0b354356275865a95ef2bdc26050b1878211ba7e1c47d0a3d196e348865b17d63e8615086591ebb1bcc9534f4f8b36190a769c0dd022a4352738c50308b5196e32d8691054206ec32f8e711da63d3c1cb8bc29e9f2dfc303852107e20d44779884f1012177c87f8a449de713d47df4ed3863a39c63488b490cbe13947a7464f88ee193a32dc6910cb607c4522465b86860a84348826b0cb62f0c0f784e51f862d2232dc69103e229141a18691054207bc0f88a450cba17b476983510cb645cc0dd91cd16922dfc13585a7227206347ae87ed1e1e3ab45d242a1a1b239c41508b611f4213ac18e8b2a854339c486c82a11de641d627b8b889f4339c4348865f1e9f206c5e14f318cbe0e5a78ec33320993bce3488e7121b22f0c1508ef30bfe06ec2e9867917121a84322c3330c893bce73890d9177939c63488e7109ce139418e8b489ce31a440dd82a109160d4429084e717ca2dfc30084f507e23efc427884b10323ea452284e509b22d2409a93b0979f17fc37046e78ae646ca310c13509b112562b98ef2854306ec34882a117ce2fac2e98333209a210c40186e70c422f842b984948c430a845f386910dee2fac1998bcf148e1b9c0fb81bb209a20ec7a088431006174c34986590c2a2e045818ff30b5a189431082570ae2159c6cc83431f863b3c1c78b4a97031a4c5c04bcf8d220a845f581bb17ce0ccc826884310061a4c33c889123422c0c5f08b8186ae1f1695d883e8dcf1a445f5865f0dce2e042338b4b072e0d6a373c4650d222fac327835b89ce2f12150c6590a0a050a0ddc1bb0d26))) (q (q (ReplayFast.packedGroup 6 0x16e437a863c85d7301420a8d1a845f000c175822f1a7d0bae1758c77a2ca14a429581ed0b3642d41f28c77241e147a63bc1ed216a17042dc80030c8131968ee8c4a932f0ccc68042eb85d6265c63c9221045e4594339865d17fa0afc63b8035028e3e0c6328ab113da2a4c05284e914d53196117899705d631e4339865d22ca48845fe82bf18ee3e0c01a852f0a5a3e1c632809b021e00a27c3c5290a5628d451e8a49148e1a648bb4f8384020d2a63bc9970ce619748b2822f24420bac5fe82bf18f217242dc822b06952ff663c85c70b9216e401b8151028e08ac5fe8a49145613a47e68a0a97fb47242e385b917c231dc6678bfd0c6610b466584151c6338fc5a64c7786e23e0c63b4c658ce2172433985b90a5e14b411581510136053c87342eb845e45941758c65192618d464b4c6598ca0db46728d2b8c6a33a2175d16504d6265c91086730cba0d2c5a782bf029a03f40a882ea98cb340431a8d0498430ccc5ffc33114912f866608c9b040a2ffa4cbc22f132e47bc8ef91ce932f4594294852f25ee265a552cc15183a0db4610499798f208bc294852f254e0d0c7c391ce86f714a4297803903c63f940d4422f8ae245944cb837b045e14a45eb8571154a000c8f24aa58a5208bc8b2857106f6445c0958be1154a09bc7e04aa58b8216e41f08aa497c309b48b2422fa2ca3194136852b045e2f848b2857106f634ac63293092442445c71885c10b72000c31d92bb23c6035c09392849c634a9c19980031a0908be1bd8c65222e14ac69592210ae245942e086730b72197411791ef254e078c15e8127203a2a96001863a845f08bc295930906f619cc294865d1c620aec64f833d154938c6984837b18ca14ac695922122ca171c33985290b7214b432e8e30845f0634984837b18ca15d429591171a5648848b285c70ce614a42dc852d0cba0ccc1178e3184d60d2c15f8151028e38c471f422f831a14ac69585c90ce614a42dc865d0576335c5528193240e291c071923f045d319663291649a5726d42ba89cc98cb15c44cbc5b90b82265a1bdc5710b7245942e0837b132f000c31e437ba612000c1bd852b262a45942b885b90b8218ec0f48c65132e3412632d2a7195a14d4691899b87b6476a4cbd1650ae216e42e0863b0ce614a4295865d065a0cf4552830b254a40721bdd1650ae216e42e080030c7607a412b9309058a14a4295899713362f345eb857b0afa19ec98c8d2b0aaa32fc16f823b18ca471c6178a3521062114384833f05ea341487a8c4b01ba045408287390e2602ec1bd53198cca19cc335852b0cba0f5482e5315936e15d44e753098a5214ac5ec8be30aea2faa88bc6650ce60bb411c911685d70bac82d52f783c609ac0d452c9a6a62f620a3c52f0a5a051a8b2d16500064b2297ac5290a5616549659164a5b714a4295807100de16628d8c5fd23611a46295852d0d214b267cc8d558a564b220a3c1471aa9473e8e78c92a59714ac69f92c9a58215fc2b98be0a58314a4295934f17ad126e2b9849aa57719cc32e82bf0a5214ac69f8cad19d2312c14a8aa485d71994339823f04760baa63ec0e320b531e66628c8118fa0dac63c52a78a5214bc10c928383c606a28dfc1931485141e0f8827906e20d9c2839052a2cb4594001852917a614ac8df8bdca4f309e434581f10326414c825829aa4bf171c29485b90a5a0f6c926c42d073948fe04d8f9ca44703ac91151bf900a465e2ba8d3ea2cb14a42958594a16b0f8c85d4aa5955e2a742ba8aa49f6f0f847db4833906621022aecff11f3e15726a9ce1d1aa6081471550778bc648f27f1c60d009a011c1fa8fe2905f1a6441746ab8c0e42d2308c6110d561fe27bfc05f00c6133a0a4cfc71efe052247cc67b0baa17fc34b907711f20d7c1b0919691f341dc33d85d50bfe1a5c45b916511f2213a83bc5d50cf641dc91e477f8efe0a7a7aac0391ea9467e1eb92790a7d40ce351835320653f564958929005102b67ea80ac97cf0dbc1b48ecc97cb0b340db4bbd809a4a0a5cfc5f70da92de60d8932493b71abc4ed4b4386a245c2402c80517ce2a9e2828a3f80061baa3c7c6a10f1d201651f8be5100a139c5de4a3f96f204d41a88b9f10963c8c5a19187154e45c451f915f86924c4a5a1c805177a13945a14b9f900a2e7c5de4b7986a220145de8b79108e214c5cfd15f09e62e7a5bcc35121a242445bc480589fe20125bcca3f226e2a9a402c80517ce050426f84dd23761af42de8b9f0cbe2d0c5bc84eb17ca1b541a48a3f068e2a9c1a890bea2cf050426f515f8dbe1a845cf510f8ef646fa7bfc3d5076d36d63528f7e89c71b0c6da84e2a1ab12243508656a17f45c47928eac9f933f2419450bb8a5614a42cd509d8d064b92839c1f106720d447bccf7920e6192488750738dba191c7bc506d867242ea830c5d506663cca3f0c5d50d8d15a638388510fc2211c1ad43858ade15a41c292de9f0f079c0d44f83840a2fda7bfc6051f051b2e365909d0c453cc604380289e3b07c47bf4d5f86a22e16888939725921b1a5a7c1bb007200dc15f4b41837601a401c803700ce4cc24edc1db0ade41842b4409f8be6027a305c6f30c150ab61fa89da837706ec15680029637066c56e480d83362bf20ddd16703751da6021873686570d0c19546938bf23e1a348c3d907690e5e2f690be8467) (ReplayFast.packedGroup 6 0xdee09480490a5214ac0388c97038e07240e68ca3198e34841bd9064992f02dc03880430a5214ac3868c5b2496348263ed28919452c0e1628735160531e6295852d096612e468e91071a312ff616f82c51607485c62e4ad18086073438649978086010465b82df18b9023e0478121190d023e581808f15a2072c02185290a5e1cdc7c390df04023014016870d0e06400c3ae81b3000e024a39bc043194648140bf905e811f2b4439b80370396010c2e385c90a5214bc16682c718ba342402480e31f3a05a40af808f190e308c63890df0242265c915920521452b465688d22932f02ec90a473785ea2ff461f8ca3052a05fc08f91fd0396010c5818d2315a21c0c39b875d040206d44cb8d210aaa346486d83d719492b46294852b077a316c5688d2098b70ef41e290db1a312ff6339865d254e0af48f74bdd8a5214ac9078d2296072c0c6638c8706ce02ec90a8d089607031c6434afb884e4402568c1eb0c6a1662560cf870402024a552c07d0a5614b4922925b1a3610cc21d853d1a3128de06d8c7101be038461f8c5d006e2676024905a9333082487048e583960b340d948e1a44a48a466b48938bfe180c51b46cf8aea15cc40245378c463e543f0453381663e72117cce5058e32f20d6c003035a2f746748367192d06b65ee81ad045e14dc8e4422f835a08bc29985b90cba0cb43678333160914de0d68d05035a14cc11785b90cba14dc3668b048a6f06b411785330a562bec2948af50a6e465c5814537835a4bd431b8571045e14a42998af50d06176c95381c304ae23844728bdd19d232b465f904d1a6607440bf8843108a40a4384853706ee0f1c09080c920bd06b6117852b0a662bec2948af5035a15c4449832d13322c142ed904d1086200c4ce82570c6a487c57f499d8b9216e411785290a662bd44cc8b05035a15c4449832d209a210c814930b031a267411585c70ce202940a784e11c7d267611785290a662bd44cc8b05035a15c4449832d209a210c814930b031a1a0c2958afb11ce2f74339865d13f6265c8d88d6115fe296c5fe82be933306b48498533045e27ec44985710a562bec2948af516061a648b08998932f18d462d4893835a15c411785330a562bec47188e70a522bd45ee85b90cba1b5458285db028e2bac19984e9209a2b04421831d100631e456882570c6a18143118afe835b08bc295853315f614a457a81ad0aea2c0a0d6c22f0a66238c2948af511262c1484989fb132e06b4655819313330d1c52d41ada12614a429792a7154a06b24cbcbdd19ca19cc32e8d01247e0dac66782ba912708bc299852915ea176c3418997065a41344219029261614dc0c68893045e14a457a8bdd0ce619748ea902514b5224e1c4822f0b8e16e40a88c0f085e105c56045338a66266463e800325ea09ac9538bdd0ce619741a582bf029a054407e8b4f0a523454449921a838714ac29781dd0385224e4ce89d711261a0c4484c7d97ba000c8e44be1a14648aa552c5c90b82406c33886730a5614bc2968f4d056a093c12680b302d2058c87349c7806e14bc296808d01ca00a24ccc533068e2a944cc8fe5212614a451a852b147a2f7429781ad193646fc2b9859519c92666294909317ba14bc0d68aa518de336c29991f718fa26647c182571d712666294899d133214bc84981ad17ba08bc2e086710b9219cc29689c719822f84127808502a2053c014816901e133065ee8d2a98fb14a48498bdd0a5e06b464d91bf04ba330462d8bdd1aaa3392637c19b155d316e96d9350954b08bc9ae49c78a5614bc0f081c28a672f744e38cd719da14cc32e909317ba08bc339935d05763e1c63c4533a50614cc62d8bdd19ae4394294815f02d231bc63c8c81154a020411c80bb196602ac391875718fa2a7455891ef0d06327c44890e098fb19cc294852f0cba2d3c15d82bd21be31f2299d28317ba335c11785c90ce614a42dc852b0a5e19741668cb303863d340f08f670576327c68089ed153a2ac42998890a5072f7417b8cd6a1cb012402590e4938f271c91fd23f21260cbc19889eca47f0ccc910c32f1561487e2fe8622a40f3154631855518bd271e117852b0cba2f7433982bb1e9a17042e485290a5e481c0318061008e06a4127909304d63c2c4e386f72595481e19992070cba16e419886d517ba19cc5a7865d22b63e742e385c91492026c90f520797ba19cc5a7865d057a039409fc13f1f3947de17b81931935439662d82cd1965333e7c38cce97bb2f7411790e523b543c687883d1079e34b2878d0f11a6d478e203839ca387059c12a4c45894212ac6224ca5894a347263bc52b0a5e470a632cd190a6a32925eec00323c62f7463b822f0b8216e431e9373025a31928f1cbdd18ee08bc2e085b90262478c09885c10b7214549b9863ea3c74dcc31e4bdd8a5e14a48f181e50352424c63b8bdd0dee34fa5eec52f0a52478c0f281a92126472c1548bdd000647dc1998d04a3ef14a429592c897bb14a42958bdd17a615d440251e3a3ee16e432e86d50dee478a8fbd1e30dee08bc1a3830ea3cb07a49a451e398ee14a469f8d23195a14d49608bd2a37f2f4c8df8aaaa3bf14a429583e323ed4776560819b1695473e6b0932122e145961e6846e845f08bc8b286f51f9a08ba8bbc1ed21693f9637a8fcd8b7219743664f878a5214bc9414f838b82)) (q (ReplayFast.packedGroup 6 0x3f607d80fd0587048c0908ce081fb03f407d87c321e2023c2e385290b7214b416d82c3029649322a6c031005a2fe216dc8e101f50b0e01f8c7518d631a40ec803124f903f607d87c321e2023c2e385290b7214bc07e920d085a42148ed8d9900c601dc0d487e7007e23844cb82db058630ca16dc7410ce6197415f85b9011e03f49d3803b1f3a036c2e39085085a03ec3e1814f0daa1ef42a682da932f30e40a791e891c31e7491547e79852129460847c3819248723dec70d1932238411c8cc485b7171c2e0845d1822310461e8c43086e0b6a3a0c02f006230d218dc741063605ac28b431b808e023c01d85b901fa4e9c7ce86730cba14bc29491db00ee171c84281a9057e497c33880f1029e30e43de831b1a6e129462447bd81f617042dc863f047e23823a0c08f01f6171c29485b90a5a0e74216815111c205bc28b47379a6e489c694431b8a56480c18d86cf0afe2a7a07dc0fb011e30544cd92ad0a2e14140b781ad06a2320a393c5c7210a03f2390c1ed1ed90c6e2958aa1240503ee047831b01f51c7669884371a51117e1aa81ac863714ac2198f75191210dc18d40fb811e14a407d8d99191104fe09e813e81f7023c07d831a88271d8c393440989a612e43a042eb8a5214ac175431b9336322a175c6371e15081e16f8c7681f70e841e0808f01f6081a16dca7906722772161c3dd094a31ca103cc67040e02fc5fb807d082a1ef2103c5c70b8202a4232845d0b7219740a786d5040e24d409e82c2840f053c1998c8081fb14a4296839c81f714a429691e3078202fc23587c30e3e490a074c5291b31023e64380fb1a3e03a463880fd1846023c61f80bb029a052c6788c05040e01f455280938e42024a07dc08f187e03a4638814b05d503a607482db01d203ec07e8c231a3e134c38e86710b8e04d4270808f187e17042dc852b1a36109c22f84390fce2c245ae860302ee05442098409069a33c418d903e8e3b301407e8135146e308c04082eb1a3e134c55291b702750bae60280fd184603a428791f91a360bac68c8533886e446a07ec0e901fa347c16dc5111a4503f607e8d1b19360b6c62e8c79008e023c61f89c718e2498464342db81fa346c023808f187e03a401b80e302d63e7468f807b010a301417580c5012a1c743e5925323f2346207ec0e901f7145469140e9811e30fc01b852f0a5a321c299815119e203a462e8737018e02ec6638c23008e0214014836d01f603f47f38cdc81d3023c61f853301d200dc02480e31f3a02146118997190e02ec5608c711a3a048c0be87450e3e43cc0748d1f08760b6a299cac1190e023c61f8037180a030439b8c5d01c626740478c3f190e3014060873718ba038c01b80470a651cde5608c7101d2321c68e873724c12b0668e8c870246023c61f8319029a052c6118cf1180a02ec103807d23d9265e2898d2281d334746438123011e30fc68d80c9132e31c418c814b1846301417580e92515265e6438d1b0192145c68e81230a5614b40be87450e3e140c1dd8d192486308c0b58c5d096a498239bc4b505b51cd60308063217519ae0718f9c8633011c4e342dba6323462103c2010412081c6518f87198d0b0e297852d006a3cc2154c0bb2455023e64382a919ba0d9c1b88d09198e08e40478cb68553348c154851519490aa601782a9196e010c65682c3198e0724643811d1a362c0c16d87110e461dd41b78201063233c460285c70b72109c0a7910118e248ac61143198a5214bc10082052212328a161cc870cd6308c1618c0500fa0c641548cb7195a010c16d9003005e04745608ca3038e49f2161c66b18460aa465b8cad00860b6c01785290a5e437c65181c70586053c6388081190e047494742c38a5e14a486f8ca30cd607a41548cb706321d5439580f30b821724339865d19e20b0414b921104021cd40438c7101be03e408a8c5d0586095239ac5c70b72109c9c747258b8e16e410f8afa8cd70aa465b8cad0cd60b6c643811d1946071c11f8d090e6e0b141678c5d0d2304a49b9466b808e07a418c90030a5214bc01c91cb0352437c1468201180a44b4904811518e2488c62e42a985b6346c15480cb017e331c11d8c2285b70ef462d42a9855231dc16f8c5d022a265c162802f0e261ce490b42a98a5214bc33587390e4a0aa4663823b1846499c0578c05086610dc86f8d1919461a440e98d20855331dc16d8d090a52073c6518f7105520d8467843198e6a0c64335cbfd18ed0c660178cb700860c6462e811517ba31f4386866b195b326c68d466b8632317406e866b0e6a0f841ea8cad1a39326e0648c868cd70c6462e873501ba1994339866b0a56197464d8d1d20ba32b691b8d1899370c6462e87350e3231e42878d1e98fb14ac29683bd18b645dc69083c5076e346262dc5290a5631f218ccc5b0632331a64bc0b924cd316e62d8d090b82172412b8169049d31f6925903098b70d342e085c906320932581c5290a56187430f85951a410c660949373196e0c64581437b819205f218cc319023a321a18cc2dd1a120b143af802f0a5214bc5ee837b1a42316c56881b302fe328c01c91cb055233c418c8c23017a02e464b43198092488c18c8c7086f70dec0948049058a010c3af8c7d03da14a4297803900f242d41de8d1b0e1a03140658c97980a437c6634bdd839207346638bdd1a41) (q (ReplayFast.packedGroup 6 0xeae2778f05028601e4150835909ee24841c7892500760eac25884cf125a166c2ba8ef887571fbc4964359806e00d42728ffd12f90a861ab801309de44ec30a8f0903824b8415080b51e7a3f1c12581f70c6e09ca18cc38f1e3d0bae3478616845f0d1c0e142138f2245c2103c34902f1070e0dd8283254905e60fb85f72415054e02580470b9a170c12a4143808e0124277835702f104fe06883d5089a1212082c19501fb1cbc10940df889a41e2059c4ef0dd5015602a8ef1086e3baa02ac43b08723ba2027cc45011d00462e385b9085d003602a808f018202ec335801123fe2fbc175823b181e2fec0a18c0706fa15540068bf3009e2fd407080b3075e11848f340b38286301c25c84b5181a143c605404f811e050c603837d063205945f88c0d097249dc38c400d8182004433591ff05d6303c05d8bef04762fec0a18c070aaa013c02392230019013e04785290a5600e44c2853517f10036006803701fa004406080bb01662fba006c0c100222fd433580bb17de08ec5fd91ff05d6303c0a18c070aaa011c04786650b8214a42958153254e2fe429a800d130a08fc7ce8c0302d6043c376845f15d9003600880c10cd602ec5f7823b17f62fe40bf808f23fe0bac6078bf101be050c603855506fa013c02a803300f6003437f87b50e8605ac22883af027613c4606401181920044335808f0f860e243928cf7047e0d8c68640118a5e19ac29490df0176023c1758011185a305c29a9319184a04fc0828c29045e012c11c8359040e30740e186b516d60ea45c843599852023c2538c11215605c2117c0bb0022041498c8c25011e19ac1758c2d0a5e14a486f8c170a6a30642aa81c303d214bc29490df0b821724339865d185e18e43fb91e521de424c12a83590ded070e6148c2d0a5214ac60e86b51791041605d801126323094047866b05d630b4297852921be305c29a8035016e14ac1f081c31826041460c8555130e3eac88b8c1d059a2bb20e1c3e1027e023c05d8011263230941be866b05d630b4297852921be305c29a803500aa02dc332852b009204ac7d58079183a077460c855516ce014c3d38ae3080e1214287860b0f6630ac0d684f7075d014e0bf805500a61d8c3ad87e9036e48c417d8588827f004498c85c10b8e118c2878035002214bc335852921be02ec60b9319027e01242198c25011e0bac61680b7185211d40e18c1903ba01e409384a71821070e047853508a21eb43aa9231051a129c7bb8c10827f10cc05d8c25011e19ac1758c2d0a6a14a42958c130386018c1f08c29096a2e3c2aa8c19047204fc0b841c38176304c047866b05d630b429a80b70a5214ac1178c29096a2e3c4a185551832070c0ee84a7222e01e40968c10845f02ec609808f0a6a19ac02980b70a5214ac0828c1908a215543d989870ec63eac88e8c1c820b012c0e18fab222d014602880550209050e226853c802300440238035010a04f47ce4011808e00d40428f9d0cd608ec175852f0a52437c0278665002202d411f822f0a7a0eac0b584e3028632841a881ac8757036c04785c70ce2313c6298c5518be481c0bf837d229e13841d5875e8a7b14ac296853c89c7023c1178535010a02d433580350476199433886730a5214ac32e80fd02d6138c0a19319035a15346238c3718822d442aa8baa845f19ac042823f0022011c01a8f9d01b608ec175852f0a52437c028805318c632f46558d1101fa312469f86390e4e03e4394872d0eba1d6494490e1045e08048f24727989214bc29490df19560a5c8ea87f71a010eae04780330a5214ac0bf85350df604e45d542eb87c60baa082c3ab020d00463358085008e00d47ce86710ce6040c078823f0e4e036c335823b008e014405b81052632004416782cd1a16336c91b81e9025a3edc687401181b632d465c82c9246e32bc65d81e900211c9e335823f02a2011c11d852f0a52437c029873b0ec61c9c3a08cb506c632ca3a0c52f0a52437c01a8053016e0b3c1668ca119b605fc0f491df025a06d403c8d1107aa155468547278ec61c9c1b18ca1251232d2393ccb32512327a38ece5b02090eae39c87af075519ae06380c91996023c2508ccd0a2a33422a6c4ab011d11ae1e0871281d30f14389408f811e4ab407443d3a4c61c320d9c00703650e760f6880685b707640e98cdf23f6329a161c5290a5615fc2bb898681fb012433540e9811e14a4296926d011e266c07440fb8246045c63040e981f6023c87887bd058603f43e1871d05b630a460b80e9024600c40e9805b0f96309c3de87270a5214b48ed807107a60e74203846f08d61874139899c85b703ec047803b0a5216e4297852d05b6048c906811718c2038c0248029274e0e7216dc71d01f6023c3de82c301fa1f0c878803b05b6153464c81d3009604fc634454d811e1ef4161854d007e49f407d454d80621d042a6814b18d11c7607d80fd0f86023c6168d37024605f43a2871f23b602bc1e9871c933b187c60d84371991265e12a82df02e11f9e0228043197103f607e808f0a3e476c03a87bd0a2e16e433285c10ce61f9c31f823b26e608fc0b582f28fcf16e418b92d10637450437b40fd811e1ef4161831b01f91ef603b91da8587171c294852f0a5a06a4842839c81fb03ec3e182c321e2023c07e8c2d183a305c0ec803124fa03a602280e91849) (ReplayFast.packedGroup 6 0x4a5c42180131006188c2b8857f0a960d4c466422f828605e40e1867b0bf217cc8d3817909d623d2103c47510dd070e0bc86850286019c032806900d6070c43f833f210620ec7878f41040e004c1ad4207828605e434281c310fe178c97288d4838705e43428035007207dc7f788050baa070c27586c7120a0cb48de41c382f23fbc40285d5028617fc0fb806700ca01a403588431076200c787932711aa004c7f88bcf13520d349734179845e0d64103835902f208bc0e182a105d6050c01a80391156217444c81f71fde17e411588b104ae0ffa0e1c35905d608bc0bc814303860d14432886f033a166443082f504a10d661178179028600d401c803b1392243444381f71fde17e411589bd04ae0d6445e909913260ffe1a8915886b30ffc0a1422f828608bc4e4806700ca00dc01a806900d60d641a88013219e212c7919091026a05521ffc179121a272436b8067006e00ec034828d06060c5c1ff8fbd0ded08be0bc84510a9a01a4033822f051a0c5c0c98037007200ec181853c8a9b08bc0a1890506a24bbc7de8804845f08bc4829187116908be33e81430d2e019c032806900d6153444c819d06a2231c00982830dbe2d3c42682f50fe21ae4831822e8a9b177c29081f10a9a050c0ce85f50d2e019c0328035007601a4035889506a2004c36f842f109e0fa41fa88090c0e226a2a6c1430ab22d045a782f50a9915660dd819d04ea0a0c2ac45998376050c0ce854d168209d42acc351106a4604468454d82860d44034806700ca01ac009867d02861a5c36f92f3109a1fc435c90630ae244ec7de89a088a30bac0bc88f508a2461c455445185d62634150d1c1028508be2b8913b11f905e62a6822f05d605e4150898c82f308bc0a180350072156446a845110fe07dc7f7880502f217dc11583450bfe0cb412b9239116911462ac822f071e01a40338315007200ec2cc8451116a064c7354599806e00e42e44559845e050c2ac819b0d1220c44684559871e01a4033822f062a00ec7f785590b3221822acc06900ce08bc18a8037007215642e4c347057115661c7806900ce0c5401d8559112a166617e86f51d79156601c803b032610e4735454f86a24bc2117c1430a9e08bc2ac84e5238222922acc4e512dd081e103887e8a9f01a4033806500d6004c27f854f006a00ec2ac84ab1ace3bdc20a85991df9156601b80350076376420b8d488a9f00dc01d854e8a9b27242ac854c8a9f12842528dd88a9b153c034806700ca01ac2a680130076105c20a85c9099e3bea2e4c5991dee144c77745998a2a1444778454f9392153c2acc4c512a9153e033806b006a00ec2a784cf1ac9153e033806b006e00d425584cf1a8d15361ac89c88a7b37042558e6a89c701047e8449f86a60bf41b9449b8bce153a24ac521202511d67f7898888bf104494541c383864bf2228c439116a0bdc46a443985fa0c0c44a43b38bf208aa0a1caa70006050c21c834713a6019401b803b00d213ac48a83431f7a223c1d989c304e609748464439800601a40338aa7139a230c18b8303006e00ec1ffcdcd09563af20a1c003154e050c0e188c3065e230c4e6806700d20c5c1818eb2876f0c0c6e543b380ce01ac26743ab87523df21acc19b11b50a860cd88cd05d6236a128c283169d0696414849f0e9d050e471819b1399024e03e80b90126499a009c14300f200d401d84ef1e0a09440d282a100260d6421583ab076608cc4be43b3806a00ec21584f7046624721acc91509e613dc478864f11d1004e0a1807904a20694150801309de3c141ac891509e613dc47888e90dd20ffc1db4359828601e412881a50542004c2778f0506b24b841d983ab0b3210e4228845f09ee24942b9892888bf270c2b989b488a300dc01d8451126e26d41d48ddd09563bb2228c4ef09ee315c48e44399f8213dc490435986ae050c03c801309de02d41fa814903821142150c4ef1e0a23b4150835907ff167c89d43d59ac20cd49a14359802613bc1ac83f502910d6627783ab18ae24ea150c035007610ac1d58233127506961288357028601e401c803b09de3c1417582a112b623b44aa85f1034a152c8a48571113e253c1ac89450b3a180c7f785591e4221a21acc5f1034a00e401d914906ae0c5c41f42a1828601e41288357002613bc1ac84f309ee0a8489d81c125c2162c79e80b508710a861ea803900761674150854b0be223a21eac5e7034a197c150891d211623a21acc035007200ec2778f05122a17c40d2854b0cbe27341ac859d08560eac845897c86b319841ab8f09107e43341d08cd884a30d5c0a18079002613bc128835907aa02d41ff8149227607042c584519e7a10e612581f704e50f5617583d509d625521eac2eb09de3c141ea84eb13a50f5617584f709d624c21d5c3ab09e613c449b43ab8872256a1acc45105d613bc782835913a6139c4be435985d613cc2758974854302d4009803900760edc0a490450b7a16742a5425186ae050c03c801309de3c1415083b706b20f541d5861b016a4a44128825708a213cc4af8963208a180c24d896888a3139449d43ab87aa13bc782814300f20d641d5893b087313d448c43d589de050c03c82a100260edc37483ab123224fc4a283eb071e17741ea8fef10d207c43ef87ed208e253a1eac945127e2464203803b090a16644a484670929)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c38e479d81721e7464b43b1816a05ca0ffc613258e0ec405a835704aa07fc0fe82890052043c06c487f83e217fc12e92a3268121ce07982f5057921c604480a68e8715847a645078d16064c28387430cd60da494d87768fab0354242477f9a9a35bc25a8d6a89070f6c24244678906147a1f5c3eb0bae119c20c46eba3663e7c7b546538c060ea427b87d481cf039c9ad42998efe26b401882991366194c45692d1226e17a4438899f03e20cc42f885ff2545194e14c89b32382269a14cc653115a21fc14c46538efe26b4329898f130600c40dd91370dde21c44cf89a70662097437542998efe26b4329898f130600c4019802f04f20cbc14c877d20523c7c43988710ba64b344cf46538efe26b40188033005e0cb41a38349115a21c413c81f110f226cc43f82990efa40a43b68f1f0be2260c329899e90ff0c0c4d3487983e209e40168031005e2d0c1a8878d0f161db43bd8211053e191c8884873806200cc345853a90af0a7c82582108eff1dfc438833f0efe21c42f1802d006243b4421876d03e208423bfc031005e0ccc42b88ad0d0e09e43bf887290af0ccc43c8857130521e62ed904d204621fa42bc85703f621e2439c33d0d0e00cc04786c70fc217844cf88fb239a21ca43fc03100661a0c29d487989d623ea439c4e712c121be166862690d3484414b87590e5a03e2009c0131f6d051e009814690cb004c5de428980260a22326c0130c9911fe009847e90c3004c762485d80264c0a41ac013260d20c6009901c83f7004c0fd428780260a1a412c0131f55157e009855e8fef004c82a47ef80263ed23f4c0131f4d1f7e00988248fbb004c7af47cb80263d8a014c013005101e6009807880d31f2c20b80688f9735642078d568f87358c1028e728f7b004c1f08f2e834701dc211924103460e7a235c04508d5025e0e780968f5f030496945078662141a3b4c0310ed11eb62ff8fec8dd3177c37447918bb642723a1c33524f10e162e183848c2f0cd430b45dd8cfa177207cc11501f11d0619f90768e77071c944472f83762c52394c1bb22b50aee0dd82ba858306ec16042bd83760af2393c1bb225d1c960dd8d3c8dff17ac53846ed8bce3b9a375c67d1d2d1ba619792e88ce706ec812466b84f22a6a327c68b1745185e34591ea8c1716f495441458d0205120bdc14102f517c62ec91928bbb1a5c97945c986a64c3a2ccd213011d15661bf91268a9b1bcc3ee454b8f3a491207cc0dd01f115061c1926c8a7f14fc2b1905c8a7f06ec2a043938026086c86f808707264e3a235c0c908d514f672183671d65127e3828f2304f244f42d3832289331a846af44978b6e16f422e4475809a011c0248d75086e37a2228cf89259e069a21cc5ef25a110ae09181210d7504160bf8104857f06ec15f43ff8b1e40221fdc01321850f5625c9260812f081404b8007032d0f4e01683d286b302ec470434582fe48c42ba81b6868304bc93542eb80e201bc2ce42a18026157c31b8596845745348a184290456150c958428f8d2e1a7c5db427d878e0f3c77642518d160cd40f883d517460d948e741ab835639341b28e3a83570dc475a41858bee089c1168185035508be71a8d81086e38ca103c013009240820e1c0bf086e02ba0d2c02107f638349d341798a7e467c22680eb089205da0a1ce991ab60824733413386063b22035c68b216d015602a8d9d1b3e10d46cd4069882a3a72033c3391ef1019619e8f84807709dc24a40398d460ccc91740379e221b8201ac5ff0c4500ae2ff8fa2802700ac0a18179038619ec0338065006a00ec034806b006e004c01c90b310763c3c7eb86ab026615c489d89a1124a10ac27588fc8267050c0bc81c30d2e00e442087f1108640a4015867b034a475c6d84037805605e40d28143038600dc97c8843108240a43f884eb118e04cc89988d0826700ec2738233119500de0d28179067e070c17e81c3005605e40a1904d10821fc434b81a50a4204cc33d86bb0fc600dc8088275040e2d3c44f420780ce01a418a403780ce00dc01d80690932125c18a8dc882673c841a082fb04ee45a201cc179034a178c0e1867b210100ae0d2814302f2070c33d806700ca01a4035908310763c3c015801306a2433a015c14302f2070c0d2867b2106211438488410fe21e1419f85e30d2e00ac103803905fa0d4c3e98133093e3ecc1ba83d10246075c12d858704fa2004020805a807300e401d88cd11a2179c2a591490ae210e435c4207828605e40e181a50cf6420c41d85ff247506960bc81c30cf6050c01c803b034a08bc8d388f910de15c42a585f1040d08be0d2814302f2070c33d869700ce019401c803b00d201ac43c822f04a221bc2a591490ae2162c42e88730606480435c88611052004c8d24251828605e40e1806700ca01a4035825100264012128c1a50386066c430422f834a21e40bc85eb040f13ac43241a582f23fbc11781a50bf213ac48041a59fde08bc0a186d702f21b1437b81f7038619ec34b806700ca00d401c806900d608ac9058257065a0694103859f209a20ec4228f0f0e12127c468801322763fc44d041a580ce00dc01c803b00d2152c84c8571062e22c41818dcd0d72339c75e8e6f051e0692117c1f7028605e40e1867b0d2e019c0328035007200ec034806b0bfe1754117822b2416095c19687e11f0a) (ReplayFast.packedGroup 6 0x17fc83943618bc641ca1afcbcb06c20d7c7104bcb9c5e0dac712487181aa21c25e4c3f10fb64f1259ec5bd0b861902239c60d08e62cf481b4aff900a066c57f4ab7833a2ada5b3c60916ce3d3a5dec08f082e103c60442e986ae0ba25dbc69706a209e49ec8f12975704c47f3424d83ee471c307824c96d7178c5b54ba38c0e4a5a5c7c3e507c218fa5b5c1f11f910ff65e183fd178d2d9e1f283e10c8528be1ee8a2e969f0bf41818a4c8a6736e45f54411882214ca5a0c60308012cf611b845c9663211c94f4b1584da09bc03c4b038d3e41ac7f840b18c1e02c485e4afb964e0e3c5d54ad78bd648d2560cac108592b3610f8e9295830fdc8154241846a09042e741a581020692553d00d11d92a963d583ae83b7076c1a18f7091fb074c0ec88fd1ee2398a083c7450e8e1ccc8019125020d280e07091e68a97280c21441a58192152a04ec09d034928de12b8a369277176c49d440b8bae102a43cc33b10f1042608a810892eb07544ba492d818e24b2550c1c7256d0ab630682ac8d971a3c365464d86ae19321a2c1cd068908ae2f9822a87a703041e948618d862182126c1e10499093e2db85bf049d2a6e74d8df305923a3a4a2c1ab12890ed61eb83b48e3b020438e4a03a0e20f74501882293f7066c4fd4a378b86173480d498d931a28da516d32b145a13d42798b54945b41d45b048e19f1e3e4c01a44159aba105420b8eb684d328b4470426784d2099c03c4a95a2a618922e9c5d30bb22072538c151126d28de59e8b34946b2c242738b1294630f845184a33865e29e22b9c573103928c6068848491e310d44784a2f87c210a2516c415081e353a153c2a703ce44c2510c0bb0182351250bce0f06b23642501c4290bea41c421683f70735258e4b18156845b17e41164983814205624b1c155014a0d2a4a4c949130500763258aa9003a040249bc93712c527ce6e384ab1d3d1cfe167862682771cfc09d49e392623a8a4eecdbf06e237324edcf531c55274e2fa842c800f04640034087810e029a4e6c5b90b8e109a4e4c3651c45271e14382bc9387038c9cf4007859a001a4cec27d133a49f2038c077137901b6038806d099d26f603984ce936b04ac48e49b383d623424c6c57f0aee2cc24adc95b131926b61eb83b893530bdc56649a783e247d24d0c5210a462f324cfcdf51d560b3c73d47018c3a1c042bf8a94933b0f2c1e28ee8843f055410f8156933744d48b18bca932747bc0f1821920f619da4c6c11f1b5a04646d949898b7e402a4c2c0c90082045c943927a84fb03240be87490e961c44235827c9293031c4a44983925a25224bec0c90176364a4adc11d12b524b6065892c92eb07440ec8e6492df1d540cc49698096077403c494f8192253a08fc11f023a04546f248d1808e2342007c00f014d258e7158e9906da3a3a4b0c9611e060f1477f4961879e0f0478040c592c2258c06280bf1a81258e6a880b91b09258606080c90176350a4afc1170f39256e09081171b5d255602380cd00f1253e05d8da49293389c6bf8d8e92430f6c49045378baa19ec29b49459d1e38ac1b38e9a92430354490493f8b76172c216493ba09a1a0c87c493784ae24da3fcc6150ff124de82b836f06d638ea498cec306e23962496c0bd1b0924a62119246924b04a495f45738afe15cc51c401d803a029a084c0dd021124860078f4881d30114074491d81d6044248cc5eb2059245640b8b60921b38e4714836b1c8124160dd82a70ced240610d938e91fb23f448081d7039239f2480c8fd1cea073474648fd839607640ea8e768f870b749b64203840610542078d6884073bd420b8d6c8287050c10187c287470e8c21e48fb8c0a45e247cc1bb0a561abc8ba48f58a5217cc2e7406783e2019a152c1bb0549004e023801291e30f0492a42b183b200bc08f82b0830f150c0c385410ced18de068804702620fea11ec0d70c6e0f8c2424215830608f402583df0a86076c10a87e9249d23b606e91e6893309e41978687093123a68bd861f0dd5238e78c8375022e048c25e481f8326414c81a8e868fa30ea440f87d11ef9238672784171aa1236e13c827b14b52356351869f0d422b5a468c0cf00f123362ff93c691970fd4309845c83c3012c0f0807888c716f42db8047009a118a463c6890d1a2a7229cc6890a711fce03587f31e3d230e7078e170c3e386240ec8bd146a28c440e819d06ae27ca45ac687066e1ffa40ec81d1466230c40e8a3309d63b94501481d903a0d1c4f188bd146a4704518481d917a28d440e8a031462461c8e089e2903b20742728a20903b28c433f88bd146a1a5c45a88c711964e3440e8d1313c613bc13c86df142e4e5442648cb918e28c445e8a350dea28bc8e088b713c6213414192d10fe216dc50b87e3105a0bd42bb82bb13b628b2463c8bd06a228d2461c4e7144122f68a0848e916b27cc0cd8a309163186c79c48ad84f20cbc19148aba53a4c9a128c27904a1229633e87a90fe214e435c818d05ea0aea17dc2fb0d3a1aea205c5ff03e209741a88331247621fc88a88110815227e346827921a905260a487ef86ae17343f781bd1e79226e3fc89aa892b09e424a48998b16151a0ffc1c103fd22561a886dd1e4a4342447c6890d1a2a62443c02d01861c4a24fc337093d1c76070813a80170a0c15d40078392002c39180ab000a)) (q (ReplayFast.packedGroup 6 0x100c3ef4529901a2012182c699060a15f435c44db833a2aea254cbc1033a2b9223dd16d17c511b634b86b888b31a5c4194435a7162faa20dcc5f149d0f9e1978af6877313cc5f743b59e0e0ee216dc6f5275102e604880b885870ccc3c441ad865e2eda0a3c33110fd03ee0918c08811f106c60a406787b214fa027c5e300cd00465528702801b00340278f7f011e14a432e80fb08fa0044275838f1606265207dc735009a012c04786650b821cdc63982c30942349444d404f801a3dfc0478389139a03ec008c04d0e6a3144025852b121223fc2628d24801b023c1c485290b7214ac32e800d0daa3f345818595035a1454639804f05b600440a342db809e023c250841702a2302a0d6c00d1f9a197458185b90daa424c0d6851105b6023c1c489cd028e103c5de84ab02a2310a16dc52b0a5216540478389139a17042e38d3105b647e422c42db898614ac29683b5011e103c29585290b2a34ec694843509522c445878b0d0ef227f20d6c08f001a14ac294865d16061654638808f071227340a380fb894231d2006c00d01f6145404784ab189604bc95e400d81f614ac296910705b6023c1c489cd01f617042e385290b7214ac0068c931916322420781470c76144422c8c91086a2c3458585751621051e2958529131a2ccc3678b3a801b171c2e0814708b219c426d851b05b6023c1c489cd07ce166437981ad001a103c69784eb1f4900362e082db0b8e19c40a384db011e0e244e683e70b32146c3798459001a34bc0d6808f0a5214ac5168fa509ce2bec2ba8b24801b023c1c489cd05b6051c1f385b90b82171c33884db0b3218fc28d86f30c3a1164006903108de1f1c3d2861d0a5214bc23692a71f0e437c1cb446d835a171c33884db011e0e24294846d1a4e31945a88b2488db171c33884db011e0df423d8ae3195228b421a857508d90f9e2e385c108b219c426d808f071227346988d291a76103c21a8a34828f0b6c2e085b901f6144431d808f071227340a385991f310b6e07d83e5137a42ea07dc08f18c231ac37980fb0a2611f423b863918f2171c33884db035a023c294852b095212846668d3506d20dc45168fa5169e139c3018afa81f703ec28b852b0a5a30da07dc08f18f2023c1c48c6118d618740278c7707ce16e42e0863f01f6049c58a40fb8fce303407d8c73001a023c019838902fa26743a582db0f6211be207846e98ef023c294852b241e31dc63cc4a1191d31de04784a1199a0dbc1b88cfb18ce338263ac40f1a5930de28183ba8b3314a42958c370b3213ac2738b2498e7023c638c4a11a6d31ae18d8c6198c2023a39bc735009a0124294852b1296262c4d286cf0e6d31a606b83e11049319e0f690f498c3128469c401182a20042612c4f709e6247a3f3cc2504761f9a628c08f0a5223bc1c7894298830aac9c049fb86660cbc88140fb81f627ea612c045007e3092606c08f078e0f2469649fb991e046c628479f93f6291a236c3c1075a1e7c2364bf597ea2d325fecc0d18122ff471b4b4f8d2e463435d447b878e11ec237499f839a03a2164c02f0066376a163c2c7133e37fc1668e7e858f267c16482c71be126a662089a909ea4d724d4cc61169e26a262dcc5b151d30360918c0c98c70d4c35190152141293e52782fd150531865a78a7698bf0bdc1818ada98bb064c2ef821095ef1a5c181827906a246747fa43ab8d4a0eaa3fdc675090e0ea4352850b0ff62bda62dc19b14a10bee34082fa98ab19ec8d74bef891a2fba629cc5309ea13cc5a94c5396be13dc5c348e987e223a23edc48d0fb531066208a5105fa2a3a3fcc6a10ff11aa633d8687150500ee354803a96f30ea43df87fd08862de46da4c4186063102627c26b0c1e284a624c4d91e763efa3fcc6a30ff1311e2bf881c95a72b4c0cd8b88912b17fc44a4c4597022f12620ca8f05ee2b9a581c5e90dea1b32126c6a106a23ab4126884a833f148c58141538b8617341ab819f265e0d5c36081528faf45fc312809107d21f5a0cfc357033e054a61fcb1b174930f61a8901898730a0c15f4c3793364e0a61ac19b156930ce33d86b6985f04a407647f98d2e2b6a0ffc6af0ff207fa202cf09080a433252cca59033a2ab2616c3a91edd30ae5228c29833a27e25b9d1d116fd0ee67b283b8833f067c3604ac995922dca613c615037e15ba5eec68123112bde57b8db4880b040c86b4153880a100c0a98028849b12245ee414983fe0522058c35704d602c41264c23a09a1b1c2f1881c8a6f15dc29b4539831a14e260ec68721491f6e1f887da96cf2d9c3204bdd8d1a2f7260dc6a904f640424e4c60f04d64c72486c35123a61b8247ec8fd121917262e482f71fe9001e05e800692eb16f42e1863a8b2725d42c98e6d039e3a3247ec9c91d5e0dc474a40b9944202e46c3459383ae23f22c8c5930b2201e260cc585071a24ea60bc3db211130561ed936698270a0c15e49c986de0db4745435f86be38f44e48e2c97cf2f9c74c83631d351c7638e91b721e530463d89164981f12ac6f14c0d823604946f24c098242045c6fd4ad792320e7456b4c079c3e3952602c3db085d300e0dd917497fb04646f64bfb8cbe2e7a57cc19b15f12fe633e8bf297ef1a045f94bf59692067455f4bf38d2e455435c4bf194ce15d45314bef8bfe4d3426c4bdd84f20cbc8a34bcb8baa) (ReplayFast.packedGroup 6 0x1ec6c88117025e052c0098d5b038a00b406087af0e96037c75084b901d2041c1cf8ea880f7045c05d92e30e8a1d1c38f900300f6356c03e928b24ba4944203843b1d3e4994750407b822e4b8c3a287330296371c38c89f309724abc75040519c56045c751851b06f61d143a3873320061cac0288e0f02ca36449468d5b0296053c6e38e9901ba03e490b9219051a0a5c1628e8f1cce04c441340519c563a8c0649233201e3644162851b020605bc74d8a9b059e04c473c81df0629002670780e11c56143c75384d30012356c3d7807f02750026287810319a600240ba8173048a092417840099c56383c2878ea701aa0f8408b800908ee0144053802100f6495c2048ea080a338ac70783e10a1e3a9c004847701aa040c028810507aa3a844329079025e27ca082c2011c1e38ac05d89051b2204bc0988dc702ae3a3c0ba8247044639e40828e6680a3143c7078e2b02060c4c0ba400989a61f54219800907aa1c74750844d1b21002607081170176364409f8ea10972102400480508627143c75384770bda0ffc4d68ea107aa12e405d889b029236441cf939283670f6c0d98d5b0846052c2248ea1096a052427584e521124d9c84f84e120e22e2a0d9c1230626383c0b281b28627048c060817d09423a7c3a2873300fe0c4c6f980e1246e3a84224c44920f10c4e091817d0e8a1c7c0b580ab1b2106ce3ce8d9082f312946e3416382620f840bc80b7018202ec48287dd1ab636440f28e790296053c0ae81631cce371c74c8df31d360a5c39f417987c223b46f9815f02c205747538d9112121d1438f83131cf202ac03e80af1ab610ec06a8ea1040e05e40e282c5036524260be811d17ce05346e348ed826204f408081171b8e143c753817d13e61d1439988ed097215647504905819202ec75180131b21226e05d82491b21113e27284eb17610e7e0f581ed073e3a7c20b8d5b14e227ca1cfc40700e601bc0308077073e1644227807324d5113e037844e8fbf1f7c75f47c798de296a3c0c32d262519063078831162a1902385c0c9137506ce38f875d036602aa367cd8d059a35ea183c42b060e0dd21d2c3a50af643a2365c6cb0d2e0d443678303065e09e4340919d170a1ddc3ca8a2925d60dcc2fc80a503ee2dda367ca9106a219ec19986970c322a344f080a521d629bc3038f850bb62a2423e826b04551b2e1a885f50d964b3c052834923822a2436790af15191b3e864915108ca4532365d1c113c11ab634b8b43211e4302227c51f0a320f8c2278484841b178c43892d90419199662a87408be3102c2f845fd9e823c3c19984f506b50c8619084d88bbb1db440186ca8b7b02ec064843e8a6f17f429b44bf8de2123a0bbc177068e0d440a486a1097e1774367913725a210e42de85d10bd21ab433286de8d5b28140f88331166621344258f230d591b3e0bb870b0bba05dc1a3835102921a8459484f30dbe21344258f2325a210e489b85d11666281419881f10d5b0c8c13a88a5100917760bb83510292177489b870b0d422ca450284f30dbe21344258f2320722aec9688439100a16dc599857526662cea2eec17706a244dc96884390b6e16f42f485dd0ccb13bc8b345dd940a05243508b330dbe21344258f23212204d42708667100a1b3c83e8b3a897f17740bb83510292122489b8439097e311c50344bf8d423e3c429870910963c8c426850b109e200c3b6833104ba17c41b989070d6a12fa2eec1490d420d447c7884d0fe2213c4018177005644dc4168a0682ef0d440a481770bba29943328a668be317fc2ec833103e2051c12e90910be20dcc312837703a20f3c09083d28ccb1a847c7884d0fe20674525882d0ae215dc89d8a628bbb05dc1a8814914ce1bd458190710cb229842ee90cf0a9e21345f891568bbb13cc5ac8a5e8a9f433c9c4884c82ef0d44332814982ee2c8c1a88149164205dc591854f0dea2c742ff8b1f116e213c40185dd14ba44dc21c89ff273a2c622eec1491642153c58f86f5163a05dc59188b7109a1fc43bd86970d020c0c86085dd0ae22c647c4818d0cd5153e0bb8b2302922c8458f864b14ba2aa483889ff0a9e2c6230cc67b0d2e47c20a4c8bd1646052455a85098d0a00e20a4c3570292139c58b44039462132c3e34177963e18648a086ad1869052647784ff028220d40bb817509be16f42e685c308063ddc96881491641100e56687808293052458393bb1646181c477883508060d0c1b089fe880713fc0a0817702b24c5c88041498a1223bc0a0910d080612440a4487f86a22cba209c413192d21c62f186c69073066c52a48338d424104279848d107120360d68a968fcf29842058a9c8d9717c40c686ca8fbf12d42598ec08f9317842ed8b328f8f03b40b9478995d2066c5e1473783764bea39ac19b15851bce7718edd094e374a33bc5e30bc22802338c3510ccb0cbc44f400d801a30ba32ec00d120911ce00684728c73003443845cf801a300a120c00d048103b600680ec854b00341524215801a08520c3c00d030d039e00680e685c3003417045c7801a45ca044c00d0111111e0068446846f003411b45c5801a4922178c00d05e1170600685ce8b7f003433b45b98bc6178450545998952201229fc0c926c914be3038ffe8a5b16fc2e2863a8a572f7c1d48ba485a7183c16944cd8f921332201c021004e))) (q (q (ReplayFast.packedGroup 6 0xd8446288970462181c17e803686c343044158f2311590c4e026804b25890aae308804d0096273c30382ab13961bd440282db22ba15b42b588d70cb216dc84a92d105e3220c97680de85b7201403080630ae2167c9678883059f48ec408802a855718444e7804d00961b1437b82192766235c2c5879113210a5e02f804d008e0124030828d06060c5c6fc8df7086e35da149c4c5128d0a464eb824989ce2602122c04d008e01247048d79086e381a0fac047009207d2118c85f04ba22ca10ec05f00c6133c28b4219809a012c30492c68413181c1b041b382b24ed40ad41a78de2421a0d2c2fd05ee037a0bcc3731f763c5a0b1c0d5014d050e1c0909882770c0c33d869b0666127c3cb882b060e0dcc1ba90c11e26031c1e88eb08233131c93e41078a1a1b5c51f40a993f60cb427f881b02824c040ab866709221af426f93811eee04049ad860b07d205d40b9812d0a32145c1a680a9225211940bd8c270006235408381190f8213dc19e8c3e82330cf45b9410782821af427f881b09220cb40ab935b02021464096817b0006121c06f81070cfe29e45268dc514d9041e083832d0282046427b83331509046627f883502ae008c7bb810102ea05cc096823f11f9041e19988c081bf041c55680df16b22a3c8388aa9153227a429085df03e204642818505150629dc55783f106a2181c78d8eac8233037c0838aad155227a40f890711532177c290840d0da60cb45ac8a8f09ca299c16d9027100a29dc30083f1101245fc3c68aaf2072203c52b410789ce2a3c27f8c570db1037e0838a8f01be3f2a084c78d109e373a083c003020e2ab406f8a670bc222e4206833306a2218453b860715061a843428f8481bf037c00141078dea201427e8aaf01be299c20589e901d3436484a40df8dae03a437b8109020e27a454780df06922fea074c0e91dca2a3a074c6f5155a03a44f485e3067e3ccc41d85fd063a29da084c40d020a2012083c0e913d2103437a86f1100a2abc082c5ff0bb209740f8923b0662051c40887d681d33e341a48b9f25ba29dc1f886c90de22abc245835109ea3efc4258fa90bf6136206fc3f916fa422a06ec0091e1a3872061c1d503b2188a057c5ff06a217c47d140998a86150432e408f81c60442007c00f1b2e02bc6ca808f188235ca047c0491af602bc6ca805f00c2023c1628627051a0c5a047c0af1b2a017c0308314801f361c196800f011e4e040ad408f801e023c6c480610032069c10d836f0011023e00780491af6045c0268da30096363402f80610062071c04c8da101864e046b98869011e0804396892108d63692061c04b1b1a003c0248d7b1a8a08244348104813312ac6b99381001f012c6c680491af6017c030800f1ae6026451080c7129e002406e8d8910d2080406140dd80be018410d80c39242030a04cc28d009235ec0078d7301f21cb40178117009a368c0258d8d0036267c6d580991b1244ac061c4ab1b41026614680491af6003c6b980f90e5a1d640178117009a368c0258d8d00be018407781c702fe26640cc846b0e2635142988da5077e0e646d0400f851a01246bd8117015e36540268da30096363400d8063055e362400780c31a8a08244cc87690eae0efc38d8da104620262061c00f009636340578d95055e36240e38031051a01246bd8117009a368c00d80ef0172369493f8da1077e0cc43b440b9878249f2007c0af1b2a0abc6c4828d009a368c0258d8d009235ec02f805d00c2018c6188a21018e253c0a580091afa038405c800f040243843a98733140648dc25c8da70a1e36a205cc41d084a09049bd40af809601246bd86cf020e030c05780dd1ae502be0748d45005a041c0268da30036361c05c80af078a0efc6d58da1225649b46c4853101bd02be083804b009236346bd8119015e03841b68d7d029a365a074c1510286361a061c01900c20a3409d8d89034e030c111821b1b2e0dac00440c380c20a3400c813b1b12069c083804b00921b3c6c681cb1af604640268da301de351401681631ae6042414987391b2e086400480c3110e03a41df8dab256a36820b1c28d2701050e1b68d968277041c0248d7b052a0a446b98d9702a205346c38a2124c235f2083c0491af601346d184b51efe369a082d3811ae5037e0258d8d02fe01246bd86cf01be35cc9c0828d24621d4c3ae88e481bf0a5406eced3021102be0e582cd09c5023e14b80f8811b1184501407d859a045c87b407b808a00cc1df927c80a30d44622400980a238ac0908e8f001237cc08e8dc701c61f0c7bb82ab17cd01460048df319a60144752812b1c5601ec70781611d4e146c0ae8d9101764b8c3a2871f02be2474057843308763a844d692570d5e0e1c2e78163128901ee0048df300a23a9403d850f0256087203dce2b001237cc751851b01920dec3a2871f02d648ac6c840519c5600246f984c30a3205840b58a16802704740d240099c560024028850f00263a9474f81b302f10146028851e8027002428784a11d490026715811700823a9c28c851b001201ec6c880d100fa3a7c01984ab1b8e04bc0a5814d0026356c0e280c10f5e105c93e874707960efc8018ea91d4242e47aa814280fb01ec6c8808f00fa02345538dc6811f12e406f8ea0811b023c046811719a605f43d78d5b029e108c7a48be71046091444d88f480fb) (ReplayFast.packedGroup 6 0x64024804700ba05c41a685130462017c02580610c962aa400a8f3f062e11f432c866120b20924125411b8236093e02e821d808e01240b9411b8a06046a00ac05d0032017c00b80150c962aa4080816302a9046e00c8513043a08c448f84e7126a192c08d42498492225c431931f11ad092e4698249833a0bc4402422f8bea04120fac69717090176118805d0d2e1a844a8405d849207d412586f500ba093c149405d803201740319187045e4b42149c135046205044b688951151093e0fa80190462093c238829189ca05da127c4d103ea092412586f5003204d4118805d00c612148c3829106924d2c1a6824f12a24704450429180c2017c031801900ba12148c383170bea3dfc11886d70096005c00d80490daa263c1cd81010cb219849c282ef269223f44d48dca84973dfc28c41f58492092c4ac84e703ea24f2125c24903ea08c4350813500324d2c1a6824b08e20a44279848d0dbe212c7d484d907da0b0c488429192f20a2e27588f2849730941454249826a08c427785030282092c124828b86a20b0c4bc828b1269092e0a085030032144c09a82310c962aa4838824b06a2093e127891f115242fc436424f8f1e093a145c7db1d59093e868909110bd092e49e891b114221ac4a183f10c0e09e419785210bbe269a124c2c312b108c6001848f0461091674082cd1d6508c600c805f002e006c03080630462192c83888c502020e6c4e78317257a0eda118c23109fe0a42118c9d703ea0922117c463090900f618b803c843b13fc0fa41a984ba002200cc0191efe147a09dc91109ca25e208dc92f2382227207dd231223e1cea062c25721a500f61cd83b6806b0cc488a40198276092c00c88050dea272a00cc21d0a0604ec12580c5046200d410e84ef00063fc4426850b0032018401e82f505fa03ec37a8347226e10e446981a9001503ee6168958818b24d437a892a807b00d410e84ef00063fc442687f10d3e00f433f86b8807b00d410e84ef00063fc4146813b0496093c42787fd0a22017c026804b007a011c03085710afa15ec07d8315058a03141228c07045e046c313870f0e2635c43b1875b0e720abc08583a91b6a0d1470d4245807a49f408b81230489031601a821d09de000c7f888530e12213c3df86030096011c06280c9017611042aa8d8a818b011c49680c5058a0a340268379069a08bc3138d7102964dea117c04908ea37aa07dc04d007a011c024822f01f625f493e424f90b61bd442c4231849604ec10e8035000613bc7f8884d0fe2213c3df86030d3e017c026803d008e0184118885b126a23043408317060a0c0c86082971e2608bc2bd811b24fa13fc2de83f112f108c62a8801900c21bd4459830320c608c44c5424b8276087401a800309de3fc442687f1109e200c3fe869f04960a2c2bb824f05261bac860889c85274304450424f849e24d48378958849f187402e804b008e018489b92d104e6093a145c92f13960a2c89b8439110646844c8428b8c3a154400c806105162644118c5ef04610a2e37389508497140c10e42318d1e0a2a09dc0030d8a1b5c8c5821d046204ec48d84fb129624f47f184e911dd04ee2758231043a00d400184ef1fe2212c382813b09f624bc47590970e82219a09dc231043a00d4001860309de04ec2d283e9049624bc4759297210a0cfc433424b809a011c9ed8218827708c410e8035000613bc7f8884b0e0a3ea4026803d008e39c442a892f11d6247c85381350e824dec433834d276204ec44e4231843a00d400184e709de3fc442587050462254449e874110d6425c27588ee846308c427f897084630ea42778ff1109a142c7b7421989ce25b201ac21d046200d400186f509de0134025824b04324ecc2b88503125e24d4464867b0f6e438c3e9424b924e26c427d8fe312ca13a447f403584620874026804b0496184401a8939139e184c963819b11cd00d610e804d00960a4c01a892f1396201430985ff05b615aa01ac017002a006400d80350a063f5201ac69709de013402580471fae21343f88035119624d42fa9187113a43042b8857f22ba15b449188c90cb2263c1969068806b13bc7eb884f1006006403082ab126a23ac2eb80350ae215fc491843908a100d60258047006a00ac12b8f5710cd0aae2778fd7109e200c026804b008e184c2b5845d0ae20aac0bb89108557175c51b8034852718447e2424b89de01340238927134a26ac2808497136e1a5c7eb884d0fe2092c7e289b084970c4c96890c1115d08c610e8231228226ac4db84ef0d56213c42590290e0a0aac12583130dee26c433d908310ea0a4c45785450686261c2ed84eb1e9623fa149c4ef0d5621343f8869705263c4a189c01900c21bd44d2857f130e17bc347843905174b3c145424b89de1aac42687f1109e200c34b90c1115e092c4d886f5230e4b444d288ff0ba24cd2125c4ef0d5621343f8869704950aae27786ab109a1fc434b806100c615c42ce86f51362092e1498c3284630874277804d0096184415583130ae208c437a82190c12162c2b7866904961a54001867b0c0e1aac5f9884d10960c0c17e8705119e225c82685db065a2292125c9d711be265430382fd17f108c610e84ef05560c4c2b8861100ba0134025804700c2018c37b859f0872263c967832d04e61854963856f0d2a092c80d834d03de)) (q (ReplayFast.packedGroup 6 0x3de1a881f10662179204ec33d2182419c78b403b97ae41c45f540198a62025401d85eb00323f846cc800308fa17ac1fa93db0c1a410c7ec8473047609b41ef86632271006607b8095007605140c080030a6211f42f5842726f200641fb8b3d12ea07ac7e185710a62478497088db0f8e4d743cf8c210c9d00661fb85eb013a11f437a91811f2e0c6459e865f0cc205440a781eb230a147c9ea91e105124eac09580f100310606298803b012a03dc0a280a1071236647b981810dea11f428f93d5012206e410887c683731bd47cb832d0bd614c40dc879f0423183c78491b51f5e284a0dcc6bf1e3e1fd43b78c5d03de183c2e041818a62231c20384e7156227444ea8a4900d62faa0a2c095007614c400186fe81ef025401d853100060ada07ac26b03ee4c12035c1930bbe01ac671403b8076025407a80f704ba27b413c8521148e15fc4ae8a1e81ef025401d80f509ce03dc558814511b6000c8178aaf00123fa418e835714f62a1c41f932c828b1484557857f12ba2a1a07bc095007603d407b848b0a621484523879f0afe2f7434c8a3d000644ec784800907b24b0a07bc32f04f2025401d80f50a62231c0c986e90ed61ea43bd904f1e3d03d629888c7080e2aac52191bf138a27042ef806b19c62012035c25103e20cbc13c848b0a42096412d81810fe601ac1c6838b0efa1ddc07a876d1e821d3c07b8c5d20720ca41b782f3026e1c6c3b081450df9060612d825904a2177c1b2830122e203d43c6838d253100ee273805517d22ac413c9221012a02942fc848b0a62231c29092dd17062ea40c087fd0dce2f8c0dc8b0505ee00ec8d6878b0eee194414e813517a106e69708f0907ee3664217418180aa2ac413c848b0a62231c29087510d362faa04ac09509a2139402a8e30828b06e438a4095828a0d1434585210916139448b89131416177c0c98279066a07c41a4818120a63e8410881d701ea0bcc04a80f70e360a7c30b87610efa1ddc09b90291e821d3c29d917107161bf438a82d10371060619a82790326122c345876b0ef6125414d86b3169503d60f8833504f2064c2ef848b0d161c44381871b0eba0dbc07a837904221dac3b387a90ef612547a0829b065245c409c82cb037214ec0c0838b0df106e62a981b886f30bcc04a436f83e20cd413c81930bbe1a2c30b8857027202521a4c58516950bce19a807f05e505162728349068a2d2c1b78055028a282a1a4c4e5068a0d241b7c4e716990d265a3836f04a2282a1a2c4e514d50c6600185e90c750bfe0f88279071e0c6440f87f30fda0d9494d42f383e209e430b83290f1a40a42558f1e85db3fdc96841f98c0a46540f78b78837f06fc1c2415d8cf646ac84140f38912148c35287d081d307e49c340558bee4b4402a8003155101560ae80df01d20cbc1a88055113e2e2202ac0550dae0a4496e8a2c80ab0d4406f832f06922e7c33c827900aa17fc2fb8bcf121a0424426884b10a604d4401877b1e461c2445681ef0b4e457c17680f302ad0bb614e829f05fe0c040c680310452095c311862506ee0f3c064927d09ca241a0c2d1c114c105760748055259e05748e085f7069201540c292cf033a294c176857122761c02176c7ad14fd06161a881f721910576100815d06a2470474486cb14bd05768e08a8880ab0dbc1a48805226e2aa40018b9f0cbe206c176805506de201489b8aa9000613cc8e08a8080ab0dbc40291371552000c02a91c110710156179836f069244dc9678aa900062e7c32f881b0de206140b0815f021a05747bb9385068a20141bc84c30a2a147426783dd101a116c1c784e500aa2d7a1bcd3850a2e427c1a886f2830b2aa4378800306922e7c89b836f030a0294402865f10360d1427282eda3822a320c2c2f3027a0d245cf86610cbe196496791370d7e056c2e2810105da0bbc039823903090bce1b78349226e2aa45cf931302ae3ddc0ab865f1036198432c86f1068a0de41ab82ed05e6077c916437989ca16621b7c3491e290dae18481a100150d860fb826b06ae02d47c8434582ee2d1a19fc4cb0a3d0b3e2ff82ce862f0d1c45241918cfa1a5c1a8832f04f20c0c1f381ad25e2467418981230f2a20a40c883732182031c2c28774841b0ce40f8820c85570d5c23b850326523f1c09e82aa862709e41a8832f221e19aa178c6490c8e0cc48be40658d0e1784032410b822e407c08542db82560922007c00f0c810aae00787ee8543003c6344297801e1642149c00f26f90a2e0078ad68513003c58a4267801e099a143c00f267d093e00789c68497003c1ce4249801e1ef2118c00f0725087600782a08433003c1fd41fb801e1c8209dc00f0511046e00786ec813f003c3264093801e11fa03cc00f10c1018e007809e80c3003c42e405f801e20d202ec00f1061013600781fa8097003c1434049801e2092023c00f0abd00f600788068053003c3f4401b801e3db200cc00f0051005e0078078802b17fc54a400f80ba0874007801512b213fc273893c802b003c02e8019002a011c024851302e50056031805f099e254400b801b00c2192c8388101007a2282007c24f09fe0054007813b09ce0a2a007c24f002a13fc00c847d001e08644df400f849e005427f823102363dac42788030032144c023800f0a1e181c232804d00923e2c049877f014a222c273886c802b) (q (ReplayFast.packedGroup 6 0x462c805702fa1d143d5803d19e64994203874d086641e201ec5250a4612d41d74007800e0b42009ccd503323272003c007095630ea003c0130a4a14840038cff07960e4402d803c800f04bc0218cf5008e330c0038cd506e231fa003c04319ea14942908013000e0e44097821901aa105c600405b8a2a340a021c5210a4a004c003840f072100f62078cf4800f01641e383bf19ea33cc63f812f008e330c0038c1f0c6e02aa003c12f008e330c1f2800118b200f40fd81e119aa001c658403d8a4e148c06a8c01007a32c420981b4807b158c01e847905d500f62b189ac80271e9c3d087930ec61c7c3988013077a01641e483c7079633e467a8cff007a30ec02180d101aa307c64b8c00807b1ccc01e4043800231642938523025e07ec0f08cd517ca32c201ec00118b2485c07c82c5051a0bdc1868cd4802731fc3d08733000231642508cf9095630ec0978013018e0324047803d198633d46588c6d054201f466a4013895630ec0198793094233e40008c590082015c02d81c50026330c0ea81cf19aa32741578f7a8027000462c804100ae1e4c019805b038a128467c84ab187604bc3d1824919ea004c60f88d107ca33fc56880428027128467c84ab187604bc3d2871b0f421eac019805319e6004c069845f1801014e2928523086e0eb2021c23b196100fe0ea81d704cd00f6060814b1801004e3c987a70002316402080570a4614841eb8865038a016c05f80cb183e330c4d989690092078c67f8cb119aa014c64e4001807a270c61d8001095633ba000c067198600040af824a8003019c661800119fa05b4125400198da000467a8067007a31fc0218169183e004c01f40438086330a000cc7f007a000401fc9c3187500062ac8cf3008a019c66180c7000233e4095803d00ae00bc088891d038e0094636927f00fe3002000c3db01fa00fc00040118a4a148c1e18010807f00bc0168c3b1802049c06a80168003000467f83d100ce330c0eb8c7f018e0734679837f00ae44a460f803f24f9000663f8067198600f45f68189000232c40948cf3013207340ea81cf19aa32740c187270e86061a04ccbed0a4600bc0188299036e30ec64e8561004e026495a41cd808a031c02b85250a461c0c3d583af096233f40b68042836f00c40168c9d12523002094c37f089610840944001839200020c4c067198631fc063803d00ae2fb402c83c319e60dfc2258421025232c4116875d0f3504a69388563031211142e040fd80ce330c63f80fd19fe07b405540fd838a0f440008cb103be02ae1b88cd48003031c02b8001183e05a4021c36919d5000602185270a4606d43ae87610e061c8c00080aa80cf019c0948cd5007a270c61d81b719f20b6c4da81c503c631b407e8c9c836f00f44e1829e825307a410340eb8d6a0f4426682ca80cf31fc67a80c9007a015c2938525138630ec01781cd183e00fc03380db01d631b404081b680cf073460f803f007a270c61d802f18fe33d40948cf9079a03240338cd500ae3d8402b8bed25661c4467f81d10396327410a8cb0839b31fc0338cd5047e09f20e3c5270a4a044406d81b78df21e6a094c12b24d503f607e819880cf1a4401ec057056e32c4172812905be33bc03381c5039a072467f8cc3007a033c0698c7f183e1e746004067838e30ec01782df19de0b9415b8cb10086019c67c82c500ae149c29181b70ec608140f2825f1986081c67a83cd05121c3a103c3db01ae081a12fc2e505ba092e675836918fd081616285270a460adc65881b70ebe1d5416f8cef05ca04a40338cf90a423274550820104960f341e88cf519fe011c0f68cc31242081460040978eaa400c29092af24ca3004203809684970b142938523056e32c40db875f0eaa148464e8aa105ca0b640e382c10eca20043b18c3b005e0b7c67781290086015c38780b7049633fc2c3825f1e8e330a0e3c2e5056e32c416285270a4614840718f7722960a3464e81c722450b960338cf905ca30ec17384a719dd0b9e66a82b71962072c16285270a4606dc3af875505ca30ec0cc8c9d1826019c67c876510020b2c67f83df0a864ad4013839a8333149c290829503310b960338cf919aa0b142938523056e32c40e581b70eca20041658cff17da0b7c6778f7705c70f7c005809903ce150c93a42df80ce0b462508cf88597148c29086b503b20f442c442b785ca33ac16f8cd506ce31fa14fc4a518750a260648c7e84cf33549348cfe80cf019c61d812b095607769358cee811f03240638cf519860774124406780ce099c63f4067811e33540958bed038a07540e581d903a2330c6588cff193a092417182e71eee02641f28cf519de005c46880d3183e019c600841119e5099e7bb808f19aa0b14293852304ce1d740db8cb105ca09f61b38cea84cf023c0058cd50256015c3a283711986078c124837b19e9023e095805705be3ddc658834106120abc021806d19de219464e9269257a00cc0e38cf504fa31fa02bc5270a46015c63f811d0242045c61d8cd518b2023c16282df1eee32c48908266811f31fc08b8c59023a30ec089808e84cf149c290828d055e066464e422d8a4e148c0da42118ae24a4a0d0c5ff0c022e0a051c26703ee17e411682290146068400b41eb8c3617020dcd27d0246045c7ef418191f244ec78481ff070e4b7a0a2d26118c5) (ReplayFast.packedGroup 6 0x2ae0558055103a102c1178ab881572bcc055883b20c102ae78783510bfe1b743508ad4813304d41614097857607b439b4095978200645e9408f85720b041419258811b17ac9bb408b830a2cd2042c0951671020625285ae80ff0fd40f5407d9c92379c25a8e4480f70d2c4fd800480cf035410c402f814a00ba02dc1030fbd0166199835a80af0d544554053854a264a021c67d105d01062ea87c8807f19fc447403d8cce1fea018cbd900322f1a017c5f900523014842402788f62f7a012ca3b227630a200dc04b057d004e1f28048800b000476b8005004d000600d8e01000a374408a80011c86004c012817d0e8a1d1c399872b0e32485c07c84890d1a09dc17c91ad1d661ddc934829b03a63b6a012ce430026006c70080051ba20454017804102fa49f43a280250e663b5438c850f1db212e42558ed10ab23b3a012ce430026006c70080051ba204541e083cf1da23b6c0be87450e6600f490b4005800a006c7008e43004a3b5c0188e130026498425a8ed10a3e11242508ece8063390c002801b1c0205946cb814b12be358a012c025000a143c76a840f078e390c009812f0036380408b804302fa1d344c287470e9607143d187b1007e11bc768837d086e0e446cb85830061010e002850f1daa390c0098d6302b2006c700811702fa1d1c801928d02ca365a002c519000a3b6400d8e0109723b4401fc12f0a3900f6162801b1c0249a47ac8244800b006c7008e43022e004c0be874720061d14399851924c2479c70980050296358c928802586823b3a00dc0250036146a018c95507ca3b6a00dc01b166e3b5a009c0c900263b5200dc02525a9004e68380c7018202ec74c8d631b2e004c00d4027894a3742012c0251da21594013402d86e20022012c0311d66009c0b08e13005a3744721811d02560094276817d20921d143a4871f0562143c76d8ed507ca079c921801706e2365c0678e988063009c0b08e13005a3744721811d005e00940be87450e961c7c28792691daa3b6c921846b133e075c6cb8e8104763a62016c0e302da270c76682c50a7a24947bb83411d020a341578ecf24d239cc76d853501f5009e72180251dae048c0b08e1302fa1d1438f816b0552365a012c0bb02d6365a00dc025016a44042f6813f1da2006c0048085044a39cc0e780cd090628c40168ece804b44040fb801b001203346838229088e009476780271db6471c0eb813f14623b44016ced71c86031c091807a804f006c00483e303ce255472183711d6604c4096919a804b0f6c24191c70b8e150c927401ba202080404280cd1a0e240410b82211ce6111c11e826b04763b6c241813f1d023b3c768817f2572447c8a74013883a109411b401189ca13ac5dc400783ce150c955912a8003004461d8001094a33e2000c01102b6004461d800118b2006c3da873d0e32004c0038cef255e33cc000802518b1006e0038cef00264abc679927f0042006c67f83c5000231642928523075e009625c850f19f9006e009800719de3d2410080d5002230ec0008c590116327400d87590e5a03e414a8cd50262086200dc0111876149c2908aa1032a32c43e58cd4802300440978066802333e400d80111801006e0168013000e33bc0008c59255e052c6798c7f18da0f0c046803c802302440088c9d006202440088c9d007e001c677800118b22fb4293852319aa006c0128cff2256150c013838306fe0a9c9c8872719e616fc17183c3007a1d0c3d98cb10ec62f92012c02d00ae03aa00dc01b000e33bc0008c590082149c292802501b603948958c6d19fe01fc16a82ca807f001c6778bed006233540ec81d5039633fc6618cb12256009410a4031a29603940ac4011800e33bc00983db0022073c0e88cc319aa035c1494011805a000462c8057002233fc1e880eb19aa00c43a587af18fd00c600d800719de004c1ed800118b2010402b8713110e02dc1498cc2802300c466a8c7f005a006c009800719de000462c804100ae2fb40608011021633cc16282cd025232c2018c02d0036001c677801307b6000462c804100ae04b40fd804718fe02dc661801102fa33cc04b8746805b004c0038cef0002316425984b519fa1124679401b800e33bc009802f187600c464e802d180200fc67c80d508460f6c0008c59255e068c8828cf3003633fc25a8cd50d6a253201fc0d507b604bc0d180168027001c677804319f20f74009802f00a630ea009ccf518fe03240218cf9000e33bc0008c5900ae149401f8cfd00b230ec0be87450e8e1d2c3d587550f6223c40094059800e33bc021834119f1014e09784ce807f014c0b2803e802733cc1bf907924ca10cc203874d0d4e016467f912b24d2004a029cc7f183e33d40038cef008633e41ee805706f61d143d5805319e641e47b485111a05014e1e08052807f33d40008c5918da038401f8c1f0102016a01fcc7f000231646368cf50192001c67780570b5216c403e807f18020dec91987450fca00fc679845720f233f421984d3101613e201fccf518fe015c064800719de010c67c83dd0002316402080b9038a00fc4aa8cc3026208fc11d82c680fb000462c80e10082149c29286fb0e8e31fc67a805706f5019e00381dc8087010c63f405b817e001c677800118b2010402d8433086e41e4679405b8a4e1494056404399ea03241e6800719de))))) (q (q (q (ReplayFast.packedGroup 6 0x2a742688055017200fc01980bb04f2147c28d84c309de140c5ca806d00e22dbc0798bcd0076025413981a8807702ec07580d3160500ce02a80fb006611f404180eb021600cc23e8291010500ce07d80bb01d6020c0358f97065a11c42688033012a021440240338106122c07d80bb01d600cc035847108ca1b1401d80eb0ba602ec7cb832d08e217d4203808301f600cc33c846506a2041440e915101be283c13c83f100fe195c8bf825703de038a01dc5d309a2006405c803b23462dbc12e81f101a60fc4300862513424c8a042c3512382233453a8a9713ce0fc42ef81f1222901ae2728465010a01ac40291c114c900ce23280fb010603ac05d8f3f16061b3436885f7213e040c7bb814d02a2043c01984e500d7022c0424033806600fc36685f709a202544028111071e01aa088d1c12795043e7028d691ca638542729280820703ac04180fb01763cfc081810b89ca0212081c0eb010603ec05d8f3f16061b342fb909f0592040c261803f0216201440684e500d72814481806b14c9042e075808301f6119405d8f3f0d9a17dc272808b86a2022c8a880df25de281a081c0eb01763cfc84f80818102303c77d40dd8ae2286203bc5e916cd01be03b806f09090366097833e810702ec5ac808301d62ecc05d80550c9628ac54981930a0e03645e0825d01b9036604180eb176602ec3258a9300aa28ac128857106622c0c3078c45178a034c8da82ff0aea2c9a069c66106ae44ec79480d9107e1f1428f8467021a0862041c0bb16b203ec04186070bfe03ac069810b151a2eb44b589670321034e05d93d716c2470453740838176192c1a880eb0106042c34b86dd109a212c3f88f23020601540698a89151a27842bf82ce81a71a5c8608b4301a5042e07580bb16b20d4402a80df100a2ebc9778a26810703ac05d80830206015478a8a2701be2ebc196825105fe15c450c8b2a810702ec5ac83510d2e1b744258f2301d602ec8e080551512278445388a3066207c42ef909127ae0c8c88a8a6f04fe0a0404183ee820702ec5ac40fb8176192a075d071017702ec001402b84ba17fc427885310061c247c582d70055038e351869f13ee3fec51c40db86ee0dcc31180c38c4a0484061870a80ff2074440887d0ba60d4419685ff01b607bc03f84f5021200dc1a38803034a188c4fb8c8d0ae5036e1a885ff2232401c8bf837706e620441f880c30242188c31285810a7d035e167923b08160cc488c917f10220ddc1b983f1072a3e2a05dc6f50176201406b840b045e05da06bc0bb00aa035c06d8a2726e2283c1268a1a81b702ec02a80db09ca281a06bc0bb00aa036c50380df01ae139451340db817601548c380df06a20cbc44f8a1a8177015437a80db01d621ec43b80e3131e207434b86bf03360d440c889f513ce0a0c0dd86d50ba202ec0c0872511261b72075c0e3131e036c02a8351103a476445b40e3868e01541a8819b01b61bd407588b7109a1fc48e089d901c620b44ef40eba382279a071c5710aee44ec4f240db81c6066c1a881f101d617fc12e88b722b2213c05580db131d03ae1a88331222607c40cd80e30d2e1bd407586dd109e212c7918b4314aa4b448c385d109b603dc7d68acb26e22b92075c6f52282066c071833106a216ac3038acb15b2140c9b884a909e615a486790a7109604d479183b11686270c52a834702ad038e07586bf0302038c37a80fb02062dc407b91871675040e1a88b970af204d40a090910f1e2ed207dc35101d6038c10086f51f62212c7919091026a03ec1ab84ef0af205d4629810f02a6137a07dc3511f62212c7919091026a0d5c075932906a23ec414680e30d2e1bd407d84b701ee2d4a07dc84d050603ec2ef8575068e1c9207dc50b0dea3dbc1d4843916d103ae07186f501d60d5c07d83511f622134425850b1e46424409a9329150229d407ec3a909ee3dba07dc0eb06a2084a075c0e30dea1a5c0758a9f0d5e18540ff8351119a29d45408f5b0db903ae34083030d2e0d441f381ad0d5a21e41898eb9018e048c1e88571031e49f489d89a281cb0c0c5fb40e381c6263c12e85ff06a222dc42781f101b5038e2ec869701c60a0c072857f00560c5c40a40e58bb217fc2058351116e213c42588530eda200c79187091f1611940a3833103e20c44057809107d2274c47b40e384ba17fc34b9141238245ac11787e681b7176419685dc81af13fc17640cf819e39442528db681ab3c4436f40d3944a311c51340d183da4962067c4a1095636f2066c2790d024042049c34306d64d542fc80a5012603a414340c185ea0cb41b6835e80b7016c75f8dfd096237da05fc35f1c5e0d8c1b48e84817715c489d903c8173207400c8a2a80ff07bc35f81f1140e283c2fa807e816f2adc59540ad833a27c2055cad501562bbc056850515ea02dc57980ad0a0a2bd42818ac709fe2b840558aef09d23dac55c884b15e21c143a0881d21fe126452940ad815a2b840558aef01722bd47ae854d0cb22ae427486ef15e502e60558aef09ce2bcc05bc6f50c96294c57884c5035902b60558aef18ae206c55c865f160613ac57940ab81562bd428280ab00062bc40568af30cf602ac57a861d210e2bb42ca85772362207405b83430666001205bcaf114a60c3c09940ad95e202ac57a861d0de2069c3258aed0b2a294c18785770265) (ReplayFast.packedGroup 6 0x9943ba87710eae30640cb40c5816a0a245158bc502520cf42d3923d10820c0c13c8c450b620d349e9919918f502d61448a2b02520cf405a877d108644fc5e08bc525d63c5c0c68287165d02d609480c5031a02d45e0913f04fa210205ac18d0ffa0a245158129067a0a447f988ad15d60d34307826b27a63e6c0d88c7b016a148c5b28605111a2cbc5e2903b0d324c32148c78b04fb1dec9758bc4818b0a245158129067a1a1c13e88ad108e3d044228795227e2f0436380c50bc21734597847d21090316094828914560cf434386c70bc22cbc0528bc5018a0eca13ec80304f20a245158129069a01440fb8291178244fc13e8bbb0526210213ec1290baa4b9c0ff827c852704a4343831f17190a4609480f527a60d840528c7b16ca2cbc291860511190a2614682010006004a143c0a501e909f63008b6484ef0f94098801684871a14611401d803a090a0d0c01d034100c600e8030802300740084025803a0092139c01d0a5102a600e80a884df0074227426d803a2dca133c01d0f11097e00e847a84a30074295424f803a10d2126c01d17e9092e00e83fc8493007461f4245803a296211fc01d0a6508ee00e89fa846f00745194233803a258a117c01d133508b600e8bfe844b007479b4221803a2c6a10cc01d1cd1085e00e9336842b007486e4213803a36ea103c01d202d081600e8fa483f7007449941eb803a22ea0f4c01d117d079e00e831a83cb00744d741e3803a27520f0c01d12ed077e00e897283bb00744e841d9803a23720ebc01d11b1075600e890e83a7007457441cd803a2b720e3c01d12ad070e00e8952837f00745ab41b7803a29e20dac01d17a906ce00e8a44835f00745a441a9803a2dfa0d3c01d1749069600e8bc2834700745c5419d803a2ee20ccc01d159d065600e8b04832700745ef4191803a2c020c7c01d17d5062600e8b74830f00745cd4185803a2ea20c1c01d17c505fe00e8ba082ef007457e4169803a2dea0b0c01d1705057e00e8b4c82a700745f44147803a292209fc01d111104ce00e8884825b00745b14129803a2f1a093c01d177d047e00e8bda822b00741a54111803a2ac2087c01d1509042e00e8a90820b00744f54103803a2a8a07dc01d162503ce00e8b4481e3007459640ef803a2afa076c01d14d103ae00e8b3e81c7007448540d9803a2822069c01d1451030600e8a1c817f007450840bb803a28ea05cc01d1481029e00e8bb0811b00745b64067872e471c03389c880f700749cd406b80b60522032c05304f20cdc244868d00ca1a6c03d80a700d60232053c5a70b623072046cfc90652168c7a1407b84f2213442590110e0a1e0a035c13500d622f4032819b0d36014c03d913d10821fc43f1935d00ca014c19b869b033622f4035813500f6122460e85a90a464a5c7b584ef00c21af426e84df1592199c0df407b8b4217842f185d500521af403d86db1ed613bc8dd8ab280f747743cc8afe80d722f4032869b00a609e419b84890d1a01ec0358f4480f722f4032869b00a609e419b8489227a307441d85b11e820c8c035c4e700a10196029868d00ca442c22a406580ca3b942758abc80cb014c244868d1b89014e06f8065117a014a032c01d01be29640ce84e718b601947728a4a80cb00742758a5880a7066c52d404b8c0e0192014c01d13f213ac4f784e71dca27c2013c01d1879004e00e807a800300742f5847d084e08cc0098001187e139c56940018a9a0002007c01d15f22f7a000c01d123208cc2f5847d084e004c3078a1304da4ea427783f70b9646d42b890c5012226249d38c4f0a3e130c0469259001e04bc09580010052055c4b1804b012a0d4400e80950ff20afc0dd832d04ae01ac44c86b100a6121c0538b730ca6009a053c0a709ce2452053cead0ca621343f88209186628e204ac01d0a66139c622406b803a0afc0c6806b16e63ab4427876d041630aa035c2bf031a0424339876d04162072014c1652385000600e826d24b20fdc035814f049e27ec00040138c1e284c136826f236a11f42f5851f011a004c007810d05d206f4035813d0051022e0218603247620a2044cf2b0dbd02162d9832081070d7c05f80c106ce0dc4748407f825603b203bc4890d12306a02acf0f21361d3a01fc279228d00ee7238b80803b12fc00e40338e6a2d5200ec03b1e2a02ec7cb8055006603ec28f851b0366140c03687f701b2007201dc055007600cc07d80eb0176147c28d803f1046140c036807102ee06bc7bd820302a2440403b80a71b86431c828802101de164c4a48009128a495c49889dd02da258408f870324fa1c7c6c381c31cad01de35f85e900ee4e3c3078088807f02ec019851f007e152c0a7815101763cfc330865f0cb217d4019851b0a3e015407d80eb0d7e140c03881af1ef6020c4ad807f00ee2514863880502de276c4618359238901fe038806d04e64f5450c859b00d64eac1c2824100fd020e038806d02da04ac4a284cf27aa09ca035c239047605c201fc0bb1e7e198432f85f50066147c02a80eb01f600fc01d86bf00da01c40d78f7b00d6251413986ff27aa286400781510b3604ac9d5814f00ff03c40b88029046d01ae28f851b00e201b427784c31f721a5c1a690cf109a1fc478986bb0d6e15c450c827300120dc47a8835714a900ee04180fb003203ac5eb819b0156)) (q (ReplayFast.packedGroup 6 0x9de31a800484e718cc00242718c620012135c62f0009096e316800484b318ac00242558c52001211bc60f00090806306800483ff17ac00241ed8bce00120bfc61d0b2d05e6135800482ef11f4002416988ee00120a9c4810009050e31f8004824f18ec002411f8c86001208cd0ad002502d63a080b4820f1a04181869b06761b7c06a884d10a6096412d87f10e123c4c183811906e903ce27a8bc880730cbc01c40b986663eca021c3330085021632a8084803b38fc00e406f866608da020c1ed04ed00e61a985c8800b22f401c80b90d0a0ccc03780410d8e20ec787800526e205040798f6b06a2114c7d98b7081e702e419983511f66114c5cb4005817203cc0028107144a08245af40058172139c10081e7000903ce05c868501e6139c35084010c0607fc5da40f38172139c5c340418172178403780f31dca206c0a490a90082050c3388a6481e7079c05c85e301e5001605c8333000a28941a18a8d23822012079c0b9066601bc00284e7144a0d0c5468499170d01be45e806f01724dc4092406f917a00e4001806f024a02e2037c4ff02823b9428c851b07c201bc04f403981e61b0c27f937102823b9440d865f0cce00e400185190806146a01cc0b90d0a13ac01c8aba820f139c05c40f38172139c2cc40b9823e02e40a08126817302e40b4817f09e603ca05cc169017203ce08381528173047c09a835102fe05dc093878f212202e40b48805219e212c7d490a707da4b74079416982d2047c09a817f02ee049c27883f1214e1c1c4288f2d117a054a0bbc141023f09540bb811f02f2054a08fc25502ee0d5c994835102fe1a840b4860709ee1b8c426850b023e05fc7b78804823f09540bb817f07420ea4784811e84cb09943b9817c84ab0b14139404988fa147c9ea804880f31a5c350807884a70914088421d8d420732108c10b09ca03b20f9c1c9017a417a0e7ce031dbd06f635785668247048c0be8c110e95065e7728e9282f713d435540dd86722daa056c0ad00060372056c0ad09ce289c27f8c5709d6281a056c17b09ce02b20bdc0fd033600a207ec14109fe137c2e185cd1036124402f8c5702f606f436083571fa609548a58acc815b02b42758a00815b0ccc33d8697032e212c3828c23109a142c056831d1fba283451180fd1429065e18e852f14190376199819709de13fc28181cf01ba139c5138a0d0cee2e8a06ec1cf032e13fc27783331f86130c2738a270cf61a5c02187f101ba1ada0e7c19709fe069e45e8124832f065c27393a909d64efc0bd8a00832f22f401481970a12291a0cbc029117a183c0e7819726de069a0e7c8bd00520d4c3cf41a78d3a0bf433d8333032e0dcc415882904ae1c147878a130d8e43f42dc41978d3a0bf433d92d50d7505e60f3880e829b09c47fc412589ce00ea010c021092501de2908076823b16f493e40f5898a1f8c2448873095d031624f884b066e373c8008f26816b3c8406f40b3834e02cc5d380f500f22f2c4024079818a069c03c8b9101662e9c34187ff15b603d410482ab16a901e60d380f501662e9c2f3820916aa01e45c4831d016903d650d80b3174e069c07a80df0d5222d456d811d100a44fc421880303ee02cc5d380c5034e17542ff83511f6632345cc411d81662e9c0d380df116a2b6c35480c5023a2e442ed81f704d60d447d98ffb173104760598ba706a202cc5d381a7116a2b6c13c80c5170a1a7c7ee8b9881eb286c0628343000a079c1a181a7215e13ac0a440c58666069a05ac4e9029102ce8a081a7066600140598343143602d44078ada816b069c13d834f26b102ce059880f0a0a0c3c20d8ec68103200c3b6825d0b6616ac1f883f326823e2c4dc8fa280871a5c420884d20fe48f201dc00300762bac13d805102520ccc05a8a93000a0d0c9ac8a2a807703140948333016a2a4c00283431456010c12b860f178a020431e803b0bce2ecc2ba80f4810302d45498129066600141a18a2b178a1d0442087f10cf6010c12b8283018a15c407a8bb31fba2eec34c86b70d72130c17a8371010249cc15f81511aa502060948333000a031405a8a930376126c15a808081eb04a419980c512760e2400084eb165d010e08e8bbb016a2a4c1418bc5018a02d454981bb025219ec3a08699041a21040c687f100860bd483186b904222eca021c1290cf61d0442087f1060a07c42f1833310861db41079029041a063434c8005018a02d454981bb12fe0afc07f814d01ea4a4c5d98575208e418c0218c191cc2386409283d281eb04a43a088410fe2210c33d8009018a15c407a8c331766130c2338296823b04a45e2867b018a07c409485e3066602d454981bb001221c4421876d0a922ecc89d80f5a05207c41008129066615c410e884909922cba062c129066602d45498bc10d0a000c00283431456224412e8aeb001203d45dd913b043a02d4549812906662f04001800506861a14515889115d603d45dd825d20c2210c3b681f126820244062893f030103d609480b515262f041998003000a0d0c515825d0a6e2f12062ce3f025102d60948687016a07bc2d385ad018a2f0489f88431082200c3f88bc5188a0c0c1298c8d1775031630e80b503e6169c13c8289145604a419e868712f625fc5e28303247a2104422877b0e124bac14e818d01ea029459780c502f20dd406381cf023a) (ReplayFast.packedGroup 6 0x12c9b482190066007c0c89327109e1ee402781a2806b00541a18257017216d402580b906a21a847c7884f0f7212243d4801506864da42da803309ca011c2908689071e3a1c808818d04ea089c160814b138602441f580350a060ec2023c01f014d00d600f812c802b079c00a402b85061012012c5ff264e074c82081cc802b02e40158035003e1464281851f09de015400a81b301a602fc06087ad20de15c4012401588ca09742ec8009002a011c35186a1044a084a02ac02b0a3e119405c88bd0a32140c0d084ef003e078c0ee8147031e00ec0c2824f02c209747c5867f0d3639741f88009102a204416587f10f7607142158055023900d601588bd0172044c0bf800904c6098412e8147027e04cc2ff801f0a3e14640698465018213bc2819347017e213c1f887bf077201545f0843e8057130c05c80d706a2004c01a8d1700f600ac99388b7032100ae427803506a2344c2ff80b9003e00ac01483310816020440c407b86a217fc05c8181015e084c36e801f00570d4405c81df03c2034c03d802a815f0d442ff82130dba213c426884b10a61db43fe88030a163c8c38480e7172602bc06084e509e60eac019831d017d039e429870910963c8c42788030eda079405780ba81af22f405c801f0076051c12e84c30662004c025831d01ae009c141818f1e5219fc3bc818281c711a402a40d98b5616cc13c832f06a22cc419140cd847e092c1f8826c80df06dc0fd806f06a209e406140c5840a05840c284f1007502e645e80b9003e049205cc01f01721a1406283330fc220ec787932709ce07cc57340c589ce0ccc3f08843100618042ea835108023de40f78c8d051d02e600f88bd09ce00ec2ff83330baa031434287e1108620ec4018f0f264e2b141ab83511ef202e40f792e716b9031618e807e81331394019407f89d600ca01fc68d0dc61394079884b006604d43c0803e80ab0fc41d1404b917a00cc00f84e5025100ce0258033117a057a025c8bd0066007c71f4033809600cc36b805509de00340a486a109e613dc43f8b0906660aac34291f080ab015400f80330dae01fc584887f066608240628fbf1402297c4258705209a2c9483082ae80ff012c1ab803301324ca202ac4e70065012e36b801f009500ce0a486a100fe03bc00f80f109e6123406c8357035e00cc7eb8055109a03b428587f10506101410b882c806701fc077835701b207dc0a4801f01e213cc36b82ab02f20a8407d8431036200cc2ae80ea80ab06bc340827900fe03bc1ab80d903ee052400f80f1091a13cc35085ff1fae01540cf884d102203ac06685a325cd036606c807f01de007c078835706620d440a4848d09e61a840ea80e3035e041c867802b01da213442582ab0506142c79180fb080a424478e860707e203ac09c81370c9202de13f80bc80ff1b5c162824c80d707fc2164061800e30e202fc5110019016e3f184e510523c3c7b582ab0259012e12691dd09ce02da019c3a1029209341d48f0901d5008e0118ddf09563bba011c4a50942375a00fc4ff001b01840fe8023260200349b886c318ae050440d84df02ea05cc32f86750cce0d341ab8247070a062c1dd801f2296012c08080e700661462025d191056a0562019c0ff00ca014c001806b00b62354019804b0491007e0a0815502ae088c0cb400d8d86315c40d865f0cce087c006851701fa01fa006c81b0cce19d432f805f003e05043618c170a2a03f44e1800d02c60afc0328dca81fb079c07e421f8a362cdc28c416382aa055c1118162842f15c42a2822e841b052427584e5034507d6275819589ca099a00bc28704fa005a06dc155043e4e3a027c3ed083100d60fa825d03ea013c1ae834d006a08b41ab819520721e3440180db02be0c940b093710039036e772831d0076035e0ee81e3034205840f885d907e20c443cb881301b500d60fa804f069a00d410685ff03e2176406b420d8bfe07c403d880b06ae074a01ac5ff03e2176427f814109be0fa401a41f583ea013c10640c38bfe44441bb837301862382014c029041b066c0d94159828213fc772817322020562027c35d069a083410b85ff009d085e1ab825d0f3d08361ae8217041a0d5c3cf420d86ba085c1a68003001208d411c868526b2139c1068275007606340c5805e842f17fc1a6804f809e07d48dc884b0e0a41820fac357005107ce19983510c31046613c868706660d440fa40bd874a214c384884d0fe2213c3df8697060a0c1c08c83a70df61c342de8377019602f421f411990a61c2442787fd0f7e155c2ae843d08861c2c0f9837680cb085c032841a800b046400240ad815a001207ec0fd000901e603c800480930124002414d829a0012000c00100090b4e169800480cf019c00242d98a5a0012155c2ab00090b5e2a7800485ab4ce400242d193920012058c0b100090a2e1458004859f2e3c00242cd92320012165c61d26910ab61568004845708ac00242c98a8e0012159c2b300090b1e8e3800485873f6400242bba076001215bcfc300090ac69eb8004855f3f3c00242a99d760012153ca1900090a96372800485434f4c002429fa7aa001214ed3a900090a6e96b80048237046c00242999fba001214bd0af00090a568568004852743fc0024291a36a001202ec05d00090a262c5800483cf18740f342878b1e001213ec58d0009))) (q (q (ReplayFast.packedGroup 6 0xfc405c804d1011003e00a8021003a09dc13986890036025c01382670916008c00782a30a2e055c09a850304da0174079400f802a122c04b8275003a0ae407f8517010613bc272819f02ce00cc0078983002d008e00a801d04ee144406888fd09e6092200dc01504ee008402d8255065a009c133802900c6006c06880668037005400e8273003645bc63385170226008c06780c909ca140c091817d04da09243a586070f6242c441940638d1200742b8838900c636c427790290211006e298801a80cf0054013853104aa1444031801b81320054139826b084e4e9c02783f702a2006a031c689003a14c42b883891b32460c6d88f810fda09b47878ef280b70cac02540218042000a020ca2725422b9a010c4e7002a01042b884eb00660084135833312760e247f08915041202b2027c015009d010600a84eb00661a0c2ed853104e6139c020804f80d610a41fb926c8083005413b82730142002c1858041002e145c14784ef0c8a0a2c018c6070c062d72005c00b02a230e2010c01504ee09ac027401d8102007c03680150006016c01084c300c6122c0238067012a007414f84cf021a04bc057857111f601a414486af006102be00a82a680b7005400182b7003900c602d803080bb1a8c10e4011803e0d0c05c81f50e5e007c00a80b903ea0a0c057801106860dac02e82d303ee053400b40c3868621343e687f101ea068a057c0af003e005405c84eb0006046c13784e5034a0d443c340b9802a0a4c01940af802a007c1a180a3006607d4397836b00ba0b42051c0150525026e45e80cc812b22f40624093917a094a01dc8bd0075024645e8094804f22f40134051917a014200ec8bd003900c645e8030803322f400c4087917a097a040c8bd047d01ee45e8a2c80ef22f45ce4071917a2b7a037c8bd171901b645e818480d322f40c14067917a0582031c8bd0251018645e8b9480b7304c1418c3903b60bba02bc30f00ca3b1a02ac28d0025013e0fb8343045101362ef81b280931054134837100d1011e00a804705620fd400a81690a223f1a023c04700924dc4025c195006501261ee8341002a05a410080490a064a52024c0150042012428882ad05660a6441b4049802a0a5416180610009011e9b88015059a00cc0ca8035802a0aaa010c2f50262005401091410a2201c4267800d07ba496401a82cd0066007410684eb09ca016c0d240358262008426783dd002a49a40388f7b24b21444006851d0a2a450417a84c3006a000c0628079008e19fc35d88291e1e1f3c86786ab1fe20d3409681bf0312122c0154047816606940d484e50c0e00cc4199379037a094201ac1310042133c1ee801524d201c47bd81bb05921444006914105ea130c34284eb09ce00cc01d8a2f014a01e41998243108220ec3f88f0f0d76196a010c015026249a401a807100da4af426782d9023e0f745d58049062a06ec019801f0406008411b806706ae44044cb4021823e054456680db046e008409385bb06ae0b840b84035802a04c4934807100da4af4267811f07ba2eac02480330406021c04d8901029e052c047402f865e037a012c3430e5d005600a80b9004a00d41a1804b262617e40529355027a03a401780a2806b22f401280b9003e00ec2458015022200c42f9804b014a4b7411f818f006a060c0e08f090d5e0e1497f40358a4615dc34c8bdc804b00d42ff8025002a02e402381e903d6043c00f835109121a840858f8f09e61394427884d10a608443df87fd1006142c38480a525ba01bc1f880f301c604d49898233065a3ddc1bb83730186238c2de81b9040e09ec38b81cb1fd648cc08181c11a95011e012801501720d4400f804f03461a847c7884d00aa00cc02693b1008e04f403b809303a5015635085d711c215c42a280471d120692027c351009e015400f85ff040a06fc37084e5109a00cc02693b1011a04f403b8093033101561f884f509163bcc272884b00663ea431093b0806b007c05c80352382069201ac0350d1a0a342ff80250172122c02a820506a219c413c832f09ca00dc0cf890d00660bd40c3813504660d5c0e0933c80ab0054027d2dd013100d601a80b9007f47040c840358bfe00941979238804b009445e8035017208fa012c025017200d412280b9006a470401f8039032100fe8e0832f0ce202e401a8025040e098c1b881910bfe051402b4035806a0d4401a836506d222f400f801503ee095c1ab8431004a02e4001804b0222060c01d8c950d261a3413c848b007d00d645e801f002a07dc12b83570862009405c80350006012c08881830076344c0d586930d1a09e424582f5007f063433587770e9e1a640c74035803e00540fb825706ae10c44588025017200d4338810b036e23a40814035817200540fb825706ae10c4109801f117a22c40d080250346081408781bf091600fa012c0b9002a095c1a18055006a2134027801f0049013e00a81f704ae0d5c45880b90686015401a884d0bfe007c02786a1040a1b6a02ac5b5009500d600a8257006a1fc405c801f0506018c1a181f70b6a0d5c01980830862139417a8047033a418c0d2404f803e005412b8343017216d404c81a2806b1ea401a80150686095c05c9369009e02ac0cd81b4809f02e400a834304ae16d4025835100663a241c788491d0e187c0c68227012202e400a83430b6a) (ReplayFast.packedGroup 6 0x552002c005051a02a400c828d000a08ec002828d005e02640154005802a006c006800502ee0b4a006c035001a01fc0148030806b005400d80050062144c169402f814a00ba018c01500360014163402f802a00140bb91430521008600a80208037015400f801b051a045200dc029003601fc00a8005046e0aec12b8f2110861db42f1868704f203740f881351fb6083a015c333005d00860bb827104b618e200cc3330051004e00681f4801300548584005803e002400285710026007404a81bf0c0e03940594013801202cc009811909de0024146806f003200542b8828900ee1a6404e803300060a72009c333001215c405983030056139c0374009802a008400482d1006900260048005002608f400f8033004215c401c894502ce00c472f4039802a00840098035000a08f40048259051a49bc28c816502ce42f2004c009000a004c11e8021051a00e4187806500ae251471d8e110a1e05bc0b691c517fa0d6201cc0050026007c019857100630254018807a801300840028013006a005411e800902a602c40fb835700e60434218809f228a143c6f78369039d00d60108054802700841468035002500de00a82b6806b00540bb802105a100c634d809c8043007c01484990005003e00a82b0800b00540078033051a0012007c03109d2003c0189371093200ea007c035001e00549b880210561003e146800f002a00cc002c00504ee00540ff8fe107be05a410085031f0220dc1bf82a90735003e01a857101660ccc14680650bc23ccc00788410fe22084038402f81520cbc085401980320182015c67b08da2fcc41585a12351008e014800b016a20ec787802b02f600bc1a8802314d900be00a802900161a5c0b48503006a019428b84c302b900ae00a8029001602d441d8f4120da082452882ab14dd00a60058029021600ac00a823b065a0a5c04c402b803a002c01480df0d2e042c010802b005e13cc087402f84fe0a0413a8649003a0d442b490cf010a212c79183270272005400e90cf109a1fc434b81e903d60b1415591f3036e040c30383f1017900ae00a801d06a2444411b82ab06ae06dc30384f507e2445408481ef03e20414087817903f210c40814029803a4704010801d034a00a427980b28053005400e832f04f20d4406c8109046e0aac1ab81a91de6212c7919171064602cc0d981ef0b4e07e40bc84310325008600a801d0016019413380270126008401486a30f6e213442587851e46432c819802b005e40e401c80d5022e031c0e482648057007404980290f6e21343f882fb098a0882014c03f0039008600a801d09de13cc27a826d02d2145c261801d035a02ca005c021005200ac00880d3003a099c1a890910f1a211c814885300163ec40ce402b802a00a401081a50cfe007434b813504ce0a0c1a8802b0236029c9d880330f0e0e3c0ce80c30dba181c0bc81f703824f34096402b804200a40d2802b098a068a005c015053244ec05385710bbe14e4005402b802a008401480d3034a099c00e8351034600ac0ce86af05ae0aac04a402b802a00a401081a3034a099c00e8351058a06ec1468fb101162134053850b03da25040188627012a3cd2014c0150042007414680110082013404c840702ee00ac136809b091600a40278015003a3bcc429870910963c8c42787bf0eda13d43039039027204dc0f883311e3a0bc40c881d903ae0c4413f85df017a02ac04382a904ae00dc1bb85bd00d500ae026804100220084015848b00b500ae00a80210082013404c84d3058a07fc00e81bb051a01e436f884d0a161fc401581a900ba06fc3578f35105a0624313857512820232015c01509a6008400e804100f21b7c4258f23009a2134285884f0f7e1db404c803d046e135c26a82c502ee07fc2038011051a181c034804506ae16f491981f106620bc478e831104fe177c03580d504ae050c2b88bf3016600ac0334045802a0044269801d00f21b7c42680690c0e212c79184d7058a05dc0ff83571c96321428888f91c920ed46c18e4502d60114128807d1bce070c10a818701c2128c09c806280d70dc4090871702fa082c3a381d112dd01a600a850b018206cc16a8f6f075202ea033c251098100f6010801100820134243805b09a6199c02e801d1de6212c791884d0c0e134c26b866d058a00441ab8181007a070c05981c7018208540c3867f027204dc031c0b71e3900f63f8850b0cce00f487d819280bb00740d490cf109a142c3f8835721f606fa02dc01d009e02fc848878f037d013e27a83f1189101360108030808300841a8801c806300540b48503008e145a010c01509ce00c434280410036420c4219029009a0aac010404d802a0126155801680830054149807e8063139c342803b06a200440fa801b008200cc34b831d231e181c40b402389e620f2010c03b0042005433d86970bc6100410480310532205a010c03b0cf61a5c2f18401041200c440b8b5b22764c44010401b802a02b200bc03b144e08245b0400f8cf6116478b400b802a003c298800b00460084139851705ea15c400b400b802a09dc139825504d6002c027801a80470054007853104ee09cc12a826b059e49a40058ac1003700cc14d8048802f0054277801d00f23b2c00a801d00f2140c27786890a42213c426884b0fe23ea423681a50352139499d80850c0e)) (q (ReplayFast.packedGroup 4 0x2b040bc822a80070054002800d01be005c34280030a3e0adc0b48033003e178400c869709d21fac5374019802a005c00182b70066007c274803a80070054002800d002e1a1406f8009003200cc2f0801b02d209cc001869722761fac0028b4114e5006e002800d01be005c199801900663c5c41d8f411e1e145c2778059000500660028015001a037c00b868502ee145c277801f03fe4e9c00480030d2e010c01187f1015a42141fb813b23e60a9200bc017003e00a200bc005002a003415b8033003e004e272810a801b002407f830b0ab5002600f801500260024006800b056e012a009c015001200341998013002202b42f1801f0016146428f82b7006613bc0b484e9002e2e8c48a4013803e0242006c00500a5002600280530012017c0054009800a04ac0978131002600340048de11d863b844f18e0b10de08e4741400d804e139c00c4009802a04bc098801b065a004c28d84ef0986044c00f81f5012200cc0ff80af0ae200246df8dcd1baa313401681670482000420f800c8013005400280790dbe21343f8850b093a12b435b80b3097a12ec07c872d0e561ec43a3800906f6032c0444013802a05dc28780130065006e097813100e624dc39482bd011e19bc142815b02ae086c01082308033007c028400d802a05dc21482b70682) (q (ReplayFast.packedGroup 3 0x54001803b0052042c000803300220ac4007400389ce00a404c8001802a000401b829f099d00060018007000200cc00f800d003a011c004800f825a03dc069400980020262003c005000200cc00f800d001200940094001801e028c00a800302620024097800f1872003400f8029015e001c000400f800a003400f8029015e15c4007801d01be043c0db87d91059003600f80150006130c004800d0e5e002c1a180ad034e01e400c86650ae2005a00cc015001a0024397834309ce012200bc2a700fd00360d38015000a000c06f84c30d2e13ac019800d015a008c3328571015d003600a84eb006605dc0ff8075014a) (ReplayFast.packedGroup 1 0x7c00a8005000600ec00380090066000400580df14fa008c26280ad25ba014c53784f70086142c16a83ab151500262758007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31488 : (runProg 6 (evenMask 217) (s31488,get4 s31488 0) p31488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h42 h46 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u23 := (R u87 Z1129 87)
  have u93 := (R u29 Z1447 29)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s31488 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z5130,Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z5989,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),(R Z7256 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4179 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5386 u107 107),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u112 Z2073 112),(R Z6310 u80 80),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2950 57),(R Z7596 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4498,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1406 32),(R Z5506 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 Z2435 112),Z6562,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3325,(R Z7832 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z833,Z4648,Z833,Z833⟩,⟨(R u65 Z1692 65),(R Z5751 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z6935 u80 80),Z2678,Z2678⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,Z5166,Z1118,Z1118⟩,⟨Z1962,Z6062,Z1962,Z1962⟩,⟨(R Z2880 u64 64),(R Z7423 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4280 u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1316,(R Z5409 u124 124),Z1316,Z1316⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6366,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u57 Z3011 57),(R Z7672 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4530,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u29 Z1464 29),(R Z5678 u107 107),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6622,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3384⟩,⟨⟨Z901,Z4694,Z901,Z901⟩,⟨Z1765,(R Z5812 u107 107),Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z7015 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1164 87),Z5188,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2002,Z6142,Z2002,Z2002⟩,⟨Z2909,(R Z7450 u80 80),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z345 4),Z4308,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1339,Z5453,Z1339,Z1339⟩,⟨Z2215,Z6450,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7715,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4599 u107 107),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1518,Z5701,Z1518,Z1518⟩,⟨Z2601,(R Z6716 u80 80),Z2601,Z2601⟩,Z3445⟩,⟨⟨(R u87 Z961 87),Z4717,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1825 4),Z5834,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),Z7084,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4130,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1200 32),Z5357,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2028,Z6214,Z2028,Z2028⟩,⟨(R u121 Z2934 121),(R (R Z7488 u64 64) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4365,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z5482,Z1377,Z1377⟩,⟨(R Z2346 u110 110),Z6514,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7786 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4629,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1608 32),(R Z5729 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2648,Z6846,Z2648,Z2648⟩,Z3501⟩,⟨⟨(R u68 Z1006 68),Z5080,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R Z5867 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R Z7162 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1093,Z5136,Z1093,Z1093⟩,⟨(R u46 Z1926 46),Z6006,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2833 117),Z7278,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4183,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1276 121),Z5391,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6322 u80 80),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7637,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z517,(R Z4504 u124 124),Z517,Z517⟩,⟨Z1422,Z5655,Z1422,Z1422⟩,⟨(R u79 Z2442 79),Z6570,(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3339⟩,⟨⟨(R u65 Z849 65),Z4678,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5793 u107 107) u124 124),Z1712,Z1712⟩,⟨Z2690,(R Z6958 u64 64),Z2690,Z2690⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,Z5170,Z1124,Z1124⟩,⟨(R Z1972 u110 110),Z6082,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2890,(R Z7431 u80 80),Z2890,Z2890⟩⟩,⟨⟨Z281,Z4284,Z281,Z281⟩,⟨Z1325,Z5413,Z1325,Z1325⟩,⟨(R u46 (R u42 Z2153 42) 46),Z6390,(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨(R u57 Z3015 57),(R Z7687 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4538,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u29 Z1472 29) u61 61),Z5683,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3412⟩,⟨⟨Z913,(R Z4698 u124 124),Z913,Z913⟩,⟨Z1782,(R Z5816 u107 107),Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R Z7035 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1175 87),Z5192,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2008,Z6162,Z2008,Z2008⟩,⟨(R u57 Z2918 57),(R Z7456 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4328,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,Z5459,Z1347,Z1347⟩,⟨(R u42 Z2256 42),Z6466,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3197,(R Z7732 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z640 79),(R Z4606 u107 107),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u78 Z1546 78),(R Z5705 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2608,Z6745,Z2608,Z2608⟩,Z3471⟩,⟨⟨(R u4 Z976 4),(R Z4722 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z5854 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z7120,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4154 u107 107),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1211 87),Z5361,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2036,Z6238,Z2036,Z2036⟩,⟨(R u121 Z2938 121),Z7512,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4470,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5486,Z1388,Z1388⟩,⟨(R u46 Z2356 46),(R Z6530 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3260,Z7797,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z748 79),Z4634,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1614 32),Z5739,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2661,(R Z6862 u64 64),Z2661,Z2661⟩,Z3528⟩,⟨⟨(R u68 Z1013 68),(R Z5085 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R u117 Z2781 117),(R Z7195 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,Z5146,Z1101,Z1101⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R Z7352 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,Z4187,Z228,Z228⟩,⟨Z1299,Z5395,Z1299,Z1299⟩,⟨(R u121 Z2128 121),(R Z6338 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2979 121),Z7643,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4508,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5660 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 Z2486 112),Z6594,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3353⟩,⟨⟨Z879,(R Z4684 u124 124),Z879,Z879⟩,⟨Z1735,(R (R Z5804 u107 107) u124 124),Z1735,Z1735⟩,⟨Z2704,(R Z6981 u64 64),Z2704,Z2704⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1128,(R Z5180 u124 124),Z1128,Z1128⟩,⟨(R Z1976 u110 110),(R Z6100 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2901,(R Z7436 u80 80),Z2901,Z2901⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4298,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1329,Z5417,Z1329,Z1329⟩,⟨Z2194,Z6409,Z2194,Z2194⟩,⟨(R (R Z3050 u107 107) u124 124),Z7695,(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4546,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5693,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨Z2560,Z6666,Z2560,Z2560⟩,Z3420⟩,⟨⟨Z917,Z4704,Z917,Z917⟩,⟨Z1803,Z5826,Z1803,Z1803⟩,⟨(R u53 Z2732 53),(R Z7053 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1179 87),Z5319,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2013,(R Z6174 u80 80),Z2013,Z2013⟩,⟨(R u57 Z2926 57),(R Z7463 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4354,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1359,Z5463,Z1359,Z1359⟩,⟨Z2295,(R Z6490 u64 64),Z2295,Z2295⟩,⟨(R Z3207 u110 110),(R Z7753 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4612 u107 107) u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5719 u107 107),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨Z2613,(R Z6787 u80 80),Z2613,Z2613⟩,Z3481⟩,⟨⟨(R u4 Z984 4),Z4729,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z5858,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R Z7136 u64 64),Z2753,Z2753⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4169,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1224,Z5367,Z1224,Z1224⟩,⟨(R u112 Z2058 112),Z6262,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2942 121),Z7522,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,Z4482,Z436,Z436⟩,⟨Z1392,(R Z5496 u124 124),Z1392,Z1392⟩,⟨Z2412,Z6538,Z2412,Z2412⟩,⟨(R u112 Z3293 112),Z7805,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4640 u124 124),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u32 Z1623 32),Z5743,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2666,(R Z6886 u80 80),Z2666,Z2666⟩,Z3547⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z5094,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u53 Z1885 53),Z5958,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),Z7217,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,(R Z5161 u107 107),Z1113,Z1113⟩,⟨Z1947,Z6050,Z1947,Z1947⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7397 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4266,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1309,(R Z5405 u124 124),Z1309,Z1309⟩,⟨(R u42 Z2140 42),Z6350,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3001 57),(R Z7651 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4518 u107 107),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u29 Z1450 29),(R Z5674 u107 107),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),Z6602,(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,Z3373⟩,⟨⟨Z888,Z4690,Z888,Z888⟩,⟨Z1761,(R (R Z5808 u107 107) u124 124),Z1761,Z1761⟩,⟨Z2715,(R Z7008 u64 64),Z2715,Z2715⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1160 87),(R Z5184 u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1986,Z6126,Z1986,Z1986⟩,⟨Z2905,(R Z7441 u80 80),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z335 4),(R Z4304 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,Z5448,Z1335,Z1335⟩,⟨Z2207,Z6422,Z2207,Z2207⟩,⟨(R Z3074 u64 64),Z7707,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u29 Z619 29),Z4552,(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u29 Z1509 29),Z5697,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2582,(R Z6686 u64 64),Z2582,Z2582⟩,Z3427⟩,⟨⟨(R Z942 u23 23),(R Z4710 u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1816 u107 107),Z5830,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2738 117),(R Z7075 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3958,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1193 32),Z5325,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2024,Z6193,Z2024,Z2024⟩,⟨(R u121 Z2930 121),(R (R Z7478 u64 64) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4361,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1370,(R Z5477 u107 107),Z1370,Z1370⟩,⟨(R Z2321 u61 61),Z6497,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3230,(R Z7767 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z4616 u107 107),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u87 Z1597 87),(R Z5724 u107 107),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2635,Z6823,Z2635,Z2635⟩,Z3493⟩,⟨⟨(R u4 Z990 4),Z5073,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z5862,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z7149,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4174,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5371,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2066,(R Z6302 u80 80),Z2066,Z2066⟩,⟨Z2946,(R Z7577 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z461 u14 14),Z4492,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1396,Z5501,Z1396,Z1396⟩,⟨(R (R Z2425 u15 15) u48 48),Z6549,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3317,Z7810,Z3317,Z3317⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4644,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5747 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2672,Z6912,Z2672,Z2672⟩,Z3564⟩,⟨⟨(R u117 Z1056 117),Z5100,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),Z5974,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),Z7242,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1087,Z5132,Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z5994,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),(R Z7264 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4180 u124 124),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1265 121),(R (R Z5387 u107 107) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2076 112),(R Z6314 u80 80),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2951 57),(R Z7622 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,Z4499,Z493,Z493⟩,⟨(R u32 Z1407 32),(R Z5507 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z6565 u64 64),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨Z3327,(R Z7842 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z840 65),Z4673,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5752,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R Z6937 u80 80),Z2679,Z2679⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5167,Z1119,Z1119⟩,⟨Z1963,Z6070,Z1963,Z1963⟩,⟨(R Z2881 u64 64),(R Z7424 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z270,Z4281,Z270,Z270⟩,⟨Z1317,Z5410,Z1317,Z1317⟩,⟨(R u46 (R u42 Z2148 42) 46),Z6370,(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,⟨(R u57 Z3012 57),(R Z7677 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4532,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z5679 u107 107),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6626 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3385⟩,⟨⟨Z903,Z4695,Z903,Z903⟩,⟨Z1770,(R Z5813 u107 107),Z1770,Z1770⟩,⟨(R u53 Z2722 53),(R Z7021 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1165 87),Z5189,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2003,Z6146,Z2003,Z2003⟩,⟨Z2910,(R (R Z7452 u64 64) u80 80),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z346 4),Z4310,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,(R Z5455 u107 107),Z1340,Z1340⟩,⟨Z2242,Z6453,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4600 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1543 78),(R Z5702 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2602,Z6725,Z2602,Z2602⟩,Z3446⟩,⟨⟨Z967,Z4718,Z967,Z967⟩,⟨(R u4 Z1827 4),(R Z5835 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z7087,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4132,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1202 32),Z5358,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2029,Z6226,Z2029,Z2029⟩,⟨(R u121 Z2935 121),Z7501,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4366,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z5483,Z1381,Z1381⟩,⟨Z2347,Z6525,Z2347,Z2347⟩,⟨(R Z3237 u61 61),Z7788,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u79 Z745 79),Z4630,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1609 32),Z5730,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2649,(R Z6847 u64 64),Z2649,Z2649⟩,Z3505⟩,⟨⟨(R u68 Z1008 68),Z5082,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z5868,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),(R Z7166 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1097,Z5137,Z1097,Z1097⟩,⟨Z1928,Z6010,Z1928,Z1928⟩,⟨(R u117 Z2834 117),(R Z7282 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4184,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1277 121),Z5392,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6326 u80 80),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2955 57),Z7640,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4505,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1423,Z5657,Z1423,Z1423⟩,⟨(R u79 Z2443 79),Z6574,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3341⟩,⟨⟨Z859,Z4680,Z859,Z859⟩,⟨(R u42 Z1720 42),(R Z5794 u107 107),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2693,Z6965,Z2693,Z2693⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z1125,Z5171,Z1125,Z1125⟩,⟨Z1973,Z6090,Z1973,Z1973⟩,⟨Z2891,(R (R Z7433 u64 64) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4290,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1326,Z5414,Z1326,Z1326⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6394,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z3036 121),Z7688,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4540,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5684 u124 124),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6650 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3413⟩,⟨⟨Z914,(R Z4700 u124 124),Z914,Z914⟩,⟨Z1787,Z5823,Z1787,Z1787⟩,⟨(R u53 Z2728 53),(R Z7036 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1176 87),Z5315,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2009,(R Z6166 u64 64),Z2009,Z2009⟩,⟨(R u57 Z2920 57),(R Z7458 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4338,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1348,Z5460,Z1348,Z1348⟩,⟨(R u42 Z2258 42),Z6470,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3199,Z7736,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z683 78),(R Z4608 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5706 u124 124),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨Z2609,Z6751,Z2609,Z2609⟩,Z3472⟩,⟨⟨(R u4 Z978 4),(R Z4724 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z5855,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z7123,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4156 u107 107),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1212 87),Z5362,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2052 u48 48),Z6250,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2939 121),Z7514,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4472,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5487,Z1389,Z1389⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6533,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨Z3261,Z7800,Z3261,Z3261⟩⟩,⟨⟨(R u79 Z749 79),Z4635,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1617 32),(R Z5740 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2662,(R Z6868 u64 64),Z2662,Z2662⟩,Z3530⟩,⟨⟨(R u68 Z1015 68),Z5086,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),(R Z5872 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2782 117),(R Z7196 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,Z5147,Z1102,Z1102⟩,⟨(R u46 Z1938 46),Z6034,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u117 Z2844 117),(R Z7361 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4188,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1300,Z5396,Z1300,Z1300⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6342 u80 80),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2981 121),Z7647,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z546,Z4509,Z546,Z546⟩,⟨(R Z1444 u124 124),Z5661,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2488 112),(R Z6597 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3355⟩,⟨⟨Z882,Z4686,Z882,Z882⟩,⟨Z1744,(R Z5805 u107 107),Z1744,Z1744⟩,⟨Z2705,Z6986,Z2705,Z2705⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3863,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1156 87),Z5181,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1977,Z6106,Z1977,Z1977⟩,⟨Z2902,(R Z7437 u80 80),Z2902,Z2902⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4300,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1330,Z5443,Z1330,Z1330⟩,⟨Z2196,Z6410,Z2196,Z2196⟩,⟨Z3061,(R Z7696 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R Z595 u80 80),Z4547,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5694,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨Z2575,(R Z6670 u64 64),Z2575,Z2575⟩,Z3422⟩,⟨⟨(R Z938 u23 23),Z4705,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1813 u107 107),Z5827,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2735 53),(R Z7071 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3886,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1180 87),Z5321,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2014,Z6178,Z2014,Z2014⟩,⟨(R u57 Z2927 57),(R (R Z7467 u64 64) u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4356,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1363,(R Z5473 u107 107),Z1363,Z1363⟩,⟨(R u46 Z2299 46),(R Z6492 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3208 u110 110),Z7757,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4613 u107 107),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u32 Z1560 32),(R Z5721 u107 107),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2622,(R (R Z6792 u64 64) u80 80),Z2622,Z2622⟩,Z3488⟩,⟨⟨(R u4 Z986 4),Z4730,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z5859,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z7142,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4170,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1234 u96 96),Z5368,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2059,Z6274,Z2059,Z2059⟩,⟨(R u121 Z2943 121),(R Z7530 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨Z1393,Z5497,Z1393,Z1393⟩,⟨Z2413,Z6541,Z2413,Z2413⟩,⟨(R u112 Z3298 112),Z7806,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4641,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5744 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2667,(R Z6900 u64 64),Z2667,Z2667⟩,Z3548⟩,⟨⟨(R u53 (R u29 Z1041 29) 53),Z5096,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u53 Z1891 53),Z5962,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2786 117),(R Z7237 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R (R Z5162 u107 107) u124 124),Z1114,Z1114⟩,⟨Z1951,Z6054,Z1951,Z1951⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7404 u80 80),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4270,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1310,Z5406,Z1310,Z1310⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6358,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u57 Z3002 57),(R Z7659 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4520 u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u29 Z1455 29),(R Z5675 u107 107),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),Z6606,(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,Z3375⟩,⟨⟨Z895,Z4691,Z895,Z895⟩,⟨(R Z1762 u106 106),(R Z5809 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2716 u124 124),Z7009,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1161 87),Z5185,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1995,Z6129,Z1995,Z1995⟩,⟨Z2906,(R (R Z7443 u64 64) u80 80),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z339 4),Z4305,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1336,Z5450,Z1336,Z1336⟩,⟨Z2210,Z6430,Z2210,Z2210⟩,⟨(R Z3075 u64 64),Z7710,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4590 u107 107),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1511 32),Z5698,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2585,Z6702,Z2585,Z2585⟩,Z3428⟩,⟨⟨(R u87 Z948 87),(R Z4712 u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1817 u107 107),Z5831,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2739 117),(R Z7076 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3966,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1196 32),Z5326,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2025,Z6194,Z2025,Z2025⟩,⟨(R u121 Z2931 121),(R Z7481 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z387,Z4362,Z387,Z387⟩,⟨Z1372,(R (R Z5478 u107 107) u124 124),Z1372,Z1372⟩,⟨(R Z2342 u110 110),Z6498,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7768 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4618 u107 107),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u79 Z1598 79),Z5726,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2637,(R Z6828 u64 64),Z2637,Z2637⟩,Z3495⟩,⟨⟨(R u68 Z999 68),Z5076,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z5864,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),(R Z7151 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3735⟩⟩,⟨⟨⟨Z175,Z4175,Z175,Z175⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5372,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u112 Z2067 112),(R Z6305 u80 80),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2947 57),Z7578,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4493,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1398,Z5502,Z1398,Z1398⟩,⟨(R u112 Z2429 112),Z6550,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3319,(R Z7811 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),Z4645,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5748,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2674,(R Z6916 u64 64),Z2674,Z2674⟩,Z3566⟩,⟨⟨(R u117 Z1059 117),Z5101,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),Z5978,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z7243,Z2806,Z2806⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,Z5134,Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z5998,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),(R Z7271 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4181,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R Z5388 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,(R Z6316 u80 80),Z2079,Z2079⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7633,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4502 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1412 32),Z5508,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z6566 u64 64),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3331⟩,⟨⟨(R u65 Z843 65),Z4674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5791 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R Z6940 u80 80),Z2680,Z2680⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z5168,Z1121,Z1121⟩,⟨Z1966,Z6074,Z1966,Z1966⟩,⟨(R Z2883 u64 64),(R Z7425 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z274 78),Z4282,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1319,Z5411,Z1319,Z1319⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6374,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 Z3013 57),(R Z7681 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4534,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5681,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6634,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3386⟩,⟨⟨Z908,Z4696,Z908,Z908⟩,⟨Z1771,(R (R Z5814 u107 107) u124 124),Z1771,Z1771⟩,⟨(R u53 Z2724 53),(R Z7026 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1169 87),(R Z5190 u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2004,Z6150,Z2004,Z2004⟩,⟨Z2911,(R Z7454 u80 80),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z347 4),Z4312,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,Z5456,Z1341,Z1341⟩,⟨(R u42 Z2245 42),Z6454,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3158,Z7724,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z634 78),(R Z4602 u107 107),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1544,Z5703,Z1544,Z1544⟩,⟨Z2606,(R Z6730 u64 64),Z2606,Z2606⟩,Z3469⟩,⟨⟨Z970,Z4719,Z970,Z970⟩,⟨(R u4 Z1828 4),(R Z5836 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z7108,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4142,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1205 u23 23),Z5359,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2030,(R Z6230 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z7510,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4367,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5484,Z1384,Z1384⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6526,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3258,Z7789,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z746 79),Z4632,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1611 32),Z5731,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2659,Z6858,Z2659,Z2659⟩,Z3506⟩,⟨⟨(R u68 Z1010 68),Z5083,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R Z5869 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),(R Z7191 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,Z5140,Z1098,Z1098⟩,⟨(R u46 Z1933 46),Z6018,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2835 117),(R Z7297 u80 80),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4185,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,Z5393,Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z6329 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7641,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4506,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1441 u96 96),Z5658,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u79 Z2447 79),Z6578,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3351⟩,⟨⟨Z864,(R Z4682 u124 124),Z864,Z864⟩,⟨(R u42 Z1726 42),(R Z5795 u107 107),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2698,(R Z6970 u64 64),Z2698,Z2698⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1126,Z5178,Z1126,Z1126⟩,⟨(R Z1974 u110 110),Z6094,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2895,(R Z7434 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R Z303 u15 15),Z4293,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1327,(R Z5415 u124 124),Z1327,Z1327⟩,⟨(R u46 (R u42 Z2155 42) 46),(R Z6398 u64 64),(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨(R u121 Z3038 121),Z7689,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4542 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z5685,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6654,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3417⟩,⟨⟨Z915,Z4701,Z915,Z915⟩,⟨Z1788,Z5824,Z1788,Z1788⟩,⟨(R u53 Z2729 53),(R Z7038 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1177 87),Z5316,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2010,(R Z6168 u64 64),Z2010,Z2010⟩,⟨(R u57 Z2921 57),(R (R Z7460 u64 64) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4346,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,(R Z5461 u124 124),Z1349,Z1349⟩,⟨(R Z2267 u48 48),Z6474,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3205 u110 110),(R Z7740 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4609 u107 107) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨Z2610,(R Z6763 u64 64),Z2610,Z2610⟩,Z3475⟩,⟨⟨(R u4 Z980 4),(R Z4726 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z5856,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),(R Z7127 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4160,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1215 87),(R Z5364 u107 107),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2055 u48 48),Z6253,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2940 121),Z7520,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4478 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R (R u46 (R Z2372 u14 14) 46) u48 48),Z6534,(R (R u46 (R Z2372 u14 14) 46) u48 48),(R (R u46 (R Z2372 u14 14) 46) u48 48)⟩,⟨Z3263,Z7801,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1618 32),Z5741,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2663,(R Z6873 u64 64),Z2663,Z2663⟩,Z3531⟩,⟨⟨(R u68 Z1016 68),Z5087,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z5914,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2783 117),(R Z7197 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5157 u107 107),Z1103,Z1103⟩,⟨(R u46 Z1939 46),(R Z6042 u80 80),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7376 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4254,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1302,Z5403,Z1302,Z1302⟩,⟨(R u46 (R u42 Z2137 42) 46),(R (R Z6345 u64 64) u80 80),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z2999,Z7649,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z548 4),Z4510,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5662,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 Z2497 112),(R Z6598 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3357⟩,⟨⟨Z885,Z4688,Z885,Z885⟩,⟨Z1750,(R Z5806 u107 107),Z1750,Z1750⟩,⟨(R Z2713 u124 124),(R Z6991 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3864,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1157 87),Z5182,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1982,Z6114,Z1982,Z1982⟩,⟨Z2903,(R Z7438 u80 80),Z2903,Z2903⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4302 u124 124),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1331,(R Z5445 u107 107),Z1331,Z1331⟩,⟨Z2198,Z6414,Z2198,Z2198⟩,⟨Z3072,(R Z7704 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z599,Z4548,Z599,Z599⟩,⟨(R u29 Z1505 29),(R Z5695 u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2576,Z6678,Z2576,Z2576⟩,Z3424⟩,⟨⟨(R Z940 u23 23),Z4706,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1814,Z5828,Z1814,Z1814⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7072 u80 80),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3930,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1181 87),Z5323,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2016,Z6182,Z2016,Z2016⟩,⟨(R u57 Z2928 57),(R Z7469 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4358 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1364,(R Z5475 u107 107),Z1364,Z1364⟩,⟨(R u46 Z2302 46),Z6493,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3209 u110 110),(R Z7758 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4614 u107 107),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u29 Z1566 29),(R (R Z5722 u107 107) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2623,(R Z6805 u64 64),Z2623,Z2623⟩,Z3489⟩,⟨⟨(R u4 Z987 4),Z4731,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z5860 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),(R Z7144 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4172,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,Z5369,Z1235,Z1235⟩,⟨(R u112 Z2061 112),Z6286,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2944 121),Z7567,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u42 Z450 42),Z4490,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1394,Z5498,Z1394,Z1394⟩,⟨Z2415,Z6545,Z2415,Z2415⟩,⟨(R u112 Z3304 112),(R Z7807 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4642,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5745,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2668,(R Z6902 u80 80),Z2668,Z2668⟩,Z3550⟩,⟨⟨(R u53 (R u29 Z1043 29) 53),Z5098,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u117 Z1900 117),Z5966,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z7238,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,(R Z5163 u107 107),Z1115,Z1115⟩,⟨Z1954,Z6058,Z1954,Z1954⟩,⟨Z2859,(R (R Z7410 u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z263 78),Z4272,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1311,Z5407,Z1311,Z1311⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6361,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u57 Z3003 57),Z7661,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4522,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u29 Z1458 29),(R Z5676 u107 107),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u112 (R Z2505 u80 80) 112),Z6610,(R u112 (R Z2505 u80 80) 112),(R u112 (R Z2505 u80 80) 112)⟩,Z3380⟩,⟨⟨Z897,Z4692,Z897,Z897⟩,⟨(R Z1763 u106 106),(R Z5810 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2717 u124 124),Z7010,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u87 Z1162 87),Z5186,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1998,Z6130,Z1998,Z1998⟩,⟨Z2907,(R Z7444 u80 80),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z340 4),Z4306,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1337,(R Z5451 u124 124),Z1337,Z1337⟩,⟨Z2212,Z6442,Z2212,Z2212⟩,⟨(R Z3078 u64 64),(R Z7711 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4592 u107 107),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1513 32),(R Z5699 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2598,(R Z6705 u64 64),Z2598,Z2598⟩,Z3430⟩,⟨⟨(R u87 Z954 87),Z4714,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1818,(R Z5832 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R Z7077 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4126,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1197 32),(R Z5354 u107 107),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2026,Z6202,Z2026,Z2026⟩,⟨(R u121 Z2932 121),(R (R Z7482 u64 64) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4363,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R Z5479 u107 107),Z1373,Z1373⟩,⟨(R Z2344 u110 110),Z6502,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7773,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4620 u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5727,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2639,Z6831,Z2639,Z2639⟩,Z3498⟩,⟨⟨(R u68 Z1002 68),Z5077,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z5865,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z7156,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4177 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1250 57),(R Z5382 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 Z2070 112),(R Z6306 u80 80),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2948 57),Z7586,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4494,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1401 32),Z5504,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 Z2430 112),Z6557,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3321,(R Z7816 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4646,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u1 Z1663 1),Z5749,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,(R Z6931 u64 64),Z2675,Z2675⟩,Z3568⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5127,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1909 117),Z5982,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2807 53),Z7245,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1090,(R Z5135 u124 124),Z1090,Z1090⟩,⟨Z1924,Z6002,Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z7273,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4182,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R Z5389 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R Z6318 u80 80),Z2083,Z2083⟩,⟨(R u57 Z2953 57),Z7634,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4503 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1413 32),(R Z5654 u107 107),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2441,(R Z6568 u64 64),Z2441,Z2441⟩,Z3337⟩,⟨⟨(R u65 Z845 65),Z4676,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5792 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2689,(R (R Z6945 u64 64) u80 80),Z2689,Z2689⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R Z5169 u124 124),Z1123,Z1123⟩,⟨(R Z1971 u110 110),Z6078,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2885 u64 64),(R Z7428 u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z277,Z4283,Z277,Z277⟩,⟨Z1322,(R Z5412 u124 124),Z1322,Z1322⟩,⟨(R u42 Z2151 42),Z6378,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3014 57),(R Z7686 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4536,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5682,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6642,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3388⟩,⟨⟨Z911,(R Z4697 u124 124),Z911,Z911⟩,⟨Z1777,(R (R Z5815 u107 107) u124 124),Z1777,Z1777⟩,⟨(R u53 Z2725 53),(R Z7030 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1172 87),(R Z5191 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2007,Z6158,Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R Z7455 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4322,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,Z5458,Z1346,Z1346⟩,⟨Z2250,Z6462,Z2250,Z2250⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7731 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4604 u107 107),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u78 Z1545 78),Z5704,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2607,Z6743,Z2607,Z2607⟩,Z3470⟩,⟨⟨(R u4 Z973 4),Z4720,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z5837,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R Z7117 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4148,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1209 87),(R Z5360 u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2033,(R Z6234 u80 80),Z2033,Z2033⟩,⟨(R u121 Z2937 121),(R Z7511 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4368,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,(R Z5485 u124 124),Z1387,Z1387⟩,⟨(R u46 (R u42 Z2354 42) 46),(R Z6529 u64 64),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨Z3259,(R Z7790 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z747 79),Z4633,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1612 32),Z5738,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2660,Z6860,Z2660,Z2660⟩,Z3527⟩,⟨⟨(R u68 Z1012 68),Z5084,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,(R Z5870 u124 124),Z1865,Z1865⟩,⟨(R u117 Z2780 117),(R Z7193 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R Z5145 u124 124),Z1100,Z1100⟩,⟨(R u46 Z1935 46),Z6022,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7342 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z225,Z4186,Z225,Z225⟩,⟨Z1296,(R Z5394 u124 124),Z1296,Z1296⟩,⟨(R u121 Z2126 121),(R Z6330 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2977 121),(R Z7642 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4507,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5659,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 Z2485 112),Z6582,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3352⟩,⟨⟨Z875,(R Z4683 u124 124),Z875,Z875⟩,⟨(R u42 Z1729 42),(R Z5802 u107 107),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2699,Z6976,Z2699,Z2699⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1127,Z5179,Z1127,Z1127⟩,⟨(R Z1975 u110 110),(R Z6098 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2896,(R Z7435 u80 80),Z2896,Z2896⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4296,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1328,(R Z5416 u124 124),Z1328,Z1328⟩,⟨(R u42 Z2160 42),Z6406,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z3040 121),Z7694,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4544 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5686,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6662,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3418⟩,⟨⟨Z916,Z4703,Z916,Z916⟩,⟨Z1789,(R Z5825 u124 124),Z1789,Z1789⟩,⟨(R u53 Z2731 53),Z7042,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3884,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1178 87),(R Z5318 u107 107),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2012,Z6170,Z2012,Z2012⟩,⟨(R u57 Z2922 57),(R Z7462 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4348,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6486,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3206,(R Z7747 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4610 u107 107) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z5717 u107 107),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨Z2611,(R Z6785 u80 80),Z2611,Z2611⟩,Z3477⟩,⟨⟨(R u4 Z982 4),(R Z4728 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R Z5857 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2752 117),Z7128,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4166,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1218 87),Z5365,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2056 u48 48),Z6254,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2941 121),(R Z7521 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4480 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5495,Z1391,Z1391⟩,⟨Z2401,Z6537,Z2401,Z2401⟩,⟨Z3292,Z7803,Z3292,Z3292⟩⟩,⟨⟨(R u79 Z751 79),(R Z4638 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1620 32),Z5742,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2665,(R Z6877 u64 64),Z2665,Z2665⟩,Z3534⟩,⟨⟨Z1023,Z5090,Z1023,Z1023⟩,⟨(R u53 Z1883 53),Z5954,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2784 117),(R (R Z7201 u64 64) u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R Z5159 u107 107),Z1105,Z1105⟩,⟨(R u46 Z1942 46),Z6046,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2846 117),(R Z7387 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z251,Z4256,Z251,Z251⟩,⟨Z1305,Z5404,Z1305,Z1305⟩,⟨(R u42 Z2138 42),(R (R Z6346 u64 64) u80 80),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3000 57),Z7650,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4511,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5672 u107 107),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z6600 u64 64),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3359⟩,⟨⟨Z887,Z4689,Z887,Z887⟩,⟨(R Z1760 u106 106),(R Z5807 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2714 u124 124),(R Z7000 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1158 87),Z5183,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1984,Z6118,Z1984,Z1984⟩,⟨Z2904,(R Z7439 u80 80),Z2904,Z2904⟩⟩,⟨⟨Z334,(R Z4303 u124 124),Z334,Z334⟩,⟨Z1334,Z5446,Z1334,Z1334⟩,⟨Z2202,Z6418,Z2202,Z2202⟩,⟨(R Z3073 u64 64),Z7706,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u29 Z618 29),Z4550,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u29 Z1507 29),Z5696,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2581,Z6682,Z2581,Z2581⟩,Z3425⟩,⟨⟨Z941,Z4708,Z941,Z941⟩,⟨(R Z1815 u107 107),(R Z5829 u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2737 117),(R Z7074 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3954,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1182,(R Z5324 u124 124),Z1182,Z1182⟩,⟨Z2021,Z6189,Z2021,Z2021⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7473 u64 64) u80 80),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4360 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1366,(R Z5476 u107 107),Z1366,Z1366⟩,⟨(R u46 Z2304 46),Z6494,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3211,(R Z7762 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4615 u107 107),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5723 u107 107),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2634,Z6821,Z2634,Z2634⟩,Z3491⟩,⟨⟨(R u4 Z989 4),Z4732,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R Z5861 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z7146,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4173,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),(R Z5370 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2064 112),(R Z6294 u80 80),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2945 121),Z7576,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4491,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u32 Z1395 32),(R Z5500 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2418,Z6546,Z2418,Z2418⟩,⟨(R (R Z3312 u96 96) u124 124),Z7809,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4643,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5746,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2671,Z6906,Z2671,Z2671⟩,Z3563⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5099 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1903 117),(R Z5970 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z7241,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,(R Z5164 u107 107),Z1116,Z1116⟩,⟨Z1957,Z6061,Z1957,Z1957⟩,⟨Z2878,(R Z7418 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z268 78),(R Z4278 u107 107),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1313,Z5408,Z1313,Z1313⟩,⟨(R u42 Z2145 42),Z6362,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z3010 57),(R Z7666 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4524,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u29 Z1459 29),(R (R Z5677 u107 107) u124 124),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),Z6618,(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,Z3382⟩,⟨⟨Z899,Z4693,Z899,Z899⟩,⟨(R Z1764 u106 106),(R (R Z5811 u107 107) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2718 u124 124),Z7013,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1163 87),(R Z5187 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2001,Z6138,Z2001,Z2001⟩,⟨Z2908,(R Z7448 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z341 4),Z4307,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,Z5452,Z1338,Z1338⟩,⟨Z2213,(R Z6446 u64 64),Z2213,Z2213⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7713,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4598 u107 107),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1515 32),Z5700,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2600,(R Z6710 u64 64),Z2600,Z2600⟩,Z3441⟩,⟨⟨(R u87 Z956 87),Z4716,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1822 4),Z5833,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R (R Z7081 u64 64) u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4128,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1198,Z5355,Z1198,Z1198⟩,⟨Z2027,Z6206,Z2027,Z2027⟩,⟨(R u121 Z2933 121),(R (R Z7487 u64 64) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4364,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z5480 u107 107),Z1375,Z1375⟩,⟨(R Z2345 u110 110),Z6510,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7781 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),Z4626,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1607 32),Z5728,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2645,Z6833,Z2645,Z2645⟩,Z3500⟩,⟨⟨(R u68 Z1004 68),(R Z5079 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R Z5866 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z7158,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4178 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5384 u107 107),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u112 Z2071 112),(R Z6309 u80 80),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7588,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4496,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1405 32),Z5505,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6561,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3323,(R Z7822 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z4647,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5750 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R Z6934 u80 80),Z2677,Z2677⟩,Z3570⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R Z5129 u107 107),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1911 117),Z5986,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2808 53),Z7248,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31488 ok31488)
