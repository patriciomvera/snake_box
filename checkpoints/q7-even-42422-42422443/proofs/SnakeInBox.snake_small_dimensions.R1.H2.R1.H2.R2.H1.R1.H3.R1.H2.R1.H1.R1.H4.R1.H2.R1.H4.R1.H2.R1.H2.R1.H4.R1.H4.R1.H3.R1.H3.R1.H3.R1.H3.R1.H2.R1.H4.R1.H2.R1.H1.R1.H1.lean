import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s35419 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3187075) (lf 7010510430214329516058) (lf 286725)) (node (lf 26941055082509) (lf 1135001672419770412) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 9150611998930776129622) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484269) (lf 7674692288364302270476) (lf 16980484269) (lf 16980484269))) (node (node (lf 5167751181) (lf 918836587625283642) (lf 972865486616985632) (lf 5167751181)) (node (lf 11363716799950764785700) (lf 1135043453861691444) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038389123694614) (lf 1022399588314824718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114800375) (lf 7674638246268285353998) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155865) (lf 1008923973201428566) (lf 882809986743828542) (lf 5973155865)) (node (lf 16980091053) (lf 1008908577555513402) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 1022421579755667488) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 828752501322219556) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 963864884029063212) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 9298194953222417596492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 1044959922616074328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 7969687076654419230742) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597603) (lf 819749699107340332) (lf 8191210137324945391642) (lf 1597603)) (node (lf 6936768500368374268044) (lf 963872580610506804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125265038) (lf 9371972933313251541088) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194609) (lf 1044912086343974924) (lf 7584194609) (lf 7584194609))) (node (node (lf 5435957263) (lf 1144016568860000314) (lf 855775194840023078) (lf 5435957263)) (node (lf 9076653869361651925158) (lf 8265069186607118663734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 124804637294614) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 8191246159524894654478) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 102264984453258) (lf 123152819290117) (lf 999906875724759108) (lf 102264984453258)) (node (lf 17114325175) (lf 9150593969139103825978) (lf 17114325175) (lf 17114325175)) (node (lf 6510338081) (lf 1022413883576811558) (lf 6510338081) (lf 6510338081)) (node (lf 3490077) (lf 96766956109872) (lf 3490077) (lf 3490077))) (node (node (lf 1026915284114751620) (lf 7527109346167288709164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 9371909873022863589454) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 855765302456598540) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473749) (lf 7010501420816051503126) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 1144008872278605868) (lf 747685505248051232) (lf 1630343)) (node (lf 12819161231) (lf 963883575726948404) (lf 12819161231) (lf 12819161231)) (node (lf 941365585509941392) (lf 1135032458745348196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 5682272792713718054926) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 1144026464464650316) (lf 7969840217733447778360) (lf 14027202705)) (node (lf 16711622809) (lf 9150593966940080570422) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570696) (lf 1022401787874983958) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007675) (lf 891795199524126742) (lf 1007675) (lf 1007675))) (node (node (lf 2214813719) (lf 126452763590758) (lf 999917870841036888) (lf 2214813719)) (node (lf 4765294659) (lf 9372080998813587701818) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 1022420481854636088) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260721) (lf 999902481302143036) (lf 3260721) (lf 3260721))) (node (node (lf 3825541159) (lf 918828889500385324) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 1035945568885194836) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 8191029985643268849676) (lf 892971) (lf 892971)) (node (lf 3391845) (lf 8191201127926667378710) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384601) (lf 918834388467810358) (lf 7674701306558673305632) (lf 1384601)) (node (lf 11879686313) (lf 1144031961552699444) (lf 11879686313) (lf 11879686313)) (node (lf 12544200349672429731908) (lf 124804503011340) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7852564533) (lf 7010456380421731205134) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 117656670355540) (lf 8191210156016643063868) (lf 1237015)) (node (lf 846779546229620890) (lf 9372080996614564446262) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321741) (lf 1022407285701640218) (lf 6510321741) (lf 6510321741)) (node (lf 140204243271902) (lf 84672328204314) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228046863) (lf 139646433361927) (lf 4228046863) (lf 4228046863)) (node (lf 8412634141899923931268) (lf 963882477960216652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 1044959920871243838) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309881) (lf 999913476418420816) (lf 3309881) (lf 3309881))) (node (node (lf 15637881001) (lf 963864885774172204) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027697860) (lf 126451354222676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1071986468854513834) (lf 7969714092754625363980) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3506539) (lf 8191291199919214952470) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 792718202986954778) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 9372080991117006307372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 9150621006130030886998) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 855760901188861964) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 102263641767994) (lf 8560289137286418513952) (lf 918813498284261508)) (node (lf 31339772698647) (lf 837769591886659638) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 1022408384407977998) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 7010609502809062080526) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 117656670568534) (lf 7969930293024530235454) (lf 14563877015)) (node (lf 69823216705591) (lf 1116994970223018042) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162959) (lf 1022435873407041568) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178761) (lf 891802896105521188) (lf 3178761) (lf 3178761))) (node (node (lf 11476983971) (lf 1116987273641361452) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1144026463994773580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8781695141208057757862) (lf 5682236762817187397644) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 6051252714582900473878) (lf 3490125) (lf 3490125)))) (node (node (node (lf 565253) (lf 927836090298646572) (lf 8191246166121964421146) (lf 565253)) (node (lf 8707709974640019669132) (lf 102262098051124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 9371981940512506298464) (lf 62127843434573) (lf 62127843434573)) (node (lf 7583965233) (lf 738671712278970382) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288604689) (lf 112159112200268) (lf 7674692308155511570480) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 1026920777310175286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 124806382125104) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238745) (lf 8191327224318187470862) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4093861901) (lf 1135030260326170720) (lf 8191291226307494019142) (lf 4093861901)) (node (lf 12819308721) (lf 1026922977138868282) (lf 12819308721) (lf 12819308721)) (node (lf 6510321745) (lf 1022424878693253158) (lf 6510321745) (lf 6510321745)) (node (lf 3473695) (lf 855785094202769464) (lf 3473695) (lf 3473695))) (node (node (lf 10847144904496058220550) (lf 8264979109117012951084) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 9371954909019137376334) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 972858892768444428) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424599) (lf 7010555464011580047382) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869320014184452) (lf 113258623778868) (lf 7674638256163890004000) (lf 79791760605869320014184452)) (node (lf 1071953479747289230) (lf 1117005965339246644) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728595) (lf 9372081021903331885156) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 6936651389728249266190) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 963883578881130574) (lf 7969849224932702535736) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 1026920778115612726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 1022413882503069718) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 114852565098911132447113276) (lf 999881590581215254) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214780943) (lf 1135033558861054054) (lf 2214780943) (lf 2214780943)) (node (lf 13624729795) (lf 9298086866831360507980) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 1022435875017654328) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424565) (lf 972881983049498686) (lf 3424565) (lf 3424565))) (node (node (lf 7046766629) (lf 8265069181109560524844) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 1144031961552699476) (lf 51132727140421) (lf 51132727140421)) (node (lf 614443) (lf 6936669403027247153164) (lf 614443) (lf 614443)) (node (lf 3539301) (lf 7969849206241004863510) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9597722763) (lf 963870384741597238) (lf 8560145022098342395936) (lf 9597722763)) (node (lf 3959857203) (lf 1117015860944044084) (lf 3959857203) (lf 3959857203)) (node (lf 12544308438262711230532) (lf 1022407284762116108) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16980549861) (lf 693632414114856974) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782145171) (lf 125353251864660) (lf 891816086486958140) (lf 118209782145171)) (node (lf 4094124085) (lf 8265060181606887161914) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 1022420479841370138) (lf 8389369941) (lf 8389369941)) (node (lf 1148553160883421374) (lf 747685509006147616) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10551960982613844508694) (lf 1135043453861691399) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 1022431477910601798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473723) (lf 1044953870738718808) (lf 3473723) (lf 3473723))) (node (node (lf 3959775243) (lf 8486511174787770613804) (lf 3959775243) (lf 3959775243)) (node (lf 1062962225558880396) (lf 139646433362004) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194637) (lf 7010501415318493364236) (lf 7584194637) (lf 7584194637)) (node (lf 3359091) (lf 6493974574551758274586) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 7010609509406131847194) (lf 1204359)) (node (lf 103915460059277) (lf 963870381587218484) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439694991) (lf 1144031961552912470) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449927759) (lf 882782498953134092) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 1026922978548154426) (lf 7674728330355460833316) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 918834385179476022) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 1022421578547707918) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 7305766415188206534670) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458905) (lf 1135024762163740677) (lf 8191327250706466537534) (lf 12416458905)) (node (lf 1564859) (lf 8412679170193105797178) (lf 1564859) (lf 1564859)) (node (lf 17114587351) (lf 1022408385884373028) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 999889287162609700) (lf 3162391) (lf 3162391))) (node (node (lf 55528894308389) (lf 7527091331768779194412) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 1008919572671791182) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 675621317361451020) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457359) (lf 6936696430122569564182) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1613957) (lf 1026915281966759980) (lf 972862188082102298) (lf 1613957)) (node (lf 11879669903) (lf 112155823800372) (lf 11879669903) (lf 11879669903)) (node (lf 101553901350691461164236816) (lf 9298276029010826690656) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974899) (lf 855765302590816270) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 1008918475777507404) (lf 7674728336952530599984) (lf 10805715087)) (node (lf 66524279119913) (lf 1144014369366638646) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297584074776) (lf 124807724302404) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933528) (lf 720658413683736598) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6241394701) (lf 1035953267547095140) (lf 8560262136579375169606) (lf 6241394701)) (node (lf 12685090977) (lf 9150620990736868098106) (lf 12685090977) (lf 12685090977)) (node (lf 6510288929) (lf 124805710577702) (lf 6510288929) (lf 6510288929)) (node (lf 3309861) (lf 999900282278887480) (lf 3309861) (lf 3309861))) (node (node (lf 12282290339) (lf 9150422824656682041388) (lf 12282290339) (lf 12282290339)) (node (lf 15638143177) (lf 1117005965339525198) (lf 15638143177) (lf 15638143177)) (node (lf 1049465172316979368) (lf 5682272791614206427148) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178841) (lf 7674674279463350894614) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646727) (lf 123154362794036) (lf 7010591498306157215776) (lf 1646727)) (node (lf 1450033) (lf 136347495596084) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 9298276032309361573990) (lf 1761491) (lf 1761491)) (node (lf 8389599349) (lf 7969669057857863204878) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 1026933973664432206) (lf 7969885253729721565240) (lf 14161207443)) (node (lf 105016045559963) (lf 1035927977370370102) (lf 105016045559963) (lf 105016045559963)) (node (lf 14899888330) (lf 1022425977131155478) (lf 14899888330) (lf 14899888330)) (node (lf 16980476092) (lf 747682210471264282) (lf 16980476092) (lf 16980476092))) (node (node (lf 6375612431) (lf 136348368306288) (lf 6375612431) (lf 6375612431)) (node (lf 46734412161093) (lf 1035940071327039564) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 1022431477239513148) (lf 1892579) (lf 1892579)) (node (lf 3359031) (lf 107762072387652) (lf 3359031) (lf 3359031))) (node (node (lf 11879653543) (lf 1008900880974118956) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 1117015860944044116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941707) (lf 693631314603229196) (lf 1941707) (lf 1941707)) (node (lf 3457383) (lf 7674728322658879438870) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10403045515) (lf 100064618741814) (lf 7674737335355692335136) (lf 10403045515)) (node (lf 12282388627) (lf 1117018059967332404) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1022421578413490188) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 6936696425724523053070) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870386017198214) (lf 7516880903) (lf 936852082760745020) (lf 963870386017198214)) (node (lf 8389107771) (lf 9150503897146556252218) (lf 8389107771) (lf 8389107771)) (node (lf 53332690001999) (lf 1022431474957811738) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523817073) (lf 855771900063236128) (lf 8523817073) (lf 8523817073))) (node (node (lf 270361) (lf 1144052852273938437) (lf 270361) (lf 270361)) (node (lf 98530627489893313900199942) (lf 9298167931624653324364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1044959921408114758) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 5903651740395191353366) (lf 3547567) (lf 3547567))) (node (node (lf 11611234443) (lf 9371954890327439704108) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 8412724221582542372950) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 7010510422517748121612) (lf 7315693613) (lf 7315693613)) (node (lf 3506547) (lf 7305631313796454940698) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 8191201130125690634266) (lf 1335435)) (node (lf 130304812916909) (lf 1116992771199516724) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297862) (lf 8486529217773582450784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958119) (lf 936825694481678348) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 102263641997370) (lf 8191327236412815376420) (lf 1187857)) (node (lf 135802102669479) (lf 8486421108292781178934) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1022435872199081998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121032793) (lf 8191210130727875624974) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269787) (lf 1144031962157006934) (lf 891820484533469252) (lf 1269787)) (node (lf 2089151) (lf 9371909862027747311674) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 1022425978070679588) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 846773496901500976) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 819749697698054188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 8412679181188222074958) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 747678911399510028) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293521) (lf 7969714098252183502870) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 94566926385196) (lf 6789140497428692369440) (lf 581639)) (node (lf 12819243151) (lf 112157702848564) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573265) (lf 9150621013826612281444) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023669) (lf 972858892902662158) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 112159246647372) (lf 999895880608481328) (lf 11879456909)) (node (lf 12416639145) (lf 9150548930943806783542) (lf 12416639145) (lf 12416639145)) (node (lf 136903762043081) (lf 9932922972) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531562716496056) (lf 828744804740825110) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1279072875734892570) (lf 1117018060974129252) (lf 8191327260602071187536) (lf 1279072875734892570)) (node (lf 104466222612640) (lf 1135009369001164858) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025179297) (lf 1022435874480783408) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 891816090245054524) (lf 3440941) (lf 3440941))) (node (node (lf 8486322021408760414342) (lf 7896125292435443646508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679563) (lf 9372062995410194464846) (lf 1679563) (lf 1679563)) (node (lf 909421) (lf 7010438364923710062604) (lf 909421) (lf 909421)) (node (lf 3318163) (lf 7305757412386998288406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646725) (lf 136348502523956) (lf 7969840204539308245024) (lf 1646725)) (node (lf 11879686313) (lf 1026938369496236084) (lf 11879686313) (lf 11879686313)) (node (lf 1728659) (lf 1144050653250650224) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 5903651735997144842254) (lf 8389566565) (lf 8389566565))) (node (node (lf 83572884127876) (lf 1135020364721520718) (lf 8560289150480558047288) (lf 83572884127876)) (node (lf 105015911211163) (lf 1135007169977909302) (lf 105015911211163) (lf 105015911211163)) (node (lf 122059885199514) (lf 999881587292880918) (lf 122059885199514) (lf 122059885199514)) (node (lf 8523604031) (lf 855768601528352794) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375563287) (lf 138546787516423) (lf 6375563287) (lf 6375563287)) (node (lf 97926681079912863791333380) (lf 1144026463994544204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 972881979761164350) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506487) (lf 108861584015430) (lf 3506487) (lf 3506487))) (node (node (lf 12416524453) (lf 1135001672419541036) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 125351842578516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958059) (lf 6789122472035066576908) (lf 1958059) (lf 1958059)) (node (lf 3359083) (lf 891795195766030358) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13624369291) (lf 1135007170716205110) (lf 7969930276531855818784) (lf 13624369291)) (node (lf 33538661834789) (lf 1144040757645852724) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151174) (lf 124803965747212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 8191075022739054264334) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 138547391594580) (lf 8560262131081817030716) (lf 3825410071)) (node (lf 8389107757) (lf 8486430117691059191866) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 1022407286104293408) (lf 8523620447) (lf 8523620447)) (node (lf 8389599329) (lf 972865490375082016) (lf 8389599329) (lf 8389599329))) (node (node (lf 6509830161) (lf 819749693805723692) (lf 6509830161) (lf 6509830161)) (node (lf 127007486189767) (lf 9150611993433217990732) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563297027211302) (lf 1044959922079203408) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162439) (lf 6936669408524805292054) (lf 3162439) (lf 3162439))) (node (node (lf 12550758563) (lf 9371972904725949218860) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 9298167937122211463254) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 792710506405560332) (lf 16980484325) (lf 16980484325)) (node (lf 3449251) (lf 8191075029336124031002) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286739) (lf 3375485) (lf 747682206713167898) (lf 286739)) (node (lf 33538393350157) (lf 1144008871808729132) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300559) (lf 9298185951520720978006) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 7969840193544191967244) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 927843786745823290) (lf 8191327234213792120864) (lf 112711552835723)) (node (lf 1499191) (lf 1144050653250650164) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 1022401787338113038) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130791) (lf 792711605917188110) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 1008923973335646294) (lf 7674737351848366751806) (lf 10268893333)) (node (lf 138551150198956) (lf 1026922976333430842) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101321431) (lf 1022424878290599968) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 846766899831734308) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 1008900880973856812) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 9371981929517390020684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 124809468690524) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 693636812161368086) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 837764097616855084) (lf 8560145018799807512602) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 1008908577555300404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092016033906830) (lf 1035951067114553440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161873) (lf 675621317495668750) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214731789) (lf 1144016568994218042) (lf 7969885243834116915238) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 927841586313281590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 124804905730074) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 936826793993306126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214813709) (lf 123154228707424) (lf 8560289157077627813956) (lf 2214813709)) (node (lf 12819341497) (lf 9298167921729048674362) (lf 12819341497) (lf 12819341497)) (node (lf 53332555800657) (lf 1022418281623388198) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522845) (lf 999895884232376368) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284316102788) (lf 7600896322462261133356) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14564270279) (lf 1008919573745631310) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 882786900220870668) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490133) (lf 747680007689912342) (lf 3490133) (lf 3490133)))) (node (node (node (lf 204817) (lf 100064484048948) (lf 6789194540624220913696) (lf 204817)) (node (lf 16040386703) (lf 1008919572671742004) (lf 16040386703) (lf 16040386703)) (node (lf 1008921229322190992) (lf 1144039658134306916) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 5903633721598635327502) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 1144026464598868044) (lf 846777891189915704) (lf 1812127763)) (node (lf 1116994424628641944) (lf 9298167919530025418806) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1008925627905540248) (lf 1022405086409916438) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072701) (lf 936831195797913622) (lf 2072701) (lf 2072701))) (node (node (lf 2214813711) (lf 126452897808486) (lf 1044953867785830488) (lf 2214813711)) (node (lf 13356277955) (lf 8265069198701746569292) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062240) (lf 1022421581366280248) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309873) (lf 1044938477575929916) (lf 3309873) (lf 3309873))) (node (node (lf 7046766631) (lf 9150503889449974857772) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 117655261069396) (lf 1663171) (lf 1663171)) (node (lf 909411) (lf 5903651734897633214476) (lf 909411) (lf 909411)) (node (lf 3424613) (lf 8560136009401529499670) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646745) (lf 927841587722567734) (lf 7969849211738563002400) (lf 1646745)) (node (lf 11879686289) (lf 1026943867054456884) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 1022399588180606988) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7852433461) (lf 7305604285601620901902) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838921751) (lf 117656804573268) (lf 8560145037491505184828) (lf 5838921751)) (node (lf 855786745484361882) (lf 7600977394952135344186) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 1022408385213284378) (lf 8389402717) (lf 8389402717)) (node (lf 140204243271870) (lf 999883789604470810) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375530511) (lf 139647037456496) (lf 6375530511) (lf 6375530511)) (node (lf 1026930679425286276) (lf 9150548943038434689100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 1022425980218163268) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359035) (lf 1044949472692207696) (lf 3359035) (lf 3359035))) (node (node (lf 1400875) (lf 9150548925446248644652) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 1117019159478976596) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941613) (lf 720652912367501324) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 972859989058846742) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 8191147086930162090010) (lf 1335429)) (node (lf 103915728511147) (lf 837769590141796404) (lf 103915728511147) (lf 103915728511147)) (node (lf 131406606508239) (lf 9298194958719975735382) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523751535) (lf 8191210129628363997196) (lf 8523751535) (lf 8523751535))) (node (node (lf 7527046280383705464964) (lf 963872583764852794) (lf 792723700545093668) (lf 7527046280383705464964)) (node (lf 34638307581975) (lf 8264979114614571089974) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 1022413881966198798) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 7674692289463813898254) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 117656804786262) (lf 936853182272372798) (lf 10805780629)) (node (lf 8523341883) (lf 1135009369000935482) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862871) (lf 124805307924512) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 936838892379308068) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 1135001672419278892) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 9298276018015710412876) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 5903597691702104670220) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359055) (lf 6125039690877872898070) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 94566926155820) (lf 7969930273233320935450) (lf 1155205)) (node (lf 8707709976289488437388) (lf 1116994970222805044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 1117015860944175200) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225344864161882050265136) (lf 792714907807514638) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5436088337) (lf 112159246417996) (lf 846773493143404592) (lf 5436088337)) (node (lf 1515577) (lf 1035927976699134006) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 124806918996024) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641238713) (lf 999877188910809102) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241345549) (lf 1135030260460388448) (lf 8560226107782356140102) (lf 6241345549)) (node (lf 12819308705) (lf 9150611983537613340730) (lf 12819308705) (lf 12819308705)) (node (lf 6510321697) (lf 1022425978204897318) (lf 6510321697) (lf 6510321697)) (node (lf 3490079) (lf 936849887495585848) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120682653817520134) (lf 8412553061706957799468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 1026933972255146062) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 81373256450060) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473751) (lf 792716003963699222) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1187975) (lf 113258757996596) (lf 792721501521838112) (lf 1187975)) (node (lf 1071961176731369614) (lf 117653516222516) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5839167571) (lf 1117019159479058534) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7010438366023221690382) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 963883579015348302) (lf 855785090444673080) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 9150611981338590085174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454455960) (lf 1022418280549646358) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980541676) (lf 1044917586855002134) (lf 16980541676) (lf 16980541676))) (node (node (lf 4228128791) (lf 1135033558995271782) (lf 4228128791) (lf 4228128791)) (node (lf 14161600707) (lf 9371873843126332932172) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491)) (node (lf 3473717) (lf 104463537504318) (lf 3473717) (lf 3473717))) (node (node (lf 3825606697) (lf 8412643133699505373228) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 1026943867054456916) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 7010456379322219577356) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359079) (lf 855766398747000854) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10403029131) (lf 1026920779524898870) (lf 7305793446681575456800) (lf 10403029131)) (node (lf 3959873587) (lf 1135030259721961524) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1022408384273760268) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8191048001141289992206) (lf 2023543) (lf 2023543))) (node (node (lf 819738705199775878) (lf 126452897726548) (lf 8191246184813662093372) (lf 819738705199775878)) (node (lf 68723570860085) (lf 8412634134196832010298) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369933) (lf 1022421579353014298) (lf 8389369933) (lf 8389369933)) (node (lf 8523849849) (lf 792721505279934496) (lf 8523849849) (lf 8523849849))) (node (node (lf 10551960982613844508686) (lf 1135043454599921784) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 47834058006599) (lf 8486511192379956658252) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229092) (lf 1022435875957178438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 122055723565148) (lf 3506491) (lf 3506491))) (node (node (lf 1417387) (lf 1008900882047959084) (lf 1417387) (lf 1417387)) (node (lf 1062963875027648652) (lf 1135043453861691476) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194605) (lf 7231862344203410636812) (lf 7584194605) (lf 7584194605)) (node (lf 3391859) (lf 6789122479731647971354) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 7674692296060883664922) (lf 1335431)) (node (lf 103915728511141) (lf 1008906378532012084) (lf 103915728511141) (lf 103915728511141)) (node (lf 131406606491847) (lf 9298276023513268551766) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735119) (lf 8191237151226128269324) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892722831) (lf 1026922978682372154) (lf 7969876235535350530084) (lf 13892722831)) (node (lf 101717107957911) (lf 7896125297933001785398) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 1022424877082640398) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 7674701296663068655630) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942553) (lf 1135024762768031830) (lf 8560262132181328658494) (lf 14563942553)) (node (lf 17114325179) (lf 8486466146488078221370) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 1022413883442593828) (lf 17114587343) (lf 17114587343)) (node (lf 3277079) (lf 1044925283436396580) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 819749695819005996) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 1026933971449708622) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 693635715870965772) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490127) (lf 7010483406417541988374) (lf 3490127) (lf 3490127)))) (node (node (node (lf 122887) (lf 1026915279751708679) (lf 999883785980575770) (lf 122887)) (node (lf 12819243175) (lf 963882476215304244) (lf 12819243175) (lf 12819243175)) (node (lf 114912858317001) (lf 9372063005305799114848) (lf 114912858317001) (lf 114912858317001)) (node (lf 811059) (lf 882786900355088398) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 1026932874152804428) (lf 882802290162434096) (lf 11879456911)) (node (lf 66524279119897) (lf 8265105215404137693238) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 124807858520134) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521933496) (lf 738672812193251350) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6241624097) (lf 1035953267681312868) (lf 999907975236386886) (lf 6241624097)) (node (lf 12685025441) (lf 9298194943326812946490) (lf 12685025441) (lf 12685025441)) (node (lf 6510223393) (lf 1044959919260631078) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 1044936278552674360) (lf 3260711) (lf 3260711))) (node (node (lf 15503515811) (lf 9297996777246626889772) (lf 15503515811) (lf 15503515811)) (node (lf 5302231115) (lf 1135020364117442638) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 5903633720499123699724) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227993) (lf 828744800982728726) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1187973) (lf 8926396468) (lf 7969822190140798730272) (lf 1187973)) (node (lf 1369121227708629008) (lf 138546787287092) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14430134467) (lf 9372063008604333998182) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 675618015605342222) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013756563) (lf 113258624057422) (lf 8191246182614638837816) (lf 12013756563)) (node (lf 103916399648923) (lf 9150620988537844842550) (lf 103916399648923) (lf 103916399648923)) (node (lf 14899888282) (lf 1022431474689376278) (lf 14899888282) (lf 14899888282)) (node (lf 139104597409980) (lf 792718206745051162) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 6375858209) (lf 136348502524016) (lf 6375858209) (lf 6375858209)) (node (lf 55531042054213) (lf 112157702914124) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 1022435875286089788) (lf 1859779) (lf 1859779)) (node (lf 3408183) (lf 999906879348654148) (lf 3408183) (lf 3408183))) (node (node (lf 12416524455) (lf 1026915279752036396) (lf 12416524455) (lf 12416524455)) (node (lf 100344237589254090412032012) (lf 1135030259721961556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941675) (lf 8191048000041778364428) (lf 1941675) (lf 1941675)) (node (lf 3506535) (lf 882787996511272982) (lf 3506535) (lf 3506535)))) (node (node (node (lf 11476787339) (lf 1116992772072472630) (lf 7969885240535582031904) (lf 11476787339)) (node (lf 12550824099) (lf 1144039658134208564) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1022425976460066828) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 7010483402019495477262) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870385950048390) (lf 9060614228) (lf 8560226102284798001212) (lf 963870385950048390)) (node (lf 4094074925) (lf 9371864826031473524794) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 124804905271322) (lf 6510338135) (lf 6510338135)) (node (lf 8523817057) (lf 882793497827508256) (lf 8523817057) (lf 8523817057))) (node (node (lf 270353) (lf 1144052852743716988) (lf 270353) (lf 270353)) (node (lf 98531217785703672605851654) (lf 9371954907919625748556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1022435876628267088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260741) (lf 6125012669280108625942) (lf 3260741) (lf 3260741))) (node (node (lf 1400995) (lf 1026915280557473836) (lf 1400995) (lf 1400995)) (node (lf 52232238784527) (lf 8486511197877514797142) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 747674510131773452) (lf 8389501005) (lf 8389501005)) (node (lf 3539315) (lf 7674566195271317061658) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 7674701303260138422298) (lf 1597579)) (node (lf 103915460010125) (lf 1144014369366392884) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 1026943867859796064) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 8191291194421656813580) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140973581) (lf 1116994971095728186) (lf 8560289139485441769508) (lf 1140973581)) (node (lf 135802102669463) (lf 918834387058524214) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1022439170734014478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121032761) (lf 8560145012202737745934) (lf 8121032761) (lf 8121032761))) (node (node (lf 483355) (lf 1026943869269082208) (lf 8560181070686570725444) (lf 483355)) (node (lf 12819325111) (lf 8412724206189379584058) (lf 12819325111) (lf 12819325111)) (node (lf 6510338141) (lf 1022431475628900388) (lf 6510338141) (lf 6510338141)) (node (lf 3391773) (lf 855780696156258352) (lf 3391773) (lf 3391773))) (node (node (lf 774711505958748292) (lf 9150404810258172526636) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047094345) (lf 8486466157483194499150) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 792714907673296908) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375445) (lf 720658409925640214) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171591) (lf 94567060602924) (lf 6936714450018637217824) (lf 1171591)) (node (lf 16040583345) (lf 1117004865827602484) (lf 16040583345) (lf 16040583345)) (node (lf 123709085556937) (lf 9298194966416557129828) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 81373390667790) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1117004866834595916) (lf 1044931877553274928) (lf 14026940557)) (node (lf 12416639129) (lf 8412724203990356328502) (lf 12416639129) (lf 12416639129)) (node (lf 136903762043033) (lf 15234924636) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121530463204868280) (lf 846759203250339862) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10478164998020239933452) (lf 1135032459349426276) (lf 999913472794525776) (lf 10478164998020239933452)) (node (lf 104466222547104) (lf 1144016568390123578) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025113761) (lf 124806381666352) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 936852086518841404) (lf 3457325) (lf 3457325))) (node (node (lf 1384489) (lf 8265060173910305767468) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 9372081009808703979598) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 7231799293808627335180) (lf 893027) (lf 893027)) (node (lf 3440993) (lf 7674692293861860409366) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1253521) (lf 138547391594548) (lf 846764697050382368) (lf 1253521)) (node (lf 1450157) (lf 117655261069364) (lf 1450157) (lf 1450157)) (node (lf 48933972369477) (lf 1144052852273938544) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 6493947546356924235790) (lf 8389566549) (lf 8389566549))) (node (node (lf 83572884127876) (lf 1135020364855738446) (lf 7231979464182001549372) (lf 83572884127876)) (node (lf 855787295844221098) (lf 1144014369366868022) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332555767885) (lf 1022439171270885398) (lf 53332555767885) (lf 53332555767885)) (node (lf 115457101795695841518534718) (lf 882790199292624922) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4228079631) (lf 138547525812336) (lf 4228079631) (lf 4228079631)) (node (lf 125907840311491) (lf 8265105227498765598796) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 1022435875420307518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522871) (lf 999907978860281926) (lf 3522871) (lf 3522871))) (node (node (lf 15637749925) (lf 1144008871808499756) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 1117018059967332436) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 6936696424625011425292) (lf 1859787) (lf 1859787)) (node (lf 3391851) (lf 8191246163922941165590) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7453250302387237781643) (lf 1144014369836744758) (lf 936836689597956128) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 136347495825460) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1022439170599796748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 8560009904213916385294) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 138547525812308) (lf 999902477678247996) (lf 5972893719)) (node (lf 12685107373) (lf 927843785336537146) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 1022408385615937568) (lf 69825364418639) (lf 69825364418639)) (node (lf 8389533793) (lf 87970863087648) (lf 8389533793) (lf 8389533793))) (node (node (lf 15100813465) (lf 837764092583641132) (lf 15100813465) (lf 15100813465)) (node (lf 118211393151171) (lf 9371972922318135263308) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777095) (lf 118753900331096) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 7010456384819777716246) (lf 3227975) (lf 3227975))) (node (node (lf 12550758539) (lf 1035922479812231212) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 9371954913417183887446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 7010591487311040937996) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 6936714446720102334490) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 6936768489915630878746) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 9298276000423524368428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609573945543) (lf 9371972927815693402198) (lf 122609573945543) (lf 122609573945543)) (node (lf 1135037413527748780) (lf 846753701934104588) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112711552868493) (lf 927843786880041018) (lf 999887084515459104) (lf 112711552868493)) (node (lf 34638441930791) (lf 1144052852273938484) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 1022405085873045518) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 8191147080333092323342) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780631) (lf 1026938371845161046) (lf 7969885257028256448574) (lf 10805780631)) (node (lf 1564735) (lf 1035930175722389562) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 1022425977802244128) (lf 15101321423) (lf 15101321423)) (node (lf 3514795) (lf 855774099086491684) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 1026915279751774252) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1117004865827897420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 127558583386204) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440973) (lf 8191048005539336503318) (lf 3440973) (lf 3440973)))) (node (node (node (lf 106501) (lf 918828890909671468) (lf 882790195534528538) (lf 106501)) (node (lf 8707655931444491223180) (lf 1026922976333217844) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (node (lf 7584161841) (lf 693635716005183502) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473613) (lf 927853682350473292) (lf 936839988132839462) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 963870381587464246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 124805308383264) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456441) (lf 8191291195521168441358) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4093911067) (lf 123152819290119) (lf 7969930297422576746566) (lf 4093911067)) (node (lf 12819341489) (lf 9371954898024021098554) (lf 12819341489) (lf 12819341489)) (node (lf 6510321753) (lf 1022420480646676518) (lf 6510321753) (lf 6510321753)) (node (lf 3408159) (lf 1044931880506163248) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 837764094328520748) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9150593980134220103758) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 891794099475628044) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359063) (lf 6789194535126662774806) (lf 3359063) (lf 3359063)))) (node (node (node (lf 335889) (lf 102263507337268) (lf 6936768493214165762080) (lf 335889)) (node (lf 855780697633505422) (lf 1026933971449659444) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1008921229322158224) (lf 9298276031209849946212) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023603) (lf 6493929531958414721038) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 113258623828046) (lf 8191201146618365050936) (lf 10134659219)) (node (lf 1531963) (lf 9371954895824997842998) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 1022407285433204758) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389566557) (lf 972859992816943126) (lf 8389566557) (lf 8389566557))) (node (node (lf 4228128795) (lf 1117019160351539302) (lf 8560289168072744091736) (lf 4228128795)) (node (lf 13624713411) (lf 927853680941187148) (lf 13624713411) (lf 13624713411)) (node (lf 123709957996704) (lf 1022424879901212728) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375413) (lf 882809990501924926) (lf 3375413) (lf 3375413))) (node (node (lf 3288670245) (lf 9371864818334892130348) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 1117010363385823316) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 6493947545257412608012) (lf 909355) (lf 909355)) (node (lf 3457381) (lf 7305766419586253045782) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646761) (lf 100064484294710) (lf 855771896305139744) (lf 1646761)) (node (lf 1466419) (lf 1035951066443415604) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 1022401787203895308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980582645) (lf 7674539167076483022862) (lf 16980582645) (lf 16980582645))) (node (node (lf 84023517546404981246148614) (lf 123154228576340) (lf 882808887232200764) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 918836584202731578) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 1022413882771505178) (lf 68725718556749) (lf 68725718556749)) (node (lf 140204243140798) (lf 1044919785878257690) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375858199) (lf 1135043453861691397) (lf 6375858199) (lf 6375858199)) (node (lf 1026932878448541828) (lf 9298122895628379537484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644005) (lf 1022431477776384068) (lf 134705812644005) (lf 134705812644005)) (node (lf 3391803) (lf 118757188665432) (lf 3391803) (lf 3391803))) (node (node (lf 3959791659) (lf 9371909854331165917228) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 136347495825492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 8191075021639542636556) (lf 7584194661) (lf 7584194661)) (node (lf 3457393) (lf 999881586957320214) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 7010591495007622332442) (lf 1597573)) (node (lf 103915460059301) (lf 918834384642424884) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609573945487) (lf 1117010363386036310) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 7305793435686459179020) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891447050372) (lf 963872583899070522) (lf 7010609514903689986084) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 837769593765707830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1022418280012775438) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783927) (lf 846754801445732366) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393365) (lf 1117010364258517078) (lf 8191291221909447508030) (lf 12416393365)) (node (lf 8523341879) (lf 1144016568389894202) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862863) (lf 1022439171941974048) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293449) (lf 972867689398337572) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 1144008871808237612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 9372062994310682837068) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 6493893502061884063756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408207) (lf 6493974572352735019030) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1220741) (lf 963864887183458348) (lf 936833391063072794) (lf 1220741)) (node (lf 11879669927) (lf 1135009369000722484) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192781) (lf 1135030259722092640) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 828743704826544142) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 963882479369502796) (lf 8560136023695180660784) (lf 5436219409)) (node (lf 31339772813353) (lf 100063075008566) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769429) (lf 124807187431484) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641107641) (lf 8560289127390813863950) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6241624091) (lf 1144037459580928096) (lf 972886377337913414) (lf 6241624091)) (node (lf 12819243169) (lf 9371972912422530613306) (lf 12819243169) (lf 12819243169)) (node (lf 6510288977) (lf 1022431475763118118) (lf 6510288977) (lf 6510288977)) (node (lf 3522847) (lf 972878684514615352) (lf 3522847) (lf 3522847))) (node (node (lf 10847144912192706764806) (lf 8486340038001930223660) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14564335817) (lf 9371972923417646891086) (lf 14564335817) (lf 14564335817)) (node (lf 1117020816129425608) (lf 999880490532716556) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490135) (lf 8191147084731138834454) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253511) (lf 8926167092) (lf 8191147090228696973344) (lf 1253511)) (node (lf 1071961176731336846) (lf 123151745450036) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5704933443) (lf 1135033558256975974) (lf 5704933443) (lf 5704933443)) (node (lf 1108019663920054450) (lf 7305586271203111387150) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 1008919575154917454) (lf 8560145035292481929272) (lf 10403111059)) (node (lf 94905178115550791936065562) (lf 9298185933928534933558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967005339) (lf 1022420479572934678) (lf 14967005339) (lf 14967005339)) (node (lf 139104597409980) (lf 720660612706992154) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 6375612439) (lf 1144040758115811430) (lf 6375612439) (lf 6375612439)) (node (lf 8338874188302428700867) (lf 963882476215369804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 1022421581634715708) (lf 843875) (lf 843875)) (node (lf 3506485) (lf 999903580813770814) (lf 3506485) (lf 3506485))) (node (node (lf 7046832169) (lf 927836088755142700) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 1035951066443415636) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 7674539165976971395084) (lf 1958125) (lf 1958125)) (node (lf 3408231) (lf 8191210135125922136086) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11476770955) (lf 1035927978779656246) (lf 7674728328156437577760) (lf 11476770955)) (node (lf 12550856883) (lf 1144037459110920244) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587159) (lf 1022413881831981068) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 6493974567954688507918) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 7516880901) (lf 8560181066288524214332) (lf 963853893275631750)) (node (lf 4094124077) (lf 8486421110491804434490) (lf 4094124077) (lf 4094124077)) (node (lf 12839492374438441812044) (lf 1022424877887946778) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 8523849841) (lf 828750302298964000) (lf 8523849841) (lf 8523849841))) (node (node (lf 10551960982613441822734) (lf 1144050653720461432) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 56630151028807) (lf 1008918474234003532) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003056068993060733092) (lf 124807858061382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 127553281785948) (lf 3522875) (lf 3522875))) (node (node (lf 11611234467) (lf 9150593961442522431532) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 1144050653250650196) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 7674584201973245181964) (lf 8389501029) (lf 8389501029)) (node (lf 3424627) (lf 6936696432321592819738) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 7969840201240773361690) (lf 1597575)) (node (lf 97318390243469) (lf 1026920777309929524) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439662223) (lf 9372062999808240975958) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 891789698207891468) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892706443) (lf 1035930177802911802) (lf 882795693092667428) (lf 13892706443)) (node (lf 105015777091735) (lf 8265060179407863906358) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1022425976594284558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957162926262) (lf 7969849201842958352398) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14564139161) (lf 1135024762902249558) (lf 999903577189875774) (lf 14564139161)) (node (lf 1564855) (lf 963872582355566650) (lf 1564855) (lf 1564855)) (node (lf 140202699579599) (lf 1022418281489170468) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293463) (lf 828753600833847334) (lf 3293463) (lf 3293463))) (node (node (lf 88253503491431971867082756) (lf 8264961094718503436332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 113257214541902) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 720657313635237900) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244369) (lf 7305631311597431685142) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 1026915282100977708) (lf 1044919782925369370) (lf 188423)) (node (lf 11879637135) (lf 1008918473160097844) (lf 11879637135) (lf 11879637135)) (node (lf 123709085573325) (lf 9372081019704308629600) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 891794099609845774) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 1035940073407561804) (lf 936845485690978352) (lf 14026940559)) (node (lf 11511025036863824265240) (lf 8486466144289054965814) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930391) (lf 124808529608784) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521802424) (lf 747680011448008726) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6241624077) (lf 125353251962980) (lf 8560289158177139441734) (lf 6241624077)) (node (lf 12416589985) (lf 9371981919621785370682) (lf 12416589985) (lf 12416589985)) (node (lf 106389051217826615441096736) (lf 1022420481317765168) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3309863) (lf 855787293226025020) (lf 3309863) (lf 3309863))) (node (node (lf 127005875298467) (lf 9371783753541599313964) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 1144027563506401358) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129196200) (lf 6051207673089068548108) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277145) (lf 8191183113528157863958) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253509) (lf 9060614196) (lf 828750298540867616) (lf 1253509)) (node (lf 1369155862660448272) (lf 139646433132596) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14430134419) (lf 9372081023002843512934) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 8191029986742780477454) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161240211) (lf 113258758275150) (lf 936849883737489464) (lf 14161240211)) (node (lf 103916399583387) (lf 9371981917422762115126) (lf 103916399583387) (lf 103916399583387)) (node (lf 14899822746) (lf 1022435872735952918) (lf 14899822746) (lf 14899822746)) (node (lf 2089087) (lf 828747003764080666) (lf 2089087) (lf 2089087))) (node (node (lf 1812127759) (lf 138546787516421) (lf 1812127759) (lf 1812127759)) (node (lf 55531042086981) (lf 1117004865827668044) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 1044959920737026108) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 1044942875622441028) (lf 3424567) (lf 3424567))) (node (node (lf 15637749927) (lf 94565516869676) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 1144037459110920276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958115) (lf 6051252709085342334988) (lf 1958115) (lf 1958115)) (node (lf 3539303) (lf 8560172038198548529174) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13624270987) (lf 1116992772206690358) (lf 891800693324169248) (lf 13624270987)) (node (lf 12550824083) (lf 126451354222644) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1022431474018287628) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 7674566188674247294990) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 136348368306260) (lf 972880879779774524) (lf 1253401)) (node (lf 68723570810925) (lf 8265069188806141919290) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701903) (lf 1022439171539320858) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523751521) (lf 891800697082265632) (lf 8523751521) (lf 8523751521))) (node (node (lf 794657) (lf 1144052852273938439) (lf 794657) (lf 794657)) (node (lf 98531217821732469624815622) (lf 8486529206778466173004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 124808529150032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293509) (lf 6493947550754970746902) (lf 3293509) (lf 3293509))) (node (node (lf 1532075) (lf 9150611975841031946284) (lf 1532075) (lf 1532075)) (node (lf 52232104534087) (lf 1008923971792142422) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389500973) (lf 7231916387398939181068) (lf 8389500973) (lf 8389500973)) (node (lf 3252619) (lf 7969714100451206758426) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 7969849208440028119066) (lf 1335443)) (node (lf 130304812884133) (lf 918836583665713204) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781587041621250719886) (lf 9150612004428334268512) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2089199) (lf 972854491500707852) (lf 2089199) (lf 2089199))) (node (node (lf 2214731791) (lf 1135009369605242938) (lf 792724800056721446) (lf 2214731791)) (node (lf 105015642841255) (lf 9298077847537477845046) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 1044959917650018318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8120901689) (lf 882783598464761870) (lf 8120901689) (lf 8120901689))) (node (node (lf 12550627475) (lf 1026943869403299936) (lf 936856480807256132) (lf 12550627475)) (node (lf 140200551866551) (lf 8486511182484352008250) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338137) (lf 1022435873675477028) (lf 6510338137) (lf 6510338137)) (node (lf 3440925) (lf 882802293920530480) (lf 3440925) (lf 3440925))) (node (node (lf 8412490009117514285188) (lf 9297978762848117375020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 963883577471844430) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 828743704692326412) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391829) (lf 8191075027137100775446) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 1116987274648551468) (lf 738678305993293856) (lf 1237127)) (node (lf 16040468623) (lf 1144026463994478644) (lf 16040468623) (lf 16040468623)) (node (lf 123709085556881) (lf 9371981942711529554020) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 999880490666934286) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 1135019265209892940) (lf 8560289146082511536176) (lf 11879587985)) (node (lf 16711622839) (lf 8486511180285328752694) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930377) (lf 124809469132894) (lf 136904298930377) (lf 136904298930377)) (node (lf 1024123) (lf 855766402505097238) (lf 1024123) (lf 1024123))) (node (node (lf 1279072875734843404) (lf 1144039658604183652) (lf 1044949469739319376) (lf 1279072875734843404)) (node (lf 104465954111648) (lf 9298276008120105762874) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709622460577) (lf 1022439173015715888) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 972880883537870908) (lf 3522861) (lf 3522861))) (node (node (lf 2751782949) (lf 8412634126500250615852) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 1008923970718318676) (lf 13893198019) (lf 13893198019)) (node (lf 1007725) (lf 7674521151578461880332) (lf 1007725) (lf 1007725)) (node (lf 3514795) (lf 7969840199041750106134) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 139646903238708) (lf 8191201133424225517600) (lf 1384593)) (node (lf 1450153) (lf 1117010363385823284) (lf 1450153) (lf 1450153)) (node (lf 51133264076869) (lf 9372081032898448162936) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566517) (lf 6789095451536813932558) (lf 8389566517) (lf 8389566517))) (node (node (lf 10000416900) (lf 1144027563976278094) (lf 7305766440476973973564) (lf 10000416900)) (node (lf 855787295844221082) (lf 9298276005921082507318) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057749) (lf 1044959918186889238) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204310257855) (lf 936833394821169178) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375563279) (lf 139646433361925) (lf 6375563279) (lf 6375563279)) (node (lf 125907840344261) (lf 8412679180088710447180) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 104460249169982) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227961) (lf 972891878654148688) (lf 3227961) (lf 3227961))) (node (node (lf 12416589993) (lf 8265105209906579554348) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 1135032458745249876) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 7010483400919983849484) (lf 1859755) (lf 1859755)) (node (lf 3441003) (lf 8560181045397803286550) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1155085) (lf 1144014369970962486) (lf 8191291205416773091360) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 138546787516468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 1044959917515800588) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 6936768483318561112078) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 139646903238740) (lf 1044938474623041596) (lf 3825475609)) (node (lf 16980091067) (lf 9150512904345811009594) (lf 16980091067) (lf 16980091067)) (node (lf 6376054863) (lf 1022413883174158368) (lf 6376054863) (lf 6376054863)) (node (lf 8121098337) (lf 999887088139354144) (lf 8121098337) (lf 8121098337))) (node (node (lf 15100813457) (lf 918828887084269612) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 1035940071998275660) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 124809066020952) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 7305604289999667413014) (lf 3293511) (lf 3293511))) (node (node (lf 1417261) (lf 9371981911925203976236) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 8486529212276024311894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 828739303424589836) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 7010501423015074758682) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1138821) (lf 3416479) (lf 7010555466210603302938) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 9372062976718496792620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967751) (lf 1035945569556414550) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 8191201122429109239820) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 102263507550266) (lf 1044923081460252704) (lf 774698310208405636)) (node (lf 34638441930775) (lf 7527109351664846848054) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 1022407284896333838) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130743) (lf 7010591488410552565774) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393367) (lf 1035945571099918422) (lf 8191246185913173721150) (lf 12416393367)) (node (lf 4228341815) (lf 102262098264122) (lf 4228341815) (lf 4228341815)) (node (lf 17114603743) (lf 1022431475360464928) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 882795696850763812) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 94565516607532) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1135019264605814860) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394278) (lf 666610819571761164) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 8559982887014198624278) (lf 3457357) (lf 3457357)))) (node (node (node (lf 303109) (lf 918828891043889196) (lf 891797394789285914) (lf 303109)) (node (lf 8707709976289488486540) (lf 1035930175722176564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 9298194964217533874272) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 720657313769455630) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957261) (lf 927853682484691020) (lf 7010609521500759752752) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 1008906378532257846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 124805576818724) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 972855591012335630) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6241394715) (lf 123154362925152) (lf 936857580318883910) (lf 6241394715)) (node (lf 12819341473) (lf 8486529196882861523002) (lf 12819341473) (lf 12819341473)) (node (lf 53332555800609) (lf 1022421580158320678) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440927) (lf 846777894948012088) (lf 3440927) (lf 3440927))) (node (node (lf 10846928731713944436742) (lf 7896044227642150830124) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14027399365) (lf 9298167932724164952142) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915945) (lf 936830095749414924) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408215) (lf 6936768487716607623190) (lf 3408215) (lf 3408215)))) (node (node (node (lf 598033) (lf 112159112134708) (lf 7010555469509138186272) (lf 598033)) (node (lf 1071961176731369638) (lf 113257214492724) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1008921229187940496) (lf 9372063007504822370404) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 6789077437138304417806) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 113258758045774) (lf 8560136028093227171896) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 8486529194683838267446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962432152) (lf 1022408384944848918) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389369917) (lf 82473304948758) (lf 8389369917) (lf 8389369917))) (node (node (lf 6375612443) (lf 1117019160485757030) (lf 6375612443) (lf 6375612443)) (node (lf 14161584323) (lf 9150512914241415659596) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976446263456) (lf 1022431476971077688) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391797) (lf 936853186030469182) (lf 3391797) (lf 3391797))) (node (node (lf 3825541157) (lf 927836086876094508) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 1135024762163740756) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 6789095450437302304780) (lf 811051) (lf 811051)) (node (lf 3506533) (lf 7674701301061115166742) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7379454317793767374980) (lf 100064618512438) (lf 8191210140623480274976) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 123152819290164) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879364) (lf 1022405085738827788) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114405) (lf 7969687072256372719630) (lf 16712114405) (lf 16712114405))) (node (node (lf 118207768879251) (lf 123154362794068) (lf 7969885255928744820796) (lf 118207768879251)) (node (lf 33539064504365) (lf 7896125300132025040954) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241820749) (lf 1022418280818081818) (lf 6241820749) (lf 6241820749)) (node (lf 140203706269886) (lf 738678309751390240) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375858191) (lf 1135043454465704056) (lf 6375858191) (lf 6375858191)) (node (lf 1026932878649892996) (lf 9371909871923351961676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 1044959921273897028) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 999917874464931928) (lf 3440955) (lf 3440955))) (node (node (lf 3959775267) (lf 8412724198492798189612) (lf 3959775267) (lf 3959775267)) (node (lf 1062963875027697804) (lf 138546787516500) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389533805) (lf 6936714439023520940044) (lf 8389533805) (lf 8389533805)) (node (lf 3482023) (lf 8560289131788860375062) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 828747000005984282) (lf 1138823)) (node (lf 95119232770189) (lf 100061195714612) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439695047) (lf 1135024762163953750) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 7674728317161321299980) (lf 8523735143) (lf 8523735143))) (node (node (lf 918828891648401540) (lf 1008908580172857402) (lf 8560136017098110894116) (lf 918828891648401540)) (node (lf 93696104703966975552176150) (lf 9371783759039157452854) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609976631447) (lf 1022420479036063758) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 8560136005003482988558) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1117010364392734806) (lf 972881979291402302) (lf 14563877013)) (node (lf 12819325111) (lf 8265105217603160948794) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 1044959918857977888) (lf 14967038159) (lf 14967038159)) (node (lf 3326217) (lf 90169886343204) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 6863008545114027376684) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 9372081008709192351820) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 8190993956846249820172) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 6789122477532624715798) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1351813) (lf 1026915279751708677) (lf 8191291202118238208026) (lf 1351813)) (node (lf 12819243179) (lf 1144016568389681204) (lf 12819243179) (lf 12819243179)) (node (lf 101553310987325458780586000) (lf 1144037459111051360) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 846758103336058894) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 963882479503720524) (lf 855780692398161968) (lf 9731956877)) (node (lf 66524279136309) (lf 1135007169977679926) (lf 66524279136309) (lf 66524279136309)) (node (lf 103971162662587912732344344) (lf 124807321649214) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136904835801273) (lf 693636815919464470) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4093911053) (lf 1144037459715145824) (lf 8191327255104513048646) (lf 4093911053)) (node (lf 12685090993) (lf 1035930176393625658) (lf 12685090993) (lf 12685090993)) (node (lf 53332287299617) (lf 1022435873809694758) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260709) (lf 101165002620984) (lf 3260709) (lf 3260709))) (node (node (lf 12282306727) (lf 837764096207568940) (lf 12282306727) (lf 12282306727)) (node (lf 15638077641) (lf 9371981930616901648462) (lf 15638077641) (lf 15638077641)) (node (lf 1117020816129425576) (lf 1044916486806503436) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3539287) (lf 7010591492808599076886) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1384583) (lf 117656670355508) (lf 8560081971703559094304) (lf 1384583)) (node (lf 1071961176328683662) (lf 7516880948) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5704933395) (lf 1144040757645934694) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 7674521152677973508110) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 1008919575289135182) (lf 7674737348549831868472) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 9371972910223507357750) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14966939803) (lf 1022424877619511318) (lf 14966939803) (lf 14966939803)) (node (lf 16980541628) (lf 738675011216506906) (lf 16980541628) (lf 16980541628))) (node (node (lf 4228128783) (lf 1144040758250029158) (lf 4228128783) (lf 4228128783)) (node (lf 1613893) (lf 1008918473160163404) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1022425979681292348) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 936856484565352516) (lf 3522869) (lf 3522869))) (node (node (lf 11342766245) (lf 963864884029325356) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 123152819290196) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 7969687071156861091852) (lf 1941731) (lf 1941731)) (node (lf 3424615) (lf 8560145016600784257046) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13624254603) (lf 100064484524086) (lf 882793494069411872) (lf 13624254603)) (node (lf 12282388643) (lf 125351842578484) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 1022418279878557708) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 6789122473134578204686) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026202252887867526) (lf 8926396500) (lf 7969930291925018607676) (lf 7896026202252887867526)) (node (lf 68723570860077) (lf 918836586081779770) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 1022425977399590938) (lf 1826911) (lf 1826911)) (node (lf 8523849825) (lf 846764700808478752) (lf 8523849825) (lf 8523849825))) (node (node (lf 1318945) (lf 1144050653854679160) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 9150593979034708475980) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 1022439174492110918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 1044957169273602142) (lf 3350935) (lf 3350935))) (node (node (lf 12550774955) (lf 9298167914032467279916) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784583) (lf 1144052852273938516) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693645) (lf 738667310877016076) (lf 7315693645) (lf 7315693645)) (node (lf 3473779) (lf 7010483408616565243930) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 846761398515499034) (lf 1204363)) (node (lf 103915728511117) (lf 100063074762804) (lf 103915728511117) (lf 103915728511117)) (node (lf 131406606491791) (lf 9372081014206750490710) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911055) (lf 7969930265536739541004) (lf 16040911055) (lf 16040911055))) (node (node (lf 927820697673220230) (lf 102263507779642) (lf 936838888621211684) (lf 927820697673220230)) (node (lf 101717107859607) (lf 8412634131997808754742) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1022431474152505358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 855762000700489742) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161576596) (lf 1144031962022789206) (lf 7674737355146901635140) (lf 7969822190145161576596)) (node (lf 17114325175) (lf 9150548933142830039098) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621446862) (lf 1022420480512458788) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326231) (lf 855775198598119462) (lf 3326231) (lf 3326231))) (node (node (lf 88255274378863047984037892) (lf 8412535047308448284716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 8265105228598277226574) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 738671712144752652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260753) (lf 7674566193072293806102) (lf 3260753) (lf 3260753)))) (node (node (node (lf 319495) (lf 1035922481221517356) (lf 6493992592248802672672) (lf 319495)) (node (lf 16040468647) (lf 1026932871938015284) (lf 16040468647) (lf 16040468647)) (node (lf 123709085573321) (lf 1035953266137808996) (lf 123709085573321) (lf 123709085573321)) (node (lf 111830139851395718072385586) (lf 936830095883632654) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 112159112429644) (lf 8191291214212866113584) (lf 10805715085)) (node (lf 11511308765289750265880) (lf 963870383332311094) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509721) (lf 124809066479704) (lf 123709622509721) (lf 123709622509721)) (node (lf 9187586568371679461560) (lf 792716007721795606) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1279055281669750796) (lf 125353386180708) (lf 972891874896052304) (lf 1279055281669750796)) (node (lf 104466222612656) (lf 1116994970223247418) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025179345) (lf 1022431476434206768) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 882808890990297148) (lf 3375405) (lf 3375405))) (node (node (lf 15503646887) (lf 7600977387255553949740) (lf 15503646887) (lf 15503646887)) (node (lf 13758980291) (lf 9298276019115222040654) (lf 13758980291) (lf 13758980291)) (node (lf 1117020815994978472) (lf 6124994649384040972300) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342685) (lf 7010609507207108591638) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1384581) (lf 136348368306228) (lf 7674692299359418548256) (lf 1384581)) (node (lf 11216124826914660876304) (lf 1008923970718318644) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728707) (lf 1135043453861691504) (lf 1728707) (lf 1728707)) (node (lf 8121131061) (lf 8559964868217642598414) (lf 8121131061) (lf 8121131061))) (node (node (lf 7748434236364146507923) (lf 1117005966212005966) (lf 8191327247407931654200) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1116992771199991862) (lf 105015911276699) (lf 105015911276699)) (node (lf 14094516378) (lf 124804636835862) (lf 14094516378) (lf 14094516378)) (node (lf 8523800687) (lf 846761402273595418) (lf 8523800687) (lf 8523800687))) (node (node (lf 4228079639) (lf 138547391594608) (lf 4228079639) (lf 4228079639)) (node (lf 97926090784102505085681668) (lf 1135019264605585484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1022431477373730878) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 936857584076980294) (lf 3473719) (lf 3473719))) (node (node (lf 11879653541) (lf 1116987273641623596) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 1035953265466703956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 6493974566855176880140) (lf 1958091) (lf 1958091)) (node (lf 3309929) (lf 7969885235038023893014) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11476885643) (lf 1135007170581987382) (lf 8191246169420499304480) (lf 11476885643)) (node (lf 837769598262853778) (lf 1117019159478976564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65427317907479) (lf 1022435872064864268) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523800663) (lf 720654011879129102) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 136348502523988) (lf 8191327249606954909756) (lf 2214797335)) (node (lf 8389107765) (lf 8412643141396086767674) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 1044959918455324698) (lf 6510338127) (lf 6510338127)) (node (lf 8389599345) (lf 936836693356052512) (lf 8389599345) (lf 8389599345))) (node (node (lf 6509830169) (lf 1144052852877934716) (lf 6509830169) (lf 6509830169)) (node (lf 118211393167559) (lf 1026932872743518284) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 1022439175163199568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 6789095455934860443670) (lf 3342661) (lf 3342661))) (node (node (lf 1400971) (lf 9298185928430976794668) (lf 1400971) (lf 1400971)) (node (lf 52232104501263) (lf 9150593984532266614870) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 7674638245168773726220) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 720660608948895770) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597587) (lf 94566925893676) (lf 855768597770256410) (lf 1597587)) (node (lf 130304812884109) (lf 102260219002932) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297806) (lf 9298185957018279116896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958095) (lf 999876089399181324) (lf 1958095) (lf 1958095))) (node (node (lf 3288473615) (lf 1135009369739460666) (lf 828753597075750950) (lf 3288473615)) (node (lf 7010591510958326464662) (lf 9371864823832450269238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 82473305006102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 891790797719519246) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 1035951068658057312) (lf 8191291225207982391364) (lf 12550627467)) (node (lf 17114325179) (lf 1008908578629353530) (lf 17114325179) (lf 17114325179)) (node (lf 6510338129) (lf 1044959919126413348) (lf 6510338129) (lf 6510338129)) (node (lf 3473693) (lf 936845489449074736) (lf 3473693) (lf 3473693))) (node (node (lf 1026913085091496068) (lf 9371765739143089799212) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 9298122896727891165262) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 846758103201841164) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424597) (lf 8560009908611962896406) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 1135001673023848492) (lf 7010510433512864399392) (lf 1368199)) (node (lf 11476983951) (lf 113255335444532) (lf 11476983951) (lf 11476983951)) (node (lf 1008921229322191048) (lf 1117018059967430756) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007219) (lf 1044916486940721166) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 1135019265344110668) (lf 7010609525898806263864) (lf 14027071633)) (node (lf 16711622825) (lf 1008906379606097974) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 127558583746664) (lf 136904298930329) (lf 136904298930329)) (node (lf 1040507) (lf 882788000269369366) (lf 1040507) (lf 1040507))) (node (node (lf 1279072875734892556) (lf 1144039658738401380) (lf 8560289163674697580624) (lf 1279072875734892556)) (node (lf 103366442483872) (lf 9372062984415078187066) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709958062288) (lf 1044959919931719728) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244337) (lf 103364025876540) (lf 3244337) (lf 3244337))) (node (node (lf 3288670247) (lf 8486421102795223040044) (lf 3288670247) (lf 3288670247)) (node (lf 1695947) (lf 1026938369496236116) (lf 1695947) (lf 1695947)) (node (lf 893003) (lf 675616916093714444) (lf 893003) (lf 893003)) (node (lf 3375461) (lf 846759199492243478) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646737) (lf 837769595174993974) (lf 8560136014899087638560) (lf 1646737)) (node (lf 1450129) (lf 1135024762163740724) (lf 1450129) (lf 1450129)) (node (lf 102762974726248130400632900) (lf 1022395190134030348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 6936669404126758780942) (lf 7852564565) (lf 7852564565))) (node (node (lf 10201768068) (lf 1144027564110495822) (lf 855787289467928636) (lf 10201768068)) (node (lf 855787295844155546) (lf 9372062982216054931510) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321749) (lf 1022405086678351898) (lf 6510321749) (lf 6510321749)) (node (lf 140203773386943) (lf 972862191840198682) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858203) (lf 139646903238768) (lf 6375858203) (lf 6375858203)) (node (lf 918844288368394372) (lf 8486466156383682871372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 1022439173955239998) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277113) (lf 114359142154320) (lf 3277113) (lf 3277113))) (node (node (lf 15637815465) (lf 8412679162496524402732) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 1144039658134208596) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 7674566187574735667212) (lf 1663147) (lf 1663147)) (node (lf 3457387) (lf 936831192039817238) (lf 3457387) (lf 3457387)))) (node (node (node (lf 5167521805) (lf 918836587491065914) (lf 8560226086891635212320) (lf 5167521805)) (node (lf 11363716799950966136882) (lf 139646433361972) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215052822) (lf 124804503027726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 7010555459613533536270) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 139647037456468) (lf 8560289152679581302844) (lf 5972959257)) (node (lf 139100906021037) (lf 963872580610719802) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523604055) (lf 1022418281220735008) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 1044923084413141024) (lf 3293443) (lf 3293443))) (node (node (lf 123156108083344) (lf 94563637559340) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 9150621000632472748108) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288167) (lf 1022439175700070488) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342663) (lf 7674539171474529533974) (lf 3342663) (lf 3342663))) (node (node (lf 24741897609229) (lf 1116987273641852972) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 1026938370301657174) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 7010609501709550452748) (lf 16980484301) (lf 16980484301)) (node (lf 3539321) (lf 738675007458410522) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p35419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c2828a5d14920c2c33b83b322ba1b6a3f0d20d150218044c481e50bf229c42a585ff147629ec36085e324f2141c288851314d2297452484270766172c3f087bd0f2616bc93b476d8ee21db293cc60924ef29dc93ac689236549ce12d8246a4e30ebc2db526f84b6092a3e8c7e70fa148369068a8314f61bec534926d8a0e1734935c3190dcd48163608309240949a62218802a4cf19242f0478b90261e2a905c54d241549960598096a4c7176c32384d6a4c3038c148525f86de15d292ec2db0c7e1b328c5c4e10bee02048c5525b824e3b6292cc26d061e0b8a928c3b507c148ae1d58066a2ab453c170915504e609d4915524f8e1601228a7c5df03f207ec8a7475d8fea1d723b0c7b90ec11c1e3838736a49b191416d523b82220b0a8bfc2fd22fd1f7e3ef85caa2ff1b4436785d30c7e45fa363c31124a2047c91d885910ae493c54086c705f6485492683b924b21342926c98910ae28ec046924ca4b3190c3729241a41a2a0a363c85710b249449278a812476490487086c72229493e17e924f24ae177c16d52578d9e495631e84d0a4a349440fd83c509b2494e3259252a4a3215c42c922724a2494e18882e2a4a3177c0fc914ca44f192c1398275244e1362927c64b04e648a4268480589a6192c17147018e022012926c0811c3d48b60fa922ca49707d42f05249a44a178291bd2370f51491e02f924580c605fa921c37f2295490618281f505b619141368a19061a2a0c30e86e8a47f033407944c5894611ea260c4c100c6131291dd23b093a2a0c277923d86261b9a91dd23b14ba1274541861b09fa292291dc49d150613bc345923986261b9224ec49d09fe297427791fe893b14041df8a48892f12743218496a46f1fe440b43bd87820ef4011521da43a29ea2bcc54d0af148d62a8861706fe1a3c2c652338d161b82918c31f0dc51f6638387d90b9548be0408e0aa45b0c4416f522b878a489a914c079023a489e1e18022a44b0eec1db8022a4471f3c40b52218aa6155401147878fce1e1a90fc5eb08520ecc04083d4a43b0c443768a8124370bf490cd21905b618fc36752198ba61b428e8c60323a1485e2289172a42b13a452852138a9e19a42fc856aa42307d4125520f8a9e17f48e8520d8dda29ea3e7c7f90f9d1f6e3ed85caa4170dbc2bc52098fa21f9c3d55207861e0b6a902c26b058d480e08480eaa403112c23c51fd8baa17348fe51ff88a213428fec6690ad542f63148623217947ee228849ea3f302c4059833ca3ef18640dc51f58c3246ea8f9c687057a1ada8f8c2b700921d7c385c7e30e1547be138864d01a20a8a8f6c343070547ae01781cf0306067a043c02b042e021a8f4c45109a5479e06580c90c994796075869301d9478e03781f70bc1478601680dea2971a448a551df8742101c22051dd8c8a192c24a51db8906122432651d98306066a8ebc18303390d260208349076a0e02838c54f0aa60d82836c1d1039e088a835d06b071e0e34836506ba0e20e4c835440f881e0d241c051d5873e0e841f051d3881e45228e8c1ef0bc1471e01f91c6a39f00fc0e9806685b3048416c91cd899e178206cc0c7021a03628e5d1bd011247260f58603077217828e3c1b900420e128e2c3a1080a11128e1c041074a019a83fc6250c5241fa8e0c0c701b146fe8de80890c06088a8dec02b010d46e601f91b8a377073c01f8183037146e60dc800b00cd1de64008778a36f1a048d951b58876019a3b2c2cf02da1d944038724a367187418c86e2a363064c179855ea35f17e433486cca35b0afc1608066a3570af418a8338a3531afc33c830d0db5469e1d78066a34b196c35f86770896468e8d086c910061c1c3b187e9058e171c31b51a18b7617048cfc637058e46763f687f90ecd466e06280dca33314148b947038d7e0c2c8c0916d0db5157e27383550cbe02042a5855f0f861c0c39c878522d217241eb519780b6130a382c7890b961c143f051958896128c23c51938c3e108a8c8c685097212528c7c45122be13648c6c3c30705110e4098762887f10fc02f8442a317109c1d983d4a29b453426c437b86f6008a8c4c1ef05f60b7a8b4c5f722d1458e2a586610be2458a8c3c54f0ad14616349864ca3070ee426b517b8bfe0ee436991678c7a135a8b0c5ff0da125066279167189645843778c4d0cca1b342e985f90c0245ec383876313f646044a08b2ea3031afc185811b05da07941654941928245fe18882da928327ec61b894104e609d453a81a101ba45f617981931e0545ee33286cd0bf230dc2a5860113f617fc5be85e30f7e2f841aa8a750326197c2af517987521ac28bbc0e302d145d6228850f22e70efc268517188a2143c8b7c3bf09b145866279161061645ba8b0d1671896313c8b0916f965e1bbc17e8c4ca2c345843778c4ca2db20548b5c8070ec9458617286bf0cca45843b187070e6e0c044fd8a7503ca1b2c2f185f90bfe30dc5be819322d302041045161823645828b3c6f3189d45960fa82daa2c7064c2af516185ca0b241348a74a2bf0efc22884d8a2bb172c40a87db900e1f6a8adc343073e199c1b15159902620428abc7051035455626b864b05c1454e040813aa2a3136c22f514f89ae453622b84590045452e2a88619036e16328a4c3490711451e34686e88b5f13c41d9836f07f116b62d680650b5d) (ReplayFast.packedGroup 6 0x47fa971c1df25ab199c2d852c98cca46fc35985e30bf217fc2c78ac915364b1e32f92c586aa156a959c5ed0d914aa605e817ea52b077c2da528189fe13f456d8aa324fb1a0492fc61b0dc1106e2eb841aa3b30d0c1c251cb8b262b228dfc6cd23470bf418091a1951a1c0c4cc518f8cc24b123b2c6c10ec9204e35e91a2900f153c97143c1801e0f023fcc54d25291fd6964927c8fe700bc8ec47f18056472a3f7c02b237d16f62de91a08ad3153c2b447e98cf6497a3f3c041231d157e2fb855e8b5f18442d747938a9a1e4a3f2c643258d1f8e2a692a88fbf09b495947cb8d0a4b523e0c6c125010656013819481bf00ac06f42cb8d820b2a2adc54b0ab515d62a68574832f009c0cb4199804e06621acc02906b10d5e014835681cb00d407241a9806e06a20d5c0370355069e01b81a6835b00dc0d6437380720dca1bac03906e90dc601c83708aef15342bb471b900e1c6a3c1c8070f051e76403879c8f7b201c3e0470d90261c323d2c8130f951e5e40987a48ea3204c3a847738fc61dca399c7e30e651cbe3f1872e8e831f8c3a0477b8fc61e5a3b8c7f50ef51d6e3b8875a8e9f1dc43a7473d8ee21cf2396c7710e591c8e3b887228f5b1ef43d647a38f7a1e8a3c4c7bd0f111cae3de872a8e431ef439047d78fce1f7a3e1c7e70fc91d263fc87488f3f1fe43cf47b78ff21f0a3b7c76f0f6d1dde3b787768eff1dbc3bf47b98f721f5a3a1c7b90e851cd63dc87348e631ee439846378fe618da3eec7f10c6d1c3e3f786368e1b1fa431b45cb8fba172a024c70f00911c2638680488dff1c2402440058dfe0012977c81d0db50b1e36082c6859f1b0416742c98d820b22166c6c105991b2635e86c88db71afc36d455d8a9615728d8c5f723614636020918c80eb00ec03a5203807a480a932c03b24c949fe020927ea4f7144c93d523d8c3a48f28f2c03d23c947de01f91f6810f02e404351ed808247b291fc03d247d474e02091d2881f010420751d7839e475a06cc02d01b1470601691c0837300fc0dc438580820e121c4c04107110e0e0208382870301041c0438780820e1a8a4c04122910676017819c811b00ac0464089805602220c6c55503190d362a9834c81bb00b406e458d8aa216328cdc02d233503b601e80ec81df00f407740f3807a03ca078c03d01e1025e01d8096811700ac045408f8056023a06dc02d01b503ae01e80ea8ad7153c2b5456d8a9e15b22c5c5510b1516262a885888b0f15442c345858aa216120cdc02f0335068e01781a2833f00bc0cf41a1805e06821b0c03106c10d7e018835e86cb00c41b2436380620d8a1b3c03106cd15be2a7856e880700ec2015071806241c28adc03122b54bb62258aac86970e142a9834b0c99455e2ee81fb03f21934229c45308aa008a877d0ef20ae14b482c50ef8a6614c487747938c1e15da1fdc6bf0c260fec36d91570f25100e05a840300e94bae31d86410d6101d603a8096a5d307d418d824aa5cf140427f8b9ea5cb17c40c982048d771aec0208496a5c715542ee819f04494b861d9842707f54b7e33a8677181515a633391790ad14b76342849925b718f435a529fa0de156481e43c180360f0494f46bb8d0a125c24c834b07051ae635c86390d754b662a492a7897a4a9a96bc109020e1ad296ac4bb09354b4e25f8546a5a33dac0988daca59f12f42a452cd9ec238f41f88f5aa5973a6488683f1220d4b2601e803f055120467fb8f9b02aa39da3b1c813102246a2383c7070ec54b1e31e84850d694b162a587bf0e8a157413e858f05561aca3aac7670ff21d5414652c38d024982960c74b0e771f9c39d420b8416178286dd0db21c51e463f38790a1b7156486d52bf8a7a05fa95ec27d0f8b1f143f3874aa577081439cc7c30ff21ce28ced19d0c6d4ae60c98d16a56f06f469952b5846208e417152b3857a0c3c15052b1861e0a8a957c685096a1ac2956c2bd0d0e1aca955c7e70f894aa63078574a5231f0c3fc880890034a4c94886b48e23200438852a7897e019a948c11125211fae40387eb0c6d4a9623988caa5470bac4d452a1931a0bac4da529f870a108a94ec03b007e092294dd1eb048d4a663fc8754a52f19843f6c7f90fda18da3a3c8070e8d1ece3fa87b2a52b19ec23c92090ae94a4e0899291817a019a947c3ad0d614a3605f8066923b1e6c231491b92362474033528b816a092a944d16b0ea54a1e1848aa88e17012438587b4927f24f449f8066a50b02d40335283822a019a940c1e505de0b2a93fc45106960e0293ec2a90542033408380ec832b07140ca527b8c360efc374864309a107b693184d70bc2116422b81f103da008a93cc27504e64892930c61d2461493634486150dc5483633f92608fc3493437147a98ff21ea2363c7e11456487454186c70a0e29a49068a810df629ea906c7e114564874541915d8626486a4c4c7bd0f251f864c48a830b9a1f8437086430ba213424c4c7e1241a2a04300898903ca17fc51d85f914e21b042e8885724ae457417284d109aa204c528845702321d8c1aa84e706ca0b2c36c9120a4ef0304033515d8e6e1efc9068a8114f61f84300898903ca17e4538854b0bfe28ec2f185d124ae0b940408a51040e197c1aa86250ab51f869068a810c0226240f285f914e2152c2ff8a3b14f61b042f184ef0fc22a0c30586f514d2)) (q (ReplayFast.packedGroup 6 0x2b445519091156e0e1c28b836f219e2b5c26486f909522b6498393190cd22b242d6859322614c1e5518abf087e2a6c2139124a19f2b445518ab70c222afc2a68681219e2b6433293191536109c2d7878f0f9e1fa42c784c30d614b260c9918ea19f4c9455f50738a6614b48395091957e4244867526b957e433e56b86f3269542465688aa30c222afc27783fd0d0a4c9456c866521221ac40f085b10bf2144456d8675237d42463328aa30c222afc27786af155a144498c8adb087e2a6c33a842722560afc8df8a170bf2180456483671332068c0c990908fa7479c06d47118e121d0c12a43fda19e1c4496483fd0fa6436655b90d789fe4caa1fec3fd219e1c44964806115a21f4c55b867b265e2b5c2da90d921ae044c556865524d62b6499b8a9b269a497c56d860f260e1b6c40c92ab268a2b242c992c58bde4b129a6c64322e549ae9978ad7219e0ff43758adb228b186c93550d98d3a1a6486c50d7a28a435a99bc4350a894cbe9648711219e0ff43e98061097e1ae42d886670d6a190c0bd83bf09b24b4e91f811721a7031c06e43fda19e0ff455184fd0a022adc9918ada9313175c26843fda592018438890cf07fa16d456b8aa315a21f4c55b838706de434c34d91348fa712dc0bd854287fb2b44551861100c2153498d84bf156e0e1c35c867b06de13f42c785b10fd2199c3e987cf0d6a262440b868115b61b6c0bd92d320ee10940a783fca19f1c4496490cf15ae1414568866f09de153455186110a062adc2838adb0dd62b640bd93070db620643e887e923974d148e55307860a0c2c99b8338a19f1c4428290cea2a317d436450cf95a21c4496484bf00c21ae42d886670d6a1a0456d860f0c8a163c98d8ab70cf613bc2a68aa30fd21f3c40b86db060a0c2c54681f505c604740bd923f01ba045a388d307156e2afc98992c915a21c448679151265a2b5a8a8c67b262649f456d860f0dde2b64332932f102e1e7c8df85f90bfe2b2454d8aad06aa128c225865f22a14cbe307867b265e1b6a867cab7157e016c5688aa3070e11141b791290a6614b483b8113225d1c4655f871115ae1bcc56d8513219d44ae1a78355159217e48c350cf957e1c4456b86f315b64b2498391b30c721be456c80610b6a2adc02d8ad115460e1c222836f26322a6c21390cf0d3644aa388cad1260e2adc33d8abf26264b24030932515b219948db8adb0c1e4cbc98c86db153646fc40b85f90f3e2b242d886b909422ab422584db06aa197c22f46ff8e221bfa9a4c669230d4c1e964931b15ae2afc983932ca6371a149a45307957e2b4498d8aa30c224c1c9a5d31515b54d2603084bb0d724b5435a53458cd24cee2fc86caa62f01c493252ed80e2025a964d31710e221bc97692c915ae4d1455b932915b61bac56c9333267613fc56b86eb15b22b443078ab70cde1b6c40c87d126920efc92b8aad098e129c2a1832722214d2655b8ad10a9a2a8c1c3836f0fd21a6c86953478ba21b2a9a2d32308a22b6c3758ad9242e47a426885d1231a0f1436586d10c720bf424f92dd819a0482964d2ed262e4cf456d92c909fe4b7455b52c995a24bb499e8adb0cea183c9a28ad90cca4cbc36d86cb1032174495592c8a68b4bb49a1caad23c24d062748f6aa5bb1a1425a92dd08aa03ac06687e6a67f10d41da8418a67b1874990c6810dc14bb698b8ad10a9a21c443784ef25da2b5c337932115b2140c2838505156e2b6c55183870c1e0dbc999933b0db620643e887e90d321a6c26390d0a6770c141858337266f0bf454653218dd6141c56d52eda62e2b44990933715b2141455b867b09de2a8c308836f0a0e2b6c99786db25da1f8a99bd3170a0a4cda99cc86f10e24ccc182830b067a2a3429c817d03ea1ae403381d5048d4cde5689321156e2a8c1c3933586de4cd23f1c67b10321f8c40b5335955a47842748f58a667097c12e80668fc71f443d487e308f2163c998c4a10d714c862819317a62e4c82991c61d24654c8655f931315a24cb456b932526462b6493e866515b6183c33a930726414cbe332887110de0c141858a8d03ea0bf419b833905b609743228800a65b1bcc995cadb26530c64993c61d0dcd4c8e5688aa30c222afc9899323156e0e1c1b78ab7157e2ab426184a3225d4c9637791b715b54c8e983868515b64c7630e86e0a2a705d48a95317a62e2afc9898ad126362adc33d931d15b6183c37986ef15ae2b643329321a6322a6c8df85e30bf22b2455b8abf155a130c251844b09b61ae42c783550cbe4c7e2ad845f0f461f1a98ec513262d4c6e568851515b6183c9835317957e2b445518611262e2b6c28b930795a219d498986f30dde2b5c56c868525fe2ab498386db060a0c2c54682fd235e4bf419b53198bfe1b2a98bcad11546184455f9313262a2adc1c3836f236e2b5c26484a921a21a6c97687f8a62b1a2c8d9531389de13e427984f715b62adc9858aa2a6230bf48d7530f84d21fb2986c5ff0d994c2e30d9232a28b1a6c8a2530983263c32964caad09a2190c964530790324aac96453058c36143437052fb8c9a4bec24d5303839647c2980c1d703454bfe33286b2a5fb077c2d8426384c6098403352fb819e03aa97cc45109b2193424f80d324054bde06680ea84af1c243a18256a5eb02c40334455892e125422a80eaa5e7163c2ad52f18a06) (ReplayFast.packedGroup 6 0x1a0c438886f097e14dc999933904961abc8d680af0b0a44941f141b38c321a0c2d086b30b0a161c15f8381081e06cc1a1920f033615b289ac503156e2ab4225865b04f21a0c1fe8adb0cee1afc2778551102e20543d4870121b22b242a585ed0fda099432684cd0cb621c443784e90d920b9417891551519436634185a10d621acc25082bf08f20da42c2858b0b9a47dc0c1856a8d771aec86c512586860e0286cc6f915ad2b463d687dc8f1f1854344858d0b0a07542db4455897a169435843fda4ea09e61fe8279226a11543c790d906ef018c228915f06ee12cc24a8497019a47923c7d12515ae2b443c78ab70cf611541df827923222b6c30786eb15b2468c92b519184f24ca2892d13508aa0ff421b8279097a14fa3f1c3bf0c3e10623c7c45504f2485a22ad13504f20ff40318aa308aa13f42808ab715b6114425992330d16175c997445595a22a8c308827908aa2adc1b7878f15ae4ca456d86eb23962b623c7caa308aa2adc1fe806301e244d413c84bd25f62b6c3c78ad90cca1b3c29f8543075e0cc435c478fa26a0ff425e8ad106de19ec30882790a9a1af43f1842507420ebc21d8fdb225e1ae454d846d0766285c1fc865d22461e3c8928a8d0fda441c0fa826502960b6c19890768fc712f40318547155a1f8c1988a1723c20bdc7a0445595a22a8c308913504f20ff403184510966464456b866f266a2b6c3758ad909a214fc2e883a1237e18e422a5191a26a0ff4259845104f246441d0853ea66b09e4991532d85ee1b2289ac27926b62b4413c913524fa2b6c33a860f157e4c4c1fe806300be1bbc56c8665263246fc54d8601133205fc04781750102379289ad13515ae2afc13c932ca65f126497b84d8a26b2b445518abf262609e41fe9135156e0dbc97d8adb0dde2b643329319153610fc2139129155a0e8c2519138a5f709e499e513584f20ff403186850972114422a8499074a03ac35880cd0cca136456c85d70dde48cc56d477786ae1ddc02446bb8cca1aea86bc4a708f143461d183a50d6116be2d4856884f32b442d78adb04f22b5c37986eb157e2b642828503269d09e613c850515a216bc56d86750c1e13bc9ac8abe84f32b442d78adb0cea183c277932f0b5e2b6c5688aa321ae2adc1b783fd0c1e19d486884bd09de018c556844b0cb61f8c50b827925f61ac432291350662478427492cf07423d6297dcad10a9a13bc2d78adb0c1e19d486b8ab70896196c1fe8a1722462a3403280630c7e199c564913505f626640d191e1032645162748f0ea26b2b442a684ef0b5e2b6c307867522462a348929164a2471afc18582690db61fac40a42798cb6112c1b786750c1e1afc2a6858f0b521fa43fc8ac90f9a17b43de87010fd615742ad827908ba1b223f1c65b08960dbc33a860f0d7e153435c87e30b1e16a436d87e90ff22b24182830b0f9a17b454681f50f7a1c043f5855b04ca117416d82e50d91435e1fe85af15a22b6c30786750a06434656d84ef00ca018c02f886f157e145c37784b90d0a114456c8665237e1ac42e791c325f516be28393150b5e144c27783fd00ca018c5688aa305862adc1b78611157e2b5c37c8ad909522ab4260844b0ff2163c34d859321a22b241cf85f9269116be98a86810a2616ba84cc66525fe41ce1d886b48b5f2b4455b867b157e13bc2a68aa30c220dbc9928ad90cca4c6454d84270b5e1e3c3d487cf0fd2163c3588aad0942480235dd32515b10ff61fe86bb269a41cc5689123156e435c56886bb15ae19bc1fe934d20e64264839914515a20ff483986bb269a448c55b8ad715460e1c1b791350d324cd48975123a2464a069918adb0a02485c551512395ae19bc991909995b6183c3758ad923462ab48b091af15362b241b3859306aa448a35dd09920e61aec9408ab6a6c303349aec10701d5426684c907307fa4d74438886f235a4d4c21c8544a6bf112c231535d95a21aec55b907307fa2a8c1c3836f058247847ad46bba13241cc1fe887110de12d435d91ad26a610e42a346bb8d0a1aec08380eb08aa007c1c15099a0e642649adcad7265a2afa84ccabf262641cc1fe8ad126b62adc33d935d15b6183c3778ad90cca0b0415f8a17237e17e43008ac91332068c55684c30326128c84c535da0e64cf29add31320e62b449918adb0c1e19d49acc6ef265d4d5e54d9355959226648d88aaca6a705f48d6535183c216c29a6c1e10b694c3e39a81a6a0e72b448398503261e2b5c9a68adb0dd62b64282934f95b6183c55b84ef15460dbc8e5caad094e112c8e587f8a69b141c839534b849609340f981b8a66b0454263530fa0e61414568907307fa140c55b91b715b6183c33d84ef15460e1c987932f95b21994995d1bf0d9e468630082fd23414c3e2818ab705824cd4568526b8e861c22892c6bf060a0c4436d8a8d261e205a848c10d01b541ce1fe8abf212241cc160912aa0e70ff484881150222016c55f8ad1154611141608ad724d62adc1c3836f095241cc892509384d20b22848cabf2122424c895cad70de6144c56d5093a1222afc27783fd15a2143c55b867b264a2b6433284c326562b6c3079319057e46fc50b85f90c022b242d889990346064c54d8aad06ce128c8959092a65719941fe861b0d021b8c35881e10b620c8c8d753079fe211cc7fa50cf84ee00640905091957e))) (q (q (ReplayFast.packedGroup 6 0xbf491653ed8226130c02f817ea7d72fa45c48a7f188646c450153e9828a04f29f3c081027d4f9686c8c4ea7c709d4170535f89464d7a97ad2f504954f8605b808ea7bf041407853dd83ea49629edc617036a16329ecc6170bc14f5e057808ea7ab055473953d38e9209fa9e8c5d305c14e06171827501e51316251844b098a198c9c053cf8cf6482a9e6c2fd27914db632d936ca7970c7c0fa92610c8a0b8a9e4c26d061e0b729e3c2f922a14f16225936aa2a3196c8a853c38a96197c3f653c194ce306c0c989eaa3cb0c7c8f253bfa77a2f0c2568c0ca77b12a42518be4a777180417f86cc855306dc15453b9819a03b29dbc26705194ed657d842715dd0c76346831d0dc54ece040813ca763180436653af84da19329d6c60127570c04366539f8cc64e7c527520784da481a9d4c6170d1e0dfc2c253a785fa4e96136830f22c94e8e1d885b6a743064c330855ca73f197c537539d8dde2f3a9b1d33b18b64d8c61646318c621b6a9cdc6ef163d4e6617d83fca72f199c2b753958d1a46ca9c9c2bd0cca1ad29c8c66f0fd94e3e2e082cca71b1704364538b83d6089a9c4c1eb04954e1e0f585e0a6b717cc9ad479985a619323a1c7430f314e163778a66a6731bac99c520f8dca1b9c322920ea7071a3c32651a18c2e46829acc65d0bea4d629c0c4630f3a1e9a9bfc5f316d94df618286e4a6f71a04372537980d2008a9bbc6830b194dd6307867d102e46a286cc66721b14dce188825b06754cb632e932ca6e3199c35a536f8c2646a29b6c5f30d914dae071847b894e11ea989c26b26254da633f867318194d9e071836f09014d9608180eaa6c71bcc62b535b8bea27029acc2f50d9119f62a6867d0fd94d5617b8a7ea69f1bbc37c8c58a6930c1c59d533ba6764d0e37c86eb185d4cee62c93398dde30aa99ac141028a3f22997c0f3247e033c16e46518ca2196c5f2532b8e1a200a992c26b24194a2e9458b1e95a32b4423d44c588961312989c26714514bee2ef8226a5f309ac16452c7821203c2945c6f9166d4a069408a7d05d22ce2940c2f705e228a291bc74f0c6d485e02e806102fd483e2ec82daa3cb18740fa87e0a2e745cc17b82f3140145ce53e82f9130d435e02d8446956f046c1644aa38c9a09cc914421d843a17823c5c10501d51b5e22590d68ad317f42b744798bf60d8a207c1e505950ff60f782da84f301b48de41b384f206cc35d8adb07fa13fc9408ab687fb1e2c31e827903661aec56d840f15b219948b98ad709a22a8c33685d10c260ff2207c1b30ad21e2c31e8279151a2a6c31c86bb15b61bac56b866715922ab42f684e506aa479425084b5081e2adc30386d708f147963338ac9155a18f45468a9b06aa13942f68a170c9e479455b844b20dd47963338ac9155a18f45468a9b06aa18e424c849522b6466c7a94a8d87721342207c667159217b42a58a17155a193c31e856904f206cc35d8adb096a2adc33b844b081d1e2e13c81b30d762b6c3c5850109fe2a8c5468ab68f171e2c56c931915361b3c36583010bf24d5450b51cb86aa139c890478b84f206cc35d8adb0dd62ab42748aad0cb62b5c13c86830ad206cc8e586b10f1616843db8ac9142e20242f6932ca39706cc2b48ad7097e4d0a891c68322451e2e341845510e221bc35886b50f164d4c8d68a9b087a151a8d1c80d02771c8409d51a186fe1062546c68f15191e2e2d091a30bde2b222b4cabf262609e40d986bb15b6154437786f315b22b5c34186650f16185c98c8a9b155a136c5468ab70cee128c8d08568951b0efc2a8845106fe4be424a478b957e1aec56d86ef15b21bcc56b86651546184c98c8a9b0cca1a0c9898551155a1e2c2b4cac90bf216848af91870ad219341a3835e8d771a2430a86e0836706cc54686bb0a0a2afa895c31122c91aee35d8ad90cca44aa8dfd23708f51dc63b88794951b06cc2828a8ca347163c2d092c715912a3655f827903662a3456c861709de2ab42898adb0de62b5c34193191536136c2878ab70cee128c99d8ac923430d542f784798cbe112c22f87a10f364aac3cb855b08f2163c1b48584a24716848c84a8d8a0a2afc37c932515ad0ff68d186d083672a8c1fe8adb0c2613bc0d98ad70cda1bcc3758abf15b2140c55b8aad0caa112c9958669142e2b242a59123151a0bf48b086d1153618048d8899883672a8c1fe8adb0c2613bc0d98ad90cca46fc2818ab70d9e1b2c33b91a0a37f06cc56c866526322a6c13c868315460ff456d861309de154455f851708a219348af8ac9155a1e2e2f784270766136c32f835507a21e143c087b70f16156c1fc858f06d2464630c8584a2bf199434185a10bf246bc97f856b06020afc89ac187033506ce55183fd15b6184c27786ef157e140c55b8677036618f43278667155a285c564844b0a9617b4207d123151a103c54d835509ca41be17b84670d921e8c406440f942e2ab41dc84d7023248fc08e80dd09d20bdc79f8ec70d920b444068f4b0e42052c09c41b387fa2b6c3778abf04f21a0c22a83fd15b6140c55b86771546184c277887110de2ab489a86db060a0c2c54681f50c3206cc564840f15360d9c1aa84e520de1ad48d6935304be4a2c2a4506f897e14e4078906f02963f4a207c68308aa140c438886f0772103c35a91ad26a610f42a4440f8c320c2c54681f5060a) (ReplayFast.packedGroup 6 0x551e1b785930ff10a56083829501d5493e92787b5096154b6032806109854c3e987952d1f4d508606a9420a61f551c82294d91e311c569878714aa9317ec2b55547828240140638f18aa8b06040d35543854e0222aa0c3a300cd54fea679446aa7b0e842048380aa77103405a8096aa73102404b422b876254d2110c2210ba608aaa9bc1eb0fdd1086072842106e954d608995068afb15f42da5533802e46f23b9c773095d54c61d08405070154be1d58362aa5b031478c552b816e0222a94c0b72379549e1a1839f06bd54960f08066aa4717442115521a88203b2a8fc3a30701547603480af0111546e1ee8088aa330314076551780d61fbaa8ac0090022019aa89c007001e019aa88c05b00be132a2bcc7eb0f9a15e2a87c3ad080a121c1c047778d0a1a0c1c2403980720d043bb550d88724a9aa0fc6170b0d1fce1d5941e839f073c3f94373868215cc1b9550b82124ee2a84c0af2379541e01580b700cd4c2e30d86e88a2b1454985423d868e0d92118c231047a1782045c0bb07b601bc04547618212122c07647098e121d8415a448f8e6a06aa068c48f01a203b2a82c41100e9540e0669202a32f017c8cb4199837a06040cc5501882a4bb28d3c0c1234d53fe6c981251b3d4eae300863b275553b62ee854f0aaa08a4044805d017253b2a7ec47319b91ef63de87cca9f701c491054f99aaa049467b42298bba08a2a7bc2352815534ea748caaa56f027464b4229845250341134bd78b2e2f5a6b3c5511ace534c1aa8b8516ff16445bf4d678b32164c5be835517c135966b28d67072635e20e4c1c9256e347aa7ac0ff196d53ce6a0812f18dd53c6017802b045153be2ee854f0aaa53b60cf8222a81b153c2aa940ca9d70ea41b14c098a9e15446068c09180153a6656827b194d07260e481c31a2135961cd83971ac9539e65681251945539605180ab18e9537e5e08bc4a993537c656417782ee5322a71c00f00960222a70d4d10445537e0978c60a9bb537469f81bf1a6553760e681c31a4152de1d194b6a9b732cc2398ca09b07360c0938cf4a9b3042c8f054d782725356390876aa9a7153c2a88be517c72f6c2c88be2a9a3153c2aa8d7ea99f164c2cb8c1aa99b110c3a254cb8ab2340aa64c0a904ad531e01c803519a1531600b80da9783153c2a88bc10b262efaa61c6410c8e15442a9849b093210141c154c1a9821a6434d8d48a983352c34e8d80a97352d4a5c54bf8a9e15540ed819ea63f17bc1aa931ea97b1034a0854bb8a9e154c1b154b99a0e14b468454b78aa2154c2438384a96b14c42998d72a9670a2466154a3805a528aa58c10d23c152be1d380bb07ba111aa56c81522d60b22a55cd851a1e049ca528cf7197e01348e04d45997604c46304d159a2a15646a254a59b0a049ca5254a98372091a935d26b04a5529e6bc86291a7d4a3e320863b075e4a3a868c6410c7643425cbc501172d35fe0ec819e9adf19842ac827c99b735bc6bf847319b5529667b8d85026232fc63e94a3818e01ac91054a18a9e1544a4fc06300c216c2a4ec0c108891c2e38584ae8ee31dc4217549b8b9a174c1255499a3d61fcc2fe9186a92f0e8c263549586860d8a3b9c7730f69524e1df841ea923074c0dc45838b02160c358548f817246f2a46c27303f20b6aa45c56f03b6461aa44c10f2381512e329944aa4631a049185487816e0f9aa42c3b909a9489e325922683f7177c0fc81fb2299520e0718fe4a90307640d1547f8d0e0a8a3f4c54d0fd151f608280eca8f7192c266914f05c551e631183f8a8ef1a2c37254758cca4c62a39c0e31f3951c608380f0a6f70c4c9bd522789b20f14913546f88a21252a36c37f0d1e1252a35c687275d51a617e9206a8cf140c8f454658a062a32a31c26d05b5518625a86b4a7271a1c9c9545f8a1a49f23c4c55b07a21e243e3517986ce0eac8bc545d8a0e1b82a2dc1db034551661d58366a8af168435b54558556128435a545383ca0b1a928c43524a145de1869176a8a3140c24a544f8e5605a2a26c3af0889512e2cc855aa89316442ad54479282308aa22c0cf01a2510a95fc0bf257d510e35486a30c99039e00e801701ce4fe21a4c38507020d249ec544181a2033c326543f80d202bc8de8089282250f61da861f2859509630c8246891b042424653778b624ddc2db43eb87d617441f1477f8216036a0d4c57303511c5e2fd942488431dfc38b441b88361082a1dc6150dd150e603084c8a86f0304223543581761112a19c3a5070d50c62e685d707cd50bea1784ad0952273aa17c9d70946278aa16c603270d50ae08984c898131644604542980ca017422254278d2218640db8586854f0f6c1ef85e0853f0a9c322829ea84b07841d886af0b6d508e3e8870ea843034c32651e783b600748f385658aca067a246c48d01d90a6e14d82930c99507e2b38362a83b01ac044541ba3ce0372a0cc289030206aaa0bc34323b216841b1541580b61102a09c56306c5504603480af012d503e3248641054950360eb819ea8171a1c150522b806248aaa04c4510931501e32f86610ca62942a02c26b1025500e04f809d2091500605580a11cd94ffe1cc8d78a7fb35ac69785731b014fee14a80f0a7f3114c24c506f8cba41ba8ecc39f23b14fde10a819ca7eb0d8c1f053f38b1e1ae28c2c26d23094fc608791e0a7df)) (q (ReplayFast.packedGroup 6 0xe942db53238a164c8aaddc1f303620632adccb550102275aadbc5ed0cb21572adac3c5004556ce22b83c309a156c630183e8ab5f191c2f051b5887a46d2ad6d16b059d56ae0f78222ab5318044ea55a78d021b8aa31c1ef28c556968a59427074a0e02a32c45128c9568e36886cf0b9a18e437152578da2174492b4de781020bcc6f355a18c0207bc92e559f84d20ba455b545384d20b9ca2955998cc21da43b392ab0e92157434d827c97af16645eb45798a9a15e201cc38d007153be2e794ee898b137c262536b8cfe4daa9bac6bf26e9454e2709152869701041a54f0d89fe3c32a76c5cf29d945de27f917681cf015407353c58cfe4f1298dc0632635201e2e78806ab0309acacc555d81f656021c9c03d07250dce1cb83728afb07542be41c3878655720d4c1c3035111563418454a66f141499b537385f64dca1bbc50506ed4d3e37d934ea6731bb499c456783b6159a203c3a5080d15960ed8564aa33040ca8c544b8bca512a114c5cf04511fa630887e8a8270eaca0953db8d224f6a9e3c4e9278d4fde0eb93f6a8070284a015401815a50029fdc10727f54d6e2f3935aa6df14049b747938cea1e4a3efc6870fbd037e08580deaa1301a4a84559d82164702a4ac39f2929566e1d494baa8771a24a1d51ed873e47b28ebc02f23ad56660f28309058d565e22182c6ab2b19a498c559386021b42ac8c6910b19563e1d884caab1b190c26b528383ba4a0aac5c6190b1156260eb819a8a470ebc0ef85b686af148c1ab554986be55241b155878176023aac2c3ad098d560e1d08405070d560623980c301c955fe30f9410aafb187c976557b8cce15aaabcc0b5081a4bb2ab7c5d1083d55b625a84968acf159c0cf554d8172555aa8dc5d90bbe108aa0bc05b08894dc605f817ea63b044c0bf52bf82264afa96dc5cd0bb2088a958c34506bd4a36342849ea34f077c8d3526780f201dc2f05245817e111a203c57b080e0e0a898c0bb2a35449608787d29e0f533413f4ea9a29a1dce08e8022872704149464357872611741e4877306ad38a62e485c50f221f441fc86230ae90f461d983d092534cb4133932a8f9718f432186b4849b0e841c14245849a1764122478f8b42509a243c6872aa901eeaa6807b090e2f4a3bbc3150545121e243955117a9158e26a84d708a2145a243d5530772121c289856309ae559430e8319090e144c5c883b92ac2558c5de9247242e1c6c580955d05e20e049269395179a2a9c9a5836f01c60ccc7dc471b8c3a0c640fa824b06661f822b1c6432365121e1dc84d10c864c7209bcea908e63a8203dd54d1c5213a403d84d10c8611445fc813709fe13f461a925f174d04deaa68e29090e13a4aaf807b09a21144ab18bf9248e3d9c764845d094e11cc7a98c311eb6505caa5407baa9a38a427484e716e2121c03d813709d230d461883e38de230b209bcc31125624a492392172ac2144c5fc84a7248a04dc1f19125070255bc1f0801b2ad90f8e30a86890aa216343c785850bf60f841f385e106b6158c05b806d237a06240f69421004504de6168ba717f230c461383870b6a0dbc2cb913080f746dc277954d09d2139c5b8892b125238a4243816f186a0f8c08281110f962fe4616860b25b601ec22b955d09ae04647868ac304da4ac203dc16f2a9a38a427484ef186a121c494892b09ce2dc41f187cb17f2145c616860b25b60444082805b2abe491c90b8777081a102c03d937106c501ee0b784e925b619dc2738b71125624a403d8f0707d201f48de81ed023229ac7868ac3026e0c9c1089267054504deabc88150e3604dc1748b2303de481aabcc6db060a096c19b4f0daaf245da783c4e909ce2dc430189ef0bf6307c53581a303263c3422e8f06a5b71a1c96d8ac32af31cb440e91a880f755c41f485d30c0601ec4f7811f0e062c8aab8c3df2a9f01ac93191e28eef24a449583e30f96145c088805b248e1ddcaa792e907c20fac03485cd0839553e92383e300b60444494892b0f96145c3bb83630a9e17ec1f3943f0c3e107296dc6430d0e135c561811922ed1dde3bb956f25b64ba48ad94170d6d4b6e03592db09ad1f2e082805b08a2143c34287cb09ae553c9229571023a047c78492e8aa9f016c00d8343248a4ba6aa783e087c724ac923921702fe541c1f180b1017e02f4ab7801f08ae5574a18841d0a2e1a1424d92e901d555de136830f27310f8e923921702fe541c05f83e2aac70414ab180ed2aeb116426843e387c655ce23c83e6aae355c402f80b72add55c60bf806307061544ab7806b237a0484301942122b60f82ab7c3e307ce17eca4a556d8c0654a2784d22122b60d0c3268273004538a627484e707722dc2243c11302fe017c05b80bf01624fb490b84e909ce2dc4228955f07ce0f8c26885fb0c06143c2438c1f06c627bc5d38021033a29ac0c98f0b1e120fc4714554d89be5532ab5c26d061e5552a24c5e5289155a62a9854f2acf018c1b1556581624bb2ab1c10501a24ee426b554d89c65532ab0c4510a221342aafc10b01b6470406584d6aabb006c00f84570242135aaadc63f05455536aad954d17dd556e5f391b70dfa2faaaacc0b72aaf01ac8de5245817e49142225555857a0a8aaa9c4eb09d22d3aaa8c6ed179d44be754913907e244baaa7c603237a0faaaa6c6f517cd552e321863d0d61) (q (ReplayFast.packedGroup 6 0x15d299dc6f1163d2726085817e8cdb19b437893cd2d724cec4e496ad22ba1a34587844b094e0c5c98586e5249a1b8c57a84ef2d862c72b56cb252aee5aea4e4d3cd2d72152c32a86c113920c1418b8bfb14da567c225867104d246724e4c66d2d7216642f285572676195434b96c504d20ba4aca89c906025ab4b6049c9a79a5ae44f889dd0d1a4c2c372924d0896129c37189c909de5b0c4f456c5a79a5ae452b8a6d0896129c346930b0dca49343718a4309de2994b61c6072a8d4f3633686f12d72155c99d96c32cd22c945369469279a55dc17e81f921a65a8c4f856c38cda5ae42cc85e526761954b348a6d05d209a4aca89f106025b0632a85e50b325654b5089f08e731ce497256bf862e568ab34c693062e59a2a95c06b2a555af617e912aad771a5c260933b14da2c944f88bfb05e64f3417e84a721a63cf2b5cc66d2d764e54b5c56bba68a4ceab5cc6f118415ab618b924d0b5a3d0ca5894d9067156560c993a10f8a0a02336d5950cda5ab2b5bc9a923622ba2336c66d26764e9c58f466da67619b4ac9c6012b2519b632a8925124227ac1768a670cda46c4a66844916da04648c156b58c26046c1858501295a1b6aa66c26903ca064c16694cd05015ace2219180ad630c2ca2956a3834245f2acad33b2d460b9417e83012d5a2c7c60d89eb2b2a2db427380812d5f046c8c094d502795ab69ca8c2ead574d1461056a98ce25a92b51d6a326755a9e9338120ad4b195422584a7123b1c3448e56a3a35e306a3bdc77b085d5a8630086d08cdb0b9c2cd46378be2167613482e728a6064cacc459b84d2079433686bf0a9617c40c9870f0c6e4aac39d874f27424b94104827d0b3a166c05282b30e215a7e38687bf289645845b9569d859a5a6e22187bea6774cec9ca83e387c630d29a1c6f726854cee37b8697272a4cea8cfcd59233d5a662fe91eaad2f1764113569583620a82138c64b04e20f0c26c569390121e7c231569182a604e2adad5b32b6a1342b47c1b12b9d5a362c993a0ad17166460c568987725582b43c1eb04b6576aae4c19b2b8e5722b42c0b1012d5a0eb418a3484e309bc138567d8bae59f2b41ca670852290ab40c08d2b7e01bc26b47c1a4d21f02b3fc26b278a112cb2e87a6a31b127c1d1918cacfb114428884d8acf72dcc61091b114d94c2e289930aacf3020486995bf1b55411e8238fa9029239fab3bc6f113d559d63788a66acbb1b048b5965c972f13fc5cb56738a9e19a49d75671874a125ab37c63d093d492e30e924aacdb047c08e9220acd71a2cb34c5110dc9599e30e91c8a4bf144c92f56658c761b32b31d4cd2b3d59862889232acbf0b542f0565d8b8e1faab13ce971f9605248325387ab1e0ec4b1347058c024eac9c3436787520d9a1e8c70507a1596e018802f0add5876225961c88f7112c23d565987720f9a9c8c54d272158561f3961507d1595e2ed864c902709ac32d8812ac430e749274633889658822e3c5c70c660b1ab2ac3bf09a9204e2258812aca712d4b28c685281156ee00c826f2b7606c40c285d7077e573a1acc55906b1593e0fa82e305be09cc13a95d30bae0f141e195cf007e008ab26c0ed0545522e333948aac9727e42c889fcac931a0c2c2564782aa3aaa409c67f102559162c79426ac8700fc020858cac83177c11247138e661c4aa02c6732809578eaf182048aef18242cb866f0aed58fe2fd9186ac431534b1040058e6a0012b1ec3bf0a0a1352b1dd421024158e62f8855a88bf117cb1bc7a30fb958d62a686110fad58ce228864ca8df140ca3756318a06305ab17c4b7022d09c61388022ac5b187c1df85e0a8970d54a25562b836e0a82aded4272b7a452ab14c0632c4f01842db56259e4257bc6d55623a9623cfaaebd00f21a63cbaaeac1eb2bae57548fa8222ac4319ec3f6561f8e620012b0ec4a708c5586e2838320ac330ea41af5089a11239ec0b18f9eac070ed4b015147805e00ac11043218c3a0c848a356178036007c090447b8ce211eab0ac43b06c5562eac58c54ac271c8409e5611a0963a0c0a48faa840f02042fb8206ac1f129c60b560d8bee1f5a14ac0cd0529582e73b8f9b02c64212b04ceb11dfa058c713560782823ebab02c1511c89580e21a841eac0307d416f522783f6489c17055ff98ae57f66208593189957ee2cc8c50abf3190c26c55f78a9a1c327eec36f1fb941568079055024637f2afac12f1b5d57ce8f18088abe31c343df55ef8172023aaf6c5cd0bae0f821a2c34506c95796af28f20abd716843418586abd33a3482d81491f7d15aea4595c706bd0d0e33385a1224615ac2b6839f068617ec1af55e79e963bc40988da0abcb3b4c0938eeaabc7063c2b555e18176555aaefc59118a955f6123957d0489577608480ecabb706dca1242a98d220aa2ad7d5af09a157662cb8c3cabaf089ca8e8244abab089ca8e9388900b20142ef84d48d2b190c2eb861909a2140c34a55d38c960b4c26b55d18a9e17841df83b9078a0f0cae7835f039e15baae7c24724ca093aae6d1dd2b97480c24f51fd8cd217e4ae392952b1247f2ae4c5b50ad515f60e7857d23f9571ea4580650756066c2b555c58bd6081aae1c1fb244e0b8a2bcc67f0a9a0dbc2bc87dd05161eb4240548b8ade522c0cd55c184da4f74228811f08ae1fd40d88022ab7f01ac04655bd83c2) (ReplayFast.packedGroup 6 0x28fc6138bcea78b07ac1114a3f8b361bc43678a3f0c7a466436893c52b5128feac0876d103a1d9c3a4859b235e1bcc184826b2bf20abc32b959904fa598c92b8505278a28faafcc6f10de619cc53392570a0a140cafc5663984e2f2a93dc61f2711166e2cd927b0dd658763788be69727165c3f44a3f8de2064c5ec459b8de2166c329865711db4d14537459b8602166c22486f324f60b9413588ed149a2744ac0959911e34d145e548eda4f60b94339826b23324d1447696b5172523b613596b5147d166e17286f124f64d145ec88f111da27542cd8a4eabf3296c27d8a46972749ec172826b138e2e4cacc9580ab8f0dfc24f5599832617c4acc527ba4f61bcc613527b8dd649ec32a82e5061219cc13586c1268a4f148cc963d0892046416486f10ece1d243f6854b24d229ba9e2c30904d64f14a33811905921d9c3a486f10ce609ac93496b5148d4f1632a83090ce609ac36093c525f248142e381190b8a571cae8c4d309aa18f49a355c789de1b6c40b87490fda112cae353c58ece1d249e295c78ce609ac93496b514814f163b387a9278913ee30984fb0db556862828544a933598c934c65504d649a293dc3090de21954135927b14f9151e37585468fff572419f45478a8e1ffa9c1c1eb0491151e2be854704b65684ae345478afa4e0c2a3413b82761daa9c1d4d902f65194141869727060aac19582c3293207640e982450de254741108a00a7074e0c3788a7c8a8f151c2be549984d61954b6387670e921bc453e82e704fd151ead0869705060cfca328547058607640e986f1140207ac11092db2a3a09222a3c69705065724a32850308a2018c03084b7020e125c2a384992a4e477c22086390d1e45c4204934d283a1bc450081eb0442526412455a18de25682ae4c05d00b60b0aae3c6f114011ffe378830904d61afc3398655181e13fc22593c50f4e1ea43ff55858a8656142a255a1a8ca2e1c04084e7244b0bb4b57445f8a960d5422f466d8bf648943368022a99f1a3c24c466d86b60f822bec66d184e15f4a6783191589533e3368c272d954ede15793b6a87759f4b3053d38caa152cb665383855e0ba47934a138caa284a613c57d0622309c2be83050caa0c64592826b24f629b2613c57d0622309a99dc5512705309e99d826b0daa195461393d3055e0ba478353d38daa15f4182959f184d49ee15782e92cc609fa937c4432b3d2c6eb5b8b1aa4ab49543655269855e47f6174827ea33f0ba453550bf84d60b3a6acc011217d309eb3a8a6c9543144c1df95f924bd1ffe40b8d590fd51d3e93486c88b3b1d2413e457d8cda16742be874f15864574b658ac48ea302046cf474f8afa19b4b6245e58caa58722bec59d154215f48ae85e514d60abc32a826705ca09fc3a787ff0e8a1e5c3a88673233e309cb358bf90896129c071847d0d4215cc14745e58afa47f4a1d86bd0ce61bdcb3585e4a3fb15f428886bd0ce6467c37b85e594ce099c27485e4a33f49342be51918c3a49ba85fc04d01b52a862ce91e50afb16741f182fd2b422a842ce83e305fa1a5c895863f261a15f4b3d4abd8ba61b32550c59d07c60bf4a4696ad0de256848d781a1154115f633482fd291a17e4ae381f5245a574430c91fd0afa5724559c05d2af92a8653389eb22fa306a509c2af04ce0bdc13f47f98ff24cb2409c11102fd1fe69e988088b3b167433690bf158a59ac559844b157e493455e85970cde15343fc86c10caa284c3f587cd0fd249ec55045e5984617945fa459d90264d142ce4c19a30e549c8c845e58a9a5a922ced6cf0ff209ac33990bf0d821954b4f82e50b3a30845f88a63249a112c1578c1904fe153491b459d90265a7c18082e52d9e533c3fc826b217e195434b85e50b325b4492685ad060e1a5c260826b0ce6467c88984a70b3a2772b4fd6cf299e1fe41358673217e1b0440986552b4630845fd854b08965a7ab67d4cf0ff209ac85f88130caa59ac61085e50b325b3cb68c2e5060227c4aca8a6cad9f204cb3590bf0da218042ff967aa99f42fc3fc8697185e4934b3585ad184613045fa94cf094e0c1c88956cdabe2512a85fc66d217e5b2e3788abea70711449c156778772495498650bf8ff2204c32a826b0de242fc33491af275a0b944f58a672d8e0abc78350bf8de21fe41848813183642fc18096770c6e299a85fc7f906121bc453382af05d242fca588f34ad8f0bb4ac055d584b65752b5cc5930be256528cfc69709821b0432a8a571306112c25381e5233d59eeb3d89f0961f007409047f9ad72493458e8b1f262a2c3c99484a7089618242cb84ef0ff20dbc2898af495170c3454556b9a6762c929e2c4ff278951b6228850f28da45c2409c8132d7219b41838ac32d8b1bdc55f45798c2215e2b5cd6b916452fcea2080f2902719b434b96c507c659ac260881315862acc27496c6902759ac9268bf30d821954339826b10262fe4613844b0fd61f3461693290b2e144c3f48ba6902759ac37b84e905e2204c5fa43e3a6860f8ab64c4e905e2204ab62c697164613a4b628b252cd6130458796c7894e443ab62c6eb16455b0ea08957907cd5b062899328ad7746ec12356b98dee2c7a6acc5c30db52fce34b84c10a9a35642538bf2942709a450956ada1a6037413a82dcac1b1b040f283b32c1951b6347837f28da540c24f53cd8b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x478c0434c259bf6048c8284579862215e25fbcebb029238ba5d2d1a326b115e65d2930b13da0bf4a468579261a19a486996a314d115e62bc930b13da2dbcadf80811bfe0bcc5344ba5986251e4b358bf70c3a07d46158579261627b453482f3174a2b0491f80e31f6e309412582472a12073c7d04ba5a2ba30c40fa93cf0642144c5d24fa197ee15e498589ed158248fc0718db91f5208047d04c25acd62fdc30e81f5023e15e412e924d2df24e546128ba52b9e2b0491f836f0372038c7e2802107111846308920a8af329a42bc8c332dfe5b422bcc5792d822e922bcc3052dfe30c40fa8c2b279e2b04133865d0d7a4984345868917ee309427e857908962f429e7d30b13da09b492c93cf278e2f429e7c60d10161f44b8081a52cd606dc5fb93cf18495c06346966b0fe95bfe8ae8c3305fa4e941868ac0ad475a8c60e56fd8cc60a029f1c0dd21a64f8ab7dc4eb0be64cb2939c61d24e54c2e17d930aadf32a8430d851305a21b9a985d30b2def564c618530ba61651e6a3c8c32a6175bdc18993990c8a45746188a6905ee4c2c5b78c3109d630ac5d2843f085243c2b7bcbd12dee18fc3228649283629a49868c3105ee13a479f56f783de0b6c1898c3322c25b4661894798dda30aa3edc06b00451f3e18596d08b9718441b7854d0b961f6c3e7878d28f21fa2b7ac307272a2b02aa3c6112a8d5bce56c859d16715bc62c987e8addf1674177899eaddb0e941c156ebac560faab74c3b92dce0fa421e9556adcf0ee41f056e595b6167459d46d78ce21b5ab71c31724995b865808547154d5b7e56c854716715b76256857ca8a318f431c9450adb7031c09056d18a021b6a0ffc5c903fd0b2e18582caac57555c02f805b02fa131c2a453db89d213ac5aa51a1ab8e0dfc8d093db01d20ef286dc6790db51f5e86d908c8c631afc30983b30fae1da440c8631058d1cbe397875eab9718f431c95cb0929309e1788309184d467635f826b233a48129c6c4a318254a462c887e895a31b0413580e30cfe2b425f1c0e30ec92f5e30e945c966b046c1664b3389ca4b1494886c8966345ac380938d05951f069e3811b0f812cbe31f86392c552c9e3788c40963b2f645f2859317c12c4e5eb8be2960b165c2c88c4495f3018c03085b10d7126b61eb8b33135a2cc437b8b2e935b0f5c59989ad2da22c72513c7b7258926b65978b0507ae2ccc27486ed166a1a049828af9264651742838b130bae13f426a90d31ed50f5e51383d7166219944d686ca87af2cbc5938b1d0de249b459a41ff83fe0f5a593ca27135a1b2c3328b310dfa2cba4d6d345164e2c142ff860113595b6603892dc88331064b6bc3a307095b560388120ada71a4c24d56d18df21bbc59891b7166954961d7952495db0af434386b4935b26b48d88aecad9f07ccb1656cd84ce198c3f556cb8b1e4b12b62c3af26a15ade22891988427084c0e756af81e203ac3429440ad1b199436556898d5a12143265687842e5532b3fc27505c5594e046808f2b7e57bc9f0801700b6036caf254d585e649a2236c46d0d41484e90981cf0b0d512e2f8968c86b30e5c1ac40e7809a039a27dc67709f54f4e18a9686a78b140cb2952c58cbe4b129d0c5f127414df60c38d7e925319744944f0980823c229b5c25b27894af602e85b6a4d317c49d081932579297e2c98c428b3b297c2ce86f927a5309e3a792f894bf167417884e90caa4df4a25459da6d6167452f869724d253542838513184e130421f86fd095a137c89b8b872cfb109c5d95269a4d21672a6ad3290b394f4eb4f857ca6d716749368c2726d64f4c934c68b24d14f4e17694d50dfa297cb3f8b60a6d716749368c270dfa49a431c93ad26d6261a934d1b30b3b16742a393d3184e12b437e8a5f0a8e137c5c4967d24d2535450152698a8e297c5c48655275a29fc334926918861d341aa87a308d159f61748a7e8b3b151c2ce93d3a6d62a12968d2d11df916762ce93d32897297c2a3936b14794f4e55b85470ed21d9c955874924d229fca25967c8b3b4d1452f85470ce609ac36082e524ae1b4428186012d125664183859d08964f4c174967cacff13ccb3f526d8a0e49b436592550c72175ca2e537d8be61b249be8802a467173491956ad85d20bb44c6568985da27122cec547180a27942ce8a60a9331b9437386390b9a1b3252fd36b14bd4df62218ab6a6d70c1ca4c4a5f94be1be42be936b09d20bc49be536b94be1bdc2a38a7e94bf5ab4b578c272d124c5452f8307023605d49b55689ad5a5abc61384ad0d2e5a248b084c109be0c1c0ba910f064e4202b57d69f2d5b151c542940522c213bc172967f14c2519461396a58dfa29faa02c3b90bfe49529b5c44b26d6038c27987af0e5a05a29bec6550a0e2a34224864326fa5012b3fc3070caa19ccb3f56a189ce28f2a0ac06328295a7e2839328a6d713cc9b5567da68a29cab3ac307059d596e2fc965aa9ab046c55b94d522a51c1e383916887a30ecc1e856638102382255bc26b060e2ada8eec68b0c9a127c8ee8109288203aab0fc1a50521571e34795c6abf312a45e351c98aa218648e455a988562e1a51fc3bf0a0a13622cec65304d60abc0c9945305ce16743b3459b8236454a0cbd61f032d151e3788a3f0dd61bcc2cd854717cd28fe2cd86f1147e5a84accc2ed05d2261a51fc6f10de6) (ReplayFast.packedGroup 6 0x284c13f840f055612d435c86670b1e4b146214c4b92be258c2778c571895316632295cc98af114418791852cda570a625d465171206cc5f4865b14fe30fe17b96fb04ce20243a48a1304fe103c155868528c1303621a83ea97cb1144342965697c70d548374b858dd60b3a59bc25b04492b5e301925093ff0f6459d89ff09fe2c5253dc3551ea127fe1ec8b3b22ea140457d4953a68e4bc24a8c69304de1932200c3a123be110420085e08eaf03149b2472980825502167c65102ea0b3c59b895312a21d5c4ff8c0d14f6489c17e872894f70b3c59b8ad7170a19441689677189527fe3ab82cf247a2cda3abcbe30a260b3c59b831312a2254c5f28757023e04749108ad7170a0ee430e81f52496599cae78a7b0bf627fc8eb8c3f032640f4ab2871a98974d3c62b4be397c630361678b3715ae2e140fa872905fa4c3431f82da97cb194426f8be48eaf25444a982cf166e2b5c5c2918322aa51ec17e87569763204406884d695af2f8c60689ff078e0b3c59b865112a6254456b95c3023256fc270808102ea2ec462b82f9174a29ea5d8c2cf166e103c17e8e0705e629ea56bcc4b059e2cdc4a9895128f630344ff80810ca213841678b3702ea2ec428983bf18b2135c186811915ae07d49d28a7b28d20b945d28c56976330344ff80810ca213841e38519176210fc2138e1927c241ea625c2cf166e25444a98c4b28f630341e39681181a27fc040865109c23822625cc0d13fe0f1c1678b3712a62544ae1840f2b7e48ba606c2cf166e19445f18c0d15ae138417d93990c7e312c53d90df05ee4ec462b4c4b859e2cdc9cc8645061a46cc62c4c0d859e55dc59b4be3859e0c4459b47578ca2315c189934e881f194427c84f309ee3164606851517610b3e32882cf18b213e43ab413b85da020409d840e8eaf24743ab845117c62e148c1916126324d14ac9811905ca193c53d8c3f299a27fa5f1c757078e2f8c2879171189627fcadf80811af7434c6d64c4b8eae2f8c8b8850f123a0c0453d90d305d23d025f1c91d078e194428c8bb1087e109c5f189ff060229ec1748f3b29b24fc48774be3976219441678c5923165acc3c0491d859e1ca23abc2cf18b219443ab93248ecb197c26d845e8eaf194428c84c1181a4ef45f284df1af6112c1678c590cee1b049a28c3f280e29ec134891c8e533164992865087ff09ac5f142cfad821874b308c0d272a2b5c135830717620b3c0d2920d0eae1f44308927518950b3e5d883ff0122046c328861d2cc23034279939515ae038c9b4826b060e0c64926824f1896078c1b782cf0ece1dac3d4872b08fe14c40b443ff9762194430e9661181a13cc9ca8ad701c60c1c3b285c50b9207944ff811b02da1ca43c892e107fe2e141b791c918951d96328861d2cc23034279939515ae038c135830702361d92207c2ed081d4c963778c56a617041c9dc46518ca227b2939c30122c146969c7932c97af17d417c86c88e035bec0409613101919465eb8c590ca2315c380830d06162b5c9d38b369f430bfc36847019f42194462b8bd718b2140c6068505176213ec40a916b0e0245fc59b4701ab3e29ea328cbe509d249cc5eb8c591f42140c2828bb1234a2cdc6068be50896254453d865113fe17d417a9359100620348ac872109f60c14b27906f0232434c1a781392dd6053cabc8e3a8ca32f5c62c8fa10a0614145d891a5166e30345f2844b0ca219dc35f82f7264a205438086c90b765b34985527397ae31647d085030a0a2ec48d28b37181a2e1453d92732df6200c8ac9325a6de4c2eabb8ad6a4e729ec5c28bb112a227fc9ac880322b213ec18296792c9d469660686130cee1f3c40a82f10616194408d8b309f432f5c62c930b264a315c7d084d528ce134ca4285df181a11645f28b8509ca4ce492c91a5166d3e869928c5717ae31649859479170a13ac93992f1078a3e84a4182fb21f60bdc53d54838242031c7b5527397ae31649928c5728f249cc5f24fa1970a3e844ff5273981a2e14275930b234a2cdc08f811d267255dc93989fea8f34c9462b8bd718b24c2c54680d517ca13a406e8f6aa673303456b80f329054696274830b05e246941348a7aa64b2f5c62c930b2b664d14a028be506ca30fc8e58b84a61713fc2808c0d22ea2ec2939c4e71f4302040468e1e97af2f5c1df8bb10bae141ca2e93150d76190c3468c0d189645242698ad706de48fc27e80e31fb52f5e28384d10c862f5a619c50b0dc930c61839324983b050c74c4b6fa7be0cf2590c61b08452b0637789eda61627b2534cfa116420c2c4f6cac118622dbc98c8b6f158230c47d08b210c7a193c334918314d2307408c82e9299a564c4f64b6f96de30cc4f68a691f422c8417681e5158230c4a2987690e7645a40c99345183930ce56096f697a30e841c24ac197a22b049ca947897a33e8459082f1156e1db44078bd113da4ce461992732cce19048d95273a4e62dba5e8cfa116424c2c3e08bd08c2319ec3085657acae1362b7fc6750db54c2e7d08b2106164c2ab7ad45322da13ea2dfd1670d9d0f66277932887a70f642df83d2ada315442a785b2ad474c641dc9166a79f10fc6d3530badea30ca939d6fb14d148ee33b84ff0db5482e0e9923aa34707ac9394fa18af23e849164fc583c20b0a7d0c57905fa30c49e594789bf709cc0fc82e29857)) (q (ReplayFast.packedGroup 6 0x53e4a448cbea8c314e42685407a40e153c2a882bd0b5a4da4a588cbe975f18243068baea7e732fc8cd8776a78b1bdc5f653bd8a9e15449ddc05f00ba16c29d9c5510aa65bb29d3c5ad0c8218ec99c53698aa24da29c7c54f0aa2592a9b4d3690b32164462953698a9e1544aec8c4683af075c0ce53658326280a13ec2690cc207940c992e5258209f29a7c5db0a9e173c2a983a7268f0f9c1b253398d6a0ec497e5207862a15442a792070b5a0af4320864920e60a82903d2070a9e310c4af8551189e4ce415e82cf0b2652aa99cc315240e153c621896312be154462786410c9218ec15192ad059e164c6878d61029e051464e8cf725eb0334a7d52d5862a0a82903c96312be1904324863b02de4b54903832706660a8c150810520e61acc16794c1267206bc2ea85dd25e94d0e058824aa6731544627854f1886164c65f95190966491a839c6410a9e154431d85ad03aa41ca992c3b10b61481e0b792d50bba481c59d932526864ce2839d0730b614d0ea5f8a7f0452037ca6953398b1e153c6218a030be229fc330826905ce5652992c16f25aa4c9416786410c761aca992c5dd240e2cec2a78c430aa2313c2e7863b0d2e164c2d68d550d9a0bc462d52d58a9e310c2a88c4f0bba173c15e85ad059e534453f85931a3e343c0c98331066a088c50152858c2e0dfcac8522f862a0cf28ebd51122530eb422249a3934627b2446c88d1081381e70385330a6244da88bd117059e1bec5828c50a22f1be437e95fc9c0f4204296907a98972a0c539859314f130fe37586ed059d29a6b0e8bea8af3312c53489ec87c730fc1f185790dea0b3a1f1c6f307c530fe61f8c4b93464d0c37e8c5a987f15e4534d34f18b9268e2be8bd492a70eb494248a38afa29a244cc6ad23b5223e2e6956e911b0154029802d005e016442e917d127d2206179885a8b1322042c489a2910346648ba8643134e13fc98289b48b1313f428089a7262a26d2286c8991102223c286858912a6221631c863d18b1162646988991102223c286804b008200ec02884b528ea228c446888508821622451c6650d961734a91489fa2763aac1f891329133226444f850d0dda4ca44514b21809601442234881964222025c2c45115192c8628c850d0096010401d8051139a26b444c89ff110a11142158aa3111a13c41b7912895471a2c2288c5893ff0efc59048938c360ed4211450d8a1a013402884cb0a1a223c8db888191461bd444c450d8a6e143428288850a0622340268051098e22242c484e9113d16264448041007e005402780510cca4c649a286cb11020d7c44985cd06aa22649bb84290b12445c1b789ac939b1854344964291a7013402884c68a1b143428288848a1b14dc4698539008200ec4918e9f0a0622341b789ad0a1a2222491c14920ea0fc483d48d3808200ec01e8fd91fbe193e1f88e528a1b22340268041007e005402884a10896131c341858b0b1a163c2d085cd112654bcb73865f263e22021ecc50d264d0dee08a84c2827f0f644ff813f06f6193c46984ff181d234e277840e8c9f0dec2778c5b182213cc27e8c2f176a2fa48cc863d26322e2492b934527760b946218a0314fe064c2af440f85fa495a1bdc40f18b6193c228837b2ce6310c2778be91c0e30bca328b892b66519c273835506ca434c7a8437b92c6257c277837b0cd22fa462182fd2cee489c5c4811d21a6139c1aa95cb2a4e3d421bdc64f12be258c22884ef11a630bc27b8bb522e2047408f922106f61932469c45128ce4bc42ed8aa28c9f1914b5e440f88a2193c4699171023a047c27c84ef1246249c6168bcf244215f420786650d0a51ac61f864c91a7193c27c85011745193e22884ef0db2140432788d317660c448b8811f023a256c2288b85139a07bca31837b05b52e168b882fb139b51945c38b851401234ea32845123322e545a2946725e2139c2e886d105a20bfc4e695bf2cc5193e8cc88d2827f27fc1ec8c4b027e475c36c864ea3bf02045d24c59807a010424f4bab91aa234c011464fa8ca140432784ef22ea2d1446988d52aee0c3c4e695c3170b020486995bf1b41284e96a86b88c9f13bc3278a1317562e1261fcc5900820dea5d5c45109b2047434293c525ae03aa509c64f03661404a3283bf172a2d14523865b187d193e0d985010c9e45d4523464f8a02193c8ba8b948c9f1404a32864f22ea2d12327c2f704ce193c28096fb101620249558749142609fc20782ab096a199c9f992c522ea2eaa1bdc27306f631628ebcc4b09f214048ba8ba2827f0f644ff8c4b09fe27fc1ec813f023a2f0c27480dd14b60bdc79f82d11e9605940a98ec728fa3bea81ec4ff0a022e7209fcc4b09de521427f890916c22f0c4858a5b244e1394b7d82f705f620344f08721010204fc0a3813c98971af4277896312be312c60884f309fa30bc5da8be9089629fc81e81fb244e28fca42925905f61164274935b036603cc06e867f01c6327c494503d9896304427984fd14fe2fa432d8bb5185e046486984e905ee40f4abb8a0317ae20343908139027a05bc0409337171140f60d9923f01c63b1a625cc4b185e381e27b91751769315e2f686671885312e4af896309de51945c484eb189629fc17b96fb17d220343908c5703660c3cabb95c3140604649d94c5794fe5bec404874910164aac17b864f04ce) (q (ReplayFast.packedGroup 6 0x33fa48ecc8f1a4115762ee85d5253a031483985510aaa15741258249064e297c0dc8c4b00ae5294687455da0e62474188855d2ade0c0c062455d818a0c9c2ae8bad195e17742e782252a3a504453f86fb266e29b2657c2e520e617542ee854f0aa2063c8dd82470622297c5178a732b6e5a6c55b4bad8aba55bc5424b1999860554642455d8aba0464931491d94be24722aec5dd0baa4a742d990730aa215542ae919b163209240dc8c4b00c2470452f8cf69633201c67582411981201e01685550aa601c406380228abb15742ee85d5253a031483985510aaa2eb4403806100aa016c0dc824719464bd497682d122ea2c625d6d0730baa17741248c4b14be32fa403c55d2ade031483986470c922eb4403917501e2035c65782d116332c640718ca0975b32bc65182d12da9201ea0885d50bba15442aa8009002e025c02e81b9100e091c65182d106051576ab780c505ca41cc2a7855d14be24741938bad2942478465294ab0cba046c97c876d101e358c3648c3d8bce17b46214badaade16cc320863b0d6615e248ec5d50bba091c6258d608abb567c83982c52ade031418185b3175a297c2d9891d0ab92eb618186410baa17742e7863b0d6a1acc9f894bf18962cdc6578249064e504499b951c923b153c2a885ad1a9634fc31082af123915765d68a5f0a9e3124330855118aa1da43e892ab20e6190432386490c7646645dd855d0fd258c4b2b4bad8ed21f4495590730bb6191c2a785510cba498c8cc92f114be157461e94071759297e2d986410c76163c3598a5e8abb17742ea929d0b9e15740c78b372946504465f8c4b049133362d68d60995b110c8c74c8f85123322625c5510aaa040e0ea81b8818b345c95c8d4d018a333483987571959031606285b31a8241cc320854f0aa2155431d82891a4a06e40ea8d550d66312a062c5b320e615442aa81031a4a06e412091bb00c2323ca6980c5199a05548e08ce8818b031407541038b663504839854f0aaa0a246668d4f01d60184081819f29d1353e2d98d410a9e15442aa8553018a0334a7494bf033e355403285731a9e0e0c8b88384a5731924a41912b2543356c54282f1145d356e17b82e91681339e6638cdd0ae63342660cce319820a246734d35a96633ea68bc5512906315468b8d350aa227f42a78c3d0aaa068495c8a789a6b15442d98d41129a253c83985d50bba153c2e785550aa6096c1118227237634941248289282201a46668023019a067c030917101e1345e2a8864922560bc44d64cab99fe53cca518caa9a27350c6b0869d2a460ec46ad45b39a2616cc68b8d5529f234d419a94631a1d34d62d98d171a26355431d85cf0d9a1774324854f29a2347c111912b28f1345e69a8d170c92344c2ee832905b6094431d85cf0d9a0aac2a7940d29f6310c59d8a7f04b60bac13e8a029a2f34d431d85cf1a261b3483993f30bba153c2aa8a5f2c260afcafe819f14fe2cec11182eb1a36345a69ac63b0b9e344c36694f9022a41cc9f985dd0a9e15549b49365057e067cafe938f04464a843128d34a71f51ac2aa854f033e18ec2e786cd26ca096c12f938f2542345c31181931aa20eb449f5613a6ca316aafec5d50bba19248958311065e091aa7cd4f91a26192489555cd80c6019416154f9a9a253e2ae1cbef278a2fa2a7cc5b30c7619043588a5f0bba173c6898cbf021a570c1118335238253e468755c3ab86344e83993f30baa17741978d12ab8718ec32085b30d62297c83985cf0d9a3554ae195cd1411577e2a785530c764c641b255d9abbe35a29ffd5d91a09297e9b4854f0aa20b3c52f8c4e873b4ffc1ce839b1ae54ffe9ff8d80abbf35e42b98d2cabb333ec2b98d0ea7e715442aa94909ac7358c5ea84e91869358e27184df17dd34666b185591a314d962a7855127e5347667c8d0e8b671544839855503c206e42ea85dd2bb216cc689c323048d16ceaec85b3297e153c2a89351075e34742ee85cf0c761b3411195df1a2634d46a88d170c52346e621936514fd344e2a794792542346c689862918b5577e2ee864905b60cac96755d98b66153c2a89351075e347435783350a9153ee2a78a851682096ca7d4d1dabb20c142a78d1d1842163c2ee85cf06520c8c18894bf14da2c94111954113e157662ea85dd0aa241cc2aa81e10372091c68e8ac50a9e30842c782ab0c92173c31d832f04b629b436682db13e2099c3308c35254249a268ec5b30d5e15442a78d1d06565b14a5c4d1d8aa2153cb628d1c9aa7153c2a893509a3b16cca5f86af0bba19242a785cf0c7652e419883350d9a0b6c1118d5328f2346c2968d1c9aa7354c2968d50ab9b281c4da96ef13b516ce2a8854f03c241cc2d980630585572e54f8b59171a167457955c385da0be45a0556f8c76173c3655541a7425a6ca295527aa2646f2a91c1df2da1075e2a7855503ad51e6950947915094a8695082f505de28baa65ccc11906052466f540f861e0cf2a03c7e9180934a6320863b0d690f761ee83609a2334442ac8d28a5ab0bd495c52078c8219241518233281d33e6a658cf8a0e718ec90390730b1e4b529f9d5df189141cea0386410c9241cc9f954fba8f228241738d16a95705d461a54838b9e5992a3ccc4903262822a35c54f0aa251aa96ad2ad26d141cea0386410c9241cc96a546b94e6164453c546385ca) (ReplayFast.packedGroup 6 0x4fdc6438559005602642a883ad02f232046018c890ae624cc9419207191a0a245634179875a05e41b0809d03522f0464a83410b26244464e85550a9e4fdc64385590056026401e81092506019c64681d1191215cc0cc877506b20f1c22041998302011c02287350e621ee40d58199055e167a0bcc02b035215542c9854f27ee02746438bc1178a0fb404e8c9506c2164c4888c9d0ab21904323854f19020dcc1d684371932126c239817917e10dce04e8c8106c2164c4888c9d0ab202642a7855106e63264a61847317fa24142b98c89191e07449038067021a31fa1b9c09d19020d842ac8593008a02642a78551180632241b985730efa24cc39a928328323232601c03f191e4a0c9034bc1813a06a42ca8405178202740d48bc5a33631fa5e0cc9b029a3202593c4090b2906a60d485931633096caa646e986c20d3c68c85731a2106a60348593035249922cac5510aa609320d4c593122219042ea840d0b2a06a411c86e9164e35820d4c5550b26153c9fb83ed081a10242ca8147046a0d846718ce119de0dcc0c0877d0e6a06a22cac5930b2a33d2488c3af188916560a282391abd0dc61a083708b2702a458c8d4d015634dc2ca85928f67049c65494a319c916560a69411081a34f22c9ccc9173e52f467281471a790d86649959b06c107262a7855529ba4fdc0e4436199261ecc1b043dd9a525b421cec1e124550d86649854f0aa6173c1b085db268d0d861b08c9307ba0e7405580a91a0635d469b8069010e04cc6a8439d99264adca5d805f00a2153ca4a8d1f07ba0d8401894a5073a32ec0938ca2873b32dca7a8647073a52d4320854f0aa22e7caab849b298e4eac5e28bc11a9613a46018c0b122216542c9924e978b536c65b4bc18c8218ec5e086b117894ae62a785510b32165c49952b7a3c255a46494d1f9a3e324a6a7c6612b29353605480a318d91c2e239870a9a8734846b64d23979e1bdc5e94d0381564ada56acd8129fa35c2328cd2315aa350a217c54f0aaa485c0cf4361885e324c1b087b30ca13346312869b059d0d866498d4f0a9e154c66892471a064ae41b04cd1ab36153c2a98cd12a5e3532668c53f19a21414a0852bb8c46529a668c5cf0bb633426a5d2eb1aea36146a58d7ca573176c2e780bf290d4a76193940aa0e71bb45614d6b8a5a27b26aac10502fd353e3d98c929a9b32749758c99192e352e3118d418d320b3a69fc6410baa0cb43714d359af20fc46b84ce98a7633a2692c29727e533461f38cd09a4335f42398cd69a2f112c2334651ab36194266fccdf18ce04ac6854c098c8e190424d8d6d181235f2681d56902fd10be217926299b70cac1254cd18a9e154c1b243dd8a9e154c1d383dc9967336c659846f08e23342659cd6b08ea3352650c10527712e7e01e80cd0fb510be649842f0f670e9ca5d47958a6e02fc98e442f9a06324c2a78d17292a10bca5d8051269e1f6c0668ca0885f176c2ea8091083a1904323854f0aa60384a5d83652a5e566c1c59247078e126c28c95df196632d497580a107e210bc3ca87b3196e038407d8473181212bc2748b9e9a2f324cacd8d169a3f153c2a9952e9a2f324c328d4bb0756343c6848d070c8218eca5c86509a07324c0638d029813361466b869908e63022681d4bb00c6036a328c6b10d32188c3284ced8c82191c01e8041093533ae01d9378999f0eb42614cb1816e05fa649ccb11926340c2ed955e992732c48cd8ccf196205040a48ced100e324a674c10b26e11cce19186e2834f03e414481a7056e1ccc3af4cc1802e1dfa645c5db0c8e1342403c03b100d2f462a8855317a112c625796dd0961312e29d84d08eef485c2ea85dd0aa215540dc8777062a4d0a3bbc6410c9205fc08287768fb715542a9802b0fb50956056862904a931162a7855125f9069e0e08289034d2c9e36c80c4963302740548c8a94bf30fc5938c448b67164c2c882ce8abb2c640a08143190103162ae80c50b66312c52f8cc09897031418285b320e6312a666c03b007e093a660cd4b197e0a1c8cd8cdc989717542ee854f0aa2312c9d3824695ab0a2c665455da0e6153c567855d2756267c2f88ad5198209442e7863b0d9a0b9417e8ce914362a3c9d081e5257515768398ae1198216cc657855c95ab41cc2a88ad50a9e2b3c2d986410c76163c2c986b315bd33062d980c5060a41cc32085d50bba154431d8a5f048e46ec62586b31a3e15746748ae0818b41cc2a780c5159e16cc320863b19823334359858f19d6345c9d582fd133e286caa08a8e9a2f03148398ae120e6153c0628acf0cb217b46608ccd19d60b94320863b0b661acc35a858f0bb6173c2a98adb1a2e2ac4a978b3307c22a7a68bd07319ee344e37d8ac499ef176c323853709a133ae320863b0b661acc35a83b120e6153c56785dd0b9e15443668ae119ee16c2666d073018a173c31d8ceb199933de0ed8223133e4b5450d4ceba0e6031456f855d19d62b82674d0730a9e33a45674ceba0e6153c0628acf27560bf44cf8a1b0c6e2a3a674d3ab133e064c50d4cc1818a16cc8398ce9064a33046758ade99d316cc65790730c76173c666c6cd15c215768398adf0dee2b6a062c54f0aa203142ae8ce9064a297c6664ceb9a861a6c6894ce98aba33062d98caf8c82153c2a8863b26721aca647c5510aaa07440dc4bad9a6a)))) (q (q (ReplayFast.packedGroup 6 0x1fc625804681331b2c03d4047800601fc0cc804301324c749d581a900fe010c00186410a9e155431d835917a201ec6be8d6d1a42011c9fb89110d6e3614a6c850929bd011e02180470b9e17742178222808f01fc0d480430006085c10d835917a218ec32085db0c92557c3bb9247242e0a941ee83270d6a011a0d4c043035217742e78335066253820d4c00300fe0666ac38099237a1754ab8407f800602641b0834f0bb6191c2e783e1283a135a023c3e5095e167c3284043a4c6000c0bc8361069e153c2a88555008e341c03f87db008600fc0208c85013e33f49fb89111a3a4ffc499407f82f2031c652404782f202846428807194901162028594808700ac2aa855319d5000e0d481ab000602940bc8cfd013227240528ca8800706a404d81790332000c1418c8f066a330c6428cfb051608e46804003833206a404d8179000608d419a8c84800706641ab891100fe0d645e881790086011c022836103ae0cd46848cfb27fe34141a0847306ea10843be8003091d075e0cc8179066a330a0ccc35700fe06ac0bc8199240e323c32089110c761adc1ac8bd1281a53042a7855115962b4c55c86e915a906669038c8f0c82244431d86b706b22f445d687350332075ca6089ed06e60a24143832d1a4d0dce9d5854f0aa2445c66e41998c8218ec35b854f0aa21dd466a8cdd19ce0dcc0cc47758c8218ec35b859f095d1cd69038c8f065a19422cfc361069e153c1448d2b1a663444239869f18010d66320864706b2126a284c3610a9e329cb6e8cbf29b6156460044af9a920a2469743e586c218ec32086b70a9e15442848ca707ca4ff42578d808a13153c2a88aa915561ba465f43e5adba536c55c435780fe06ac0d480a50136029c0bc8d0719a6325c69b82351a5a0cd46a392070512351c6b986410b9e18ec1998d3f0d6a1b34062869d15822b7203fc1a9014a029c0bc83571a0e34dc19a86410c760f941d181a9014e0d5c0528d370136325c11a8d2d19a6153c6a39207051231146bc807f0d661a6c2d98aca87cb06a4053835702f2341c0528d37066a0f941d88c4487cb06a405280a71a6e026c64b82352bb201fe0d480a7014a34dc04d8c97046a34b46698361069e176c2e783e50aa2351c903828900fe2a62257c559158d0d5e0d58099263a0d5a1b9c361069e15646888d15051233121abc3ad0352029404d817901320d841a7854f0aa2321467e803b164e244411a8cfb27fe0d5c941802f1a3a24c21abcd0f198619042a8863b19fe481c35982890d362b4a0d5c1a9014a026c053817906c20d3c2ed85cf0aa206ac1ab83730a7a2f4429b8cc3190a33f46828d0b1a1a244411a8475079e4ffc1f48b5e86e7029405381790c8217546838d370a7235dc37080c50db20cb46ab435786c20d3c2ed85cf06e60f941ab43738c82191c29e8537190a2c9c24f4357896612d41b086410baa153c2e7863b1a0e34dc29c95230dc21b2c6bc859f018906ae0d480a706c20d3c32085db0c8e153c2e785510aa618ec0d5849b0932142c28480c50b2a0e0c9d983e51af21b2c868859e835706a4052809b02f20d840d583730e6a1dd42578cc30a7632cc1ab8cd68eeb0d842a88d09193234e429d8911046a32cc6be93fd079e2d7a39ac361069e1cc62ed85cf07d112be28c80a5013605e4021804706c2153c2a88593190a33f46828911046a0d0423993ff06ea2d7c5fe877906aa1ec425745938bb6191c6254373835606a40538361069e176c2e783e519a635a46b984731ae60d846ba8357879e11745a641ab8352026c05385510aa62f441c48cd3192e10546bb815919e2201c65a41a982f2319c0d48c7303560dcc63a80a106ae317a1b9c53d06e50d5e63181a918e606ac1ab85928b3f359c52f459398f6318c0ac8c65100e31821abc17918ce026429d8c750142317ca80835718c90dce5e883598742530a0d5c1a918e615442a981ab18f60dcc5e8835907110dce0d48c73035631eca5b817918ce15442a992470706530c1acc41518ea028462f435782ae05546388c5f164e31d4056823918d906ae0d48c7302f2319c04c86410c8e13bc0d5931d093106ae32086490aa218ec923834a83533184631817918ce042c0d4846b08ea11cc63d8c770a7206ac62f80a1199e31d20d5c5db0c8e201c26b41a986c20d04631834f0bb6173c0d483e518ea028462f880718ca06ac0ac8c7a8357028462f80ad18da08d4635817918ce318c021836118f20d5c1e48c770a720cd463792070a520a2454a41a982f2319c0d58c5f013e31b40d4891118fa317c1b486410baa176c323854f0aa213bc1fb849f08462e645cd8591173906ae0bc8c6718c6201c6328159035333a463d4179814602740bc94e518be06a463181ab028231920d5d579029a31ea0d4c0a302f2164ca72891118fa027462f823518d62c9c6398573035600ec97a81a883570d842a78551005e24c42ac8c688353028c0bc8593013a317c6328145047231c20bcc593015605e4681803b035233c411c81451aad06a6a518cb482f3164c04e81a902f208cc64881ab173e051464141ab9922052c6404179813a06a40bc8c99178232541b08593122232742aa854f27ee321c2ac86410aa218ec644857303561ac461c41ab92221a6464e41998d3e30e20bcc09d03522f0464a83610b26244464e85550a9e) (ReplayFast.packedGroup 6 0x154029805700b205e4426883111d2201c47c866511de1bd44729393062a066495681a9094220ac2c785b111c24e848a583dd0cee1efc1b480e10f2e11fa403c807001920c6006834111f2201e37688ee8fb7163c2c8942712911dde42d82e5274a22741738373107d194e0178031126a15bc2fe883886af0d5c61f800c86af1ddc1ab87db033221044124357801a194c1ab477d8cf24672329c3410fb600ac0188653116617fc41846538ca61df48b088468efb194c016802f22f9194e3298807001a064c3be46538ca62104423465385fa201c1a0805700b2194c2db802d005e3c4c2cc88968ca70b9432985f1001a151c134884110c25654b5c858f284e22d2420c5ff005600c4418c3b907d1201e016802b005e23d432f88570326201c17282fd113653346cb812b1e1d201e42b82f3005a00bc78147db8eee00343ed88f50de223ba3edc4e7068206643dcc02d006229ec016802b106202046d547b186aa064c84a477d8de2214a3bbc9670eee00323bcc24b23ee09123bbc6f10dd6255a3bad3dd04da490c0db86910fe91ce66b791628e6b11141f54711836e4bf218ec31d07d11c162a592968dd30bec1b9465582ba05547ce46519cf2056472143759fde4f547c9400d801a46dc1ba459f89e651ca1bac00d06ea167c0cc88408b3f23f41a0893d10ba46c4a3a88c08b2b36ac1008f0e885f199c2b443b58c0608921bac97311fa2174331802d005600bc01882f706ea21040f5895f0bce096c11285fd0c0624f44608b3306aa189478e437592e623f4274885d05ee198c006805500a600b4015800b0062015c02c81fd278e202c404880d25561e1c3a4872112be1bec4968375127e522c2e985fb1182020490f813d1b3e237408c830324a628fa1bac19327420a042c7837504ce509c43d434ba53e421a18ec3b50889003618e800d114221741348595085e25b447e834b10ba0b9432a8341060224f442085f12d725654b22894c8b2b003402b837312da22341a0834b869625ca2c0cd9f1dde048c76b40ef81fa3cb2006c31d01de00321c2c68b281103be00480070241003618e800d110e5a7c472805500b2132c9ca8865060e03bc98a88e081df4e5402a800901d6219447a84a901c60c647e4400d801a03bcb4f89ec81df00349ca805500b215f499184c701de16741c2926d10ed0e169ca86f710dd03be02a800901de00b442f888b094e038c762400da72a015402c85190996003455083850b2a1674431858124ea21b22c0c4f1089612b42c04595889612b49ca888309e20c6492688950b03551c37c8580870b0e1498a888a870b4e542ce931510d100369ca887300aa014c004800d00ae016418c91b3249a1a2c8dc8945070a03bc48684a31542235c1b790a31fae0a2c882459386de48022c0c48f0b3a12be44883411139123e435834110ed0c76247831d063e07d430e805500a6015c02c924d0dce46e4257824e8a13093c92681b8895f014c0038513012d0c7630e831c891f23f44b6848f274a0b949ee811903ea51a4abb8973108213a48a88809101a1e7c39085e5027a04e448b8081118251940ba892c891f21ec4b688fd10ba0abc02b8055058600b40158d9d091e3cbc09a8f26891f00b417e897309d23cba217c87b11fa25b42ce88a08843197c98f43e58db236821eed427036e1abc14f437592be16444a64359a7420b9c39c435792ae1bc44b3434b8dee257a0bcc17900ce13bc19095132a2a0d5c1ac834b012e0f74a328375114a140446043dd87ba140427e891687bb237427f88c886eb0f7428083e511b20dd4441830b02360bac424437587ba14041f288d90be6196c273802d27ba4e9417286c9101a1c841ba43e587ba140427784e700620d048f488d102420d5418d8e9d02ce4402175c2690cc613942f982ea87bb00b401884ef0642139c1ee897306823d441aa893c87bb13bc190802d10ba5bec17b8803101a110c390837527ba22841cdc11b2d22567a1bac119024204e418d815102a638c21a5d17507365454a89817900ce0d5c076837509de0c8448b83bf005e00c4268863d0c96190c4af83dd069625341f2856d127a0d542c8911b08ea3f521f2c5b5062a55521eec31505510e6e0bc806706b20e6c2778321118213fc8ba88ac873700ac0188c0c86eb13fc1df861f09ce0dd41cd882d0e0a242437689128737139c01584ef01021354704831b02410dd627f84ef02be054c185888b2aee4e94207882d109e0b948ef891286b313bc190835906ea13fc27c917512010bae175874f05910dd6277832106b224b42799175122d0dce12d914686af05e403384ef064223f40bc806706ae13e4472435986b2140427c88cc86b3237427b892c86af05e403384ef06420d5c47e850111890d5e277832102f2019c47e84ff2d6e23821a0c6692cb506a625a939283330c040f5860129e105e62778321007601040bc81990352237a0ccc4ef064205e40cc41ab807e00ec2ef85d7049d05e60d5817903af13fc28088ca82f3010401e84ef02f106ae020803b09de06a61df91928333010401e84ef09fa24640bcc69323f502860ea83a50b0216c204cc62707361c4203fd1f72711010e18b8c328007010c66b800302f2330c023c5cf0c760262001c1790086330c0018361069e176c2e7859319a6028464083e12a39010e2ed86470086)) (q (ReplayFast.packedGroup 6 0x1a5630e869490b71984934485984d247f242bc66304fd214e33094cc807300a401c484f9ace0d82426c4e920dd21260f59190908f001c1d881df2525211610a954c90872a0c503917d188d21069d7963a907f0bc455b483d8cc64d7a41cc0072cda498a41bcf0d036520c6376892a905b050c72947978de227b20bcc1790c3e1e5a3dcc6fb12ed1e5e01d804102f20efc20e4179807e003c0bc87970f7225dc332968d0d9e17342e9882d064a573a416c03f007620862e685d304911ee60bc892f0df6258a3cbc17912de24bc37e896282f31e5c3dc86ef0de605e44b589391042564c47b8859117646c441e41798f2e1bbc37a895b0022003c332968d0d9e174417e81789057136c1aa911c9047053c0b08f969043005402883b90fb717fc9fa47b98f2e1bbc3cb93450dea256a3cbc8cf11ce1f6c3cb88a328ea1ee44954797807600f445887971256139449384291d4605247ef4797802a01441af88b1009a012c0278796900f36ec1e68fd08fb7228c026804b002a013c02887db28ea22c41af8797a68a246c1aa84e70f2d1f6e026804b008200ec01e892b09d205fc73b89231f351ee637689268f2f010401d911d1d3a0fc488c4777808200f4228928c8ee73f6c1f88fe08ea3053c0a58e548e6b010401d907d1cf20fc483b4493886a4cfc20d957f2861105e00381f90ee50a6e20b84110bc1041e24592c681d7041c068829b01d603c424994408e0f001c8f792488dd3001c8d64653800e5492316c05f00ba16d22b6cf4d1c62058c75e44af800e59b4b1943f9876618341fc43c180e20f02247c25b271209148fa92da83e32f7c33085f104d20b9caca82e704d22f7c0c98661050217c417381e503261d2c39d82050c4a2fa2041c60303e2020c112448da8ca5072234c42d08522bd2230ce0f2bde42c21ebc6650b1e1644358868307ad10be234862d08c10dce0fa8246844f18041108227030a067a1abc00700ce4a0c0ef86b286831864af581cf068506661518233054901668858e090796440202bcdb10292362202ac6fb00a71be41674031829e05847c6402fa8a6064c656402d805a14b42988ef6805b3d742998ef88017002c799402b85da064c3839452801b0f34858400b84f63d0a004c6652759001e02a800b000e00c400686ed00160bbc16281fd00161b0c181802d00ae064c429400780161e5c015802f033207ac59b85e30c06001c029890900b222dc42984e908962f8a003c02f00aa0b1401581eb166e1744004800708a20d0409084d8868300bc02a82c5005607ac59b85d1001a1b5400480070a06143c0bcc1210ac5015602a81790333014c41c417986e60bec029889680b30d5c329866712690156018800b0f2e014c429819300ae0be42729151101a1c84016805502de4f9a016c02d00561d4202bc357126a22dc333880680ab002c172879709ca454440687210d8607f41818311005a00ac0408da127d23652029c00b0dda0032018c02d005e1e5c8a2800b8f2e0d5c006805500a600b40158009005e00c402b805900160c44374819910b620fc1a0893b032622042af88bd22fa3c1421782d3061a21dc0bc8687057a0a8c78880ed0a06143c39a442f83320d0449d800b0dd220fc42d8193005a0c440178f050056365c8be805500124f74767887701d6048c7598ee7050e0cc4780434183320d5c3338807117a002c374883f0f2e00b401582078102139c6d54199a2fe002e3cb800b095e22740cc8823108a46c4420887e80171e5c1ab802d005600bc018805700b2002c10388770eee0d0441f81eb085e4f4c59b8957127616c430187db117a0d547aa434190b600b4015802f03fa0c0c8be8d9f1276020433388071179081e00581990682081c410434180161e5c103848f108646c44208860840f0d5c33283410012015c02c9393062a4ab42d8914b091a0f72005c00b1056081c2b687b912ad15b64ab87971082214c8d888b6840f002c41588388017081c415828306ae002400582770ada207c41f456d801a09ac18487970ada0aac416885b0cc60b9c7839452905b003430583090cf220b436d84ef24ad20b6418800c8adb20b42b64831902a45acb63482d86ae207e33286ce8adb003413583090f2e0d5c35f802d005e00c442d866305ce514ca6987690ece1cec412893b0cce15b42d089490cfa1124225864d0d0a244a103c82b050600240058277040e0c0c3dcc79706ae0d04a3a88b309ce1ee2103c2e506ae0034103881f105a51d441f482d801a0c24ac087690e762094420885a904b0794aa0862525c9207e1848847104a0794ac095410c4a1da439d92e4840f0b94006860b06121e5c1ab83551062199441687bf0e6e4b1441b881f03ca1894103482d8f2e197c2a5826b001a0c2433c83570d7e4564221870d0db6560497c844b09de04645f2882c906f0d5c3cb8355005a00c48b192c50b1e164441b8f450d060c8c97f4831907e216cac0969b22c520ae3cb8357005a00ac0048007005e00c40f5819904b610bc49d82250c0622f41aa812102363b6a403c02f006217ec2b7442f805e00c4217479791de20c4474800d0f2e219433c835700aa00ac004802f0c161bb447c819928ea20ac4548081109a064c4038de706220c9c44380eb1baa1c0c0a68db4900f0204015802f0326379c6f482fd0612221a3cbc357001a) (q (ReplayFast.packedGroup 6 0xbcc27f8f3516b60b5c34284ae87eb13c45a188b109ea13ec5ad868507ea2ba4464936f15290fd62788b43137613d427d8b5b0d0a1afc5b6860d0bd6199413482e703ca514c3b4876708861f443a492c916d2153cb19915f169e2dac42c8675077a58d415583f50aea4bfa27ad1b716e513c627884f5236e2d2a27ac6f5168913c64dd89f70cca13c436a96f50c2613d437a86db077a2d8433c894115364cec956915f0b1e55045bb44f189e22e868db8b8889e3514c22182e704d219942f584f10d0a4b248db8b9ba68a2dea54fc6b50ade12841a7842e89e317aca2987690fa2110c17382690cca13c434392ad259246dc2c78b6716f61fa42d08b8289e317aca2987670f52110c1738269001246dc54f8b670cfe13c45cd8b8289e313c41b7919516b12e6e33286190d064b245bd8a8f8b42484a4fbc9f7151e2e5e8bf91b715e52a3e27d861309ea1bd436d88b915de2d84335867911922a6a4fbd17f15c526ee00489f7137527e68bf89a093ef00244e086f513eb46dc4e249f393be205239cc2692a82514c2c787690ece1ae4955874905561ce24dfc9b7137e1fa44dc49e7823604e24efd16b2b3d1e2627b84f3174117be27c8b96858f198413485ef258a0d543df87890886172416349d393a614c4299910893a7418c296906093970e4492749bd803e008413b49ab9f0a05247354997a0ce3f340a09020930b46dc5bd49538102489241ad1b7136920ce5438267143920be50f8267151109fe5478267145d069e0c081a683cf163c43b419783ce26ac188819683cf2e6c4fc81e713ce1bd44f941e793e6079c40a916b032e0c14acf898483cf2e6c4fc860b032e0c1437889f52476277c25a81e70a025adc4e541e7973627e437889f50c1646a43768997272627da0cbcb9b13f2065c13f89ab03ce1a1c185882f0cca4c644de89852b3e110c4f986f513ce06a44ef89d30896139c1bf482f973627e413f89ab061627dc17889d309d20c0c86f43dd853e0f740ea85b083cf2e6c0f389f884ff2e6c4fc827f13ee1bb44f9427f84fe27d40cb88350d0e0af417e895284ff2e6c4fc827f05fa1bac4fb427fa74a065e5cd89f9032e079e4fa86f113e5065e4cb8b9b13f227cc30586f50dda279c4fb830d032e140427f89cb2d6e277a0cbd475137a19944e9921b13562e6c4fc89970cf21b6c417883309ce1b3c6ae82e5130a198c13386790d7e205c40a87490fda45ac13f8281089a113c90282ad03ce07a40cb4b9ba652141c4f389f3236e1bf44fa4b99862621aa5afcc210b1e45fc0048b2513e22cde13482e710ed2cce2c893a0964f3bc40978da092a7254c19b4af58dfa2b12569c6cf0da218fc9e84ac7aaee0c44aea4abd957a51a2560ca030dfa281a55cc27322551dd617983c703fa40ec9f08de6849f18640fa831b036e4f743ba95cf00e2093a551c06321ad251eb218946868f0eac1a3836294d307740ec822093ff478caa146ff806a55741c886fe896303ec1c88473096110c631480ad0861001e228850f000e51b24b9c54f0cce1932464c26d0cca2324a344099839a02624b6c1f50622092a4b3d6cd102920063419427057a0c548d585a70b4a2cbc400833692bf1a0c2d086670d65255e1798a2892a7199497f86b5108e0ce2489c2fd14510ef630796fe86ff1e6c3a2866310b2515423141bd85fa45820dac3af088d001e9d4928503aa06d41bf86910c2e590c48984952b8e03a408483bd000e108a002c037000a06f22bfc57f23752546a6c93e11b5125362fc968c8f8f1c843e349498d021ad24a2c06b02410e9e1d384408a8350542a0493f8cbe512249ec4ff01c646fc495493ba662119249ac36f09fa3a822bac58f0ae9123602d848c926312d4342946e925b183c495c4ff2351233616082bf119a23e42a449298a06150a491c11b10a5082696082089237144c93e4917a24e0f2c70a4007800e254a394c0070e51244e00391a08cdb001c336490d800e489a484c0072b6909c600382709203001cb2748fd800e570247cc00723690e4e003839291eb001c75448ef800e4a0a474c0072a1923960038f0883f7001c0fd48e1800e469a46ec00729492366003947a91af001c9fc4453800e114a468c0072665233600393529193001c8ab4263800e098a462c00725b1230600392a69003001c40048bd800e49e245bc007229d07b600381ec916b001c8aa43bd800e0ef2459c007245122b600392209153001c8a648a5800e473a450c0072385008e003802280cf001c033470b81f61c2a006c8a1001a42d41e590b2801b0f3c00648a19bf237dc1e48df4913b0f2c6df489b8c8a1ad232cc6592565225e308922309f522562a5866104ce1faa448c6470c8618f45f9488d800e0eb493b488b85ee2e921ffc30707fd221e34296888057079401548838afa348a0d3c1c1034d220661f8a6883ff17040ff487f8afa5b8243dc66129a921de2f88d4e907b137c41e441780ee105a1fcc42907f1010e345804286b307941ac427d85ce09f2439c425257521be2aa89508f9f184c3e748598cc62162429c2e710a521b605a953886e30e341b8477586361dd20dec1bd2a890e16288838490d71a2c61948698a2627fa432c3192345212618c884890c714445514861821a043c35c485f862a09740d7824488bf197c22f485d8d7a24a216cd26705b1) (ReplayFast.packedGroup 6 0x207c17e82d7060a2b94185966b16b1118600b827684e346dc5ea41a9a8ea28c409ed47504e206a409e91b7147904f609e947504e22e940d4c271027a51d40d48685103e002433284db09e245e4286865f06aa118428a8535122629fc04085af07a645c428795bf0a3e384a2d7c7850f021edc2218bf32c7114d600481a928ea04f413886850cca13c48bc850d08c214541aa865f09b610b404083d30f0a1edcb1c893f0b1e4ea437a8a7888c3136c28c843f0a6a10b4040835507a611843c28625144d14d628c843f148e109c41544f1827a09c428c947503521a1440f82fd001219942a785f90b5e506c228963309e221bc2b5801b108202348b8843f0b8e291c21385348b8f10b429ac0811b4d143609e84db04e206a440f82fd05ca29bc512850d0a2a1bd4539450d83ca1b0453785f7148a487c30683b30f02110c3ec85c70dea0c14b358a7288d300240d1945b057e4bfa138c81f05ca04f426f827104d206a40f282c684e31a14332874b027a137c13894750352207c17e8469027a1464a3a881f05fa0b5c182966b13ed11a628c91b1165210b437a8b2d0a2a144421f8af709ee3d82138c13d0a3251d4342881f05fa0024332854f0bf216bca0d84512c6613c49c9886f094214342b5948b0036585c1a7827122e210bc277848b151e10fc3cf8ec31dba1eec0a08534827b51d40d48685103e0bf40048665027a21445748a23163e2c6c040854f0bf216bca0d84512c6613c4437856b0036585c046917108d24f3a428c685103e199441a413d8d0a207c332813d106b12d435a833112511f1e0f283f584d22cd21e8c443166904f640f813d28ea28d427381a90f8e17ac0f286c10d0a0b9433283f514c6152c32f835506c258cc13283d1000e45c453281192d3a51221e8ca3514865a0c30683d087eb114440f813d10a21f1ca3a81a90d0a0bf400486650bf216bc1fa897314ca13c4304966910de29b42b5867500360f0cb0b88a909de1c0a09ed4750352199409e84e7262a45d4365934516d2174442981190ac504f613481a903ca51d440f82e502362cd43b58721027a020416b8305061659ac5b947c7a8ea06a4342881f05fa00243328a6716da02048d884e71836153c2fc85af2c6613c4b349225185d1f1601f81d500cd1d2e9f894b10d690b1e0ba811b29ae2cd20d4c66526321f143a58bc1035200249a281970d0a207c172866522f226ec273835506c2506c3e389eb132a46dc4f883091e8a0c9478e86250c520b1a3e3c81f0e961a149a2866522f22f044dd84e70012065c1aa836128361f140d482e50f8e266441a8305061259ac5014835903e19941aa836128360b947a28323064e4bfc779858f0a660b1a3e3c35509ce10b437a8f4f087e001c28a850f22e227f47a98119127e14843e381388f8b1d2c40f82fd001220d440f82fd001226a437a89ae8e9706a40049345032e2f04342881f05fa0b943329319255e12d48bc858f0d6a0aac19194b110d61d2c4c789a104ce4b143e288568e97152c33186c104d221643a5874525564b144e28991095e19e47a48f4508b7116c38641a98cca00249a2819703524ab42c78c330f424aac9628c38986719940049345032e06a49c984a1186630e698c89ba9867139c1aa842e983348dcb7e44f1937a15ac1af84f097831a1440f82fd001219944bd8bc113064c640d484b512fa25e435a8323296221ac4c68309268a065c8bc83551e892f060048bc100121bd44c34c0d93aa1bd4605d1b713b5300e8db8b0c98031bd45114bfda7ae561ca494bf3ad8e163c9568a1697cb1a0c97f4be38dea293a5efc44b2c6e345a5e8d1b1160d2f1637a89d0978346dc4c64bada83652c48f0868315f12e9637a8a38974345fc0f84187830e0682017c26905ce00ba5cbc6f5160d2dae0f290be96b7274437a89d4969f038c75d4b43887210dc03344238ba2173401d804108452c9e32f866314e52b8e5938f348e730b9c39c4ac58a6614c489c4abd94520c2450b4a9f96362c024a0c30b1281264e4c98309134912be2578990952b2dec1848a9684fb0b140f8830904f909fe59d8a2f165a26d413f83d710f5255e4ab89ae951f11a49da8b1e88d311a4574842b15c52a1e0b28f7893f3189485b49f795de1bd457941f194aa276c0f88b0c93eb1bd4580427d95122aa44c9827d141d26168bf8b3a92832b141838b2491931a14b3886b09163174c2e68ccc89eb17ac0c9918f16661a0c4d644af861227d216bc2d7102a277c16b88192556199427a826504ce12bcb5e8a87255a163c9d08825a68a2baa257c009134212bc4c844f5801227e48bf82d709ea2ba437a8b9689eb2bbc17e84f50c8a44aa27ad1af16ee456433282f30ae90fd634186650bf2168460c42d793760fd416b917f104a1a0c27a925f15e513d6004861709ea1a0c332826905ce514c22185751309209616b8b9705ae0fd4412891b1705209616b8ba113760b5c8db8b9b0be31644aa044f1830e15ba16bc9bb05ae0b9ca2987690e7613c45b68825268a2da22bac5f1259113d63418a8e89e31bd4a2987670e921e7c5a982e704d2199426f88592dfa20f4155818f03262d845bb86850bf22a7a16bc66505ae13c417e86ce89e31bd457744af8cca0bf455e42d7937619945b68ae90c160bf436685d328d22a5433c86db09de22c4332890d21a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f41e9402f8cfe002440f82e5027a062c17e93130aea112c33183092cba2054017892d089627ec0f2877d0a964d1461b402f8cfe198c22583090b7a1b04332868312be4bfc2c7802f032e152c38693190f7e4b144e0402f8612112c3329581005e110c1bf84e726322dda2bac66513aa2fa4ac0876d088620742d78be10d06257c2ba8bd88b5f24b45e1458793c2560460845858dea27721ebc44b0cfe4d9a1e9c767156d0b5e60291b126322d9a138ce290b9507fe1aa87bf0e6e1e0496283d303fe189cae2418b8fb2207c19186650d961734ad382bf00124d140d185ff29620af417e8271031609f42578a9504ee16bc51e427d943a2bac4d0827783263c3a0c5c2710fb24d1433286cb0bfe062c11e86430892207c19185cd2b4e0afc00481a30bc652c419782bd027a0bf4172827d0b0a0b5c1eb8277132516160f889b5145e1ec4596427d84e24d1433286cb0bfe062c11e86430892207c19185cd2b4e0024a5882bd027a0bf413e81f114f62c9c2e386c114e63014567837f0cfe32e4386427d84e21f649a286650d9617fc0c5823d0c86112440f83230b9a569c2f194b1065e0af4004827d05af29ec0cb82d7040d09f618486c1027a207c17e82e5001219941eb8993154a283c2a586770cc209a438692c884e31f640c586430892207c19186650d961734ad385e3268a0af4155813d05fa0b94004827109ce2e841eb899304ee0c2413e8a0e84e3207ca5886650d9617fc004827102321f640c583230b9a569c15f934503460af417e845b0b0a28745798aeb1342064c36c84cd1e2116162578a950616214cb5042718fb2207c19186650d961734ad385ff268a0af417e827107ae139c5bd830b15d50f5e40f82fd00122e849438b0284e31f640c586430892207c19186650d961734ad38009268a178c15e813d05fa0b9413884e71742264c18582778d7e152c4178a1f15fe4b2433086770e1909c640f832f066252c4af282bd268a199436585ff06461734ad387d904e2002415582fd07ae2874419827713410f5e15e93450cca1b2c2ff881f06461734ad387d908b60cbc19894b12bca09c400482ab095e0c2c2e396a104ef189443d4271903e0bf413884e715362e241848aee84e3207c17e800917422ab41848b068317207c19186650d96173415f85d30b9e0cbc15e82c1027a09c435386af0c9a09dc40f86650d960bf415e85cf04e21a9c32689bd057e1abc19185cd0ba60cbc160813d097a0f5c0c54461803211821ebc5cd0b0e161445283810126526a13fc0811bde37b41e48dea84ef130c1d185850317091c0c581b884e3207c17e82bd06460cbc13886a50cca1b2c2e7864d0ba617442e68247031609dca1084d684e3207c19186650d961734ad385ff268a0af415582fd05ca002435886830f7609c43ec827f106a12bc41585c7147a2e0c5c483d716f520d650e89ad15de20cc57583d7134120ae15e82ab061212bc54c8a9b141a2a5c2c8826910f5116e40f82fd00122e845728309152109fe3ec86650d621a0c40f83230d961734ad3934529620cc415e82ab05fa0b94004827f1742116c50f8309141d116e4c9827d135a20bc5818b0707af164442d427d84fa0c241348aad1552189442d427f8cca1ac4335934509ce09fc36083d70cc609a442c8f511eca32e422d874487af3d441aa8a730612285213fc4e70cca1b2c2ff934504fe20ac55e8a2312f628942a4808107ae561c710482b89ce2a7c2a48f512b0e0d5410381968fb3199440f83230d9617fca588331065e0024af382d7a7ae526a138c81f06620c8c3ec827109be4194298910e84e3146440f83230cca1b2c2e695a700124d142ff82bd05560bf41728ba105ae2f8c13889a5105e2c0c58383d710b50b5e16b8a308fb3207c19186650d961734ad385ff268a00243ec882b17421bd45a9482b89be0af415f86650d621a0c36585cd103e0cbc191934b0a3217fc2e8833110551f6615e82bf0cca1ac434186cb0b9a207c19783230bfe00249a593d70a32174419887d909b620ae703843f081a13423ecc81f0646199436585cd2b4e4d1419882bd05fa00245d0899309c2020470e85311bc51eee40f93450cca1b2c2ff83650ba617341978323057e0af401094a88eab03844088141029239a23a5c5331ec118360938f6a8b8f09a41358a1a8b5f0c24506459b941a09ac50e453582463bc2286c1571f3913c66d68ee302563daa166c26b0cf21d5497c42718dea27545278aad17b206a6184802a827b04f440f82fd09e206a4138966b161909c609e881f05fa06a4583885113e906a628681e5035204f440f82e5023609c429a915306161c6422182cd04d246dc52a4271827a166c42882708b3714340d4813d06162144526802b11e1143609e8685103e00243328c0d106a2742278c13d00121434605881f05fa04f40d4850d18060c14278853589c2046c0ba813a89e3207c17e813d0d0a199419186b5096a143460184f1149914363428665103e0c8c35a84b5027a0bf40048b5b0a1a2e5c580450d8d0a199440f83230d6a12d409e850d149e1bd4526450d903e0c140d482e528a61dac390859b09e3079440f82e503520c14a2987690e7645a40c7802b0d0a199419186b5096a42641e3813d05fa2f2c2a785f90ade58cc1af8315137906a6342881f0cca20d40d49475027a) (ReplayFast.packedGroup 6 0x1b2c9a283650b9e065c22d8a7a83ab00242c3827f0cee06a422582d7027609a436086630316207c172854b0aae1c1438687eb102e1d143cd87cd2dfa063c1bf81d50b1e156449d41d5903e0bf40e186650d96174c2e680092632209c0c5813d08421ad497f9099097e07542d388c102fa117c4db838109f64ddc0db84ae88bf14145a1854483ab209c4df85b123321414b1e81d50c9611641e0818d004510863218683233226fa1bfc54b09ce0d545ef427f8cca4c6409d82690d8206a4331802f031604f4004827f13ca271422585e909ce4d140cb854b06aa2f7c233866b0f424bfc95592f284ff199498c813b035200bc0c5881f05ca00241bf827f268a0314332931908b62dec2738081040e5894ac383dd8c523d7a13fc44b04d2198c8d8887704fe163c5f28b8286ff199498c81a9027604f44a68c0523622d9a16bc13b035204f4004866506fe0f744f2894d05ad0f761bf813b035200bc0c583dd0842128c22f8c2889471a0c4af8b5f25fd117e225866304fe5aaa210c3dd03ca06a409d8269103e0b9426f82c687bb06a4225837f027609a436086630316002433289f109be128c9af879b263226ec1ee866b0cf64bfc4fe858f12be0f4c0cb43dd8e1a1d942a6819712be27f21bfc13b04d21b040d48663005e062c00486650c160f7422586770dea10842af870d0fda205c22f837f09ce30e22afc54b0a9a065c4af89e888bf1a1c4958994884300bc30581e707bb4d14017813d0012161409d8269035200bc0c5813d103e0b9433283dd032621dcb7e858f0b221d1495692ff08861a0cb638ab487bb00bc09e86f517e109fe2a582690d8219ecaf88b3283ff097c19e413b8cca4c640178009103e0b9417e813d035209fc21086bf02760f745068a1d12fa166c22586772b021d9c9a293c3146d04ee2b7802f0012207c17282fd027a06a413f84210c16139c0ff8a111302288413583090cf20204b5a811b0e06290409d91992c7a053422c8891128a36fa0ffd345103e002417e845f12f6020413f8a0b0352139c01782e5027a10843058a250abe07fc8ac892a88bf002440f82e505fa04f40c5802f035209fc21086770896139c35f857512f209ac9a281970a96197c22f870f09424aacb6586b88aeb06a40178009103e0b9417e813d04fe0f44210456f805e002440f82e505fa04f40d4827f0842182c60086f51306079c52b4421945e286c2e38665131a298433f844b0d824c64b508a3d01024d145398b270a96157c38681fe84ff06a409e866527264ab4250858f04fe4c649a2856e87bb4c64519427f8cca1b2c2ff802f0c1604f440f82fd001216f43328009027a062c0d493930d0e426413f93450d96173c2ff83dd06ce1744956858f094215d452c898108420d5404084491c2256fc26b4575903e06a49c984a10cca4ab42c7934500120bf4017860b08960f4c51281e7032d0f7695686870aea12fc18a83dd23de03b22deca1d12fa079c519457589ce28d22b7d6a10add09fe28c827e8adf29cc5308a3d0896108213fd39303161a1c84c813d098604240898665255a52840268009062a0f7419e829f0bf2073c11681b1046e15bc38392b10bc106a6017813d103e0bf400481a9143e295452583d112fd06a601780090aea155c5d081a904fd16beacf916d2475116e9f88bac84ff00245e2813d0012273c33b881f05fa269413482e504fe11248cc96b5138d09fe004813d139e19dc40f82fd134a09a435f87050ece0c2cacf41a98012207c2ba8557174200bc0c582fd0cca064c0d4888908b64e4c34392ad0dea0ec42348b01062a4c6425f8ae506ce234419e93e10a7a09fa22dc81f05fa04f457f860b05ca1994544882f08b624aa27ad3a11666163c5f289ac88b720648ac92ab09e906a63329319031600bc2ba8009103e155c5d085af0d061a1c0f2819305ca06a459985f10f92116c39e916883532aac0d48b508b5f4bfc2c78b368aeb207c17e8575268a2c0a2bac0090aea161e9a281968aeb00bc40f82fd001215d49a281f08aeb04f41e89345177d0f4630581e78cee13fc381402f903e0b940048665005e079c1e88aad149e2754956858f0aea4d145ec457584d221da1e8c02f027a19941e88a1714b64e4c956844b0942163c47683d3263228e21e9c4e708410f460f386c1005e062c09e80090cca09a433185750b0e0f444cc8a0313c2065c34386770896257c1bf95f713f50f462ba802f07a24d1456443d183ce079433285750b0e09a409e881f05ca1a1c1e9844b07a20dfa2c3c4e70d964d142ff8b768aeb079c13486c1005e04f440f82e5001219942c392ad0b1e21dc2ba8a028b0f155c98c93568aeb152c331887713c2112c33b870f25564b14a3a89c083cf199440f82fd160e244c00489af268a2ca48d8931915dd00be0c5813d103e0bf41728009262600bc4c28b0712262c544d786bf0cf2198c22581e7135a153438687452dfa064c9a28b2883cf1a0c4af92ff03ce2ca2017c81f05fa4c4c0c5813d05ca0024360802f149e29fc4c38a5b03ca560422587670aea29d44af939f14de152c3be4575889619f432f88ec805f207c17e9313031604f417280090aea00bc4f085870ece1d24b7e819307a74d145ff402f8012207c172813d03160bf49898575005e280c1e98c4f0d06257c97f81e718850f4e22586630d82)) (q (ReplayFast.packedGroup 6 0x204441687068eab1d5477b4a27842e57ba50fc629143d28962a8854f264a21ca3aac7551ebd2886314813a943f188c85d4a1da16a189489e482d828605043148e4e902318a4408413b827620b40a181411c8920b673681551f1920467cb8e7502aa3fca2bac5751df51d560938edc843308643aa882d1021286e0ab8e92942f169c0334873a94e21cc3128d368efb41fc3be4a15a06605047f24a118266049c76b4a0f9f36058473b49a5934a408c0a08fce941b41847cb81571fe521de7758d9b025e3c62330c66110ee395a505c3eb07520eea4fed59b139d0eee1f5801b077655ca4dcce8f07e243b24dbc9b713723814091901693f704b409a8dc2936f049409989b692df25bc7b649f7826604c470049f59dd63c840988d9a93e3574c18149bd937a3bfa4f4ced30246366a4e7c5cf0bb60f824bfc97f20bd271e83d90f1025e386206bc6490c8e035a43bc14d1d5901960328876937f017c02d84c690ef018426342198eaa3e0a105c2190415160643b907a8aeb3b840918daa822b045416144f58aea160427a8ecc937b57d47a149bb80ca50e24dcc131024e37224dbc12f1ba126a66f181291fed269e7cd906502ae3fda4d2c14502963e1a4c9d4b704fd26466d381311ebd261e00c819e930b4ba404449819dfe3d0c0998f6c92ff4114313905692fb174497d49798b9a5a5a478c8f11dde365409a8efa91e323c409781331b5523c679f81311b3d1ede2cc859716e908763db88f0841b083410e496f826236ba4b5c60b175d254e30e8248929b18749a5493f8c4e43f249ec5d12c8115be2b789ec92773b9c776827b1ddd24b679d8f2b04f63c2a005c00b211d245e58295fb187522b601480251b45027604e88ac9227052c0a48e9291e33ac407c8eec91db23b40a281411f5123b6803814b1ee90276054809c915b027405680a51bbd228e01380251b2d222673d8f9f02c241a243dceb11de2058471344af850e0a2c84f4375895e0dd240fc81f1ce9035e06b88ac90ef412c31390869047054472047859c9e208c7e344a381521e121bac375094639640b08f7090a3214477b409f813e1e1242dc1410296053481041a1838a072c81c409f815a027a0c3c1870342155432648519dd6189c77f4833806a20ca420ce870296391a41ac835200e05847ba483582b605547d448278a422b12387c8270e1d20ce0198e4281df0b5c07748319f02052c80e482f8a2a15e2415c6f510611e063c089ec904f209c0a181411c45209e75881551c4d12be25184af029e052c720409d813a028c0558df6813b375c053904881370274736809b1bad1f663ec8e74903f3e5c0b1907c8fb3208c83047c98292053474247bb9dee188c77f47b781fa03dc75c47b1807602bc0334785a806500474047818b2e5a2a3bed0490c46413a32acf250c463c7a2fec6550bfa388a3b2ce6d1f1a058c826409d814602746c644c987621322223c44712d61bc44bb474b8dee1bec4f64447987e1bdc4b7431d863a111a39eceb91dda052471647378c32590a387ce251d9a0524757409f813e39d2386c62921e51c2e020839f00cd1c1e73281491efd1c0e10081968d4f027c0528d8a8ccb00d4385466182a205247f3465f82a2052476440ff81ee03fc76246558292053c75e46538296395a328c149029e3f3a2fec14b1c61124624880f28be327b402a8adc8af315e42cd87968bc718a47b145cb8bfa199c8c345c79bc204a47fa45bd838e072c845459b8a321bd42bc45918dea27b22c3c677127916164518bce8aeb160409794fe8adf0b3c216842b168d157e7388fed02aa3e4227ac1291b2912be7bd8fef02923982251c4a302b605140ab8e4289470dd40a181411c95062e234818b0282051c72a446988d2062c32844699cb23dc40b18ff888cf14843a54425884a119c48b911888cf0f341e48e0c88bf485c19f445b8c3a1b8a210c2ff22c1107608880bf0ca50f4e0f583818a9e17f42f0437fa31a235a107c20f030b06140cd42d781fe0404776427f8bb6175420e427d80e201dc1254265a88251f2104c1130985075630c95ea835306cc15782ce8317050c32a4009a36e002209ec44b07a504ee72d8fe902923dd2017cec31dee052471b4009903e0bf400481a902760754a3a802f136a2bcc8d89345165900bea3a81a90412112c0ea813b0cc600bc0c5813d103e0bf400486650d7e19dc13f86cb268a173c13e84e715d60dfc2a587bf0e1a099441993930d0e0c5425f91ef2c9909f6004881f05fa062c01781a902760754104844b28ea09fc1c087850cca1b2c2e7934508b619dc35f866319720b5c13e837f28b61efc95688330e190b5e9a281c306ca199436585cf08b63d4416b921f06aa081c57b95bf2c790e0633286cb0b9e4d1422d86630f6e1e7c1bf84e705ae118c10384a127c2561c2a4437f934213d4575427f805e04ec37a947503aa207c17e8009268a2a7a104d4750012207c17e81d5027a269c09d81a915ce46c49a28b1083ab04ec0d4802f027a207c172866504d24c640ea85eb03ca0dfc273934504fe2d740c988532dfa04ac104427f805e09fc30581e703a90dfe017827f03aa182c0f3827f03aa254c332813d02764c640ea86cb268a173c2e8845b16ba214c13b81192b1a11a20eac665263206a409e881f05fa00240ea89b909ce0b5e33293190386) (q (ReplayFast.packedGroup 6 0x18c60048c5b064618c462b86b2858f09a40048c5b185e1abc19e86310b820b1a318c305265a18be93788028bef184c2fb81e528a618c43b6862f25dd122659c830915b1120e1858b3888cf249c1b3c9630dde256a149d17508ce12248d98a1d08ce4fc452a829306660c0400483672d0e120caf7436786ce26442b786f1105d1eee91986ca8f2f53acaf6423180ea08c2233ca1d14aa0a4c1998325001251dc9f8825d268a4e8c3cb84670f7520be4178b0d08562d2a11dc23b0466163250ed175143926ae25c89aa943b0a4c1998a1d262a0a4c5138a5527e228d45328429132128761498a1d262a15e425c803b135615e250ec293064a59ac50e84b90af12876149832506662954575848b0912287437183750bae1734b4383e695d70a4c1928aea943b28741494aeba8ee2872532ca650df61bd45dd4a6597521bb45d3422f845e08ec2f04887ac16221c7f281491d55295614983ad293a50dc52a850f2809295614983ad293a145450ec5790f7226ae25d88d090e70574739483595ea2b7a417c42d1619208e41a8b1090233e540aa8ff088d311a473181491ef911a60a181411c99062e0c58469135605344114461a8420484169963285270a4c1b0956f069e118443989cf277a2044931941d291201ec5328cb488c30a4cab783ad08c220bc437c361069e50d4398843e85270a4c43783b12b1e4e1c03093450b6a15e434791b2934b02dc98e486f90de4fc432a4889910627b2437c29322ea475a242c45123050d9e1b383ea863b0d8c18e42939112122c242803d05261aa425d94452d5e21bc484488995d60a4c357833d0d52002423084bb0d0a12e403d817f016e02c44d284512cd629544448a1d146b2bfc37a86fb171d287602c8a1d1fbe286e0b08ea2934b28d43148a1a852711844168aeb00121a1403d833d0efa114415e86ad052619344d282d32842433a575c32708c21a1422893f115d61aa44d48b2716b729944c84aeb88c21952539c64114e51a9e0b786a6831704640c5478989f21e2252cc0d314b1264e4c98aea96a3042c6584b1b9762135247ed2eb181102b618d88fc813302b404c47f98cba1fe2586cba908522dca52aca5507762c6a230c4b908c245d421f9435161911868ba846084033c441008dac962339fc72281571cb5226637a86ed17a51e56168833c88c312e421f943508a22c441dc91830f2a11823f9cb5b0dea41ca3cad5d305a222643ca44618d0a11448c183b90012070c5a891db284204843f982bd08c11fce22891830d0a508409081c300120ee435987f306052d6e6898ae08fe7180c04187f307d12d46333830329d656c2018d047006239140a58e6c910f05340a88e5285271ab425d888705265aba5a3c127024631e259bc14702a239a2593c64d2842296258dd4210f320482444d0712c321e640e146539112194432944838906460a3cbc79713452c468ba8b85087d2c36acd8730960b02fc2224b038c7259ba43fc9ed10fe268a57fcb710dda2dca57bc5ab28b12bae2ed85d5083d0e8e1d18382953f36cc1008f8893f30a1c1428fa2905758f403a84d48d470ec435184c68f7320ac3dc892e876f42f44fc913e86cf4d141d483b706cd27de7a081331ed50f361e6913b1c3e0f2c89041a1834240dc0e390428f6f1edc54f44198aa615442ed85d50831271e4fb943f138d2ba6a8e8ad72a110f361e68e130792386a1e6c3cd079e447a572c5cd0ba6091a562c1cf226a0a824e3c9c7158a049c0988dd2958b3fe40958de4957b2af45628ff9026640ca562c125025a421255ed05d2032049c87d4a11957a284477d81251dc12846508812d1d992af67778a111e7d183677e860d1dc527de6c18d0c938f387c8198123210904d64e389f702692ad64a288f09557553447848dd91ba343a554cda502623d622bac5750d4e3b340958d949323264477b4aa593ea25bc313899110a1062600c81890fdd0b7e8c4827905bd28565528a15028e05347c14aa59fee3e6c0ac908480af04c402b4a9f96fe2de23e4c3ad0f912a465489126953302fc29e9128952f55d40904a1b943640b2510d19f164525be4b78efe909b288499446618946189433090888f9302d422047658bce2132251c7c90ec9026e251809a8f931f24b028fac952b4b44b048151029a388a548c3f71d4526f676e8ef70246369a43bc9bd0c4a21da544ce8b02923eea53dc1850bc129e69ca81b894eb188c31490ac94e718eca5086b28f2b1e5419e4a6194c20ce2537c2fb219d299631489f494c709cc0114a61ad0e0cf252cc06b05a604824a6d24d272a253252bc31906e90ede1f585ff268a0f9c1db836293d327a47754a55a3060facb2c8457075211e22aec55d29951ece67e87b31a751a9e2ba81270262364a251c0a90d4d035e01d943f00d2035a04fc4a3013d00160c080049497286c7bf8e6502c2406a50dca4b1436393a525c15b02aa3f1a523cb230dfa2cf2522c1551db9290e73e900502aa3e9a2f8c74b0be22b0a520cfbb1d1605548094a359d063eac0aa9008826b377c09a905693535794314875486af26dc4d4905a817302e41ab4a33826237322f8c6fd0be114269ca861d0a1128c62088230944346dc28384c08cab19542f1c6250bc5269647686251349287e1978cae943b18a4006482d943e2872408cd3b0c5235d2383c13b1442) (ReplayFast.packedGroup 6 0x57a4510ca2105e20bdc5114a3584b60c5419d49d19bb604ac7f643d187a2079c4f391830c7a190ca0d8a1087a30f444ac494192822a2c59243d183ce28d4aab805b277247041e88d63124e29544e88a6d09d25542536cbf9169e2b0a4e8c9ef05f213a44e849ef93de0bcc5354a558d0e55aa1e8ca3503ce358c2df84e913de2fe459183d1185928d60f389e7287a145a4f3d55316e2139c5e94341a92a0d048ec492594d629b43768a6685df0bbc49282f525450bbe5358a2305de260a492c9ef05ce2c8a45acf3d08ba3cda2dfcbd511322f3a10ac2152601143605d850d2b0d089e8d782268a1b09e4153422f8a1a3fe201cc45d007107b6aa6833a83cf08bc0f38521087e16fa0f3c52103da08bc45a843f09ae135431e864314221f4c031805b15461114205867506ae358c27184df05b2182c58589d903ce2f1a33ad571237907b61178a110a4210fc26b84d50c7a190c3e9806300b62a8c2228603081607b2117c22f0cea24942904675ab2614841178675124b57843564675887e08bc33a851b146a474450e86ad81b223c233ac9250d5a19d2492d2810dea1bec492497b8bfe59624abd59912ad08be11785208b831704167422f845e564caf08959a1a623c2117c22f0a410986a1f80712db623c2117c22f067108ce4d589e6845f10fc119833f045e17ec551897a8467098421f833f0182146c8e28a350a2e097411782330c0a10cc9bb8958887f0ee41df843e84c3098419c4a358816145a130c2610a412146099885085b3138c26f8be684c328d4301851b067e145c20582d90182098421980cd018e045ca8a4a359546249c19f8a1f91c21ae250ec0bb283920be02f92bc890720bc24149f1933e0c1c4da49e7a69206ca4d5c30d0365269e0db829e934b0614124497b91c2256635c892687d317fc1b183e892ab0af435c49278af24d8a492cd5b150924868408fe302923a9a437c2bb0572019a3a6c2f912f508a6a76806b04511d1686995bf11e11abe7cd907508e64202295d3bb036914964178c2e8a431494703451b8a361d1428e852121011496294852b0a4a41e228dc51b0d5d1d168a0853121091abe292852b21051ab6292852b20b119d687a853120b5196676381611c7518be73c81611f391706b728be88ad3151c2ce8be88ab34b44aab860c891330bc58f8547157d120e5c48427176911861b083cf079231d21f0c0b508890e5e7f2964720650e360ad81611f050b1e7bb8e5d02923faa0c3c187134d06460c8814b02923a5a0c8cfcb029e394a0c3c1870296050480f41879f0605147e540a98152412c0528de2815302a40518df882ef0d841cb838d1ae1020e0c880830c8e153c31d868505260bec0c393f102ee4f046534177810606442ea9231018a4fc450f86ef02ed064604185d52cc2020c25c94bb0bb6173c062917510de0f840418a1f03220b1a1b3c03b0082106a041c29306ce249c4d58082885f3aac0a1903286cf00248db8083097612e4149836711a10d4e9ce8be8810746dc041435184d219d4b5a428180322c3a041c2930942020c140835306a24fc49ce82fb26b6002434282e50cb613a436488090f3e1bbc53389eb16da46c4103846318360234224897300de27c21a8c35301060a040c8c29309424fc49ce8009060607f417284e9032213a49cd86ef124224945338b6d04d25bec2f987f91e423bec40480fd039602a43cf825706a210ba1a9c083058f0a4c0048be7185a137c5c384b927e20b1c77d92451ebe45d4b3e42c782ea30b2140c0090526358c5c48c2f22ea4fc421f8bb5084e3d7a041c00905260b9425082c701060bec9f88177050201ec3778a67179e27ac32e935910121e7c3a4842f08c60d3c31a83532df90a0614086ef157e299c5e789eb09d24d6413388090f3e1d2421796fd069e0d4e0c786ad27810a0615e940e8403099c42b417785f600243428293185a2f9c50084df02ee0c9c1989217134a13e47a5830d15b255ac562848b04023c8a0bbc00917ce30b426f81751df5020e163829305ca020c0bb800900f606460b7939b270a046c3184177858e020c149939d05260b1c041938505260b1c04184e927360b941348177067a0aac15e86ef157e215c18487f90e8a1704acb417786460c1414982c701064e6c34282e50dde05dc3598667183618bc32c417789420b941498009058e020c9cd83050dde09a418186a92b3e1d9c3b6879f0e92203c21796fd0cb20d3c0c785691835020e004829305ca30b453e8be709be020c0b78009167205dc3b5872113cd05de0048b390906567a041c00917ce29f459c826912b60c0c0fe93f10d0a12e417284a1010605dc19e82ab057a1ba442b8489010a1d147788da10886048c164417789be198c134800912aa256417283230e321acc3b386670f3e1d24620842f05020d4c0c885591dfe05dc792408380122f9c33182690d0a0b9435486af067a1c643b387490502063c041846102ea046c7664719860a567a163c00905260b942508d6318b62fa432d82c705f629fc501935910121e7c3a4842f08c60d3c31a8281031e346c356c5fb272d0b1e14986851676046c5f4800918b6358c1728a7f058e05bc318c26902721c643918443101e46922f6c5c126590b1e134800918b60b9425082c70c620cf415586ad10ae1fe43a685ed0f46310c217834f2c7d)))) (q (q (ReplayFast.packedGroup 6 0xcda60dc3190679300632a82cf178b2f1434e8c0098330c044934c0d802e0372605c5b30de6310a49fc93f21e130261e981ce95d32ba47934c05835206cc1838a2894eb29d48798625215118069d5860125b6478a4c5c32311e10c2637a898a859b0c241664bdf8a4209825e2cf2d0d323cca24cd19b21a64fc48f0806309312db634c8bde8f7307bc13c47758eea164637885908eeb0b3c37993c114ce27ac3ba8b6c8adf15bc49644678f72119a5d6cc0517090b5ea4d82d69317262c59f4531978a3be2244c2cf175a12220f3c5330a62385c09181e6975b2eb437982af15b52ee616785c1187e2ee2602c69b12dd300e34287cb0935300634d8f6897ff048c70e4ae99b3a04a476a4a0d9dca04a46d749f9a3c2037402d9532895f12bc4fc8fb293ff04c46c3407f83a601fa3f3c0bb13fd1a3e861900f025237f224cc451092e126434787e685173ae478a828b1e5103fe07f8a0c932f176c4cb49b393663ba246bc4970082235a4fdc3eb2bda2ba4b0149d18c7218f424c49b79e5e3b540958d9c85af07ac16b822486af0d5c4db89fb13a12fce2be8bce97c704c46c84a9197c62a425f8cec702663aea5f2c0271dcd2f8e1f783f31d3d102605a8408941b283407d8eb0978b36a40918ede936736640918ed085af4e248fa824481df03bc16b8be28e9b009c78142ed85da26cc3a64bb1a0b22f1480a49a190865b740f8442d925a0bcc174842d134110262048bb097c7414c07e8ef897bf0734b104a178b4a285a4c7c2e905e6263a292c52527312f2e027804d05852f160918e0297833c1413d8f28977f04a46ef418983060622292d37d2b55120e241852497735bcc5f340e7a3c203749f880e697630e842224bafa1ee11cc7e04a7ba8b6076c2fd8a7a8b2719ec2c94bad8de65a925d4d12708e63f7a555d0d301ba11648c149e581b22aaa213c4272b51278e4f186f313c92e9e5d386ef0de62a02445c08111151d36178874c974f2a1437c8a82974b1464493917f16761bf459f4a2d89be13845ac42ed93660bb451649b385e60ba417b89b296e31bd43778c0e931b1bbc53e42f996e20be417b898c88df11bc23a8fbc974302046d64b97972e2e8409881271b892e8680481231bf12e5e7f4904b0256375a5c1d055170604c40938dc697072e0c7f54b859e5e3bb40988d9c970704ac6ec4b7f8aea0b44af34b7b80c60e1a5b9cb870de22e2a138c36f04e11f76406865d265a16ec3ee454b8cc60bcc2a54b71950a0bcc5044b698c32092a5afca830cba31725aec4e7243d2d36a5684fa8a97152c0c98c189317281c62388531505245e48b95fe85db0ba4176898a86f3185c1bc85a52c912a4e5a6859d15250a4613592f925120a425a7c8c10d612d2e13496a8964f47541c34b118d7a196c274932b04e52c3e87590e708e23ee2586cbb30de22eda57fcbb50dee2ee257ac47108de3f6242ec67f10b916662cc93a095d70f141e181ab00452b1634c869b21912b0e2259422957b1a0c33394569573043ca6245358dda2c7a139c2f10bce196c36441f99db214d46d0418d83f209cc0c64ab5a1fe1a6c8624a8b85fa249a536c63d0c861aca522c703214d28d64cb84d6944727b43c0953e932f17442eb83b92be508be1178996943f20c47f781651ee1283607f8ef893ef291471b49ef91b2135a256c9ef095a4e324f7d5f917d526960ec819a916b018ca0b46d38da628321c6c38d1d2e3f2c0aa901e871b0e3473481571ca5088e1118ff520c6055c7cc482793ee209c7e481551d29209e0ab815b1ca11f5e41387d68f6b26944f781571ca91ade29887b487a70f4c0f5929a8ac3187c0c2856105361ada413c82711691f5e41390830a3e41e2381c7d7211a1c0c6ff47458e8a39ba4fbce67203a05847c049a582b627ba35bc1cf134908be35b822e93df3a6481081551f99277634386b50c7e0a921d5c3ab0f8921b6436801b2a79219e43380e311c5268e4d181451839268e810814f1cd51ade35b885b1f0a054c7bd49838bce4dfa326c6ab0d4a193245ac52d0a3a41f2418c15902be3e4a3dac52d1fe51d167f5815b20a11b4e369814502823f1a369d01b02963dfa35bc14502823f32258c14302823922111d3351061079e299902a8157197c71e4085815617742ed85cf0baa56bc931851706c20d3c04281e7139e578439841e78e8a498a042d26306c20d3c31d85cf0da619042ee81e7139e1cc40428433173e528c49386e9022e1adc50f94bf0445079e11492628157079c17781e7015612c445a87b5023e0474ad98ab9004522d6258922d0156434c4fb8efc8ef73a647e6814920cd12c605581e709621dec3dad65507a11dee25880ab1579161645a8f3e8963079c05584b107a20efc268845921a62ad2258c1e7015628848698f4087a317bc5fd84fd175102ae0f380ab05df0024130c9ed13461bc42c240ab815609841e8943f06ad098605583d10432546450840ab85de09849d2923f03ce288c17783d10a2e10541f695092af2260c87a905b1f7e43c470290e9073202ac23984b113ba1ed4040877a85df288c1e881e705de27bc985923f061e0ce24f7c1e707a2288c53682ee930727bc17b82f913050bbe51a82ef2bd128d606695191569288e511943f04c223c408e80dc944728d491f83d1144629b61888a0f8322283cb134a2383ce) (ReplayFast.packedGroup 6 0x32921f1cd45194906d60da802d07d248648f283e2885b02fc8e243e986260d2e8bf892686133efc0b08e8c836b06d418495650a260aea184c1b505761c6c01642bb951600b2130c521111106d6869802d05a20bf449396f90a2206d4092931725da0cf49ca95c8836b4e5491f4125822a579c0a781611d61045671d89ff1c4d022e3128d40805b022c01685c704c204540da89f927e20aec8bd91e129622a8c19c8125062a0c6443f42bb805a098404585c7124e52c418c833884f3079c34e90c683cf1a6c34c90c0824b049487781e70d6e14b45df4261805a466c045832f064a0ccc0da91e101ba4fc400b8aab15460dd411a9265053e2a8443f8ba513a506d6869802c81a33a6c3289068805b022c0169217065a0ccc05e8d5501a206d406b81152bde46f413c80190a12458449341b581a200b404580bd263a0ccc19a832d242e491c5748115036a144c926939523662c142da8c570c7219d41f491af22f61b345068781034610b20dacae9242e491c0b78927235e45ec2db81a3248a0fa433a8a0d0eea188c4d08f5c81a30a04016808b017a35541998335065a485c0b78115033603449ca95a318ad034649391af0d9e458431c863f04c21dd451682a3174a3d2a016c02d01a2284208ac25b01150346045802d163223c2016c08b04b60c0c0169687010e289c0378c4e805b15d4045825b06060c9419795e7268a2e1401685110a26493498b9395247e30142d6896f16261e0426f8658805b022c1978b8504b60c0c19295e7023203444c8897b005a2a3c1858482805b143c13084c1005903469a2852312de1a6c4f68309059d022e22f81b5186652c422f81b5022a022cae480d1011e28441dc8c6081a30344523845e81a3045460c8a108177459c365408b8116117c28994110d1a0c540da82bb022a1b8c2eb84d701a20dd2045c45f022a06d415c82bb0d3e022c18a833b060602ec32a82cf06962fca219c6f327d50d2e0e193450eaa14843798533290214a4a75834b188502eeac78bde811702ecac3808b0866549a045c08b0ac51a7e18a8c19067514c67bc81491cbd045622f81b50a62144428993952b9204544dd95570a42564c444453188be06d434f85312b923064aab469f924e4584ac995be8a6306d422f84cd128a00440668531099e585c60c87da8a6302ec8e28a1d10de0eb421996d30a2d117e0da94b10d3e144c28881b508be14c490b924710260cac198942b160a5724926868d0b6a1b8c32a897912ae30dc79e453193d2262c4de8629098230dc298445f8d3e144c28881b52c2e117c9268a23242e491c409833128562c142da95c92b461a34371897928620bb41af807b21ca161470290f1127e0f2c5a94a23836a1a7c289851113ea262c4c88629059e13042908bf293174e544dd469f836a1a7c4c5816f242e491c4098331017e52c4493917b235e089c0d185b70caa1dd49f5498b836a52c42ba869f836a036422f869f10260cc4058892729361b4234fc1b501b2117c19d95e713ea31b41819345174a0ae434f86290c4a2644938896e8d3f2e9416795bd288e16b44b78c0b1445117e195898a836b1a7c22f81b518363004a9493e100de0c6419b8c618606313e8b393189803117c0da8a478a265044424445f836a144c34f9247160a1444a15921708be49342da94d91801117e22f81b50a261a7c9238b050a2250ac90b8c1b064e291c8d794d90b6e313c5744a4785da536433a445f836a144c34f851106321874923845f160a50ac371868d29b2291a61dc6990d3a4332523ca4718c519d65748f3d0cea3cea61bc2cf277e2fca60ecc3b20622ffe5ff9080927f24fc8554c1b836a30740da85130d3e559461b469f983606d21f4c2cf12ae3cf434f8f42836b0fa40da8c6118de249c18e9247242e31c2631cc631e9131c69a285b7180131be92392452d46249a1f4c3e9036a5564636d593124d31ae2058b0487d306d4923921718c20fa46358927235e31b2635c1b5242e31841f48c6b248e0c0c9a28c6d8b6e0c7460043e9899e585c0da9247248a31ac6368927235e0fa2636c303268a0fa2635d217183231a6113892698cf3a247db81552021318e7948f470ceb1a746b544c99e7e12266cf812b1dad0c76a88931c836b3184244850f0cea27d45c281b5124e4d14668896f2c5213245ef41b598c6318433a8927170a27d4b0b934519a225bc1d7882f036a17fc18e4aa995523bd2631cc610aea19d62448c63081602ec63386752b0d318e244850f09822f7a244cc61067a318c4fa8b85124e33449a2896f105e51344c88629062a1222631cc63067e31a460c95e098d3318c2679617067e319c3edd557060656fc02f93450fb5319e60c833e98c731842ba833f0a2e11444938301090a5a0251ad26314693186a6c8aab23c24fc4551833d062a148443f4c5f8aa20efc9ec40c7818e2512216c6fd0d8e24b4216852d1e79315e1768a471e692ec6149884c8b8f02f44e441259762171c09781251b9d26eea1488b5058504564dd8114948f315c2f8874b060e291a62bc1b3060e4a2c59c4ba58466250437e86f5174a0c1c56f4c4f8caa0b3c4ab869b1e85312e41186291495311e17982e91361311602d91e0987730ec6e781311fe930ee093812b1bc1117e180845f044d30e60758374986f485c193894c986702dc4094c1d8632)) (q (ReplayFast.packedGroup 6 0x9cc0a388731fdd051e0a381511cc109ce4d1906684b33174b078bee845318fc44d41cd886a27ea0e4d149164d067608c87b482ef27bc40240f781a629ba023c643008d035e2748272818b051c41840b984d659d201bc4b9006d02be62c837e815b03ec37f404788b202b2022c4fd07ad00de4e888c8805b0c2c2d7402985f62b1a002c0270009000e014802d008e000a016c02d00060d841a786410baa173c31d89cf0a761b2c370837a805b000c2ed864728c255bc0148003006e19042ea85db0c8e0fa4931945d09a2557ca9580c50a7602e423086eb16ad00a62968cba800700dc1b0834f0a9e15442aa80030052013c01f80410a1200b468593ff1a1e247c4998cf9033a4eac271894a805b00a46ac8029009a01440018037099608a405c8cb70a4e239a014c003006e176c32384d1107200b2001c0370c82191c02281cd000614dc62c88d28007146411480370a12010401f803d06c20d3c32085d5015e096439881c9000603dc95c845d27fa251a001c17700060d840148d8119ba035c6b8422999da00dc2848041007e00f42a88d851a6235b46a18522839b55bc0228361069e273c01e803b039a08a41f183c91a0e334c0a48c96845300ec020827f06c20d3c4e780370a1235e464e83c91a6a229a022d56f045233dc02243e3806e15442a787b716ee16cc5be4229808a0d841a789cf006e176c93192f1137e522411441cd8c8207348d980c4845350741f141cd806e15442a785ad039a3612022c5430a92011432085d528b9011602280c5045210648cd84ad01b2498a1bdc37b0a5b434c93144ad806e153c2a885ad11fa53041f444198bb6153c2e785532c2a528c93143e9a7b62e2c2738bea86f708a406240af807a010401b850919da02bc56a854f04b24ae4427893884b333b401b8509008200f42a78551121624dc4a185b315a9095e8cd818a845300dc61f85510a9e16b448b8cbe839b30fc48b41bb987e2dca07bc0370a9e154458980f681fb018c8f040f7806e153c2a88b1c81af117433240b981720d82041c4b5010502e622e8cb6815f0d842a788af11c60d544824037839a00dc08980fd2552175401b81cd01fa19042a785510c76485c98e932501621acc956832b269500de0e693f1039a02e405783e9006e0eb407e9175286902e605783e9006e095caf081cd075a03f4320863b2a5a0deca7789110d6502be0e680fd006e0eb4041837b14e6130a01bc55d06c20d3c05c8d65039a03f434b80290c82191c2ee85cf0aa2154c06b82290106316425c84bb07d2095c5cf8003093e0e0c4c980af2a121ec412c81fd037641b4a8b803703b203dc655926b123a47c2114c0d7039a03f42ea93210b8e031206bc1cd01fa0d841a780d701060fa412b89cf045212b206bc3e30c8218ec05c86b3039a03f41b0834f0bb6035c03591971309035e12b832f01ae264c20c40d78baa177406b8d2527f6091a20cc6410baa1ccc28b40b98a5a02e432086470c9218ec2999656817307342ea852d2642031407e80b907d232f404184190bdd02e60e685d50a5a4c8406283b101fa1904323863b0b8e020c62c84bb04ae02e403585728b8f10642f78cbc8a5b14b42aed3f1039914b61f181cd13fa0734a8e93bd283a022400b87610ab90736320863b0d6a52c4320863b0d6a0734296805f1aa64baa296c0fd0c8218ec40986b4839b0734947854f0c8218ec358855126a21ad20e6c3e324c60d841a7806b0bb62614320863b277a1ac207ec0fd191500de01b8035198d03f629680fd039a0d841a785c70a6e273ca7188388ae752fc2b945c78a5a171a2b9c5dd277a1fba12bd4e7194907369318573173e154c2a885030a0a0e24a6384ad03fa25140088361069e141c001806b0a5a00a432085db0c76171c25f84bd0a6e02e44e789850f6601749de8a250d66359446e81cd29da0af41918257046605c468045c78c82153c2a8863b0d621524b6286b48ae714b407ec57301fa337a2b9c52d07c614ce320863b2912036435a452d8a7218ec32086b524c61414ab283350baa177466d4529819a2512291c573120d1426028804f2da103f65a38cf30262319207bc0f719fe03e466140f781ee03f46654073a46a50940399684890b30e419e42e1824637ca130c5f1036506d60da82610c921774016848505c212b4130802d090a19242ee82db06264eac49344ad86c20d3cadf95e1139d12161308485036a00b493195090baa0b44b439210890b0bec016426184c2121417e802c84c309842844485805a249c13093ca87fb121428b4261836a00b4130952b2ab2180c7d0802d036a0984aac82fb2a56180c05b87b91962044c0269217248e01ac2918927062652341fe80d3117a1784336807b2ac218542db888900aa445c25691428a4731ac1534261836a00b4294826105fa564c29142618a5206d4016892706262984ae495cd1796555c3dc82fb0fc20cec30d88ef088a0982294c1b5005a50fcabb830f2a9a555c02e894d005a0c3c0da95772a9a2a2c19d4523aa9a1ffcaab448389060a1c1428db71ee6048c7c5448389060a246f8903f0246400215dd5c923f106d60da802d245a0aec0da93cb00591426916802c898313040ab814b1fd513067c781451eed120e7c98db902463dea22fcc2520190b1e163845f1cde05547c7445f8286050472343e9a992) (q (ReplayFast.packedGroup 6 0x10401e81d7092e238c46388eb0bb60dbc7ed816110ce0c6c883403f8022003ca428121151a190c6ac83b9008200f40eb8497009a012c01f80150076013c02889cd0b1a162c43a85cd0b425854a9380ab068f192c9cc832b0f95075e02081d70986124c1a344c3809a0144265877709850d1e42681d71ab20ee4026804b008200fc007803b007a014454694650c86131c43a85590b1616841a392e90a7a02aa2acc1d7109a5194028804d098e51d42d7800f151a11241dc804b0ab24ba41a787bb11b6231c3b2884a8f773564020803b259915660eb8011001e52140908d59009614f49b985588b5f01044b1890b11e640f446a894312b60dbc274913283af1eec026804b02fe075c02888790b5e218c2634879809a0144a3384c68b5f1eec026804b02fe14f42d781d7001e0044090840f10f221be61f844712b52136431884c8f77013400880db001e00f401d804b01122a522d7c1d7117622e437886f7118622fc42688850f75075e026804b008200ec0eb85af02fe14f4004841b115622fc43788a68b5f075c02680110eee1a7c42688c309fe21aa0ebc00f0096022401d803d03ae356454a41d7801e012c044804d0082005401d803d00a205fc29e956d0012106c1af83cd03ae16bc43cc03b0082106c4bb88df09d61f5243ac1d711be13f448c487386de3f62437c4e90fa91cd6020803d20ee3e748418735254921ae06d885b807600f4055484f829a39ca3ccc6f30f312116376891490731f2c26b48318dde0bba3ffc041007a441c7e6847322211fae3f588da863f010401d847302923a7a0d5c31f03551fee01d803d12411fc643a800910f1176e020803b126906ae0d588b10bb51fae1b7894a8fcf191c7e247e188a21a144b947db81a6298c09047d59522227a363c501187e2c32319cb0d17750d9e01d804106ce224c59045b38cc618ca24ec50709aa134c2eb864328b90f6636387d515021b2c31e86d105ca0f64515811b0fb629c40e187e113da49b48cc8a8314920c2c309849d0a06297491d8b4d103209ac3e88a192b4a29dc2d987e8893b1f5454087e113da49b4541849d07b2070c52887db14e2501451d836523951f861ec81c30faa2a0452887db14e2146426f81b5280a28ec1b283552652448427c8a828fb71f549a28a808fab1f54b4f92408fab01544f643d9a2fe0f644f681b5247a2e9a1ecd17f15021b1c3ea831307b221ac9268a4914ba29dc1b7921526524f2c9ca85db23a6286491f87d981c63f623ead21d15051f4e42288f08f9b057c0ac8fb68f0b1f6448987848f6b187c4b647b3874250d23d8c1b526511e66004857c8f2b03343c54781aa22020c8cb44138af6104ca1943e1881a0f82104c08304111dd60ec8d7f0cce0b0a1e9c22112f225f41e94773875e1f123b8d6170dfe547a3b0c7731ca91d560da91408e9705f40bd80668e6713949b6468984320b44af443cba1ca0f2c878466b857a00f401f89dc8c2b1a242c645bf81c61ada2d7c4b5109915f64f6857d05dd0e3e96b861486e30e3c1e5877106e111b617784b517d903ce2d780f285df11b417785be88db0bbc5ea800913da1bc45e742ef85de2c048db915d17a61d2c5e742ef949a11b417745138c1e00b2177c2ef179d11b65e791b708da1ccc1838aa688db27b413486c123664c5499493950cd61a245de8aa7179a15342cb846d0fd2144c5c842ef97aa0bbc44c473393da1cc4441469f96c21ccc5b3869f16ca00243788b628e671a7c5b2800922ba2d8c573939515251a7e3aa8b670d3e1cca3aac6ed16c11cce8db8b628e6300240da83208cf7153433d8ac30fd111b63e887fb0faa1d6c3e68657055e1adc23687ea8e371e9c2404637861618da37fd4930836185cb6b46eb83a655f2371c8d1245d1b8632d96932df5164e904859284ff40f45da84fd182108be31f82a0818b08bc13f80c48bef0b9c2fb46b78ce64eda230cb8f08c22e221f1c3e3059d11be587846f175d1a7e37b8b608d330b442fe44adac2e12b20fdc1fb24b11a3606692f726ba4c6a33ac2a5022e1f12332c0b525d919663ca833e8007000c8e6465180061f9a326c00314f51926001965e8ac3000c2b0464780061932320c0032d9d1436001850c8c77000cb53461b80061e6230ac0032a41082e001820a8be3000c518420d80060832132c00304c917be001912481d7000c075429b80060a6a2f0c0031855100600184008bbb000c8ee45db8006492a2eac0032879173e001962c8b8f000ca1045af800651022b9c003287d0d2600183488abb000ca164555800651122a9c0032885154600191e68a9f000c8c242a780060a9a2a3c00323dd14ce00187f08a5b000c2f045278c161bc48d48adc808b011490487e88a474f4c6284509860e5b22271c2bd04b60cf225ccc5106de304a256c01b00420f0c454448580061212230c6f7171910660a78fae80570c2c015427998762b1488941e783ce09e487c43e99536151c577437f8cde0dfa15dc2bb25d909c633d8270846345b441f410d800604343e940ab81565822059c003016608c21f1caad0ad22c1a1ebd19b23c20374869805b002e11648b7809703150dfe30493cc818b08bc0628a1f10b63dea1bdcb3f156e2b7a1b0c0811b5109fe0a98a1e84e7072c9354147828e09cc0af815302ce3962139c14713463fe40ad8e78828f) (ReplayFast.packedGroup 6 0x2d4c8db8b550dee1bf45ab926d05dd07fe5a986ed0de22d5c0048b5483a34a6439340498ede01220d8ca550fbe0af4343830f04da06c49d281ff067a074423386b90f96019c4b981b7293d07fe05f81050ee625541d6853d041106c615e830f036207fc0be80bd066e1e0415e81ff0d0e09b435c87cb12e6093c9dd41ff94aa06c43ef82bd0d0e09b49ee81af1aaa328401e87e50d721ad44b980a128a106c618782bd067206c44aa808314aa542c9ee41b188de0af4187833914aa06c4041855501d906c615e830f067a1f7cabb846f06721a1c004826d0f9625cc0ff83ab27ba08dc0d8955707d61814014864883ff0af418781fe88df1f7c15e830f067a2954343806302124b5c35c86670e21119e084831a88a75774a858459147d111e188825b091e15cc1e9400f801e1f6a222c00f0e95109600786e28847003c25641fb801e07ea20ec00f083910860078a16882f003c5a74177801e05da042c00f01090e760078b4286cf003c400435f801e0e721a3c00f11990c7e00784168637003c4464263801e54d2115c00f108d075e007866c8357003c486419d801e2422023c00f008d066e00788f882f3003c47a4137801e541a09ac00f11d1021e007822a80cf003c4704051801e2362027c00f2455013600784528097003c4684041801e098a01fc00f118900f600788c08077003c45b4029801e22ca011c00f0045004e007806680231ba4007c00f0356003c0098029009a012c02780510022538ca9387b90c0600ec00a84448077004c0bc4011809a012c009817f0335003e009803d001e0024233400f8022003c090803b009a012c009817f026d00f600981b50051005620586508027010400980290096003c00a8051007e00f42678505268a021c29b8d5906c626141af4087a68a012c00a80510a920d8c22085ff068d00f6009804d002200ec01e80db0e1d00fe020803f08d6004c026804b0022003c09080870a920c6c21a80890269021e02680511ab2131c2ba947529c5010600980290022003c01d803d008214dc0eb831f024208646ac819d1422021c383431f83ae012c028804d009e549c009937283af004c026819b802204d606d8011001e15d41af81208083066c223866b0d2e00fc0098011001e00ec01e80411ab206740eb89770fe2038c186870f1d623af409082d117e1010601f801300820044007803b007a04d40908a0f0ff61abc168831f1ab22fc209ac013007600f410c403f826a066c0148503007d0d7e01d803d0aea23c41688124826b0d7c09a8013009a012c02780511ab215d450883012a4d04d6009802900960044007803b007a048428185051196242c1b38089115e10a43c282d102690d9e008800f037a04821afc02900960044007801500a24d142828441063617fc0908363068f1084b74431b80960144b5184408337141c0144137807a295a009c0290a7614e428385030a0a04dc0098d5900960104007801500a2111c34b866b033606740eb88fb0fe2139c45f831b0772448c1b192e88637038c020803d0fd63b020ebc4e90dda23fa0cec8f309d2256a0cdc4470d2e012c020800f002a00f402881d70336265c4c2836322460c6c0ce88d510e2250c0718872833b067431186ed129e23fc022887c8637010401e87eb0fb21fc20cdc01500a2066c1f584792cb1066e00a805106be066c45c88c30dda22fa0cdc1d7033610a40ce41d7808200f45d49136833b237c37688da83373564020803b007a23544388f5f01c6193c21240139ab2012c0078013009e014400493452b26066c2db91bd12f606740eb84e71eda3d7c3118855126e09dc41d41d791e623fc37888f6833b22e446186f1117504de48c890b0dda245400486f1121d00fe4858845123100a6014803f009a012c0bf831a805300fc0148423008200eca8d81d70022003c249813718be35640ce812110b6103c8cc863d0026005402884470f96552c1a3856b26a10676b2a8028826f0104014803b10d100fe0148041007621a40208029084600f40eb8497007e24641df8041007a125c4859255108900fe0208029007e124c0eb803d09fe230c47f84e715ea44b423a8fe2807f00a4020803d03ae125c1b3803f09fe13cc497403f920613e448c4029808200f40eb8497009a012c028802902fe111401f81370fae240a09bc4fd09e6233a01fc04b00a200a4222804d02fe010401e81d7092e1cd40ba89030996233a014c04d0022130c435803f00a2012c22084c30ab2132c453800f0112075c008803b007a11bc0ce87ff026e3e146e08121010220a44588028826f075c020803b02c204da237c04b0ab2130c007803f0112075c020803b007a0c9c237858b025237040aa8d8e8b171564261804b065a0054009800f0022014401f844109962eac1888121205e18a480544cb83ae0104008800f007600f4897876108e63a840aa81612052132c3ff455989860144025803f0882010401e81d7092e0044007803b115e232c485876108523a940aa8161205e4b2c265c3110241130e020803d03ae125c9948874888f111c4378962807f2a3432194850022003c090803f081e48e4020803d03ae125c39b84470b5d0c6e6ac885a807f004400794850242010401e81d7092e51d401f831b26f621d218dcd59008200f40eb849706363d6c7648f671ed611cc27489148637))))) (q (q (q (ReplayFast.packedGroup 6 0x61c11482db0281061e0da89ed0a3a3d32065d1af001247ac0654181865a0cd419981230202002c05e81871d72060498e91af00123b148f5869d1d6609ec1ec4187865a0cd419981230202002c1438181001206d40b28f308303002c05e931d045a0ccc19a832d02820b6c11491e5124d050612d82ec82473c9c79a82871d75040614581011e2e0a2475e4101850e0a1475a40fd895e117a07dc30921bd032e1ec8bc11e69030e31c822e815b4a049508c3f0de20f641748b3c806b000480b815b1d19002e01a83330016096c8b08009235e1b0c19a832d2b46486436886cf0ba2255c97895630332029c37896ad03e2162cae589b5236228ba053cc4707b100d6199800b006a14e492b4035866605ec00591e104b645849f0825d235e068c00480bd066a0cb4ad19219006a079c0a088a10b5a16148a581f10de20f8a01ac3d91086367c79a95b9061626c457891b11655002ea6c8035017a05ec00581410456096c0258333066a0944b4f8585015208a489580a681532204ae140a78b1e029c44085a901521bb45838bd9149e2754185873881532f745858a5306b22762053c1f117de2fa42d493c4814b02947e0901902ae4382052c7cd150e404204cc16502ce392201ac00b0456096c199833505da44ac8f282290069002e12d825d066602f400582ed2256479431f8645082e00d68b982f90de21bb41ec82f31409002e12d825d02f6012c19980bd066a0cb404c84b3007a0c6c29c93f1006a3284793800b156a1a6c87181651f85002e167800b07b10266199825b04ba05ec02580bd066a0cb435c81e7059e0f6401a959d001614ec993819b086e0e9c2c2888117d9002eace8099291a002a04cd59d0502002eac4800a806b05ec8f0825b00960ccc19a922d05da13249f0952908760064ac480350d72079c16783d9001724b4311800a806b14e4a42401f8e860952000c57300023744012810123363e0c01a801f0162272404c9003014e402405281bf056a0cac193900f202e03e4144820303023ffc935825307161cfc222875d03b60adc34d9034814f0004080801f0132400c058810b1392466c7c180351ba20094199832d066a088c80b9601075a0a7c07c81c10efe005cb42804b04b60e2c21b898f0e12029c8164099846a02c408589c923363e0c01a8dd1004a402405280a9015a40c429c82632066026407c900f0656059480f40ad804a466c7c180b10216272480480a5015240b428c803501f602643e283ab074a4094813847306e20fb42714099a05a402404c90348153146401a853b0a7a1dcc8199031206a03ec2388b6c803f0404606810101ba0004080919b003e032c06480ad2a7613d406190250a9206d40c380a923c225ccab340c3800202b4a9d902d1fee13d4818852f02023744051919b1f06030c622809681870fb420a902708e60dc2000c2b5032a0d5c1918001018613d408091e100b6541441c81b481cb03f41f040c3832a02b6080919b142902a632181b50dba1a1428b841109ad00060ca8b83020258f42bf8195056a08e45cb81cb015204048cd839901f2030c05a80970482006c17082890b6e2ffc000812310da0934235857101ca1c4c0d64001815a557400087148b6f040405a8ab9012d048e83a81231c2915fe9f8854889eb4fc408044e399825a1222fd0a1075b12bc7e5828921950b861709040856b065415a8100873336fc0918f9a856b466c0c342998d0a020c35a426387621f120cac1950201088e19983350d1d065605889c92c7a01d4aaf41018aea02c47708195064e3d2c0ab8ec7020a05fc080828328ce4f7a080c5751dc202c40ca83331e420cc44db83271e96055c763810502fe072c1318f650d3a040415b875f0e8209547af853b0445098e2ba8ee1016206541938f4b02ae3b1c082817f0a72088e0af84f0832b3cfc0948daa830307040c0827b032a1cbc15a4213802e54ea0e3c2990afd05060ef804e825f135c2eb83bf2b4e145a07ad0d301d715f407a800901d601ec80f40f581d615f407a919b075903d67f7817102e61a5c06283751ef615cc6e581f9004a04bc80894b108be050407a838b07c24fc43698399044505060e581c7038223b47fe8213200103d601a91f101c6493c9f8822281d703ac13181f90eae03d46ee812b20c903d60a081231b7103ae131857d001203d48cd93df020a05fc058807b01d613d488a40f5a48e1a5c2db80b1139205fc409931d09c603d47a683e11e8e3af46d08035004a04a40538f351e923ca419983991e364c0c0e580e3249d16de2db94d91d7916de0aa94d91c61098e2db80b70afa485c92389971866098c41c45b78ae60eb43ab8b5106e913d60ae8e3089c7056475e448b891605740ac8e4a891739840b18f7a828b1d140a2814f1cb903ae2db84f5036a16bc0fc800906ea122c075830309c62502075c1f505c618fc07582288b6f15f4004807b1e9638ec0ad8ee08b5f46dc2be45a1a306585429486748b172cb49a28b408a8f509c34895bd134e490cb148b2f0a8e03b22acc009167d155637a82ee89970bf4004831103ea4e9492e83370676482c57244c389c249b42be44ad81c60abc7d84179823e05e223cc11502ce4b4223ac2e92125095e4e382570c1911be0da940488cf18e4aad43ad9e96496c77842378b8e25120ccc63f0c720662104c1ff16b2) (ReplayFast.packedGroup 6 0xae4195800b016205fc0c283d305da46bc8b091e1047e5a140fb95db04870bb40b789570b5a283401587b6847f0e744ab85470b5a19520dcd4b109910616a5883310991036e198832b0016076490b81d3048a2b949b580af2a1258f4b42801701b61322057c6d105d901d600c80698656002c03481f5015e0b0c03a82b7048902be02e86ea80d3585c140800b06560f4c4d280af1026491c90b937101625724034894d048a00240dc91f705da1a0c31d85c7261e199c355836300f61c0c4168232815f0cac05780d38a0e4c9a057c00b06560f4c0b780af05da255c00491610056029c37895ca815f0cac0be8185001602bc06981d324ae091428292ec830b0a04005841d00e209140e981b923ee229416183a12c9101c6ab280712332035409040d3ab3a002c05781e1057e19545dc40af82fa0a04005832b07a62694161806900ea111412281b923ee108422a83430c7659248ad80af261e08cc312870c80eb01a4005832b07a60b0c8db8009016205fc009807500325674abe956500e207d40c2839d02420bb406980d5261e0ddc28287e30fce0d04abd87030bc608ca03ac0b100d2090c11f85cf00ea14b2034c32b00160b0c572949b056e02c40098019050255941bc81b880330b0c00c81eb04b60b6c195848f016205fc00984bd00d208844bc827d048d01a603494112afe1fbc1bc96ba8033006416dd4b1142100661618009245a0bb4005832b05b652c426495292a1200640dc824485b7002c19582db16d254248f084c885b707dc8f0952909910ade005832b291a06e40fa922d16d25594058837900250ad618881868517090497341a98c6630fc57f414d835229fc61f8a7c8157582432f8e23029a02aa144cc11181e1bbc5fa40c981b2424406482dc84fb47ac0c187752376160c891427bab3a036432c42618d8e18cc27e8c16837706ec230401ba63218f40de85ff268a460cb7481c3047a006c1b1404589d2139c54e8b49008a2e02129c6bf0cf2259c8d4424189d613a4104413d971e2fbc60b813d1891088e00482bd0445084e17d8186838f071c2a89090803717fc02f843b237a006c109954e847b585c1dc961484274d143cb812683e302349a2820928ea17fc36886cb0c7a50141dc9183036a07c4b0a82fd2c2d07c604682090bfe1b2c31e918303e2564caf041f1811a08242ff86cb0c7a460c03581f128ea50140da85030da24d1409396e7137e53ac8de82ff2c2d07c6046820928ea50142ff86cb0c7a460c12a897b2b265562046d5930119049e2a4857d036a146a046c3c7005605bc046808f811e25641ab408fab7e27e4508408d85fa00ac0ba816f078e4d14004857d03860d9404685490a8624a4ac38505011e466c86980dd0426015a047c16f0d4e55e408a8149011e50549dc408f97c63b1a046c16f078e4fc403e86a7011e0234a8581270a0a14dc9768991022a052476383c9100d049e2a28a95016b100c0388a96811b05bc97891750a0601d404692d0811f05bc4df85030a8a4b4405a808d82a2045203ed5bf011e519c4df405782de08640938056805745fc03e80090986139c9a281f1011a2c244eb83d900562f6a046c6f1149e27545ec8637160d01f6046824100fa0204004823d04a6574412ac53b0369094e4ea800b00124d144169629105e05fc93689d70de2276a11ed345032e0f1c1aa94d91ea20d1411e84d680fb090403e800b099501f69a283c72c2e0d9400482412b3a023403e800b04a61b3c368863d0ba213440da853b001a0f2c1ee895684a709040059345078e585c1b2808d010201f4193825304aa1b2c2e685d104c2134422c827d0241098628295652935095693683270662002cace863d2332559412a853b0a06003402c8ca108ce27c47af86291355095626885df0bae092a129c327268a0f1cb0b8365050200240da92470afa0c7412986390c7a1b94268819d078a033446b942f13c613cc3aa4253878e1b2c2e692450dce0f3427c8ac08483023403e824104a300042ba919b043109068698efa811b0f1c04682411bc656fc08d8ff684834f84128811b1ba102361e39345011a09049f0800b1bf2002431286291c42386420e8dfd2c524dc429e853b1c3a103c70f869d0b1247841038b088483378cac396530c5241ea046c241078e094c6f185732b7e023c046805b00de2c6a129d3ef04a34f84ace8daa84834d144d78a2917a22ca2117c94101d508ae22b834c84470c0c0c3420389ca1b820f3cb7f11e100a60148178835b0b9c3e341958a7610b20c3c33700160ce2057c2211489013602680ae80e701cc122418185f61492091c6bd0fb9032e3608b4a817b0ba4318400b865a0ccc00580cb017a048c9ca8261036a5262091c32d066a02f492681810cce048c0898af8817b032c00580bd066a0cb40ca8009030e06b20dfc98d14fd06b60bf810528fe06663f981b2832b032c005819500160ccc49391af017a0cd4196817f263a27240829629274a119c14f86cd261a4ec48f58235154615f40da888f033215bc1ec41998dfa255c0f34195832a2afc16786f315b506562c888348197032c085812283031a040c08948830f08a431f8645030308ac35941418df61bf437a85591681032e06581050247002c95440cb865a0cd419981230202060419683351e5208b40058333017a4c747a4869d0196)) (q (ReplayFast.packedGroup 6 0x786025833a83b35a7c0ebc6fd0af9071e3d88578838b3bec22e8ef8829b5b7c62d4145a8ce051428180bf03890516a338503028a103c5cc82c5096a067ca4481c7010e04fc0a68f30838f140ca328545143a04fc96841458966140c2288423038e1a2c98286bb28760e0ca818b030289071ea3284b5033e06cc2e082cf0ad20fa461f808d167106e616785b504f104de4438573026e579c0b28ec6833f067c8ba81c503722a6425b94672b3a559497885d70bbe002c0be865504c609220e2c5032b6645d422894cf092e093429f41b9a8ce067c28194650a8652240dc8a1d22ea1f2454a41b98a0615120cfc50328ca45d4a3387952a06150497b40bf8f2a540c2a14013875e02fc00941458a1617720a1c745028a40340a18e8683371304806960720a1065e4208149083106260ac815d1ca5061691f919b25ee12340f34183854e28720c0ca070dda281209bd2d121a6271a088c03d0a8503ee057892681bf021c0c340db89c2137c10440b7862a061a057c0a70f32006e046801a811753641eb401ba2fe006c05780df104a08249a280a70b3a02dc18086c1146e065c0458269035a1cc4b7180430ece2dd42d9869e816f029c8d782090b3a5afc04540af815e2e6c00dd17f016e036c00d8af281b749b400487b0816f02dc06d80dfa4da002423740dba4da029c004857d0e62036a05bc0a700362e2451e811b016e564c4e2401b8aae49cc8bf83b90bfe0024a02801b0175036e104859d0dfa2a6a05bc2690b320794173969c814f029c057c1bd001217fc8b0940526320c0431e86692306006e0da823d2ab2006a053c0a7001202bc17e840f26220f64ac9808d245a036c0478b7921a60b3c005853b22fa516c32a40af815e00240468af0814f564c05b800907b20bcc0da89ed015e45fc5848af1014e108c8d8817527ce2cac38f871d0bf219a42b587870f3e0a048c5883d15fa45c458b40b7801202da057c0af01b70024ac980b7811a270a057c08d00124d145bc892307b1029e58484db15e1004601b8010814b2bac26c408b9592022c56780a5159a1bdc8db8aca814b022c567800915961bf49368aba813312d42a1408b8dda1bc456680091595022676381491c75021e088801680ff51942828075877e17eca428a8d24a2124c21a83e72b6601ac06a835d069207cc0eb406f87e60fbc748406d84de5a52034c48b02ca059c0af8e4080bb059c0b28e52805739a40b18f82803344540b18e96802f0cac198801700325564a95802b00d2180c005805d026e0d740c08281033e4daa034c6032dcd00ae00b8019196254ac02e819a80330cc402e806d0031007e29d93708033017400c80172b3a0cc4195800b02de0b0c00f8255036a14e41e993a5036a585c28384cf0a064c2c03491af22c200ac1b281f10b0a255c05386f12d5a2bca034c2ed01f6526c1f381bb09ce02a200fc3310656002c1e9801900ba007c034807f05860c8400b959d06620cac005806f24ae01d203fc39d083501d617681a900ea3a247a683f721b901d61768245052e02647a0406f80ba0b0c19893a480d301741618321002e5674198800b10264dc4634834b00fe021c167401f80320cc4005801f00be02fc037806912f225f420f927f09a101a6037801f017e05f402e80172b3a0cc4005807500d201b403fd5c90642022403f82ec8113249c53a91af105d01a6037801f02fa0cc403495c9059e0c84043c927235e59dc219857c80eb0cc4037832b241e007c0be805d00ea0d2a03fd1af105e195203ac33100d901be00f817d00d206d2036c2bd00e901a615e833100ba01d200fc05d002e567408c83310656002c00987290e1622841d08655003e07c490c822712ae161200fc331065605bc1f5865507a645cc2c28be7149e2754120888b0411006600b83310ae602c4034817f274a01c200bc0af0ae6002c195824500da02bc05b801906be0174043801f026e0cc419582df0016062403782c3272a01fc00b406f857a1694a484017866202dc0379091002e54dca94407f85da01fc15e80ac80db02bc05b801906be0174043801f026e0cc419582df00da47ac0c185a30b5229e40e380ad00df1614054406d8656002c1224019803e02bc02e8137065630cc005806f003206e419880b718660cac16f8089041e00d40e780df0ae6123c93d82bd052e02a40d480a51496208c29c8585104e0e7c04589b8806b0914abf8246803f017419891af01b5006600580af00ba0cac1988c3300de01b405b82df030a02240ec8a75078e04dc1c58519003e265c26b9485155618f479a80190a7247cc054811b006a13a459c401fa0263fec80281c5003e10c20ecc32b037315cc4a64089a96206e2036c0af016e0cac198800b27c2547404492db00da092a0dcc655250101be05b819b0a76022403784d481b702bc05b833122c206144c38088815f0174057833100e9017615c81b900ba076406d81858662002c0c2916127c2180404441b98662076402e800b037255640f5951683730cc415c806881b70afc02e8331065606e416f80da83730b0c198832b14d206e426480c901b506e6b0082ec830b02bc198800b0012573416195c903a60784534916123c213240c28655245a255a0c2d1af08822b4c36782430c72507a057c3310372061419893c90656002c1e9949b015d061619893c9057a) (q (ReplayFast.packedGroup 6 0x28c0c28a0f026236e204ac01b000a029c225888080932b74609892b102e1ea494c80e309fe0c3433c83c712ca25a42a484a1258e161c23f863508960dac1f8920d051a3f7c0e0804909d9020600280a700ca51942bc4065800a029c040806506060014053801b0dda020459e811b012a0c2c1ec84750eda207429383bd0a45025605384ff0d8e45d4609408180ca001405381bb00361bb417d81810102025427f86c7182645c416895bf21a60f9204ac005014e01940dd82fb0302020400d86ed0af202546098503028a07ec24c95bf1b59025600280a700ca06ec17d81810102006c3058579016e48ec40c87870622064404a81a88323187c2828bfd1c1502de00d8005014e01940dd82fb030202043768579061a2b7412793dd2b7e02dc5db85051af502de00286ed014e11ac25c83f90f1a1e0c04acb5d1101019600280a7037617a400d86ed0af2025460980b70a0a06a421483b3026e2cf4916806509fe19dc376860b0d7e0014053923b07f62064048827118a24e9430c831100fe061c908808713c904de00d860b000a02fe01683d8816f006c00280a70dda0254609801b000a029c376860b07b200b459e81ab21a60014053801b0dda182c0168b3d09fe15e47a082f3030255dc56e80bf01c63b2204ac005014e06ec2bc8503028a1a4c07380a909ce45d400d8005014e1b1c7b54065861a2b7418593a51679006e00280a718ba179c00d816f00ca0f6417b932d101a1c8404a81190271025600283d900ca029c2bc801b02de317404a8b3f012f046c05e4095a45a0c9c402850300020e3401d925927bd019600280a7012a317200dc005014e317404a8005014e15e400d8c5d0bce01945af83d905ee141405b86c910161e1c04b88030886202c00280a70af2006c62e85e700ca30541ec82f70a0a06a427786bd167e070c1bd8269166a1724ad2827118a5025e00280a70af214140d4831126e624040c0811f099e487c0dd81372a76025c98b96c30a9220b438b91f8826f0644a8c930b14c2079c0a78114816f001405b8b3f014e01942bc801b026e0c149b98901023e067c0cb8161035a523c05389010352074c12781d7a47e434c09241d3982a314c1b781d32a32542c55495830a91074e0928f9516f647020d6c005014e15e400d8065016e2cfc09b8305033e065c0b08901067a03649858eb0833f2404267811f023a54ec04b93170a921df48fc833b2bba18b4ae495d30551065e62e80951ced04de00280a718ba0c4404a9064816f00141ec80a70af2006c62e811b0a0a06a405b84750eda203c06b80a8816f0014053830715be0b1462e8065182a0fb40e195a518a60dbc1c49075012b13a40544065800a029c2bc8503003700140538c5d0b3615e42a1801b00ca11b4274814528ca07ecabb81bb07b204640c082f90e0101962a180a718ba02a4ac284e9021e0424188813680370014053857918ba150c00d8c15167e0f641348065021e042405484e908963dac7638cb908ee2c42032c005014e56142bc401b800a029c62e8b3f05e2166c2bc846d096612dc06b880910061d24221837b084a0aac42c83d8800b07640eb86f100361bdc00282830ce6067c60b80e3150a195c13382af00ca02a412c844b012a1d4c3d387f7051e11f435081a506d2163c2cb958a812b112c54282af0cae1e743a385e508ca0804273834f05f22b5c5c7406580ca00141418311012a0aec051c31112010256378801b03b21bdc05181a9000a2a14157828303ae067c60b80e3012a021c9ef8e468147001414181d70de2076400d86f7033e09840d48a85055e305c0718091012a002c04393df1f4a3ed43148255095902560328311000a1bc40ec86f700362a14157828303ae067c60b80e3012a050c91f81971f1d0256002828303ae1bc40ec801b0dee067c60b80e300ca01fc17c809503ea0c44ae6832f28e209145b4803103a6471c62a934d0c4a3f7204ac311030e03249978eba80ff0c4417d848e80cb1bc40ec86f700362a14002828303ae067c60b80e316820c1c35b89df0ea50016378801b03b202a437b800518aa2b8403293d30de2076437b801b150a2d045708a09060606b43b3874910b20aac05b40658dee1bc400d81d915c200141278c54800b076437b86f100362b840eb800516820c3cabb8a0901520194281869328ca039c40281bb2b7e081a032c6f70de2006c0ec957714122a142cb857104b201fc62485ad027a064c5558f691e2601940d1407f83b21bc400d86f704b2305c0548a850cae55dc504830f0cde165c0eb80950f421e8c3e887fd172615dc3508bbb034a0aac282807f053e20140dd95bf2336114c1b040958896195c2f2846509ce0d3c5c783b90bf65ba40bb4005858a15c40eb800522ea187c1df8505233258f422c8121012a0f0421b841e800b076437b86f100360b1430485970a9a25d44b881d70352046c00287690ece1dac3c387d10f861d243908b9306fe305c1b69465150a02b40dd80a90bd210a41d9960d09ce216431583d502720ac415980a324d50016378801b03b2075c37b811b0d820b140f881e9150a02b432b82692b3e07dc2819465093206ec05484e71ed6054c09c871f0e3a1f443a493910aee5bf4226844f000907de32b86f1003607640d485970dee305c33d80a883e31bc400d81d90dee0b1454280ad07e9) (ReplayFast.packedGroup 6 0x43ea81a882434c8c25a8069035e065c8ba84b3088a060442f406f951a03540908945141501a60d7853903760b0c005853d00d201c43b881c30dfe3284140811902fa021c08984a102de09b4164806f000a0edc25e803d0b1e067c35185a70b561aa4a7585c7033a04844a2864b07760f341528241027a07fc022869e80df01bc96681f280df13a45e18b0717d22e54185861300de0c5441b426da65209fc00284bd04c62a3406a8121128a0eea131c241051607a60f484e7049501a60be849d2caa521426984d51056090431e8643132e09942788069056e0c9c1588488837712d4a3293150376139c05441af84c6051413184b3088a021c187826d0d2606bc1504263850e06c415a8327010e0b0c00582c502fa14e429e81130046328414f82630caa0c241678f310d363dba143c2b5064e0b0c29c853d0016021c9ef82d51e9a3cc418183b703660a1c76443038a720ad419380232b660c0c01442d58226002c29e817d05860ad4193802305aa0b1418483b10f8a55f2184c655027d0c0e0be811307621f14222830183b6063215ac08705690ae640383cf079236f204ec09d2af2026a0afc15f05710bfe0c380870675024e12f80930f690b6e288832128761aec34641c585b649820dfc55f096214c200cc0191f95062651381890cce4cf412d800b064a1f5c177828f2cf6094486992d10db2579a0c4c00b0a85057e0df86fb0dea07120aec15d1cd2057c74b415d82ce057480f402b872e062401542fd85fa3fdc73b815d21090bf659b842e85f30ee40e18687057a2bb44aa85490f9608a433383af087a1682179c2bd062a071c0c342ed857a061a174c04b06790b9e19e82e18d721ad41d792e285bf4d84b3f935c85bb141c91e42dbad3e1a043d842d99fbe22747e942c3858605f48cb42c98a724ca2161d31d257e01d215dc163109d0a361468ba2829b073413581fa801300240a6428980120a220ddc00903750a2e004828a808b0024022413d801204f20dfc009037d02a600480a8833300240cc40ad801202b215cc009124906a600481a8856f002497342b38012109a158c00925410abe00489168553002417642a780120be214dc00916e10a5e00482d8851f00244f3428d8012299213ec0090fe509e60048a2084eb00246b1427180124a02137c00922e5098600492de84b3002460f4255801230b2126c00914f9092e0048bee84870024535423f801230d211ec009164508de0048bf8844f002456e421980123172107c009182d08160048c548403002460741fb80122b620fbc009188107ce0048bb283e300245dd41e980122e3a0ecc00918b5074e0048a08839b002459c41c9801231320e3c009060507160048a84837b00245c341ad801228020d5c009155d05de0048be6807700245e3401ba15e006c7d54023807637ec0bb82e307860f1413a802281d3284411b88f0814b03a422884d92b7602920cfc11304c5065e0048005177104ae7b8812b1b6506463448a0e831f02442348810830b39640958d8a83035594000414b8002086209bc2bd15da0c54233413188ba3b6a093cef9026236a2046c009133a02344cf86ed133102fe8db8004811b0234b4f8994811b00244ce86f90dde02344cf40bb801202ec61a84f3182d02ee00484f909fe2fe203dc00900f502de87d80af9d1a058c7df40a78f120f42051c5930c210256287965080df4b2c0378e9307ee440a047c76b01c613cc08d8175289d02368db899a810309a418582c880130024057407d8c8207ccb474075a9b215fa032c005059d00269a280652b2601d400480a7011a01f40be808f0232434c10480950a72103c0404095812a129c34f84510a064bc40a28693092a14fc2e885df080102560438005178a27045bb945b2611023e04694672ba20824a6c869f0a72129c76f8f650256254203ec08d014e002404782fd04120254a33869f094e01f42ba93f1183901f603e9587024d025608c8081800a2bbc4e0885316ed01d6032808d0012001451c4065837a564c2ff83b901765194a3a9345047a5784b154047838a3bca00dc16502ae05840a590b920123a0c825829b2ac9001600280a700364ca428381c68037019400d86ed000a029c2bc8047176e10d4a3285052b6601d429f94eb0399012621a94652c7a4cdc282807109261dc429f4047800a029c032801b0dda15e402394651825011e00d867708d60014053850107da012403286ed0772020409b8b3d023e55dc136830f03020f641798047049e07d45468c510972025405187ab016e297c2fd80a921a60724b61844b1c6a058424040b7a5221ef459940a3800a006c376846b014e01242808081026e2cf4abb8181049e12e462883d905e617ac187826d0cee01942bc92ab0e761f447148b330fd2184452f858f0c4a06942fd82050fea5ba40c7863906ba0d6caa440958bd619dc23583ed000a029c27d889710320694955873b0fa238a4ae787f516661fa42e6863914be163c31295e2810301941dc8005014e006c02486ed0c16020405f8b3c81030c3c0bb4049800a029c00d86ed0af2012408c811b167a58f40514049800a029c2bc859b0036182c376806501022b74609892b10361cac18680e309fe05b4786816f02e205cc40b87a9266e06a40248091102a45ac33c8095090212e430c91c90a1a06048c08b3d0622)))) (q (q (ReplayFast.packedGroup 6 0x24494c8869186207cc0d2836f0c2a0722080c30701c621244328091034a05b40e88c30817313cc18380e30f4e1ebc8b5872d0eb602e45b5816d1862078c0d68091034a096c4a940ed85820774042800b04be4594025803f007a18fc32283af0d61030e2aa824a818304040614085810a0c641888315032d0216192800b01da0214087808523360c940058a10810b03040768319064a0ca40058239021205040429489020905060608140821303040848141862a48fa084c00b0652434c08484bf097a012a084c6b9022e019c2a440c181da0c64192832900161a14084810f0472434c08284b50a9258bc35c80c108420b82082c15f0fa60412087c239037d0426192800b233628448cd832500160424187852911e1042606682390652466c342846b01da1a5c18c832500161a34084810f0132124411d410fa3361d3490180ef02be066449d8f3d02e605d47938e2f055a00cc0a8924f1e820e442488f3882130ca4346895f064a002c10a88f0820b2fdc49d40ed84b603b2079d199282a180c55582f881db0c4415440d3a92a2af48f640c9819208dc37a820e81931bb437d8bfa812b03cc0c340738d02116a008c0d30d0a008408481990302057c1338451006e0314041849b00220a6419e86b90cce0194050807280231a14228803700222404155861b0cce09d461e87f8806f58040c380c9010e23c49b981ec802f1a14a048037010612ec0c3801703c10046049850f012a0044041818681a746dc0cc818102be099c0108109060e034c37d85e717f6038c33f80ed09de19fc133865d0d7a09d4177932d08962024382867d0f52308486c8c2881db2fec32e86bd100a434c13a82ef265a112c4048c9f0fd9034e0af8199185e304409f80d30cfe13140ac4021a36e008205dd47116dd01960418331248e485c509829880430424087818103ea08fc0ec806503e210ac05d800b010e491c90b8187019e2c140cf82e30d725674ab2877916d2008410285b107061f847ab836f041d02ee11f806502ea07d40ec80bb018a0cf416082df020a03b41499650820b08fc0ec81f10856014428b91e10d0a0a4c24d81050da610241ba41058d0a047c08e88e5008e092a05dd3732c02061c4f2833a80cb08fc0ba809301764dcc0e9810500ca58040c395570d5904161df861f012607d419e82470f6a0b7c6048573020a034c2878010820b2a7c7c640bb8126057c11f8199263a05fc08280950176034c107867f098a092a087c2bd030e031419e80cf033e121ca058aed12aa041433381b7277605fa084c6d501f60c2c18681078daa06640d88100800301ec000810502fe02c4083815d222a3aac0ad9032820f000492392170726466c08380fd021215f428f851d1eb9042607e832b0f96134a083c001233601ec7b540fda3d202da000c07b000200aa079c0c5067903c691f889122dd03ae31f86450bde08a2067c63f067a08a414c80b6818b019406740c3964a050459d40b38d0e030c14f8299071d01960758065018a0cbc192800b036a06c40788235033215cc05985d301e64c5c07e850f247d03f613a80fc81e70b8c31f8645053203cc241819a81e303ac03280c5065e0c9400581b1033203c40a183752336041c11482e30ba6176411685e113660a140fc40f181e209d450740f1ad0e466c0f3811504ea053c77d40eb81e201940628325001606d408081b103320c3408480eb01ea5a1c0f3410980ca03140da80f1020206c40cc830d064a002c37a8175052e4192080c18d0dea1bbc0e640b38be202ca078c2c5019f096c0e34065818a019434b81b480cb46dc03240c5a652001c19783250016031406780fb01e2542c0c493b881e31a1c0a3838f046a030a067c007018a033c0058891247e4b1c07887d722de22d2062c0cf000e0cbc192800b01f60314076829f28fe08a4a4481a681db066406981751f3a167c05d86fb0511033e0848007065e0c94005810101da03c49dc80cf028e53dc07d41018212002c19280c5238206a40058325018a042419791c102010426197832502f20424087810102f2042408781a98016069e11a80aa82030a7c0808198831b14d411e417981f60cbc114800b000e05e49698189865e1ae41928aed0cce2cbca4f417980160c94197814729ee002c1928147256a08ba003c0fb08a20cbc34280830532125435c8667074a077c2d880a1000e15ec1be949d03120ee48f4820b0c9a071c0c68178833f02dc0348083063906064a0823303320c1c0a0415997d220c40bb413d8382072c84e4121a88e0ef40ec411385720b62069c19901c60a2414d86fb041d02de03493ec815f09e415886f504e101be0058f2280d306bc0be8539001601a4090806f007a044c09e81db02b202bc0699321016e0c9c96d8956815f14e429e827f038602bcb1e4159824201a416185391ed504f6089806f00d206bc09082c30a72021c5368271016e04f47b540b781a60c84a2f832727be060405b413da33209fa089c17d00de00f434b8069035e048429c853d0016021c089882d033e1a8c35481db04ca04f485c8fab02b2058c80480711d0504f63148fdf212e42940d390d4815f01c437f406f835e002c03481210226131c1d8853d105a070c1d4949702fa14e409e8ca100e201bc37f87d5283a2d140d481f315f60f3406982f1064e02ba09ec49d2caa) (ReplayFast.packedGroup 6 0x1a029c00700fa014a02fc017008701fc0338007187e010c0d881b300fe019c186804303ea001c61f84e906223d2ca5890d301d60b8a024c5050a85010e1388049000e010c274865b0142028c5eb89af00fe019c02f873315de30fc12d83b9007a0af418a82ff019e558ca3f40a380fe019c02f800710161f4418a8c3f05da00f415e82f3016601a49e981a512aa26b42c78792809301fc03380070cb60c2c02484e905e2046c5988815247617142dc874f059500f615e80b90d0e0c5419e80b304ba097c0db803f007a0b9a024c04300fe019c18580a100be001c32d84e905e21f0408d89e116624f4c40a8c07077a09fc0248a5b05d61a7a050c07f00ce010c02f80070cb606cc33c84e9014609ac178850902365ad45ce8c2700920282051c1b300fe010c00384e900ce196c09f8b150896028c003827114521b2442e88030b861d8a051c043162a112c03f813f00ce16e42dd8253145102862f9869e80ff5a7c02f406794fe019c0218c110896001c27482f700fe0b3c25385e504061e7c5c488091556454479f82fb140501fe0338a7f000e0bdc2748043058a04fc60881b1036601fc50181ef05f64f8c79f407f800e13a422582670cfe048c3d686bd0bea152c42e8c430a9a4f92033c043182225744b08b3b14fe112c003865b09d2032c23184a5094214240d9826901460b3c343805f023602f40b7817302e20bc403f81c70142575c3e5854912aa08a48f8897301e6019c09e91eb0b79032e13482f10f361e7c22188090bda2cd2051c4e9089619c42f287a30245028600384e9057a52c41678cb9019501feb1180b88087028c349807f00be001c02184e90a0651940738a7f17125bec401880d08861c840509341000d028600382f7073604fa021c0a300be010c050831505d9028625a8aed0cce0af411489550a0624c42a180a1253902e619f8085030d028e0a2805e80ff4c8c02fc07f00be001c32d80a305e202e455f8ab70eda203c40e85af0d9230bc4c186790f9e17545d140b98146001c03f805f0afa196c15e811b000e0bc48db831527a630bc611830b0c1e2cc440a923b05120bb40328094814b3bec869919b0295028e03f8b1f05f601fc0f7805f000e299c9f182f71e7d024eabb82fb088d01fe02f800713d64f1c40184430b5e30bc8c08b1f062201fc55f830d01ea3d2a03fcc2f0506037203ec31700e5017e2748006808730fc00340178dde001a004c00700aa16ba003c009000e005c12a814500860764280917503e5005e003800909f213dc02f81d8800f002400b824d000e143c0f9809303b201f4abb93d3039a09c41a881c880fb001c00480170a0606d418a824d04aa11440d682230a9e29543ef866723360a5c0e7827703ed005e00480070a1e07cc04981d90c2606cc8d4801700fe0c3408c881522d601f203fc09303b206cc1868017000e002428182550622434c14b8f4a802f005c026c3110045005e00480070a06143c04983fd0012005c126809303b2073418580070a1e07cc28181bd0bee06b44f981d906164f4c09040178126076400480070a1e07cc30981b3235220548b581cd0616005c08d81cc800f024c0ec800908a2028c0f98613009a06cc0a28679061a46a412a8819102e1e4494c800709b2177c2eb83b9087e06f4159902f25c244340488155010a0c44124814d2c3d001e04981d9014607cc309804d036646a440a916b061a0464003807d839a005e13892f8800f046404981d9014607cc309804d036646a440d872b0012051412a830d02ea05ac0b4809101c207d40a2807f062209bc8709067000e485c0cf8331248e2da400b81b8809b0024126809303b2028c0f98451017213649ee83b9039a06f418585f7035a114426c83c50bae1744349831527a6029403e804c81730024126809303b2028c0f980b9035a04140e6830b2d6217dc3b681bd103a519409080fb038e0d9a082c0b9035a002434982c501ce0414a3281bd2b7e2e82082c2830126076406ec10701f502e6abb809303b207341858119049a4f4c0e483bd102a45ac1388080814745d40044093a62a002202fc51503e500d630b9590801300240fd8201049a02e40ec84ff006a0734185805f03924f4c8a59427035a0da42c796b12a821d9c0fb87a90f1e0b3c36b817680bf144c1264035840202e40ec84ff001207ec18a824f2aee4f740fa81c9035a047408f8109059e041401a81a502ee037425380a303e6187c04985cf0a6617ec10381bc806b0424167800903f64f7408f9577274a093c18a803500160cbca47829f2a324ee40319295175900d600481fb062a4f74100824f03ea047c0e48373048a55f401a861f2d0a017c02d81f3070e47041b78aa8820b06b427f824d020a47ac9808ab30345042600481b103f504160fb819303920b3c15785ad0de6512c84d82550f7e14143d296f103e502e6004939503f50026100828301720764b4f825509e60714b4f8255039a46dc00482ce82030c348bb8f0d0e4a1714ad640b981720804126817704ce0c3427f86bf01c619fc225866326ea072430c8101034a48343a992992d9a205c2e190da82031a0c33f81d50b1a07dc1b488950e3502e6186820109fe038c167824d0b7e1d643d6847b02ed00260d982c5040212a4004811b01c619fc05c847f06d20c1c30e8101035a07945b583ff0ece)) (q (ReplayFast.packedGroup 6 0x15cc29480c70156071c10f80010422000c00e814902e6031c2948015064608744a280d52d0e15cc52c806b2c2e1cf40448eb70396001c3148625000a00bc7658553143a44c42038ec5078e3afc01c8ec0803b05cc00080c70a520054191821d128a03540e3821f2d0e08442b98a592c2e007439e80ab1c56072c001800700d618a43128005005e38fc2a98a1d2262101c71c83c71c6600e471a401d800215cc29480c70111005600085730a52031c2fe80010ae614a4063887a802701340a981671c850006000808b0002007400981c70422085c10f80150ae6007c29b86510bae135c31e848506461f2c02a401f803a15cc0038013038e007410b80011352466c3834015803a004c0e38001002a466c00f82170ae61c1c003401f803a004c0e38211043e06d401286510bae102c2b14015802606d400e81c7043e084400f8015004b01cc36f8650802b007400981c70422087c0da801f000e009400a8516804b0074a5780830182046c04780c31dbe04c4770401f800e004c0e3801d042e00044d4401d800215d4000919b06ae052c00f801d03160dd402b8323010a04ac0c28833058e026c09d80f902aa072c6e18025038600ac03385190a0601d429b9531183a4c1c0c7869d1395019e1fe80668057466c0008a56803b000400e8356803f00041ab801f003b0074045401f8002466c0a5835703160dd402b8323010a04ac0c28833058e026c09d80f902aa072c6e18025003e14640038075000a101429b8697260e063c4e58c1c803f0c8c0da83bf09ae4fc43e5401d800215d400e8075181a54ea00ec0010aea094406280e5172e4fc42908097000e007408d8629146500760008097000e046c3148ff28027000400983571422466c2b981be80030074000801f01620074415401f803a03f400e965509a647a426a94850c7a190c00094d90ba2177c2eb945d04ca14fc328802b04c613c200ec01f00d20c9c003817d001614ec29c8087003a312ca8280a0803b007c03481c7000e05f400585030a7614e48cd93df28fa558c32a801d0ba2177c4cb8225000a15945764069803e004c281853b0a72021c005817d030e0c549ef8055000e1f2c034950509ad007e0da8087003e071c193819f0f9602440588d5501321054601812e813302440589505236e158a048c1eb064e46dc005927b16d201960328516803f06d49239217010e004c0038091032a4afc00f8b0507261034085809918ce3aec0b081571cbd02668db83151806030413e80c90236038c7bc4091800e06d48db800b0026030408d90050c52404a034ca430c522902009c0070132004c05f80ae80275a7c056808705ca01a435c809102f605f400582a90a7e004c3b981db25b608842b9938281230ac4305817b02fa01a4005808702de0b9427785030a76061c0518305015a1bb435c842104c21b6c40d872b29b20244094812d146a36aa048c16b02d202444fb86291da5028e3e580ac8143135c3e5800481330b9450894b10171025e040823c8117022c04c84d323d202840c5814711220c5cb2a80968133022c04c80a18ae615d201fc03f00090266a428257093a519cb1e826305f9025e8f480a704ad023e04086fb000d02062d780c1000e09e40af80810bce09a408d82ef04ea035c05e87f9100605bc15584430e320252040c6ed000d01fe04c800480fb09040f4406d83620512033c0db051d017e32980d080ab001400340098d560022029c1271ec901360b282ba80870f0c115403d83b6158200bc68d247d0026352810c800f002401e82830086001c00b969f07c5005e021800700120b7405440078012001c021805505dd002602180172586056400b804d000e010c00b803d00122f0c52782f725862fa418680e30506046491f90d300a6079c2b9819104824cdc5ca8613106e1a645f8405380864b0c5f4816f035e05f40bd8087106e1ae4210805e802f46dc00b8009007a0a0c021800700ce038c0298505160e2fa407884ff19b201b42a191991fca128422486c515a101b6135816f02360402029c03d0086001c5838be900a62e52033c00900862f0a029c23126dd005e060803d050608cc0048007002e3044617808f107d005e01e826b050608cc00480070cf2005c5fa80e309fe0bc441f811b2d6a0b34148876b02020a3415581a50e5605bc30f809502da0214048833f2706071a004c03d00120a0c0a2806680130a0c0a2807d001100f601e81b30086014c5839669036201b2029c043149e001c029807f06422fa203fc11b05ee1bbc04082ef0eda519440796fb16a5014e02180070a0614441a9403d808606cc029803d2c3602a2036c043015100f60d882bd0d0e00f418a806d00d205f400589550d6a04dc3e582f30aca328426b89971279014e029804305dd014e021805302b1019e021815880bf183c5f0404380be01fc03380070086137453f8175012d01fe0218067000e137405081b300fe55dc02f8a7f14060bd49ac880d0e42001c02184dd02ea04e408c80a2814301fc03380070086137405086ef14fe05d413380a3023204e438e87230e92203c188885722a20aac1098a028147010c0ba800709ba48b4052832700450286033800700861bbc9aa800680ff019c02185190181019e03391b7059d01f6039831312361a0416d84510a220e1435d849f08460e8a033c0430df2) (q (ReplayFast.packedGroup 6 0xce0e2802b012600cc043800f0062002c0fa830501be067c06786b905c65674aac811f006a00e400a807b0b2a3c8201cc1f5010e002c06782e3023e024c0e2968516d200340324035839e516c01e9685048900ce046830d03a500c610c830d044d00be2b9953b154900ae0d88054804b06c40024021860a0082007c69700a90036011800902fa003c00640178a060062007d5572862002c9084009804a005c012853b00aa003c00488612381002629d802500aa003c00480b8804b140cabc853b004a02e498580d9004d009628195790a76000caf08055004a075a00ed30b0c8e00c4312805e801f0214007801785a20002007d5790a6e001c00789810d72189414a801c801f23c4af08017143a0f6c1ef852d0a0601ac266913108260d340078647017100a6a4485488037154c2a4400d8052000400c952b0a063284ace80152aca046400385390a7605bc2838005001605ec0be80870d72163c21094330066010c18f896b000a2954188949b005618a4006801b0d3e0114104402b805e0824089803500fa090401581aa806b286c02c403395ee013a017cf5f1eba11747a740298002008c193922c8033001c0148015006600140be80b70002021c35c87cb003200b4ace8ca12aca0c44005856d006a059c0b2802e806b01bc3148f60806700140368000805300a403f8006805300a401680150cca1512014c5430052062ca4480ab005300b4a858542802b0154282802d002a00a401a813523320afc5364029806a12f425f85050002005401995b30051005600a95a0806b0054024403388720e743e28300802b005425a80b6802b021c3e591988027004c00a402f9c9e18a4722402d805a2014000402d86220002012c1b10001004e0098024804f17f443d4025809a392c0a88f92802b00543bd401f8f2a59fc3c5401dac223c640998eea802f07bc00040158ea218ba001c2fb0003005c00a8003064e0074000959d00f63cfa00ec015002e0c6405740198a760ebc5468440802f000c00a80012b3a0a04038800b064e05f418a8795002e0aa40f58007003254ac4a289972a2e180c06a84d10a765b9c2b3865480334e2c11096991041005e0058071003214ec00b8f4080333c6400386291e75005e71781631d750056001801700f6000c00a81c700160004043828100e2006400f93890bae1344aba864b0c86251415182d6803300040018071002a021c14080550a0632840be817b033e002c00e4017800600540cf800b010e0004140801702f605f403880190a060154650801d84521ae421084870206091200cc01f0032017475581611fc9005e00180012b3a0a0400b81b5003a007c00c805d1ed5007e65080cd08a2067200ed5652daa0efc06a84d0802f000404780032b3a00847a5401581be000e0018001002a02e412d89e4802b0054001833a802b000c0008959002a00044a285730a5201ac063808500060a0405c80251afe007c0038005003a44c42e540158002031c00b84cf010a000c05c802525b600540018001018e15cc2948945000e00742ae8a1c804b00042b98529018e251404280032bc2009400e8006804b000400180c7003f02e400ac01500a900764c0801d10a202242c0401da61e25fc3138a88802f0214000800301720a540038001000602e406c8005002a19842b98876802b1aac35280e880070004003801d003e009400a8027002e001c0138025003e007400180010a360a4ca858a94802f025c0408243000a02ac96e8079002e08fc305802d23fe032200bc6bb062e005a013c025003e031400e800700060004b6a80d509a2100c5ad4015804a007400180150001009600f801d000606d4012808f0042579a012c01d003e0314001800113ea06d426784cd000e071cb0b86290c4a26444b7802505262ec4a8785530a2e003c07b829d081601dc01a820d07020ed429540258006000400e8007003e03144fa8629132255e408a803306462e1404e81b5038e07f41728053045203bc8db86210c4a0c1404780c102be030c134959f0cc61da43b392ab0e925bf40138273072a12ac252855b01921f8412c401f803a001c00181c703fa0004b0b8281003e009401795790a0614dc08a95312772014c0198aa901fe049400283910646021435c8b85013a27d413988a30ace22b2017c0b5152a01fc9dc4025800e018402d802502220012012c063003e007400381c70002133428185050a6e5054002834701e648fc08b401f800e152400f84bf00090056af392d1002a05940a996d91d61007e0e38003000e00744c880050c524b3c02089f4803b434c000401588f2579a001c01d00025a1c00180c71dd5000e0e38211043e173c00380012c2e071c294857304225a1c10f894501aa031c00a8323003a007c00186df004a00bc28195312a3e1522017c1b50a2e1ecc149852105de034c0234025800e00040e385290ae60844b43821f128a035400a8323003a007c00186df004a06d428b82931805009600380012c2e071c294857304225a1c10f894501aa031c00a8323043a007410d81a117ca007c00186df0c0e20cc52c81fd062a009404f854920fe49ac2a9906b0d2a504c2e340258a060004294806b018e046429b9131008e00940158bc901c63ac2015c6ed1e1a00ea012c1ab0dda2ac200fc4a3003e207c3148006803f26240c1401d8002) (ReplayFast.packedGroup 4 0x83110046000c003800b04f6001403d8f4a800f0034011802b0012008c00390d3004d001e011800d04f6001a006c003018a008c002825b03ea55349f18ae280134d8432c40038032003c006802b00460064281923f000a000c02d91c103ce15cc01340038046003c0048003000a555c13d95e68013097412f8008801f0bfc0c380ed00a9001e002857303cd001600380250026097c12e800b03ea0c1400282df003602540049466800b004c12f825d060a001401180098016001c0078009007d003e005811100a90016009825b000e003c0e283050dda001415380108027015400b801303ea0c1400a801f05ca0714008401383ea0c1400982df0679006e91f93808027071400b8015002606d417283050021004e00b802d002a000c0fa8305012a09ec16f80132a12006c9684015802a006200dc15302ca3ac200ac0170a06006c0018305067a02ec00e95c9002a008c976827b2aae049200ec305067a140c00382c100a2008c16991c1023e191c017801c8037005c1828019001b000c00a80232aca003200bc30505fd003e182803500a20714015800f006200cc01b8021002e008c08f82d30012006c2a492cf0052001c25f804b005e00741744033806600d600c8021838a00ac00780210061)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35419 : (runProg 6 (evenMask 217) (s35419,get4 s35419 0) p35419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h10 h14 h15 h64 h78 h79 h87 h90 h96 h106 h109 h110 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35419 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,Z7323,(R u1 Z6 1)⟩,⟨Z1088,(R Z5188 u120 120),Z1088,Z1088⟩,⟨Z2004,Z5804,Z2004,Z2004⟩,⟨(R u117 Z2788 117),Z6842,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z248 14),Z4376,(R Z7479 u110 110),(R u14 Z248 14)⟩,⟨(R Z1313 u10 10),(R Z5415 u90 90),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2215,Z6034,Z2215,Z2215⟩,⟨(R u121 Z3026 121),Z6976,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4594,(R Z7772 u110 110),(R u4 Z566 4)⟩,⟨(R u96 Z1541 96),(R Z5544 u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u15 Z2421 15),Z6314,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3331,(R Z7084 u10 10),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),(R Z5079 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z5700,Z1813,Z1813⟩,⟨Z2649,Z6682,Z2649,Z2649⟩,⟨Z3671,Z7183,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4130,Z7367,(R u65 Z33 65)⟩,⟨Z1123,(R Z5331 u90 90),Z1123,Z1123⟩,⟨Z2028,Z5842,Z2028,Z2028⟩,⟨(R u64 Z2874 64),(R Z6879 u110 110),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4418,(R Z7601 u110 110),(R u4 Z341 4)⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,⟨Z2242,(R Z6102 u10 10),Z2242,Z2242⟩,⟨Z3076,Z7019,Z3076,Z3076⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4657 u120 120),(R Z7812 u110 110),(R (R Z646 u78 78) u79 79)⟩,⟨(R u87 Z1597 87),Z5569,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u64 Z2464 64),Z6402,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3456,(R (R Z7114 u10 10) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R Z915 u90 90),Z5103,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1851 68),Z5724,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,(R Z6739 u10 10),Z2694,Z2694⟩,⟨Z3712,Z7206,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4186,(R Z7419 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1172 87),(R Z5364 u90 90),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2079 u120 120),(R Z5858 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2936 121),Z6901,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4510,Z7692,(R u68 Z379 68)⟩,⟨(R u96 Z1439 96),Z5491,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2289 u106 106),Z6170,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7046 u10 10),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4694 u120 120),(R Z7843 u110 110),(R u15 Z706 15)⟩,⟨(R u1 Z1663 1),Z5586,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u110 110),Z6494,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3548,(R Z7134 u10 10),Z3548,Z3548⟩⟩,⟨⟨(R u4 Z978 4),(R Z5134 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),(R Z5756 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z6761,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3776,Z7254,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4322,Z7455,(R u68 Z171 68)⟩,⟨(R u96 Z1219 96),(R Z5389 u90 90),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2158 u10 10),(R Z5958 u10 10),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u57 Z2955 57),Z6923,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,(R Z4554 u106 106),Z7738,Z493⟩,⟨(R Z1498 u125 125),Z5508,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u14 Z2363 14),Z6238,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7064 u10 10) u110 110),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4719 u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1761,(R Z5676 u120 120),Z1761,Z1761⟩,⟨Z2599,Z6594,Z2599,Z2599⟩,⟨Z3586,(R Z7160 u10 10),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5161 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1971 u110 110),(R (R Z5779 u106 106) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6788,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3808,Z7280,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R Z7339 u110 110),(R u65 Z21 65)⟩,⟨Z1101,Z5192,Z1101,Z1101⟩,⟨Z2010,Z5808,Z2010,Z2010⟩,⟨(R u53 Z2807 53),(R Z6852 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4384 u106 106),Z7486,(R Z276 u78 78)⟩,⟨Z1349,(R Z5421 u106 106),Z1349,Z1349⟩,⟨Z2221,Z6050,Z2221,Z2221⟩,⟨(R u121 Z3036 121),Z6992,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4606 u120 120),Z7782,(R u68 Z581 68)⟩,⟨Z1566,(R Z5548 u106 106),Z1566,Z1566⟩,⟨Z2432,Z6330,Z2432,Z2432⟩,⟨Z3351,(R Z7088 u10 10),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z849 65),(R Z5085 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5704 u120 120),Z1817,Z1817⟩,⟨Z2662,Z6715,Z2662,Z2662⟩,⟨Z3677,Z7188,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4148,Z7380,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1127,(R (R Z5336 u90 90) u120 120),Z1127,Z1127⟩,⟨Z2033,Z5846,Z2033,Z2033⟩,⟨(R u64 Z2879 64),(R Z6887 u10 10),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4474 u106 106),Z7646,(R u4 Z351 4)⟩,⟨Z1393,(R Z5467 u106 106),Z1393,Z1393⟩,⟨Z2248,(R Z6122 u10 10),Z2248,Z2248⟩,⟨Z3092,Z7028,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z660 14),Z4666,Z7820,(R u14 Z660 14)⟩,⟨(R u96 Z1637 96),(R Z5573 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u64 Z2468 64),Z6418,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3464,(R Z7119 u10 10),Z3464,Z3464⟩⟩,⟨⟨(R Z940 u23 23),Z5108,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1859 68),Z5737,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2706,(R Z6743 u10 10),Z2706,Z2706⟩,⟨Z3719,Z7229,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4270 u90 90),Z7428,(R u4 Z158 4)⟩,⟨(R u87 Z1178 87),(R Z5370 u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z6907,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4518,Z7700,(R u65 Z421 65)⟩,⟨Z1470,(R Z5495 u120 120),Z1470,Z1470⟩,⟨Z2293,Z6186,Z2293,Z2293⟩,⟨Z3183,(R Z7050 u10 10),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z710 15),Z4702,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1698 65),Z5661,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6514,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3566,(R Z7140 u10 10),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z986 4),Z5141,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,(R Z5760 u106 106),Z1935,Z1935⟩,⟨(R u53 Z2735 53),Z6769,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3783,Z7260,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4334,Z7459,(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5400 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u10 10),Z5974,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u121 Z2977 121),(R Z6928 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z535,(R Z4566 u106 106),(R Z7750 u110 110),Z535⟩,⟨(R u14 Z1506 14),Z5525,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u14 Z2367 14),Z6254,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3263 u125 125),(R Z7069 u10 10),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u15 Z728 15),Z4723,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5687,Z1765,Z1765⟩,⟨Z2607,Z6630,Z2607,Z2607⟩,⟨Z3594,(R Z7165 u10 10),Z3594,Z3594⟩⟩,⟨⟨(R u53 Z1043 53),Z5173,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1975 u110 110),(R (R Z5785 u106 106) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2756 53),Z6797,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3833,Z7295,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7353,(R u65 Z25 65)⟩,⟨Z1110,(R Z5318 u90 90),Z1110,Z1110⟩,⟨Z2018,(R Z5813 u120 120),Z2018,Z2018⟩,⟨(R u53 Z2818 53),(R Z6859 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z281,Z4398,Z7540,Z281⟩,⟨Z1367,(R Z5444 u106 106),Z1367,Z1367⟩,⟨Z2233,Z6066,Z2233,Z2233⟩,⟨(R u121 Z3040 121),Z7002,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4613,Z7788,(R u68 Z589 68)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5553,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u109 Z2439 109),Z6350,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3422,(R Z7092 u10 10),Z3422,Z3422⟩⟩,⟨⟨Z879,Z5090,Z879,Z879⟩,⟨(R u4 Z1827 4),(R Z5710 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,(R Z6731 u10 10),Z2667,Z2667⟩,⟨Z3684,Z7192,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4166,(R Z7388 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1158 87),(R (R Z5353 u90 90) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2056,Z5850,Z2056,Z2056⟩,⟨(R u57 Z2922 57),(R Z6892 u10 10),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4488,Z7661,(R u68 Z365 68)⟩,⟨Z1409,(R Z5472 u106 106),Z1409,Z1409⟩,⟨Z2267,(R Z6138 u10 10),Z2267,Z2267⟩,⟨(R Z3099 u128 128),(R Z7038 u10 10),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z667 14),Z4674,Z7825,(R u14 Z667 14)⟩,⟨(R u96 Z1644 96),Z5578,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u64 Z2473 64),(R Z6434 u110 110),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3495,(R Z7125 u10 10),Z3495,Z3495⟩⟩,⟨⟨(R u87 Z954 87),Z5112,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1864 68),(R Z5747 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2715 u120 120),Z6748,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3725,Z7242,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4288 u90 90),Z7435,(R u68 Z163 68)⟩,⟨Z1182,(R (R Z5379 u90 90) u106 106),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5866,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2947 57),Z6912,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4530,Z7713,(R u65 Z428 65)⟩,⟨Z1476,(R Z5499 u120 120),Z1476,Z1476⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6206,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R (R (R Z3208 u110 110) u125 125) u128 128),(R Z7055 u10 10),(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4710 u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1723,(R Z5667 u106 106),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6546,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3572,(R (R Z7148 u10 10) u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5150 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,(R Z5771 u106 106),Z1945,Z1945⟩,⟨(R u117 Z2740 117),(R Z6775 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3789,Z7266,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4356 u120 120),Z7468,(R u65 Z212 65)⟩,⟨(R u121 Z1277 121),(R Z5405 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z5994,Z2196,Z2196⟩,⟨(R u57 Z3002 57),Z6936,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4575 u106 106) u120 120),(R Z7755 u110 110),(R Z544 u79 79)⟩,⟨(R u14 Z1510 14),Z5529,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2406,Z6270,Z2406,Z2406⟩,⟨(R u64 Z3269 64),(R Z7073 u10 10),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4729,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1787,Z5691,Z1787,Z1787⟩,⟨Z2613,Z6646,Z2613,Z2613⟩,⟨Z3620,Z7173,Z3620,Z3620⟩⟩,⟨⟨(R u117 Z1059 117),Z5177,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,Z5796,Z1984,Z1984⟩,⟨(R u53 Z2760 53),Z6809,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3840,Z7300,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,Z7359,(R u65 Z29 65)⟩,⟨Z1117,(R Z5324 u90 90),Z1117,Z1117⟩,⟨Z2024,Z5838,Z2024,Z2024⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6870 u110 110),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z334,(R Z4408 u120 120),Z7558,Z334⟩,⟨Z1376,Z5449,Z1376,Z1376⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨(R u64 Z3069 64),Z7006,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z599,Z4620,(R Z7799 u110 110),Z599⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5558,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2454,Z6374,Z2454,Z2454⟩,⟨Z3451,(R Z7108 u10 10),Z3451,Z3451⟩⟩,⟨⟨Z888,(R Z5098 u120 120),Z888,Z888⟩,⟨(R u4 Z1836 4),Z5719,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,(R Z6735 u10 10),Z2677,Z2677⟩,⟨Z3694,Z7197,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4174 u120 120),Z7400,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1163 87),(R (R Z5359 u90 90) u120 120),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2065,Z5854,Z2065,Z2065⟩,⟨(R u121 Z2930 121),(R Z6896 u10 10),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4500 u120 120),(R Z7682 u110 110),(R u68 Z372 68)⟩,⟨(R u96 Z1425 96),Z5478,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2276,(R (R Z6153 u10 10) u110 110),Z2276,Z2276⟩,⟨(R Z3103 u128 128),(R Z7042 u10 10),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 (R Z675 u10 10) 14),Z4684,Z7834,(R u14 (R Z675 u10 10) 14)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5582 u120 120),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2487,Z6474,Z2487,Z2487⟩,⟨Z3530,(R Z7130 u10 10),Z3530,Z3530⟩⟩,⟨⟨Z967,Z5129,Z967,Z967⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5751,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2721 53),Z6755,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3756,Z7250,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4304 u90 90),Z7448,(R u68 Z167 68)⟩,⟨(R u87 Z1209 87),(R Z5384 u90 90),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5870 u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2951 57),Z6917,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4546,Z7730,(R (R Z487 u78 78) u90 90)⟩,⟨Z1487,(R Z5504 u120 120),Z1487,Z1487⟩,⟨(R (R u109 Z2347 109) u125 125),Z6221,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u64 Z3221 64),(R Z7059 u10 10),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4715 u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1735,(R Z5671 u106 106),Z1735,Z1735⟩,⟨Z2576,Z6581,Z2576,Z2576⟩,⟨Z3578,(R (R Z7154 u10 10) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5155 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1950,(R (R Z5775 u106 106) u120 120),Z1950,Z1950⟩,⟨(R u117 Z2745 117),Z6782,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3801,(R Z7274 u110 110),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4364,Z7474,(R u65 Z219 65)⟩,⟨Z1293,(R Z5411 u90 90),Z1293,Z1293⟩,⟨Z2210,(R Z6014 u110 110),Z2210,Z2210⟩,⟨(R u57 Z3012 57),Z6943,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4582 u106 106),Z7761,(R u4 Z554 4)⟩,⟨(R u14 Z1520 14),Z5537,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u15 Z2411 15),Z6294,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3276 64),(R Z7077 u10 10),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u14 Z773 14),(R Z5073 u90 90),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1797,Z5695,Z1797,Z1797⟩,⟨Z2639,Z6666,Z2639,Z2639⟩,⟨Z3642,Z7178,Z3642,Z3642⟩⟩,⟨⟨(R u117 Z1067 117),Z5182,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1998,Z5800,Z1998,Z1998⟩,⟨(R u117 Z2784 117),(R Z6825 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3861,Z7304,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R Z7328 u110 110),(R u1 Z15 1)⟩,⟨Z1090,(R Z5189 u120 120),Z1090,Z1090⟩,⟨Z2007,Z5805,Z2007,Z2007⟩,⟨(R u117 Z2789 117),Z6843,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z264,Z4378,Z7480,Z264⟩,⟨Z1341,(R Z5416 u90 90),Z1341,Z1341⟩,⟨Z2216,Z6038,Z2216,Z2216⟩,⟨(R u121 Z3027 121),(R Z6978 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4596,Z7776,(R u68 Z574 68)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5545 u106 106),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u109 Z2428 109),Z6318,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3333,(R Z7085 u10 10),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z840 65),(R Z5081 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z5701,Z1814,Z1814⟩,⟨Z2659,(R Z6690 u110 110),Z2659,Z2659⟩,⟨Z3672,(R Z7184 u110 110),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,Z7368,(R u65 Z34 65)⟩,⟨Z1124,(R Z5333 u90 90),Z1124,Z1124⟩,⟨Z2029,(R Z5843 u120 120),Z2029,Z2029⟩,⟨(R u64 Z2876 64),(R Z6884 u10 10),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4420,Z7613,(R u4 Z345 4)⟩,⟨Z1390,(R Z5460 u120 120),Z1390,Z1390⟩,⟨Z2243,(R Z6106 u10 10),Z2243,Z2243⟩,⟨Z3086,(R Z7023 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u14 Z654 14),(R Z4658 u120 120),Z7815,(R u14 Z654 14)⟩,⟨(R u96 Z1633 96),Z5570,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2465,Z6406,Z2465,Z2465⟩,⟨Z3458,(R Z7115 u10 10),Z3458,Z3458⟩⟩,⟨⟨(R Z916 u90 90),Z5104,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u68 Z1853 68),(R Z5734 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,(R Z6740 u10 10),Z2695,Z2695⟩,⟨Z3713,(R Z7223 u110 110),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4254 u90 90),Z7423,(R u4 Z152 4)⟩,⟨(R u87 Z1174 87),(R Z5366 u90 90),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2080 u120 120),(R Z5859 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2937 121),Z6902,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4512,(R Z7693 u110 110),(R u1 Z398 1)⟩,⟨(R Z1444 u90 90),Z5492,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2290 u106 106),Z6174,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3158,(R Z7047 u10 10),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z707 15),(R Z4696 u120 120),(R Z7844 u110 110),(R u15 Z707 15)⟩,⟨(R u65 Z1689 65),Z5656,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6498,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3550,(R Z7135 u10 10),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z980 4),Z5135,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5757 u106 106) u120 120),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2726 53),Z6764,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3778,Z7255,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4326,Z7456,(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),(R Z5397 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2159 u10 10),Z5962,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u57 Z2956 57),Z6925,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4556 u106 106),Z7739,(R u15 Z512 15)⟩,⟨(R Z1499 u125 125),Z5521,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u14 Z2364 14),Z6242,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7065 u10 10),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4720 u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1762 u106 106),Z5677,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,Z6602,Z2600,Z2600⟩,⟨Z3589,(R Z7161 u10 10),Z3589,Z3589⟩⟩,⟨⟨Z1023,Z5162,Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R Z5780 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2753,(R Z6789 u110 110),Z2753,Z2753⟩,⟨Z3823,(R Z7283 u110 110),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7340,(R u65 Z22 65)⟩,⟨Z1104,(R Z5313 u90 90),Z1104,Z1104⟩,⟨Z2011,Z5809,Z2011,Z2011⟩,⟨(R u53 Z2808 53),Z6853,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z277,Z4386,(R Z7508 u110 110),Z277⟩,⟨Z1358,Z5424,Z1358,Z1358⟩,⟨Z2222,Z6054,Z2222,Z2222⟩,⟨(R u121 Z3037 121),Z6995,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4608 u120 120),(R Z7783 u110 110),(R u68 Z583 68)⟩,⟨(R u15 Z1569 15),(R Z5549 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2433,(R Z6334 u110 110),Z2433,Z2433⟩,⟨Z3355,(R Z7089 u10 10),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),(R Z5086 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨Z2663,Z6716,Z2663,Z2663⟩,⟨Z3680,Z7189,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4150 u106 106),Z7383,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1128,(R Z5337 u90 90),Z1128,Z1128⟩,⟨Z2038,(R Z5847 u120 120),Z2038,Z2038⟩,⟨Z2882,(R Z6889 u10 10),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z352 4),(R Z4476 u106 106),(R Z7648 u110 110),(R u4 Z352 4)⟩,⟨Z1394,(R Z5468 u106 106),Z1394,Z1394⟩,⟨Z2253,(R Z6126 u10 10),Z2253,Z2253⟩,⟨Z3093,(R Z7031 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u14 Z661 14),Z4668,Z7821,(R u14 Z661 14)⟩,⟨(R u96 Z1638 96),Z5574,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2470 64),Z6422,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3465,(R Z7122 u10 10),Z3465,Z3465⟩⟩,⟨⟨Z941,Z5109,Z941,Z941⟩,⟨(R u68 Z1860 68),(R Z5739 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2707,(R (R Z6744 u10 10) u110 110),Z2707,Z2707⟩,⟨Z3721,(R Z7234 u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4272 u90 90),(R Z7430 u110 110),(R u68 Z160 68)⟩,⟨(R u87 Z1179 87),(R (R Z5373 u90 90) u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 Z2086 57),(R Z5863 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),Z6908,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4520,(R Z7701 u110 110),(R u65 Z422 65)⟩,⟨Z1471,Z5496,Z1471,Z1471⟩,⟨(R Z2294 u106 106),Z6190,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R (R Z3205 u110 110) u125 125) u128 128),(R Z7051 u10 10),(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4704,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1700 65),Z5662,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3568,(R (R Z7141 u10 10) u110 110),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z987 4),Z5142,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R Z5768 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2736 53),Z6770,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3784,(R Z7261 u110 110),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4346,Z7461,(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),(R Z5401 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨Z2999,Z6929,Z2999,Z2999⟩⟩,⟨⟨(R Z540 u79 79),(R Z4572 u106 106),Z7751,(R Z540 u79 79)⟩,⟨Z1507,Z5526,Z1507,Z1507⟩,⟨(R u14 Z2368 14),Z6258,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u64 Z3265 64),(R Z7070 u10 10),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u15 Z729 15),Z4724,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1770,Z5688,Z1770,Z1770⟩,⟨Z2608,Z6634,Z2608,Z2608⟩,⟨Z3595,(R (R Z7167 u10 10) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5174 u120 120),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z1976 u110 110),(R Z5786 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2757 53),Z6798,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3835,Z7296,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,Z7356,(R u65 Z26 65)⟩,⟨Z1113,(R Z5320 u90 90),Z1113,Z1113⟩,⟨Z2020,Z5814,Z2020,Z2020⟩,⟨(R u53 Z2820 53),Z6860,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u87 Z317 87),Z4400,Z7541,(R u87 Z317 87)⟩,⟨Z1370,Z5445,Z1370,Z1370⟩,⟨Z2234,Z6070,Z2234,Z2234⟩,⟨(R u121 Z3041 121),Z7003,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4614,Z7789,(R u68 Z590 68)⟩,⟨(R u96 Z1583 96),Z5554,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u109 Z2441 109),Z6354,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3427,(R Z7093 u10 10),Z3427,Z3427⟩⟩,⟨⟨Z882,(R Z5092 u106 106),Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z5711 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R Z6732 u10 10),Z2668,Z2668⟩,⟨Z3686,Z7193,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4167,(R Z7392 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1160 87),(R Z5354 u90 90),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2057,Z5851,Z2057,Z2057⟩,⟨(R u57 Z2927 57),(R Z6893 u10 10),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4490,(R Z7663 u110 110),(R u68 Z366 68)⟩,⟨Z1410,Z5474,Z1410,Z1410⟩,⟨Z2273,(R Z6142 u10 10),Z2273,Z2273⟩,⟨(R Z3100 u128 128),(R Z7039 u10 10),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z668 14),Z4676,(R Z7827 u110 110),(R u14 Z668 14)⟩,⟨(R u96 Z1646 96),Z5579,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u64 Z2474 64),Z6442,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3503,(R Z7126 u10 10),Z3503,Z3503⟩⟩,⟨⟨(R u87 Z956 87),Z5113,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1874 53),(R Z5748 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2716,Z6749,Z2716,Z2716⟩,⟨Z3727,(R Z7244 u110 110),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4298 u90 90) u120 120),Z7439,(R u68 Z164 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5380 u90 90) u106 106),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u121 Z2123 121),Z5867,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R Z6913 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4538 u120 120),Z7715,(R u65 Z430 65)⟩,⟨Z1479,Z5500,Z1479,Z1479⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6210,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R (R Z3209 u110 110) u125 125),(R Z7056 u10 10),(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4712 u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1726,(R (R Z5668 u106 106) u120 120),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6550,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3574,(R Z7149 u10 10),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5151 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1946,(R Z5772 u106 106),Z1946,Z1946⟩,⟨(R u117 Z2741 117),Z6776,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3791,(R Z7268 u110 110),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4358,Z7469,(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),(R Z5407 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z6937,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4576 u106 106) u120 120),Z7757,(R Z545 u79 79)⟩,⟨(R u14 Z1517 14),Z5531,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u15 Z2408 15),(R Z6278 u110 110),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 Z3270 64),(R Z7074 u10 10),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4730,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1788,Z5692,Z1788,Z1788⟩,⟨Z2623,Z6654,Z2623,Z2623⟩,⟨Z3637,Z7175,Z3637,Z3637⟩⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R Z5179 u120 120),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1986,Z5797,Z1986,Z1986⟩,⟨(R u53 Z2761 53),(R Z6814 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3841,Z7301,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,Z7364,(R u65 Z30 65)⟩,⟨Z1119,(R Z5326 u90 90),Z1119,Z1119⟩,⟨Z2025,(R Z5839 u120 120),Z2025,Z2025⟩,⟨(R u117 Z2846 117),Z6871,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4410,Z7564,(R u4 Z335 4)⟩,⟨Z1377,(R Z5450 u120 120),Z1377,Z1377⟩,⟨Z2239,Z6090,Z2239,Z2239⟩,⟨(R u64 Z3070 64),Z7007,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4650,Z7801,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u87 Z1590 87),Z5566,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u64 Z2457 64),Z6378,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3452,(R Z7109 u10 10),Z3452,Z3452⟩⟩,⟨⟨(R Z911 u90 90),Z5099,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1837 4),Z5720,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,(R Z6736 u10 10),Z2680,Z2680⟩,⟨Z3707,(R Z7198 u110 110),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4176 u120 120),Z7401,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1164 87),(R Z5360 u90 90),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2067,Z5855,Z2067,Z2067⟩,⟨(R u121 Z2932 121),(R (R Z6897 u10 10) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4504,(R Z7683 u110 110),(R u68 Z373 68)⟩,⟨(R u96 Z1426 96),Z5488,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2278,(R (R Z6154 u10 10) u110 110),Z2278,Z2278⟩,⟨(R Z3104 u128 128),(R Z7043 u10 10),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z676 14),Z4686,(R Z7837 u110 110),(R u14 Z676 14)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5583 u120 120),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2489,(R Z6478 u110 110),Z2489,Z2489⟩,⟨Z3531,(R Z7131 u10 10),Z3531,Z3531⟩⟩,⟨⟨Z970,Z5131,Z970,Z970⟩,⟨(R u117 Z1907 117),Z5752,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z6756,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3760,Z7251,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4306 u90 90),(R Z7449 u110 110),(R u68 Z168 68)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z5386 u90 90) u120 120),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2138,(R Z5871 u120 120),Z2138,Z2138⟩,⟨(R u57 Z2952 57),Z6920,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4548,Z7733,(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1495 u125 125),(R Z5505 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2359,Z6222,Z2359,Z2359⟩,⟨Z3237,(R Z7060 u10 10),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z719 15),(R Z4716 u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1744,Z5673,Z1744,Z1744⟩,⟨Z2581,Z6582,Z2581,Z2581⟩,⟨Z3579,(R Z7155 u10 10),Z3579,Z3579⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5156 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,(R Z5776 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z6783,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3803,Z7275,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z225,Z4366,(R Z7475 u110 110),Z225⟩,⟨Z1299,(R (R Z5412 u90 90) u120 120),Z1299,Z1299⟩,⟨Z2212,Z6018,Z2212,Z2212⟩,⟨(R u57 Z3013 57),Z6944,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4584 u106 106),(R Z7763 u110 110),(R u4 Z555 4)⟩,⟨(R u96 Z1528 96),(R Z5538 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2418,Z6298,Z2418,Z2418⟩,⟨(R u64 Z3278 64),(R (R Z7078 u10 10) u110 110),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z5074 u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1802,Z5697,Z1802,Z1802⟩,⟨Z2645,(R Z6673 u110 110),Z2645,Z2645⟩,⟨Z3645,Z7179,Z3645,Z3645⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5183 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,Z5801,Z2001,Z2001⟩,⟨(R u117 Z2785 117),Z6830,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3862,Z7310,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7333,(R u1 Z18 1)⟩,⟨Z1098,Z5190,Z1098,Z1098⟩,⟨Z2008,Z5806,Z2008,Z2008⟩,⟨(R Z2805 u120 120),(R Z6844 u110 110),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z270,Z4380,(R Z7483 u110 110),Z270⟩,⟨Z1346,(R Z5417 u90 90),Z1346,Z1346⟩,⟨Z2219,Z6042,Z2219,Z2219⟩,⟨(R u121 Z3028 121),Z6979,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4600,Z7777,(R u68 Z577 68)⟩,⟨Z1553,(R Z5546 u106 106),Z1553,Z1553⟩,⟨(R u109 Z2429 109),Z6322,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3337,(R Z7086 u10 10),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z843 65),(R Z5082 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z5702 u120 120),Z1815,Z1815⟩,⟨Z2660,(R Z6694 u110 110),Z2660,Z2660⟩,⟨Z3674,Z7185,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4142,(R Z7373 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1125,(R Z5334 u90 90),Z1125,Z1125⟩,⟨Z2030,Z5844,Z2030,Z2030⟩,⟨(R u64 Z2877 64),(R Z6885 u10 10),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4470,(R Z7619 u110 110),(R u4 Z346 4)⟩,⟨Z1391,(R Z5464 u106 106),Z1391,Z1391⟩,⟨Z2244,(R Z6110 u10 10),Z2244,Z2244⟩,⟨Z3087,Z7024,Z3087,Z3087⟩⟩,⟨⟨(R u14 Z655 14),(R Z4659 u120 120),Z7818,(R u14 Z655 14)⟩,⟨(R u96 Z1634 96),Z5571,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u64 Z2466 64),Z6410,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3462,(R Z7116 u10 10),Z3462,Z3462⟩⟩,⟨⟨Z917,(R Z5105 u106 106),Z917,Z917⟩,⟨(R u68 Z1854 68),Z5735,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,(R Z6741 u10 10),Z2700,Z2700⟩,⟨Z3716,Z7227,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4258 u90 90),Z7424,(R u4 Z153 4)⟩,⟨(R u87 Z1176 87),(R Z5367 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2081 u120 120),Z5860,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2938 121),Z6905,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4514 u106 106),Z7694,(R u65 Z415 65)⟩,⟨Z1447,Z5493,Z1447,Z1447⟩,⟨(R Z2291 u106 106),Z6178,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3170 64),(R Z7048 u10 10),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4698,Z7846,(R u15 Z708 15)⟩,⟨(R u65 Z1692 65),(R Z5659 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6502,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3563,(R Z7137 u10 10),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z982 4),Z5137,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5758 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2729 53),Z6767,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3780,Z7258,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4330 u106 106),(R Z7457 u110 110),(R u68 Z173 68)⟩,⟨Z1235,(R Z5398 u90 90),Z1235,Z1235⟩,⟨(R Z2160 u10 10),Z5966,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z2973 121),Z6926,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z517,(R Z4562 u106 106),(R Z7744 u110 110),Z517⟩,⟨Z1500,(R Z5522 u106 106),Z1500,Z1500⟩,⟨Z2365,Z6246,Z2365,Z2365⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7066 u10 10),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z724 15),Z4721,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1763 u106 106),Z5678,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2601,Z6606,Z2601,Z2601⟩,⟨Z3591,(R (R Z7163 u10 10) u110 110),Z3591,Z3591⟩⟩,⟨⟨(R u53 Z1032 53),Z5164,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,(R (R Z5783 u106 106) u120 120),Z1973,Z1973⟩,⟨(R u53 Z2754 53),Z6790,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3829,(R Z7287 u110 110),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7344,(R u65 Z23 65)⟩,⟨Z1107,(R Z5315 u90 90),Z1107,Z1107⟩,⟨Z2012,(R Z5811 u120 120),Z2012,Z2012⟩,⟨(R u53 Z2809 53),Z6856,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4388,Z7522,(R Z279 u78 78)⟩,⟨Z1364,(R Z5427 u120 120),Z1364,Z1364⟩,⟨Z2224,Z6058,Z2224,Z2224⟩,⟨(R u121 Z3038 121),(R Z6997 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4610,Z7784,(R u68 Z586 68)⟩,⟨(R u15 Z1572 15),(R Z5550 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2435,Z6338,Z2435,Z2435⟩,⟨Z3357,(R Z7090 u10 10),Z3357,Z3357⟩⟩,⟨⟨Z859,(R Z5087 u90 90),Z859,Z859⟩,⟨(R u4 Z1822 4),Z5706,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6719,Z2665,Z2665⟩,⟨Z3682,Z7190,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4154,(R Z7384 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1156 87),(R Z5338 u90 90),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2044,(R Z5848 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2917 57),(R Z6890 u10 10),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4478,Z7650,(R u4 Z353 4)⟩,⟨Z1396,(R (R Z5469 u106 106) u120 120),Z1396,Z1396⟩,⟨Z2254,(R Z6130 u10 10),Z2254,Z2254⟩,⟨Z3094,Z7034,Z3094,Z3094⟩⟩,⟨⟨(R u14 Z662 14),Z4670,(R Z7823 u110 110),(R u14 Z662 14)⟩,⟨(R u96 Z1640 96),Z5576,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2471 64),Z6426,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3467,(R Z7123 u10 10),Z3467,Z3467⟩⟩,⟨⟨(R Z942 u23 23),Z5110,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1862 68),Z5742,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2713 u120 120),(R Z6745 u10 10),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3722,Z7235,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4274 u90 90) u106 106),Z7431,(R u68 Z161 68)⟩,⟨(R u87 Z1180 87),(R (R Z5375 u90 90) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 Z2091 57),(R Z5864 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6910,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4526,Z7703,(R u65 Z424 65)⟩,⟨Z1472,Z5497,Z1472,Z1472⟩,⟨(R u109 Z2334 109),Z6194,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7053 u10 10),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4706,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1706,(R Z5663 u106 106),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6534,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3569,(R Z7142 u10 10),Z3569,Z3569⟩⟩,⟨⟨(R u4 Z989 4),(R Z5144 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,(R Z5769 u106 106),Z1939,Z1939⟩,⟨(R u117 Z2737 117),Z6773,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3786,Z7262,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4350,Z7462,(R u65 Z207 65)⟩,⟨(R u121 Z1274 121),(R Z5402 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2193,Z5982,Z2193,Z2193⟩,⟨(R u57 Z3000 57),Z6934,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4573 u106 106) u120 120),Z7752,(R Z541 u79 79)⟩,⟨(R u14 Z1508 14),Z5527,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2369 u45 45),Z6262,(R Z2369 u45 45),(R Z2369 u45 45)⟩,⟨(R u64 Z3266 64),(R Z7071 u10 10),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4726,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1771,(R Z5689 u120 120),Z1771,Z1771⟩,⟨Z2610,(R Z6638 u110 110),Z2610,Z2610⟩,⟨Z3596,(R (R Z7168 u10 10) u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u117 Z1056 117),Z5175,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R Z5787 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2758 53),Z6800,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3837,Z7297,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,Z7357,(R u65 Z27 65)⟩,⟨Z1114,(R Z5321 u90 90),Z1114,Z1114⟩,⟨Z2021,Z5815,Z2021,Z2021⟩,⟨(R u117 Z2843 117),(R Z6865 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u87 Z323 87),Z4402,(R Z7542 u110 110),(R u87 Z323 87)⟩,⟨Z1373,Z5447,Z1373,Z1373⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,⟨Z3050,Z7004,Z3050,Z3050⟩⟩,⟨⟨(R u68 Z592 68),Z4616,(R Z7791 u110 110),(R u68 Z592 68)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5555 u120 120),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2444,Z6358,Z2444,Z2444⟩,⟨Z3428,(R Z7096 u10 10),Z3428,Z3428⟩⟩,⟨⟨Z885,Z5095,Z885,Z885⟩,⟨(R u4 Z1833 4),(R (R Z5713 u106 106) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2670,(R Z6733 u10 10),Z2670,Z2670⟩,⟨Z3691,Z7195,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4168,(R Z7393 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1161 87),(R Z5356 u90 90),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2058,Z5852,Z2058,Z2058⟩,⟨(R u57 Z2928 57),(R Z6894 u10 10),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4494,(R Z7674 u110 110),(R u68 Z367 68)⟩,⟨(R Z1415 u32 32),Z5476,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2274,(R Z6146 u10 10),Z2274,Z2274⟩,⟨(R Z3101 u128 128),(R Z7040 u10 10),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4678 u120 120),Z7830,(R u14 Z672 14)⟩,⟨(R u96 Z1649 96),Z5580,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2476,Z6454,Z2476,Z2476⟩,⟨Z3505,(R Z7128 u10 10),Z3505,Z3505⟩⟩,⟨⟨Z958,Z5114,Z958,Z958⟩,⟨(R u117 Z1900 117),(R Z5749 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2717 u120 120),Z6750,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3729,Z7245,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4300 u90 90) u120 120),(R Z7440 u110 110),(R u68 Z165 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5381 u90 90) u106 106),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u121 Z2125 121),Z5868,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2949 57),Z6914,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4540 u120 120),(R Z7719 u110 110),(R u65 Z431 65)⟩,⟨Z1481,Z5502,Z1481,Z1481⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6214,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3211,(R Z7057 u10 10),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z716 15),(R Z4713 u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1729,(R Z5669 u106 106),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6562,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,(R Z7150 u10 10),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5153 u106 106) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1948,(R Z5773 u106 106),Z1948,Z1948⟩,⟨(R u117 Z2742 117),Z6779,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3792,Z7270,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4360,(R Z7470 u110 110),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),(R (R Z5408 u90 90) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6006,Z2207,Z2207⟩,⟨(R u57 Z3010 57),Z6940,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R Z4578 u106 106),(R Z7759 u110 110),Z546⟩,⟨Z1518,Z5535,Z1518,Z1518⟩,⟨Z2409,Z6282,Z2409,Z2409⟩,⟨(R u64 Z3272 64),(R Z7075 u10 10),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4731,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨Z2634,(R Z6658 u110 110),Z2634,Z2634⟩,⟨Z3639,Z7176,Z3639,Z3639⟩⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5180,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1988,(R Z5798 u120 120),Z1988,Z1988⟩,⟨(R u53 Z2762 53),Z6821,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3854,Z7302,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,Z7365,(R u65 Z31 65)⟩,⟨Z1120,(R Z5328 u90 90),Z1120,Z1120⟩,⟨Z2026,Z5840,Z2026,Z2026⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6874 u110 110),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4414,(R Z7574 u110 110),(R u4 Z339 4)⟩,⟨Z1378,Z5452,Z1378,Z1378⟩,⟨Z2240,Z6094,Z2240,Z2240⟩,⟨(R u64 Z3071 64),(R Z7012 u110 110),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u109 Z644 109),Z4652,(R Z7804 u110 110),(R u109 Z644 109)⟩,⟨Z1592,Z5567,Z1592,Z1592⟩,⟨(R u64 Z2460 64),Z6382,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3454,(R Z7110 u10 10),Z3454,Z3454⟩⟩,⟨⟨Z913,Z5100,Z913,Z913⟩,⟨(R u4 Z1838 4),(R Z5721 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2681,(R Z6737 u10 10),Z2681,Z2681⟩,⟨Z3708,Z7199,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4180,(R Z7407 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1165 87),(R Z5362 u90 90),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2071,Z5856,Z2071,Z2071⟩,⟨(R u121 Z2933 121),(R Z6898 u10 10),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4506,Z7685,(R u68 Z377 68)⟩,⟨(R u96 Z1427 96),Z5489,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2285,(R Z6158 u10 10),Z2285,Z2285⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7044 u10 10),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 (R Z677 u10 10) 14),Z4690,(R Z7838 u110 110),(R u14 (R Z677 u10 10) 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5584,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2498,Z6482,Z2498,Z2498⟩,⟨Z3534,(R Z7132 u10 10),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z973 4),Z5132,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),(R Z5754 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2723 53),Z6758,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3763,Z7252,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4310 u90 90),Z7450,(R u68 Z169 68)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5387 u90 90),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2147,Z5872,Z2147,Z2147⟩,⟨(R u57 Z2953 57),Z6921,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4550,Z7734,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1496 u125 125),Z5506,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2360,Z6226,Z2360,Z2360⟩,⟨Z3256,(R Z7062 u10 10),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z720 15),(R Z4717 u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1750,Z5674,Z1750,Z1750⟩,⟨Z2582,(R Z6585 u110 110),Z2582,Z2582⟩,⟨Z3583,(R Z7158 u10 10),Z3583,Z3583⟩⟩,⟨⟨(R u68 Z1013 68),Z5158,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,(R Z5777 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2748 117),Z6784,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3805,Z7276,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z228,Z4368,Z7476,Z228⟩,⟨Z1310,(R (R Z5413 u90 90) u120 120),Z1310,Z1310⟩,⟨Z2213,Z6022,Z2213,Z2213⟩,⟨(R u57 Z3014 57),Z6972,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4586 u106 106),(R Z7764 u110 110),(R u4 Z563 4)⟩,⟨(R u96 Z1530 96),Z5539,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u15 Z2419 15),Z6302,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3281 64),(R Z7079 u10 10),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z5076 u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1805,(R Z5698 u120 120),Z1805,Z1805⟩,⟨Z2646,(R Z6674 u110 110),Z2646,Z2646⟩,⟨Z3649,Z7181,Z3649,Z3649⟩⟩,⟨⟨Z1076,Z5186,Z1076,Z1076⟩,⟨Z2002,Z5802,Z2002,Z2002⟩,⟨(R u117 Z2786 117),(R Z6835 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3863,Z7311,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3875,Z7334,(R u65 Z20 65)⟩,⟨Z1100,Z5191,Z1100,Z1100⟩,⟨Z2009,(R Z5807 u120 120),Z2009,Z2009⟩,⟨Z2806,Z6845,Z2806,Z2806⟩⟩,⟨⟨(R Z275 u78 78),(R Z4382 u106 106),(R Z7484 u110 110),(R Z275 u78 78)⟩,⟨Z1347,Z5419,Z1347,Z1347⟩,⟨Z2220,Z6046,Z2220,Z2220⟩,⟨(R u121 Z3029 121),Z6983,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4604,Z7779,(R u68 Z580 68)⟩,⟨(R u15 Z1565 15),(R (R Z5547 u106 106) u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u109 Z2430 109),Z6326,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3341,(R Z7087 u10 10),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5084 u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R Z5703 u120 120),Z1816,Z1816⟩,⟨Z2661,(R Z6713 u10 10),Z2661,Z2661⟩,⟨Z3675,Z7186,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4144,(R Z7379 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1126,(R Z5335 u90 90),Z1126,Z1126⟩,⟨Z2032,Z5845,Z2032,Z2032⟩,⟨Z2878,(R Z6886 u10 10),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z347 4),Z4472,Z7643,(R u4 Z347 4)⟩,⟨Z1392,(R Z5466 u106 106),Z1392,Z1392⟩,⟨Z2245,(R Z6114 u10 10),Z2245,Z2245⟩,⟨Z3088,(R Z7027 u110 110),Z3088,Z3088⟩⟩,⟨⟨(R u14 Z656 14),(R Z4660 u120 120),(R Z7819 u110 110),(R u14 Z656 14)⟩,⟨(R u96 Z1635 96),Z5572,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2467,Z6414,Z2467,Z2467⟩,⟨Z3463,(R Z7118 u10 10),Z3463,Z3463⟩⟩,⟨⟨(R Z938 u23 23),Z5106,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1857 68),Z5736,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2701,(R Z6742 u10 10),Z2701,Z2701⟩,⟨Z3718,Z7228,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4266 u90 90),Z7425,(R u4 Z154 4)⟩,⟨(R u87 Z1177 87),(R (R Z5369 u90 90) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2082 u120 120),Z5861,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2942 121),Z6906,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4516 u106 106),Z7695,(R u65 Z418 65)⟩,⟨Z1469,Z5494,Z1469,Z1469⟩,⟨(R Z2292 u106 106),Z6182,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3174 64),(R (R Z7049 u10 10) u110 110),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4700,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1694 65),Z5660,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2505 u128 128),Z6510,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3564,(R Z7139 u10 10),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z984 4),(R Z5138 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z5759 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2732 53),Z6768,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3782,Z7259,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4332 u106 106),Z7458,(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R (R Z5399 u90 90) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u10 10),Z5970,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u121 Z2974 121),Z6927,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z523,(R Z4564 u106 106),Z7749,Z523⟩,⟨Z1505,Z5523,Z1505,Z1505⟩,⟨(R u14 Z2366 14),Z6250,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7068 u10 10),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4722,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1764 u106 106),Z5679,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,Z6622,Z2602,Z2602⟩,⟨Z3593,(R Z7164 u10 10),Z3593,Z3593⟩⟩,⟨⟨(R u53 Z1041 53),Z5172,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1974 u110 110),(R (R Z5784 u106 106) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2755 53),Z6796,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3830,Z7290,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7349 u110 110),(R u65 Z24 65)⟩,⟨Z1108,(R (R Z5317 u90 90) u106 106),Z1108,Z1108⟩,⟨Z2014,(R Z5812 u120 120),Z2014,Z2014⟩,⟨(R u53 Z2817 53),Z6857,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4396,Z7529,(R Z280 u78 78)⟩,⟨Z1365,Z5430,Z1365,Z1365⟩,⟨Z2228,Z6062,Z2228,Z2228⟩,⟨(R u121 Z3039 121),Z6999,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4612,(R Z7787 u110 110),(R u68 Z587 68)⟩,⟨(R u96 Z1580 96),Z5552,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u109 Z2438 109),Z6342,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3359,(R (R Z7091 u10 10) u110 110),Z3359,Z3359⟩⟩,⟨⟨Z864,Z5088,Z864,Z864⟩,⟨(R u4 Z1825 4),Z5707,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z6728,Z2666,Z2666⟩,⟨Z3683,Z7191,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4165,Z7385,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1157 87),(R Z5339 u90 90),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2052,(R Z5849 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R Z6891 u10 10),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4480,(R Z7656 u110 110),(R u68 Z361 68)⟩,⟨Z1398,(R Z5471 u106 106),Z1398,Z1398⟩,⟨Z2264,(R Z6134 u10 10),Z2264,Z2264⟩,⟨Z3098,(R Z7037 u10 10),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z666 14),Z4672,Z7824,(R u14 Z666 14)⟩,⟨(R u96 Z1643 96),(R Z5577 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2472,Z6430,Z2472,Z2472⟩,⟨Z3493,(R (R Z7124 u10 10) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u87 Z948 87),(R Z5111 u120 120),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1863 68),Z5746,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2714 u120 120),(R Z6746 u10 10),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3724,Z7239,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4278 u90 90),Z7432,(R u68 Z162 68)⟩,⟨(R u87 Z1181 87),(R (R (R Z5378 u90 90) u106 106) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2093 57),(R Z5865 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2946,Z6911,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),Z4528,Z7712,(R u65 Z427 65)⟩,⟨Z1473,Z5498,Z1473,Z1473⟩,⟨(R u109 Z2336 109),Z6202,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R (R Z3207 u110 110) u125 125) u128 128),(R Z7054 u10 10),(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4708,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1712,(R Z5665 u106 106),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6542,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3570,(R Z7146 u10 10),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z999 68),(R Z5148 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,(R (R Z5770 u106 106) u120 120),Z1942,Z1942⟩,⟨(R u117 Z2738 117),Z6774,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3787,Z7263,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4354 u120 120),(R Z7464 u110 110),(R u65 Z208 65)⟩,⟨(R u121 Z1276 121),(R (R Z5404 u90 90) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z5986,Z2194,Z2194⟩,⟨(R u57 Z3001 57),Z6935,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z543,(R (R Z4574 u106 106) u120 120),Z7754,Z543⟩,⟨Z1509,(R Z5528 u120 120),Z1509,Z1509⟩,⟨Z2401,Z6266,Z2401,Z2401⟩,⟨(R u64 Z3267 64),(R Z7072 u10 10),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z758,Z4728,Z758,Z758⟩,⟨Z1782,Z5690,Z1782,Z1782⟩,⟨Z2611,Z6642,Z2611,Z2611⟩,⟨Z3613,(R Z7170 u10 10),Z3613,Z3613⟩⟩,⟨⟨(R u117 Z1058 117),Z5176,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1982,(R Z5788 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2759 53),(R Z6802 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3839,Z7298,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7358 u110 110),(R u65 Z28 65)⟩,⟨Z1116,(R (R Z5323 u90 90) u120 120),Z1116,Z1116⟩,⟨Z2023,Z5816,Z2023,Z2023⟩,⟨(R u117 Z2844 117),Z6869,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4406 u120 120),(R Z7553 u110 110),(R Z329 u79 79)⟩,⟨Z1375,Z5448,Z1375,Z1375⟩,⟨Z2237,Z6078,Z2237,Z2237⟩,⟨Z3052,(R Z7005 u110 110),Z3052,Z3052⟩⟩,⟨⟨Z595,Z4618,Z7797,Z595⟩,⟨(R u96 Z1586 96),Z5556,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2452 u79 79),Z6362,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3430,(R Z7098 u10 10),Z3430,Z3430⟩⟩,⟨⟨Z887,Z5096,Z887,Z887⟩,⟨(R u4 Z1834 4),Z5718,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,(R Z6734 u10 10),Z2671,Z2671⟩,⟨Z3692,Z7196,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4170,Z7399,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1162 87),(R Z5357 u90 90),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2061,(R Z5853 u120 120),Z2061,Z2061⟩,⟨(R u57 Z2929 57),(R Z6895 u10 10),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4498 u120 120),Z7675,(R u68 Z371 68)⟩,⟨(R Z1419 u32 32),(R Z5477 u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2275,(R Z6150 u10 10),Z2275,Z2275⟩,⟨Z3102,(R Z7041 u10 10),Z3102,Z3102⟩⟩,⟨⟨(R u14 (R Z673 u10 10) 14),(R Z4680 u120 120),(R Z7833 u110 110),(R u14 (R Z673 u10 10) 14)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5581 u120 120),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2485,Z6470,Z2485,Z2485⟩,⟨Z3527,(R Z7129 u10 10),Z3527,Z3527⟩⟩,⟨⟨(R u87 Z961 87),Z5127,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1903 117),Z5750,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2718 u120 120),Z6751,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3749,Z7248,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4302 u90 90),Z7447,(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),(R Z5383 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5869 u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2950 57),Z6915,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z436,Z4542,Z7724,Z436⟩,⟨Z1485,(R Z5503 u120 120),Z1485,Z1485⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6218 u110 110),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨(R u64 Z3216 64),(R Z7058 u10 10),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4714 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1734,(R Z5670 u106 106),Z1734,Z1734⟩,⟨Z2560,Z6578,Z2560,Z2560⟩,⟨Z3577,(R Z7152 u10 10),Z3577,Z3577⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5154 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,(R Z5774 u106 106),Z1949,Z1949⟩,⟨(R u117 Z2744 117),Z6781,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3799,Z7273,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4362,Z7471,(R u65 Z218 65)⟩,⟨(R Z1282 u90 90),(R Z5409 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2208,Z6010,Z2208,Z2208⟩,⟨(R u57 Z3011 57),(R Z6942 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4580 u106 106),Z7760,(R u4 Z551 4)⟩,⟨(R u14 Z1519 14),Z5536,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u15 Z2410 15),Z6286,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 Z3275 64),(R Z7076 u10 10),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u14 Z771 14),Z4732,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1796,(R Z5694 u120 120),Z1796,Z1796⟩,⟨Z2635,Z6662,Z2635,Z2635⟩,⟨Z3641,Z7177,Z3641,Z3641⟩⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z5181,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1995,Z5799,Z1995,Z1995⟩,⟨(R u53 Z2763 53),Z6823,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3859,(R Z7303 u110 110),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4126 u90 90),(R Z7366 u110 110),(R u65 Z32 65)⟩,⟨Z1122,(R (R Z5330 u90 90) u106 106),Z1122,Z1122⟩,⟨Z2027,Z5841,Z2027,Z2027⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6878 u110 110),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4416,(R Z7584 u110 110),(R u4 Z340 4)⟩,⟨Z1388,Z5453,Z1388,Z1388⟩,⟨Z2241,(R Z6101 u10 10),Z2241,Z2241⟩,⟨Z3072,(R Z7018 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u109 Z645 109),Z4656,Z7805,(R u109 Z645 109)⟩,⟨(R u87 Z1594 87),(R Z5568 u120 120),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u64 Z2462 64),Z6394,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3455,(R Z7112 u10 10),Z3455,Z3455⟩⟩,⟨⟨(R Z914 u90 90),Z5101,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1848 68),Z5723,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z6738 u10 10),Z2690,Z2690⟩,⟨Z3710,Z7200,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4182,Z7414,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1167 87),(R (R Z5363 u90 90) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2077 u120 120),(R Z5857 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2934 121),(R Z6899 u10 10),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4508,Z7688,(R u68 Z378 68)⟩,⟨(R u96 Z1438 96),(R Z5490 u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,(R Z6162 u10 10),Z2287,Z2287⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7045 u10 10),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 (R Z678 u10 10) 14),Z4692,Z7840,(R u14 (R Z678 u10 10) 14)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5585,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6486,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3547,(R (R Z7133 u10 10) u110 110),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z976 4),Z5133,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5755 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2724 53),(R Z6760 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3775,(R Z7253 u110 110),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4314,Z7451,(R u68 Z170 68)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5388 u90 90),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2157,Z5954,Z2157,Z2157⟩,⟨(R u57 Z2954 57),Z6922,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4552,(R Z7737 u110 110),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1497 u125 125),Z5507,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u14 Z2361 14),Z6234,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3257,(R Z7063 u10 10),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z721 15),(R Z4718 u120 120),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1760 u106 106),Z5675,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2585,Z6590,Z2585,Z2585⟩,⟨Z3585,(R (R Z7159 u10 10) u110 110),Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1015 68),Z5159,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,(R Z5778 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2751 117),Z6787,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3806,(R Z7279 u110 110),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u14 Z243 14),Z4374,Z7477,(R u14 Z243 14)⟩,⟨(R Z1311 u10 10),(R (R Z5414 u90 90) u120 120),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2214,(R Z6030 u10 10),Z2214,Z2214⟩,⟨(R u57 Z3015 57),Z6973,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4588 u106 106),Z7766,(R u4 Z564 4)⟩,⟨Z1535,(R Z5542 u106 106),Z1535,Z1535⟩,⟨(R u15 Z2420 15),Z6306,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3325,(R Z7080 u10 10),Z3325,Z3325⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5078 u90 90) u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1808,Z5699,Z1808,Z1808⟩,⟨Z2648,Z6678,Z2648,Z2648⟩,⟨Z3651,Z7182,Z3651,Z3651⟩⟩,⟨⟨Z1082,(R Z5187 u120 120),Z1082,Z1082⟩,⟨Z2003,(R Z5803 u120 120),Z2003,Z2003⟩,⟨(R u117 Z2787 117),Z6839,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3864,(R Z7316 u110 110),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35419 ok35419)
