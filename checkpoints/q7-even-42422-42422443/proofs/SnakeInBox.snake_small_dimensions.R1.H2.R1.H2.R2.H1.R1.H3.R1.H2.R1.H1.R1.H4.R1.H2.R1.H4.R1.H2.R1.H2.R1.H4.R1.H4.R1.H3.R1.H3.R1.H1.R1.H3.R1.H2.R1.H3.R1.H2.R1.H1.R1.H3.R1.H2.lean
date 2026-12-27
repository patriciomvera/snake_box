import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s30999 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539315) (lf 90117) (lf 90117)) (node (lf 11745419427) (lf 98961684070444) (lf 11745419427) (lf 11745419427)) (node (lf 6107521091) (lf 103363489062924) (lf 6107521091) (lf 6107521091)) (node (lf 141303419363537) (lf 1044953871141371930) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812045835) (lf 119855827861548) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 7600977388355065577518) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118984) (lf 1044959919260631078) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 206715971502136) (lf 855787295105073200) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10403094675) (lf 125353251864660) (lf 10403094675) (lf 10403094675)) (node (lf 12819259559) (lf 8855473082258443518004) (lf 12819259559) (lf 12819259559)) (node (lf 1794263) (lf 846773496364531724) (lf 1794263) (lf 1794263)) (node (lf 3227927) (lf 140751985492038) (lf 3227927) (lf 3227927))) (node (node (lf 14698373275) (lf 1144013269854748700) (lf 14698373275) (lf 14698373275)) (node (lf 5033746499) (lf 963883575726997582) (lf 5033746499) (lf 5033746499)) (node (lf 909421) (lf 990888684977258516) (lf 909421) (lf 909421)) (lf 3211591))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 112155823800364) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386380) (lf 1022431474152505358) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958547) (lf 990893083829141536) (lf 958547) (lf 958547))) (node (node (lf 80999653353768227677749252) (lf 95666437783598) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131953275027600) (lf 8043744282121173909550) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531287650685304900) (lf 124807724630084) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 134156258083004) (lf 1153035865627951152) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 83418980840614172431630340) (lf 1026940570868416602) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 466969) (lf 9371873833230728282170) (lf 466969) (lf 466969)) (node (lf 811043) (lf 990899679556829196) (lf 811043) (lf 811043)) (lf 3424547)) (node (node (lf 1319063) (lf 1035940071326973980) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 9372026966613175435342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958091) (lf 990899680093700116) (lf 1958091) (lf 1958091)) (lf 3490133))) (node (node (node (lf 581639) (lf 102263641554972) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 981902372551442476) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 103364160151574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 120960775880736) (lf 2023603) (lf 2023603))) (node (node (lf 96216999387275) (lf 98964972666932) (lf 96216999387275) (lf 96216999387275)) (node (lf 29140480991253) (lf 9371783757939645825076) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 124809066971216) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 120960776077368) (lf 3195139) (lf 3195139))) (node (node (lf 1761431) (lf 102258474057756) (lf 1761431) (lf 1761431)) (node (lf 855787295844221098) (lf 1026922976333529146) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9003074083391570215076) (lf 7674566188674247294990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522861)) (node (node (lf 6509830169) (lf 131948912214044) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044291) (lf 1144040757645852756) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941733) (lf 1153018271696814102) (lf 1941733) (lf 1941733)) (lf 3440993))) (node (node (node (lf 1253511) (lf 125353386082332) (lf 1253511) (lf 1253511)) (node (lf 97318524510375) (lf 7600869301964008489006) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 124807187529760) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 990899681167441956) (lf 974951) (lf 974951))) (node (node (lf 9731956877) (lf 102263641866298) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 8043744285419708792884) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564262040) (lf 6493920523659648335884) (lf 14564262040) (lf 14564262040)) (node (lf 3178765) (lf 127557845876840) (lf 3178765) (lf 3178765))) (node (node (lf 14563942553) (lf 981880382318559260) (lf 14563942553) (lf 14563942553)) (node (lf 12819325103) (lf 1080976068271833164) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243941) (lf 846761402273316884) (lf 62129454243941) (lf 62129454243941)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 139646433230876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 9371981937213971415130) (lf 14564270279) (lf 14564270279)) (node (lf 16175194319) (lf 1153018271965249562) (lf 16175194319) (lf 16175194319)) (lf 3391851)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 1026919677798285356) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 124809066414092) (lf 14698520779) (lf 14698520779)) (node (lf 141303419347121) (lf 846766900636844064) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9597722763) (lf 125353251864620) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 8855355985369596788782) (lf 3288719377) (lf 3288719377)) (node (lf 1080978823225868432) (lf 118759067770928) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17248985309) (lf 118759873708080) (lf 17248985309) (lf 17248985309))) (node (node (lf 12013723795) (lf 139646903238740) (lf 12013723795) (lf 12013723795)) (node (lf 16577257623) (lf 7896125300132025040954) (lf 16577257623) (lf 16577257623)) (node (lf 1761487) (lf 846777894411108364) (lf 1761487) (lf 1761487)) (node (lf 3162395) (lf 140751985573968) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 963872580610506780) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 1144027563506171982) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 972878684514353172) (lf 909387) (lf 909387)) (lf 3391821))) (node (node (node (lf 1089541) (lf 8925839388) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 1144026463994478636) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 1022401787740766228) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 891816091050360864) (lf 974931) (lf 974931))) (node (node (lf 79174300680324) (lf 981880385338818606) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959857203) (lf 981880382721572910) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 14497054819) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884832141374) (lf 140752253747248) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 810731505810817156) (lf 139646433230853) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 1035930175722389562) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 1044953870201847820) (lf 1859747) (lf 1859747)) (lf 3309861)) (node (node (lf 10403111055) (lf 963883575726948380) (lf 10403111055) (lf 10403111055)) (node (lf 1630279) (lf 1144031961552699476) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 120960775782420) (lf 1663147) (lf 1663147)) (lf 3424599))) (node (node (node (lf 1630343) (lf 5637373959) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1144031961552699436) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 124809334931478) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 140752253616160) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7600842263877932630150) (lf 1026919680013271092) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716797751741530132) (lf 8043699249423435006004) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430134423) (lf 15235514584) (lf 14430134423) (lf 14430134423)) (node (lf 3326211) (lf 1153049060304551992) (lf 3326211) (lf 3326211))) (node (node (lf 3825410071) (lf 117653515894812) (lf 3825410071) (lf 3825410071)) (node (lf 855786745484361882) (lf 8855473085556978401338) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118798918) (lf 7674638246268285353998) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873)) (node (node (lf 2617548835) (lf 1026938369496236060) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 9371927891819419615318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 1153029266813255702) (lf 7584211047) (lf 7584211047)) (lf 3539297))) (node (node (node (lf 1253509) (lf 139646432673797) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 810743596881182766) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 124809335013408) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798679) (lf 846773498109362214) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 112156629106693) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 981883681256456244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558312547386998810) (lf 990873291277369356) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3162383) (lf 972886383914434622) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 1080959575597105180) (lf 50029725442067) (lf 50029725442067)) (node (lf 17114325167) (lf 8486466156383682871372) (lf 17114325167) (lf 17114325167)) (node (lf 7584161893) (lf 846764700808249364) (lf 7584161893) (lf 7584161893)) (lf 3408193)) (node (node (lf 810740302977712260) (lf 1080990361923141660) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012101) (lf 1144039658134208608) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 855787293628678170) (lf 16040911023) (lf 16040911023)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 927843783054671916) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 1022399588314824718) (lf 13893197963) (lf 13893197963)) (node (lf 141303419117745) (lf 972868789714862112) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403045515) (lf 139646903238700) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 8855364992568851546158) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 103366441852984) (lf 6107619411) (lf 6107619411)) (node (lf 17248788669) (lf 972881984928333872) (lf 17248788669) (lf 17248788669))) (node (node (lf 7748434236364146507923) (lf 1026938371710943318) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675349635222) (lf 8855355991966666555450) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 23623114832) (lf 936852085981970444) (lf 23623114832) (lf 23623114832)) (node (lf 3375389) (lf 17181671640) (lf 3375389) (lf 3375389))) (node (node (lf 1279038238836817932) (lf 1080966172666970140) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021443) (lf 9371909873022863589454) (lf 55531042021443) (lf 55531042021443)) (node (lf 1007659) (lf 936852086518841364) (lf 1007659) (lf 1007659)) (lf 3440975))) (node (node (node (lf 565253) (lf 95666437472284) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 1026933971449659436) (lf 15637881001) (lf 15637881001)) (node (lf 130306960662733) (lf 124809066479636) (lf 130306960662733) (lf 130306960662733)) (node (lf 679987) (lf 1044938478381236256) (lf 679987) (lf 679987))) (node (node (lf 1171471) (lf 95666572099630) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 1035923578652721198) (lf 12550840499) (lf 12550840499)) (node (lf 1540295949585891350) (lf 127555966140515) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141304358953151) (lf 118759873773624) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1252013892092182534) (lf 1035953267547095140) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11585104751532957909018) (lf 8412679170193105797178) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280612) (lf 6124985643284297842702) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227943)) (node (node (lf 1564827) (lf 1035941170838618140) (lf 1564827) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 1144034160575987796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 1153049057888632852) (lf 7584194637) (lf 7584194637)) (lf 3391835))) (node (node (node (lf 204817) (lf 119852807454725) (lf 204817) (lf 204817)) (node (lf 11068532859376786243596) (lf 1080983764853276716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448523) (lf 103364428587034) (lf 14027448523) (lf 14027448523)) (node (lf 7852564565) (lf 846777896021721124) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473615) (lf 1144013270325116980) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 7896134304032744914996) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650839) (lf 127558584336488) (lf 16577650839) (lf 16577650839)) (node (lf 3547567) (lf 118760410677316) (lf 3547567) (lf 3547567))) (node (node (lf 10268893333) (lf 131948911886364) (lf 10268893333) (lf 10268893333)) (node (lf 4228341807) (lf 8043708269816829296716) (lf 4228341807) (lf 4228341807)) (node (lf 135805324288199) (lf 118759873429518) (lf 135805324288199) (lf 135805324288199)) (lf 3473717)) (node (node (lf 12013838499) (lf 119853210615836) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 8855473100950141190230) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 140751985098774) (lf 8523735143) (lf 8523735143)) (lf 3457381))) (node (node (node (lf 1384593) (lf 95666437472300) (lf 1384593) (lf 1384593)) (node (lf 105015105872015) (lf 7600896323561772761134) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461298487368) (lf 103365099675684) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16577781975) (lf 1153025969352065062) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027071633) (lf 1144026463994478597) (lf 14027071633) (lf 14027071633)) (node (lf 12819308723) (lf 9371927873127721943092) (lf 12819308723) (lf 12819308723)) (node (lf 14832853147) (lf 1153006176397639692) (lf 14832853147) (lf 14832853147)) (node (lf 3293455) (lf 140751985426494) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 927840484519739420) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228325409) (lf 8486484170782192386124) (lf 4228325409) (lf 4228325409)) (node (lf 132506789388489) (lf 6789140490831622602772) (lf 132506789388489) (lf 132506789388489)) (lf 3522881)) (node (node (lf 1026919682362613892) (lf 95663149137964) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1663051) (lf 9372026979807314968678) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 140750106083354) (lf 1974385) (lf 1974385)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 102261024309292) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921869) (lf 1022413881966198798) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445818464107209818288) (lf 990888685782564896) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13624369291) (lf 918829990421299246) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849681) (lf 95663954755630) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569923) (lf 140752723574840) (lf 14698569923) (lf 14698569923)) (node (lf 140753864851676) (lf 1153029268558086192) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 46732801155093) (lf 119855693693018) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 927843784262795322) (lf 3825639465) (lf 3825639465)) (node (lf 193520556703776) (lf 140750105968652) (lf 193520556703776) (lf 193520556703776)) (lf 3178785)) (node (node (lf 12819112091) (lf 963882476215304220) (lf 12819112091) (lf 12819112091)) (node (lf 125907571876035) (lf 1080977167783559246) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941731) (lf 140750106034196) (lf 1941731) (lf 1941731)) (lf 3375445))) (node (node (node (lf 1613957) (lf 98964972404764) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 6443139116) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 1022401787874983958) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 1153025968949411872) (lf 2007251) (lf 2007251))) (node (node (lf 9961593089371192508422) (lf 1080959577141149742) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466515) (lf 7600896326860307644468) (lf 1466515) (lf 1466515)) (node (lf 119311441748119) (lf 936853182742134846) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061708850118846) (lf 990896383974686776) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1253527) (lf 1080990363332509798) (lf 1253527) (lf 1253527)) (node (lf 105016045559963) (lf 981886979791339578) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474179749) (lf 1153003977508569102) (lf 128108474179749) (lf 128108474179749)) (lf 3391789)) (node (node (lf 855771900466610318) (lf 119852807913500) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 118211393167559) (lf 139646433230932) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315497005) (lf 1153011674626949142) (lf 7315497005) (lf 7315497005)) (lf 3539291))) (node (node (node (lf 598041) (lf 6442680325) (lf 598041) (lf 598041)) (node (lf 34637904994319) (lf 131948912312364) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448463) (lf 1022407286104293408) (lf 14027448463) (lf 14027448463)) (node (lf 2007221) (lf 120958896865316) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 102263507550266) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 9371873829932193398836) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 6124958620587021942796) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227913) (lf 118761215983696) (lf 3227913) (lf 3227913))) (node (node (lf 10805780629) (lf 918829986595848220) (lf 10805780629) (lf 10805780629)) (node (lf 1432213954964701230) (lf 981896874993287244) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9076870068535266394278) (lf 1153029266276384782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803)) (node (node (lf 1351717) (lf 1144034160575987740) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1080983764853325914) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 1153009475872096282) (lf 8523735087) (lf 8523735087)) (lf 3408231))) (node (node (node (lf 1646761) (lf 112159112134700) (lf 1646761) (lf 1646761)) (node (lf 8781442908838841073806) (lf 837765194645454894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595529) (lf 1044959919126413348) (lf 132505178595529) (lf 132505178595529)) (node (lf 206716105818216) (lf 972878686393401392) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1543675923) (lf 6443139077) (lf 1543675923) (lf 1543675923)) (node (lf 16577454265) (lf 1144013269855109172) (lf 16577454265) (lf 16577454265)) (node (lf 990912328639266970) (lf 990879888347234316) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 1044953873959944260) (lf 3227925) (lf 3227925))) (node (node (lf 12550627475) (lf 98962489376796) (lf 12550627475) (lf 12550627475)) (node (lf 175926021652512) (lf 1035940071327137868) (lf 175926021652512) (lf 175926021652512)) (node (lf 8855486620552901755048) (lf 7010510426915794632724) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227973)) (node (node (lf 10847144904496058220550) (lf 1026916379263352876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 1022405085738827788) (lf 5167996939) (lf 5167996939)) (node (lf 13577312605488510992432) (lf 1153029267081691162) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391859))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 15503515811) (lf 963869282075574316) (lf 15503515811) (lf 15503515811)) (node (lf 6107521035) (lf 124807187365900) (lf 6107521035) (lf 6107521035)) (node (lf 141303419363505) (lf 140751985131546) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812062219) (lf 6442811397) (lf 1812062219) (lf 1812062219)) (node (lf 3288719405) (lf 918829987132964910) (lf 3288719405) (lf 3288719405)) (node (lf 941365585509941392) (lf 103365904982064) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040507) (lf 882808892869345328) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 126450682986501) (lf 12013707411) (lf 12013707411)) (node (lf 12013854871) (lf 9372026952319524274228) (lf 12013854871) (lf 12013854871)) (node (lf 1794255) (lf 7674638245168773726220) (lf 1794255) (lf 1794255)) (node (lf 3277079) (lf 1153049061244076102) (lf 3277079) (lf 3277079))) (node (node (lf 981886983751221386) (lf 918836583665713180) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 981897974504915022) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 1153018271562596372) (lf 893003) (lf 893003)) (lf 3260743))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 963882476215304236) (lf 12416524455) (lf 12416524455)) (node (lf 12249124496039062568972) (lf 124809066430478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958515) (lf 1153022670414479392) (lf 958515) (lf 958515))) (node (node (lf 81000833945388945089052676) (lf 963865986695086126) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080961229026295952) (lf 963865984212058158) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1531270608053633044) (lf 108864268427334) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089087) (lf 120960776011824) (lf 2089087) (lf 2089087))) (node (node (lf 99516071190675) (lf 1080983766262743130) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 963872580610719802) (lf 12416622761) (lf 12416622761)) (node (lf 1876195) (lf 1153029266142167052) (lf 1876195) (lf 1876195)) (lf 3178789)) (node (node (lf 12819112079) (lf 1080976068271767580) (lf 12819112079) (lf 12819112079)) (node (lf 1026930679425286276) (lf 117654187327572) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958059) (lf 1153029266679037972) (lf 1958059) (lf 1958059)) (lf 3539285))) (node (node (node (lf 1171591) (lf 112159112134684) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 117654187327532) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1022425977131155478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 1044953871544025120) (lf 1859795) (lf 1859795))) (node (node (lf 13892722831) (lf 981883683739484212) (lf 13892722831) (lf 13892722831)) (node (lf 31339638464533) (lf 7600977391653600460852) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 124809335406672) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 1044953873154637880) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 112155286667292) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 1035930175722487866) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892455) (lf 1153009475066789902) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 6509830161) (lf 139646433132572) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 1144046255204073556) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676941) (lf 1153022669743390742) (lf 15906676941) (lf 15906676941)) (lf 3473761))) (node (node (node (lf 1384583) (lf 126450682527749) (lf 1384583) (lf 1384583)) (node (lf 105015240155307) (lf 810743596075876398) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 1022425977802244128) (lf 53331750412365) (lf 53331750412365)) (node (lf 974935) (lf 120960775913508) (lf 974935) (lf 974935))) (node (node (lf 10805715087) (lf 1026922978548154426) (lf 10805715087) (lf 10805715087)) (node (lf 134702322458773) (lf 963869282746941492) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 6789068428839538032652) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 17181638844) (lf 3195149) (lf 3195149))) (node (node (lf 14564139161) (lf 95663954444316) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 1144026463994544204) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047274597) (lf 990876590349172756) (lf 7047274597) (lf 7047274597)) (lf 3277119)) (node (node (lf 125905424130211) (lf 1035953265466703900) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638012103) (lf 9372026973210245202010) (lf 15638012103) (lf 15638012103)) (node (lf 16175194287) (lf 846777895350632474) (lf 16175194287) (lf 16175194287)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1080962874132037676) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 124809334849548) (lf 13758980235) (lf 13758980235)) (node (lf 141303419314385) (lf 990882088712699936) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403029131) (lf 126452763508780) (lf 10403029131) (lf 10403029131)) (node (lf 7583703087) (lf 9371864819434403758126) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 124809335144496) (lf 1728595) (lf 1728595)) (node (lf 17248985277) (lf 120958896963632) (lf 17248985277) (lf 17248985277))) (node (node (lf 14161207443) (lf 139647037456468) (lf 14161207443) (lf 14161207443)) (node (lf 855785096216887446) (lf 8043699252721969889338) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2089175) (lf 990893082486964236) (lf 2089175) (lf 2089175)) (node (lf 3195163) (lf 140752254009424) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 981886979388424220) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 8043744299713359953998) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 990893083023835156) (lf 909355) (lf 909355)) (lf 3440973))) (node (node (node (lf 106501) (lf 2953019399) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 963883575726948396) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 1022405086275698708) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 936852087324147744) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 95663954444293) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959840803) (lf 8855419035764380090414) (lf 3959840803) (lf 3959840803)) (node (lf 1531287650685190164) (lf 15235481788) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1720444884832075838) (lf 1153049059767681072) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 98966046916740) (lf 139646903238752) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638576115739) (lf 1144016568389894202) (lf 34638576115739) (lf 34638576115739)) (node (lf 1876069) (lf 140751985016844) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 1269911) (lf 981897974504865820) (lf 1269911) (lf 1269911)) (node (lf 56630151028807) (lf 119853210615892) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986468854513834) (lf 1044953870738718740) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3473751))) (node (node (node (lf 139271) (lf 117653515763717) (lf 139271) (lf 139271)) (node (lf 11068532859376786292772) (lf 119853210615852) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523106831) (lf 1044959918186889238) (lf 44535523106831) (lf 44535523106831)) (node (lf 958565) (lf 1153049058693939232) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 1035926879268028468) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 918833286473154612) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 118211661586583) (lf 127558584303720) (lf 118211661586583) (lf 118211661586583)) (node (lf 3416479) (lf 118760008024126) (lf 3416479) (lf 3416479))) (node (node (lf 2214797333) (lf 119852807585820) (lf 2214797333) (lf 2214797333)) (node (lf 12685107381) (lf 9371981919621785370682) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798886) (lf 972874286065123342) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375413)) (node (node (lf 87650737709102135901454371) (lf 1035945568885194780) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486466157489772093574) (lf 1035945568885276758) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523751535) (lf 1153030366324899862) (lf 8523751535) (lf 8523751535)) (lf 3375461))) (node (node (node (lf 1384581) (lf 139646903238684) (lf 1384581) (lf 1384581)) (node (lf 105015240155279) (lf 8486313017503677579310) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418185) (lf 1044959918857977888) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783975) (lf 1153018272770555942) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 112156629106695) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 8412697181293080428596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388194831515674) (lf 1153002877862707212) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 972891881472655422) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397643) (lf 1144009971319816220) (lf 32437539397643) (lf 32437539397643)) (node (lf 2089151) (lf 8855401037858544992332) (lf 2089151) (lf 2089151)) (node (lf 132506789404901) (lf 972865490374623252) (lf 132506789404901) (lf 132506789404901)) (lf 3440961)) (node (node (lf 1026913085091496068) (lf 1144040757645852700) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564335817) (lf 1080990361923141728) (lf 14564335817) (lf 14564335817)) (node (lf 17114718415) (lf 936852086921494554) (lf 17114718415) (lf 17114718415)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 102260219002924) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 1022405085873045518) (lf 14698504387) (lf 14698504387)) (node (lf 9445818464107210014928) (lf 846773497706709024) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476787339) (lf 810743599364210734) (lf 11476787339) (lf 11476787339)) (node (lf 7583703081) (lf 9371873826633658515502) (lf 7583703081) (lf 7583703081)) (node (lf 14698602707) (lf 124807187726392) (lf 14698602707) (lf 14698602707)) (node (lf 16443613373) (lf 990896383437815856) (lf 16443613373) (lf 16443613373))) (node (node (lf 1220629) (lf 1035945570965700694) (lf 1220629) (lf 1220629)) (node (lf 1107989974287171734) (lf 9371864826031473524794) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 23623114784) (lf 118759873413132) (lf 23623114784) (lf 23623114784)) (node (lf 3391773) (lf 140753059381352) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305586188) (lf 1144016568389681180) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042054213) (lf 981897974907617358) (lf 55531042054213) (lf 55531042054213)) (node (lf 614443) (lf 118759873478676) (lf 614443) (lf 614443)) (lf 3457359))) (node (node (node (lf 1155205) (lf 95660598853639) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1080977167783411756) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 124809334915092) (lf 121510062301325) (lf 121510062301325)) (node (lf 111830139851395718072385586) (lf 140750106132512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 43433863553039) (lf 1026916381478387758) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170899) (lf 1080959575597514798) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 127558584074344) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249067247) (lf 120958897029176) (lf 17249067247) (lf 17249067247))) (node (node (lf 10256777027746147745798) (lf 1035953267681312868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104751532957843482) (lf 8486466146488078221370) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076771388835266596) (lf 846758103335731214) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260711)) (node (node (lf 1237135) (lf 1080977167783411740) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 125351037239380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 846764700942467094) (lf 7584194605) (lf 7584194605)) (lf 3440987))) (node (node (node (lf 335889) (lf 119855693643804) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 1144034160575987756) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 124807187480602) (lf 14027448519) (lf 14027448519)) (node (lf 7852564533) (lf 990893084097576996) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957263) (lf 1144013270459334708) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995749) (lf 8043708256622689763380) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 17181728988) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 120959433932868) (lf 3383707) (lf 3383707))) (node (node (lf 10805780631) (lf 139646432804892) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 927853679867445324) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288167) (lf 140750105985038) (lf 135805324288167) (lf 135805324288167)) (lf 3506485)) (node (node (lf 11476983971) (lf 1026940568519524380) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 9372026971011221946454) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 1153049058022850582) (lf 7449927759) (lf 7449927759)) (lf 3506533))) (node (node (node (lf 1646737) (lf 95666571690028) (lf 1646737) (lf 1646737)) (node (lf 131403384938639) (lf 837765193840148526) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 124807187562532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023655) (lf 120960775929894) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 1144026463994478599) (lf 14027202705) (lf 14027202705)) (node (lf 12416606359) (lf 1026919677798645812) (lf 12416606359) (lf 12416606359)) (node (lf 14698569931) (lf 6493974566855176880140) (lf 14698569931) (lf 14698569931)) (node (lf 3326223) (lf 140752253861950) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707979) (lf 98961684070428) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228259873) (lf 8855419052257054507084) (lf 4228259873) (lf 4228259873)) (node (lf 132506789388457) (lf 990882087907393556) (lf 132506789388457) (lf 132506789388457)) (lf 3547567)) (node (node (lf 1368103) (lf 963865983540641836) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1022395190134030348) (lf 5302231115) (lf 5302231115)) (node (lf 62129856716849) (lf 990896381961420826) (lf 62129856716849) (lf 62129856716849)) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 1026922976333217836) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 103363623280654) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464106941382832) (lf 1153018272367902752) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7453250302387237781643) (lf 918829990555516974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318457376912) (lf 1035923578652622894) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698569875) (lf 104466221916222) (lf 14698569875) (lf 14698569875)) (node (lf 140753864851644) (lf 972886382974910512) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 46732801187861) (lf 119853210615815) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 8412643141396086767674) (lf 3825639449) (lf 3825639449)) (node (lf 827491) (lf 972881982512414732) (lf 827491) (lf 827491)) (lf 3211553)) (node (node (lf 1319067) (lf 981896874993221660) (lf 1319067) (lf 1319067)) (node (lf 125907840311491) (lf 1144027563506270286) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941707) (lf 990896381558767636) (lf 1941707) (lf 1941707)) (lf 3391829))) (node (node (node (lf 122887) (lf 98959536390151) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 125351037141036) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629901) (lf 1022405086409916438) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007219) (lf 972886381901168672) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723237347941498886) (lf 1144009971790233646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 7896044232040197341236) (lf 12550824099) (lf 12550824099)) (node (lf 14564384967) (lf 124809066823742) (lf 14564384967) (lf 14564384967)) (node (lf 17249067249) (lf 1153025970560024632) (lf 17249067249) (lf 17249067249))) (node (node (lf 14429659287) (lf 1080990363466727526) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 8486484160886587736122) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003074085041039229124) (lf 6125039686479826386958) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440941)) (node (node (lf 1318945) (lf 6443139100) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1035953265466703956) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177957) (lf 846773497035620374) (lf 16175177957) (lf 16175177957)) (lf 3318163))) (node (node (node (lf 598057) (lf 8926265372) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 139646433230892) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 1022408385615937568) (lf 13893198023) (lf 13893198023)) (node (lf 16443547829) (lf 140750106165284) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288604689) (lf 963872583899070522) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 981883680853753908) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564376728) (lf 846754804666581004) (lf 14564376728) (lf 14564376728)) (node (lf 3260681) (lf 120960239239248) (lf 3260681) (lf 3260681))) (node (node (lf 12416393365) (lf 927837185984806940) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 112156629172300) (lf 12819325103) (lf 12819325103)) (node (lf 8781695141208057757862) (lf 120960775733262) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440955)) (node (node (lf 55528357404707) (lf 125351037239324) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047094345) (lf 1144034160576036954) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 846773497304055834) (lf 7449731119) (lf 7449731119)) (lf 3424615))) (node (node (node (lf 7379454317793767374980) (lf 113258623778860) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 8486340039101441851438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595473) (lf 103365233893414) (lf 132505178595473) (lf 132505178595473)) (node (lf 1693418338862825528) (lf 990893084902883376) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1812111379) (lf 8926265428) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 8486529193584326639668) (lf 12416508055) (lf 12416508055)) (node (lf 14832853197) (lf 1153009474932572172) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 140751985475652) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 1026919677798285340) (lf 14698111123) (lf 14698111123)) (node (lf 175926021586976) (lf 1080976068271931468) (lf 175926021586976) (lf 175926021586976)) (node (lf 1049465172316979368) (lf 6789194534027151147028) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293509)) (node (node (lf 10847144907794660253702) (lf 1080959575597105196) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214723) (lf 1022407284762116108) (lf 5302214723) (lf 5302214723)) (node (lf 13577312605488510795824) (lf 990906277566218266) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3424627))))) (node (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 981883680853491756) (lf 15503581351) (lf 15503581351)) (node (lf 13893214411) (lf 1022425976460066828) (lf 13893214411) (lf 13893214411)) (node (lf 132507191877809) (lf 140752253567002) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5033287691) (lf 8926265388) (lf 5033287691) (lf 5033287691)) (node (lf 62125695688749) (lf 7896125293534955274286) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823360118928) (lf 124807187660848) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007707) (lf 891816092124102704) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 126452763508820) (lf 14161191059) (lf 14161191059)) (node (lf 12819161239) (lf 7600977394952135344186) (lf 12819161239) (lf 12819161239)) (node (lf 2089179) (lf 990888684440387596) (lf 2089179) (lf 2089179)) (node (lf 3293463) (lf 120960776274000) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 927843783054671900) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 113256140800078) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 846777894947979284) (lf 892971) (lf 892971)) (lf 3342663))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 981896874993221676) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301387) (lf 1044959917650018318) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007735) (lf 855787294031331360) (lf 1007735) (lf 1007735))) (node (node (lf 81000834017446539126980612) (lf 963865986829303854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953274978448) (lf 8855401021365870575662) (lf 131953274978448) (lf 131953274978448)) (node (lf 1531287650685304852) (lf 114361826566224) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1720444884832141422) (lf 1044953872617766960) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 810731505810817156) (lf 1080983766396960858) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 981886979388637242) (lf 12416622745) (lf 12416622745)) (node (lf 1892579) (lf 1153035863212032012) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 1319055) (lf 1144026463994478620) (lf 1319055) (lf 1319055)) (node (lf 1026932878448541828) (lf 1035945568885194836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859787) (lf 990906277163565076) (lf 1859787) (lf 1859787)) (lf 3359063))) (node (node (node (lf 1237127) (lf 113258757996572) (lf 1237127) (lf 1237127)) (node (lf 837765199679471754) (lf 1026938369496236076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 1022431474689376278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 140751985180704) (lf 1859763) (lf 1859763))) (node (node (lf 11745222795) (lf 98962489376773) (lf 11745222795) (lf 11745222795)) (node (lf 11363446580124630417428) (lf 918833285667848244) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804250415255) (lf 140752723771472) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 140751985377336) (lf 3260675) (lf 3260675))) (node (node (lf 1677910037) (lf 113254932512796) (lf 1677910037) (lf 1677910037)) (node (lf 855787295844155546) (lf 1080966172667281466) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 65427989127207) (lf 1153012773601722382) (lf 65427989127207) (lf 65427989127207)) (lf 3440943)) (node (node (lf 10625756950164750401552) (lf 981902372551442460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7896134315035445444742) (lf 981902372954128470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941709) (lf 118759873495062) (lf 1941709) (lf 1941709)) (lf 3490145))) (node (node (node (lf 1646727) (lf 126452897726492) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 7896017207143898185774) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 1022431475360464928) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800679) (lf 1044953871812460580) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 1080966174076698682) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 8855401024664405458996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1558312547387064394) (lf 846758103201513484) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244301) (lf 17181671612) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1026916379263352860) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 8043744298613848326220) (lf 17114325179) (lf 17114325179)) (node (lf 7584161895) (lf 1153006176934510612) (lf 7584161895) (lf 7584161895)) (lf 3350935)) (node (node (lf 125906229436579) (lf 1080989262411497500) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1035953265466703968) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 990893083426488346) (lf 17114718439) (lf 17114718439)) (lf 3539307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1144013269854748716) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 1044959917515800588) (lf 13893198019) (lf 13893198019)) (node (lf 141303419314353) (lf 1153011675298037792) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11476770955) (lf 131950321729580) (lf 11476770955) (lf 11476770955)) (node (lf 3288703017) (lf 7896134300734210031662) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 140749300326448) (lf 5839167571) (lf 5839167571)) (node (lf 17248919773) (lf 1044938479454978096) (lf 17248919773) (lf 17248919773))) (node (node (lf 12013756563) (lf 117656670437462) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270054) (lf 918836585008037946) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2089167) (lf 1153022669072302092) (lf 2089167) (lf 2089167)) (node (lf 3244315) (lf 1153049061915164752) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635348) (lf 102261024309276) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8338874188302428700867) (lf 963883576398102606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811083) (lf 1153022669609173012) (lf 811083) (lf 811083)) (lf 3457357))) (node (node (node (lf 172037) (lf 9060057116) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 981897974504865836) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 103364025933844) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 118759873576992) (lf 811091) (lf 811091))) (node (node (lf 112159649513604) (lf 95666437881902) (lf 112159649513604) (lf 112159649513604)) (node (lf 3959840787) (lf 9371927869829187059758) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 14765490275) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 855787295641944120) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 98966248267908) (lf 139646433230855) (lf 98966248267908) (lf 98966248267908)) (node (lf 32439015923739) (lf 8043744288718243676218) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 140752253452300) (lf 57731139018789) (lf 57731139018789)) (lf 3162407)) (node (node (lf 12819062927) (lf 113256140750876) (lf 12819062927) (lf 12819062927)) (node (lf 47834057990211) (lf 1035947767908483156) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941613) (lf 140751985082388) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 204807) (lf 117653515763719) (lf 204807) (lf 204807)) (node (lf 11068532859376786292748) (lf 1026940568519524396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12322920481182758551622) (lf 140752723296278) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958549) (lf 846773497975144484) (lf 958549) (lf 958549))) (node (node (lf 1140973581) (lf 1080962875541815348) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741415444) (lf 8855355988668131672116) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16577650887) (lf 17181638755) (lf 16577650887) (lf 16577650887)) (node (lf 3449251) (lf 120959031279678) (lf 3449251) (lf 3449251))) (node (node (lf 3825410069) (lf 6442811420) (lf 3825410069) (lf 3825410069)) (node (lf 12685099188) (lf 927853679062138956) (lf 12685099188) (lf 12685099188)) (node (lf 108203214782563297027211302) (lf 1153018271159943182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391797)) (node (node (lf 11208532131) (lf 1080981565829988380) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1080981565830070358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1153035863883120662) (lf 7584211023) (lf 7584211023)) (lf 3391845))) (node (node (node (lf 1646725) (lf 139646432673799) (lf 1646725) (lf 1646725)) (node (lf 131404458762415) (lf 8855247898978539700270) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192781) (lf 140752723378208) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783959) (lf 118759873626150) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 8486484157588052852788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388194831515674) (lf 846761401736445964) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 120960776126526) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442059) (lf 837768490630152220) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325167) (lf 9371909871923351961676) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404873) (lf 990879888884105236) (lf 132506789404873) (lf 132506789404873)) (lf 3473729)) (node (node (lf 8412526037914533249156) (lf 1144046255204073500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1144040757645852768) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 118759873527834) (lf 17114718383) (lf 17114718383)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 963872580610506796) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 1022407284896333838) (lf 14698504331) (lf 14698504331)) (node (lf 9445818464107210014896) (lf 7674638256163890004000) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13624270987) (lf 810743599498428462) (lf 13624270987) (lf 13624270987)) (node (lf 91882494582086001678942224) (lf 963865983540953134) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 124809335210040) (lf 14430134467) (lf 14430134467)) (node (lf 16443482301) (lf 1153025970023153712) (lf 16443482301) (lf 16443482301))) (node (node (lf 46732801122323) (lf 1144031962157006934) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989973884518550) (lf 927843783457488954) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 193520556703776) (lf 120958896668684) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490077) (lf 140753059414120) (lf 3490077) (lf 3490077))) (node (node (lf 10805797015) (lf 927853678659469340) (lf 10805797015) (lf 10805797015)) (node (lf 55531042086981) (lf 8855419053356566134862) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133264657432618) (lf 120958896734228) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178833))) (node (node (node (lf 1220741) (lf 95666571690012) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 117653516222508) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 1044959918052671508) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 972881983854592032) (lf 2023669) (lf 2023669))) (node (node (lf 43433863536651) (lf 1035923580733145134) (lf 43433863536651) (lf 43433863536651)) (node (lf 1532083) (lf 1144009971320225838) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 17181409379) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304358887615) (lf 140750106329144) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1252047977019793414) (lf 1080989263820882020) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 11585104749883086422042) (lf 8855401027962940342330) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 134705812644037) (lf 7010429358823966933006) (lf 134705812644037) (lf 134705812644037)) (lf 3309863)) (node (node (lf 1564823) (lf 1144027563506122780) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 126450683084884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 972865490508840982) (lf 7315693645) (lf 7315693645)) (lf 3473755))) (node (node (node (lf 598033) (lf 119852807454727) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 125351037239340) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 1044959918455324698) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 1153022670682914852) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214731789) (lf 918836587491065914) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995733) (lf 927840485727911988) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 140753059471464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 118760544895046) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 810743593928343580) (lf 12416393367) (lf 12416393367)) (node (lf 8523341871) (lf 9371873843126332932172) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 990896381156114446) (lf 128108608413863) (lf 128108608413863)) (lf 3522869)) (node (node (lf 12013854883) (lf 1035947767908483100) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 1026940568519573594) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 846764701210902554) (lf 7449927727) (lf 7449927727)) (lf 3539301))) (node (node (node (lf 1384601) (lf 98964972404780) (lf 1384601) (lf 1384601)) (node (lf 7010555477762724118670) (lf 7896044228741662457902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461298487312) (lf 124809066610724) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023639) (lf 140751985229862) (lf 2023639) (lf 2023639))) (node (node (lf 7674638256168252850316) (lf 117656670355540) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819308711) (lf 1035926877187604532) (lf 12819308711) (lf 12819308711)) (node (lf 14698569883) (lf 846764700271378444) (lf 14698569883) (lf 14698569883)) (node (lf 3178773) (lf 972891881875308612) (lf 3178773) (lf 3178773))) (node (node (lf 10404224881745549475850) (lf 963869282075574300) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 3825606689) (lf 9371927886321861476428) (lf 3825606689) (lf 3825606689)) (node (lf 1080992019110461640) (lf 1153011674492731412) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178821)) (node (node (lf 10846892702916925472774) (lf 981880382318559276) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5167996995) (lf 1022398488668962828) (lf 5167996995) (lf 5167996995)) (node (lf 62129454063665) (lf 1153025968546758682) (lf 62129454063665) (lf 62129454063665)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 1080966172666970156) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 1022424877082640398) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818463007429755056) (lf 846777895753285664) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1155085) (lf 927837189676056622) (lf 1155085) (lf 1155085)) (node (lf 131953275027624) (lf 1080959575597416494) (lf 131953275027624) (lf 131953275027624)) (node (lf 981902380672499858) (lf 124807321976894) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140753864720572) (lf 1153030368069730352) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 83417800140907063963435012) (lf 119855827910746) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 466997) (lf 8486430117691059191866) (lf 466997) (lf 466997)) (node (lf 843875) (lf 990896381021896716) (lf 843875) (lf 843875)) (lf 3244321)) (node (node (lf 10805764239) (lf 112156629106716) (lf 10805764239) (lf 10805764239)) (node (lf 125907840344261) (lf 8486529207877977800782) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941675) (lf 1153025968144105492) (lf 1941675) (lf 1941675)) (lf 3424597))) (node (node (node (lf 188423) (lf 98965106622492) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 131948912214060) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 1022407285433204758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 990906277968871456) (lf 2023651) (lf 2023651))) (node (node (lf 9961593105863934074886) (lf 837768495663366196) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550824083) (lf 8043618184630142189620) (lf 12550824083) (lf 12550824083)) (node (lf 16577667287) (lf 124809335308356) (lf 16577667287) (lf 16577667287)) (node (lf 17249059056) (lf 990906279579484216) (lf 17249059056) (lf 17249059056))) (node (node (lf 1237139) (lf 95660598984732) (lf 1237139) (lf 1237139)) (node (lf 103916399583387) (lf 8855419042361449857082) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003074085041039229092) (lf 6493974567954688507918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457325)) (node (node (lf 2214830097) (lf 125351037141020) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151171) (lf 1144039658134208596) (lf 118211393151171) (lf 118211393151171)) (node (lf 1974509) (lf 972874286601994262) (lf 1974509) (lf 1974509)) (lf 3375457))) (node (node (node (lf 79791760605869320014184452) (lf 9060483100) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1144039658134208556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893165199) (lf 1022413883174158368) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 1153025969217847332) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 102263507648570) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 98962489638964) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311374549144) (lf 7010402336126691033100) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293449) (lf 140751448539216) (lf 3293449) (lf 3293449))) (node (node (lf 14563877013) (lf 95663149137948) (lf 14563877013) (lf 14563877013)) (node (lf 1564859) (lf 1026932871938080844) (lf 1564859) (lf 1564859)) (node (lf 9076870067985174806694) (lf 140751985033230) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473723)) (node (node (lf 55528894341157) (lf 126450683084828) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 8486529214475047567450) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 972874286870429722) (lf 16175194343) (lf 16175194343)) (lf 3457383))) (node (node (node (lf 1138699) (lf 8926167084) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715618958) (lf 8855274920576303972398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 124809066627110) (lf 132505178579145) (lf 132505178579145)) (node (lf 206716105818168) (lf 8560118009296671146032) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1812127763) (lf 6443139079) (lf 1812127763) (lf 1812127763)) (node (lf 16577405095) (lf 8855464075059188760628) (lf 16577405095) (lf 16577405095)) (node (lf 14832845004) (lf 846767998806310924) (lf 14832845004) (lf 14832845004)) (node (lf 3162391) (lf 1153035867104346182) (lf 3162391) (lf 3162391))) (node (node (lf 12550627467) (lf 1035926877187244060) (lf 12550627467) (lf 12550627467)) (node (lf 175925618933792) (lf 1144026463994642508) (lf 175925618933792) (lf 175925618933792)) (node (lf 1080992019110232232) (lf 846773496901402644) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342661)) (node (node (lf 11745435815) (lf 1144009971319816236) (lf 11745435815) (lf 11745435815)) (node (lf 6107553867) (lf 1022408384273760268) (lf 6107553867) (lf 6107553867)) (node (lf 13577312604388730732592) (lf 1153035864151556122) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3473779))))) (node (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 98962489376812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 1022431474018287628) (lf 13758980291) (lf 13758980291)) (node (lf 141303419347153) (lf 1153049058291286042) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5033385995) (lf 6442811399) (lf 5033385995) (lf 5033385995)) (node (lf 3288719401) (lf 918829987938271278) (lf 3288719401) (lf 3288719401)) (node (lf 1080978823360086160) (lf 1022431476434206768) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1007675) (lf 936852088397889584) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 131950321729620) (lf 10403111059) (lf 10403111059)) (node (lf 16577454247) (lf 918836584202731578) (lf 16577454247) (lf 16577454247)) (node (lf 17114521807) (lf 1153018271025725452) (lf 17114521807) (lf 17114521807)) (node (lf 3326231) (lf 1044953874765250640) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 102260219002908) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 1080977167783460942) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 7010591491709087449108) (lf 909411) (lf 909411)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 2953019397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 112156629106732) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 140752723230734) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 882808891795603488) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098436) (lf 981880385204600878) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 9371909855430677545006) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 124808529936464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 140751985311792) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83572884127876) (lf 126450683084805) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716906541208) (lf 102261024522298) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859779) (lf 120960775716876) (lf 1859779) (lf 1859779)) (lf 3227941)) (node (node (lf 1564833) (lf 113255335444508) (lf 1564833) (lf 1564833)) (node (lf 1026932878649892996) (lf 1080981565829988436) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859755) (lf 1153035863748902932) (lf 1859755) (lf 1859755)) (lf 3408215))) (node (node (node (lf 1368199) (lf 8926167068) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1080981565829988396) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 124809066496022) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 1044956070567280672) (lf 1728691) (lf 1728691))) (node (node (lf 13892968591) (lf 98962489376775) (lf 13892968591) (lf 13892968591)) (node (lf 11363716797751741530148) (lf 7896125296833490157620) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134471) (lf 14765719651) (lf 14430134471) (lf 14430134471)) (node (lf 3293443) (lf 140752253812792) (lf 3293443) (lf 3293443))) (node (node (lf 2214797335) (lf 5637505052) (lf 2214797335) (lf 2214797335)) (node (lf 846779546229620890) (lf 1144016568389992506) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 57731273252903) (lf 846773496498749454) (lf 57731273252903) (lf 57731273252903)) (lf 3457327)) (node (node (lf 10805772432) (lf 117654187327516) (lf 10805772432) (lf 10805772432)) (node (lf 8486430125394151096454) (lf 8855419057754612645974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 140750106050582) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 1187973) (lf 131950321729564) (lf 1187973) (lf 1187973)) (node (lf 105015240155303) (lf 8043591159733843034158) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412361) (lf 124809066577952) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800663) (lf 140751985213476) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 963882479503720524) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 9371909858729212428340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558312547387064346) (lf 972858892767887372) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293453) (lf 140753059151976) (lf 3293453) (lf 3293453))) (node (node (lf 32437539397651) (lf 1035923578652311580) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564847) (lf 963882476886474828) (lf 1564847) (lf 1564847)) (node (lf 7047274569) (lf 6493974571253223391252) (lf 7047274569) (lf 7047274569)) (lf 3375425)) (node (node (lf 125906229469349) (lf 1144039658134208540) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 1080989262411497568) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 1153022670011826202) (lf 16040911055) (lf 16040911055)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 918836583665713196) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 140752723214348) (lf 14698537163) (lf 14698537163)) (node (lf 132506789224625) (lf 846768000148488224) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624254603) (lf 131950455947308) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 927837187193028654) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 140752723509296) (lf 6107603027) (lf 6107603027)) (node (lf 17248919741) (lf 140750106263600) (lf 17248919741) (lf 17248919741))) (node (node (lf 14161240211) (lf 117656804655190) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287270038) (lf 8486421110491804434490) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 139652608213198) (lf 855787292689154060) (lf 139652608213198) (lf 139652608213198)) (node (lf 3277083) (lf 127558114541672) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635340) (lf 1035930175722176540) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 8855401038958056620110) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 855787293226024980) (lf 811051) (lf 811051)) (lf 3490125))) (node (node (node (lf 303109) (lf 95660598853637) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 113256140750892) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 124807187431444) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 120958896832544) (lf 811059) (lf 811059))) (node (node (lf 112159850864772) (lf 95663954444295) (lf 112159850864772) (lf 112159850864772)) (node (lf 1482931) (lf 1026916379263762478) (lf 1482931) (lf 1482931)) (node (lf 1540295949585891398) (lf 15235514556) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 17249067255) (lf 936852088934760504) (lf 17249067255) (lf 17249067255))) (node (node (lf 1237015) (lf 139647037456480) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 963872581281824826) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280644) (lf 1153049057351761932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211559)) (node (node (lf 1269903) (lf 1026933971449659420) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 1080983764853276756) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 140752253517844) (lf 7584194661) (lf 7584194661)) (lf 3359067))) (node (node (node (lf 204805) (lf 117656804573212) (lf 204805) (lf 204805)) (node (lf 11068532857727317475340) (lf 1035947767908483116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12322920480632667160590) (lf 1022405086678351898) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958517) (lf 1153018272636338212) (lf 958517) (lf 958517))) (node (node (lf 2214731791) (lf 1080962875676033076) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447603) (lf 9371864822732938641460) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430036119) (lf 17181728984) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 140750240579646) (lf 3514795) (lf 3514795))) (node (node (lf 3825475609) (lf 125351036813340) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 7896134317226884448332) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 1153022669206519822) (lf 131407277777063) (lf 131407277777063)) (lf 3424565)) (node (node (lf 11476967587) (lf 1144031961552699420) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1144031961552781398) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 120960775798806) (lf 7584210991) (lf 7584210991)) (lf 3424613))) (node (node (node (lf 1253521) (lf 139647037456412) (lf 1253521) (lf 1253521)) (node (lf 96218744414351) (lf 9371756733043346669614) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 1022413883442593828) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089207) (lf 140750106181670) (lf 2089207) (lf 2089207))) (node (node (lf 11879587985) (lf 1035940073407561804) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 8855419039062914973748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853203) (lf 990876589812301836) (lf 14832853203) (lf 14832853203)) (node (lf 3260687) (lf 1044953873557291070) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 918833285130780700) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228325425) (lf 981896875395989580) (lf 4228325425) (lf 4228325425)) (node (lf 132506789404841) (lf 1153009475469443092) (lf 132506789404841) (lf 132506789404841)) (lf 3506497)) (node (node (lf 1026919682161262724) (lf 810743593928343596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143177) (lf 1144046255204073568) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 120958896783386) (lf 16040714415) (lf 16040714415)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 981886979388424236) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1022408384407977998) (lf 1679437) (lf 1679437)) (node (lf 8892402629997261095088) (lf 972874287273082912) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476885643) (lf 837765197128482862) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849705) (lf 981880382318870574) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 1044959920468590648) (lf 14430134419) (lf 14430134419)) (node (lf 15906611389) (lf 990899681972748336) (lf 15906611389) (lf 15906611389))) (node (node (lf 46731190542357) (lf 119853210615813) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 7896134307331279798330) (lf 1515577) (lf 1515577)) (node (lf 193520556703776) (lf 1044938477039058956) (lf 193520556703776) (lf 193520556703776)) (lf 3522845)) (node (node (lf 10805797007) (lf 112155823800348) (lf 10805797007) (lf 10805797007)) (node (lf 97926681079912863791333380) (lf 1035941170838765646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 1044938477575929876) (lf 1958125) (lf 1958125)) (lf 3244369))) (node (node (node (lf 1351813) (lf 98959536390149) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 119852807913516) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 140752723279892) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 990896382364074016) (lf 2007267) (lf 2007267))) (node (node (lf 9961448974183116652550) (lf 1080959577006932014) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466531) (lf 9372026949020989390894) (lf 1466531) (lf 1466531)) (node (lf 14564384979) (lf 17181728956) (lf 14564384979) (lf 14564384979)) (node (lf 17249067199) (lf 972881985465204792) (lf 17249067199) (lf 17249067199))) (node (node (lf 1252047976952643590) (lf 1144039658604183652) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 94905178124557991190806554) (lf 9371909862027747311674) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644005) (lf 6124994650483552600078) (lf 134705812644005) (lf 134705812644005)) (lf 3375405)) (node (node (lf 1564815) (lf 117653516222492) (lf 1564815) (lf 1564815)) (node (lf 113812943986883) (lf 131948912312404) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315693613) (lf 1153009475603660822) (lf 7315693613) (lf 7315693613)) (lf 3490139))) (node (node (node (lf 335897) (lf 119855827861532) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 126450683084844) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730831) (lf 140752723329050) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 118759873609764) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 927843786745823290) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 8855364995867386429492) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564376776) (lf 5903597691702104670220) (lf 14564376776) (lf 14564376776)) (node (lf 3211529) (lf 140750777450566) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 837765192095219740) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 963882476215369804) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394310) (lf 1153025967741452302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 1080983764853276700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 1035947767908532314) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 990879889286758426) (lf 8523735119) (lf 8523735119)) (lf 3359079))) (node (node (node (lf 1646745) (lf 102263507337260) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651750) (lf 8043618181331607306286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595533) (lf 124809335046180) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986815033) (lf 846777896827027504) (lf 7986815033) (lf 7986815033))) (node (node (lf 1204243) (lf 119855693643860) (lf 1204243) (lf 1204243)) (node (lf 12819308695) (lf 1080962874132398132) (lf 12819308695) (lf 12819308695)) (node (lf 14698504347) (lf 7674566187574735667212) (lf 14698504347) (lf 14698504347)) (node (lf 3195157) (lf 120960776175684) (lf 3195157) (lf 3195157))) (node (node (lf 10404368996933625331722) (lf 981883680853491740) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 175926021652528) (lf 1026932871938179148) (lf 175926021652528) (lf 175926021652528)) (node (lf 1080992019110461608) (lf 846767999343181844) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195205)) (node (node (lf 88859811084653856798556166) (lf 95663954444332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 1022401787203895308) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992464) (lf 990899680496353306) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359091)))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 1144016568389681196) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386436) (lf 1022425976594284558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974965) (lf 972878685319659552) (lf 974965) (lf 974965))) (node (node (lf 42334217805837) (lf 927837189810274350) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961229026295952) (lf 1144009971320127534) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 46734814781461) (lf 107764756799556) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753327849660) (lf 972891880533131312) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 83418980732527781374738436) (lf 1026940570734198874) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466985) (lf 8855364999165921312826) (lf 466985) (lf 466985)) (node (lf 811075) (lf 1153025967607234572) (lf 811075) (lf 811075)) (lf 3359011)) (node (node (lf 12819112087) (lf 1026932871938015260) (lf 12819112087) (lf 12819112087)) (node (lf 918844288368394372) (lf 8855473096552094679118) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958115) (lf 972885281584218132) (lf 1958115) (lf 1958115)) (lf 3473749))) (node (node (node (lf 319495) (lf 102263507337244) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 139646433132588) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1022408384944848918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 1153035864554209312) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105863866925062) (lf 918833288956182580) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1482805) (lf 837768493180338228) (lf 1482805) (lf 1482805)) (node (lf 14564384919) (lf 140752723673156) (lf 14564384919) (lf 14564384919)) (node (lf 3162371) (lf 1153035866164822072) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 98959536521244) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 9371927876426256826426) (lf 102816351084699) (lf 102816351084699)) (node (lf 8707908163813707907236) (lf 846764700405596174) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3506477)) (node (node (lf 6509830173) (lf 126450682986524) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173379) (lf 1080990361923141716) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177933) (lf 990888685111476246) (lf 16175177933) (lf 16175177933)) (lf 3408225))) (node (node (node (lf 1187975) (lf 125353251864604) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 1144046255204073516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 103364831240224) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1040503) (lf 972885282657959972) (lf 1040503) (lf 1040503))) (node (node (lf 5436219409) (lf 102261024309255) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 1144013269855010868) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374549144) (lf 7674485122781442850828) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326217) (lf 14765719740) (lf 3326217) (lf 3326217))) (node (node (lf 12416458905) (lf 963865983540641820) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 1035940071327039564) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 972859992816402452) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 88255274378863047984037892) (lf 131948912312348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 8855473103149164445786) (lf 14027399367) (lf 14027399367)) (node (lf 17114734831) (lf 990888685379911706) (lf 17114734831) (lf 17114734831)) (lf 3359083))) (node (node (node (lf 1006739467) (lf 119855693643820) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 9371783754641110941742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579089) (lf 124809335062566) (lf 132505178579089) (lf 132505178579089)) (node (lf 206716105719864) (lf 1153022671488221232) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10134659219) (lf 9060483156) (lf 10134659219) (lf 10134659219)) (node (lf 16577405079) (lf 9371972909123995729972) (lf 16577405079) (lf 16577405079)) (node (lf 17114554583) (lf 7010510422517748121612) (lf 17114554583) (lf 17114554583)) (node (lf 3211543) (lf 120960776192070) (lf 3211543) (lf 3211543))) (node (node (lf 14698111115) (lf 1080962874132037660) (lf 14698111115) (lf 14698111115)) (node (lf 4765294659) (lf 9372026965513663807564) (lf 4765294659) (lf 4765294659)) (node (lf 1080992018976014504) (lf 7010555462912068419604) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3162439)) (node (node (lf 15503532199) (lf 927840484519739436) (lf 15503532199) (lf 15503532199)) (node (lf 5302214667) (lf 1022413881831981068) (lf 5302214667) (lf 5302214667)) (node (lf 141303419363561) (lf 120960775831578) (lf 141303419363561) (lf 141303419363561)) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p30999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d0e11c8f42a0d735bc0c48cfaa0d335bc67d81891bb1419e24884e68f271fc43c9506586aa0d4c44b4ced99da33d40c48dd499db06140c58ceca0c70aa41635061858e1f463e887f10ea1417e3e7880b0e75413e141904ea0bb168c30c4f699ed218ca825d04b00b9416e132826b0691416611e835b04fd415e033806b053541562ef86b8a0a717742ac505197e21d9a827c23504b91ebe3d7881b0f7a1442826c7f10fa115262e885488db3200c36c805ca06740cc02e426784ce081a37ec8130df91fe640b87f90c651c760e2871d0e011bde40a86f6a097411436b47498e921eec3784f9581f204ca371cf950dc5412602280470629411e32987fb90161fec319474d902e1d32374c8130dd11c76401871c9f4b19a42578fa50a91411640a86e2a08706dc22f5041836a0c4281fc141062140f60b080ef00f540ee0228047062140e637188150dfd40de1c784a09243248448f807aa06b1e6425250338db2200c3cb5031808609fa393c8030e4d40be073807a9e8b058c03d47b78cce124427387b70f8e1d7c4118f45066540b62f1827aa057052425844ed8666409c2765029857a0aec7e650278ec21dcc3dc50258cd6179435c50238a2a1b2e36587ae8f53202c3d4502181e601ea80fc7730ec11f763f887dca03b0a0c12f46a78d061a9c315832ea0371efc28950198922139280bc0f30912405603c82a4a02716cc7d947898f12205c3df4fa78a3a3e9a808c6650ba21a92807c5a50c8613e2806c3af0a912e7e2dc809f173d402e2bb9009845a0c9a267c4cf0629401e40d8766a00b0a0c1bd50038b7a1af2384c8130e111b6e36d805ca00316a412082431e393ffe24884b09ffb15542bd46d38da61cda7fdc5bf0c253fe60c3824c9fef172c3524ff58bc618623f1c7e30b293fce23285fa9fe30ad47d54fd1847a3f427f7c1651fc53fb611e85aa9fd73f342d54fe98ece0dea7f3c81b0f5d1aae34186aa8f8b175c35546cf8d9e1f127f2c24302fa3efe1ae8fbe9fc70ad41ae834289b70d5431644d789ae01dc26d42a1845e0a6a14ec2a100e20a727f0c67502820c527efc7e90bf5104633a8314881b104420680269fbb1a0c33285d10d4d153628e854c9fb71aec35c4fd986d21ae27ebc5250a52081a3efc6d30fbe16527eac78f0f8e1cfa7e9c6cf0f6d3f4615a8fc582ca3f123d8c8170f613f3e15a8fa09f9b102c20380269f971a94242c4850f613f2604c838b021e009a7e3c2910bf13f161b083489f871f6c40f4fc18a4e14a40134fbf856a0d227dec6670d491e363f8878c9f7716cc23283f3013e10827dccf270fd13ede2e58fb58d061a9a7d9c2910bf53ec629186570b8214f27d7c0c71f5b08f41b0827a9f5719d40a0830e9f371a0c7cd47db90161f6a7d4c235050a09723f0c7e10b293e9e1d7854c9f4b1f743f887aa9f3708d41aa82830d5a3e6c12e4fa38b2a1ed43f887e29f430d741a04f9f8b3e165c7cf46a58d061a927cfc6570a791e1e27284210f5e206c3c34f9d82c60c9a3a3c7f10e8d3e6e3a387f110411b6e3f386da9f330ae4324810b061d0bbe01b821f039a07b2172c2e50c760bba7cbc0ef038d3e5640a871a9f27041408186489f230ac41a04f8f847e16aa7c6c2af061d049601a82af0572049278dc6731e353e2e25b84bd0c913e2601a815b00f53e1e0e681eb03d2196c1744f85839a07aa7c1c049070e10141e2445b88b63c641e583c908a60e0c21e4f1987ba0f7c21e445b88b63c627c0c5e7080a16aa7bfc047044601ea7bec10102493dee27b85aa9ef304040ad8124899b10242d544c7899a131c3244f7787be114c2434f7580920f8c03d4f739c9617d471f4f6f80663dba7b8c5250cd619227b7c10105b60492054c03301511c9640a872480030024001800100ba0ec436a877f90261dfa366c1dd0d993db62e086570d353dae1f6807a9ed31fec405875a8f1703fc09546cd872a194404f851b0a661f3c366873b0f163c8c2c984229ecf01bc26c4f65891a12ba5f8c81b0ead2f7e7a685108d97206c3de44858d962072240c48100e612125cfc46307e6108232ecbf113d206fc32e8bdf173e206640c86d31ec71ef42894f6188c614527a2c58b0d4d3c961418f248cbb2fc44f4865d0da63cf63de8bd09e4716e47a24bd1837e144a49dc51b0ca616dc79e465d90321ebc341893b177e123c27284e70b1205940b786a50d562d2432e8667069e0ad45e8834902820c54120823d1e453d7e15882ec8a77148c29d4f5d8e02200c3764f5b8cea19227acc1d90502092a7abc40909f13d5634185d707fa1a9431484e4973f1a0c280850317a22e7c33385d70d493d4e2e284090d423d4631c84f88ee320941bd86d18da21dc27a7c2b50c913d3679387bc9e970e6c0134f49856a0d027a3c81d0eb3205c3ac4f45813e093a7a1c2a9065d3d0615a8f3f847a0d0279ec1dd0a653cee23185109e730fa42be462d8d061aa440e86cb0f620fdc2dc8f370c5a139279bc6830bb208d43538f358b2a20743f0c8170fc13cce3318f318c9e3cbe18e867c9e5b1a1424784e49e570a0c2ec835506ee1a9c794c7671e4f206c40c4f25837e0dea791c30f0446081a790c09f19e93c7e04f818e9e3b13e424c849b004d3c6e29285e9040a157278cc38707993c5e1f983af089915de0378075054915d62ba80790aed) (ReplayFast.packedGroup 6 0x46c25451418bb22aca89fcfe70e2144f657b8be703ba296289dc2831c3544e632f86a8a26f1f042895135a11a0d02899c205062944c6314858909c944be58f8463162144b6337835f0d7144ae2d18348a25301bc093512782260c5c17451258bce19c41e18556a24707743298530a243196434d4fd98cde17b47ec511f8cc21fea88ec2b7040d446e32d8648a23307741635117891e139a88ac3950a65444e566846315ad4446158908d1f21443e19d8648a21b1214274510b881a16aa884d08d068d441e32d853aa20b163427251038112009a3dbc16f0f6d44061588342868b090c1a250ff8abe156287ec6d90dd943ee03c807509c143e624684b0a1ef03a422050f58abe14f2879c06f091143c615882e8a1df0d2c35050ed846e0cca875c5ef0b5543a63dd875aa1cf123425048198cce2064354503387b608748198472a1cb3f4c41186a8a1c7023405450e18e2a063a86fc385073d437679384e50b121a9286dc3a9095d43662af83a90aad435e7e984e6a1ab07440f450d387060f12868c5b50ca212341ca84a1083e1e343cf50cf8c96124485e50cd8bca19ac2ae8557044a15fa060c23f018209ea865cfd310464042864c7b109c9431e2e086570d314316325852ea187200c33c87a58f4a2012860c5c3073a14ea85fc31705cd1c867e98720a13f170484f50bd872a42a285dc16309c142e61188578a16f192c2b1867aa16b08c42be50b38f761eca858c4af0f521eca857c2110db1384670885471c8542b67c98128a157158c7c3c5b51f0d42a67d48814a14f20743d88814a14b1b0437550a38266428637e86c8a13f195c29d509d8b8a1a62365c6cb0a25426e25087d38f421f4a84cc4fd0d31425e2e284fb0d311ffe23187fea10b171434d50838922419e1fb84e4a03308bc2bc500d87fa13927d4c4a11f4b1e743d94f9b8c9a19e27cac0e300f53e1e1ca852e866f08e419b4f43844e07a2795c22f0af91e463c88f178f5212ba73ace750a8e3c0240dc3830791205e2b18678902b0fdc79644ed8d0e13b23c3c6850f0d204e28e8fa48f6f1a1c3db480b806e3e1a404c6831e55200e334900c900317647cd445b8092116a3ffc5d31e2d1ff621290848fef147484145d58d0617523f8c6871e851fbe01e8f948a9314742a44267808e099a3f3c68320cd1f9634290188faf173c7d447cd81d60a92199c687066514be28d852e823b00b408e41df805e077a0f0c02f03c10e5e0188396814b00ac05240a180560282051c02b0145029e01580a6826700f40994137807a04da09ac03d026904c601e8130824300b409040b7807602da05dc03b017502e601d80b8817f00ec05f40bd807602f20fbc03f03ed07e601f81f883eb00fc0fa41fb807e07ea08fc02d023d0ece02083b2876b01041da43b180820ec2354c6830d51152e28e854a8e73205c39c4713902e1c4a3cdc8170f351f1e40b87cc8dbf206c36f46dd90361b723d2c81b0fad1e0e40d87a48d8b1f9c36247338fce1cca377c7e70ddd1de63f387828d87200c361477390061de2398c8030e611c0640187008df3200c37c47558ee61d523a0c7730e811c5e3b987168f5b1f1c3d647a18f8e1e823c7c7c70f1d1c563e387148fc71fc43f147cf8fe21fba0e5c80b03951eee40588088e9f202c3a7479d90161e723bec80b0f9d1d963b2877c8f0b1d943c247358f761cd2394c7bb0e511b0640a86c08eef20543bb470b902a1c2a35fc8130d7d1cb6409872c8c67200431947218ffe18ca38fc7fd0c651b7e3fb86328b2b1f942ca41cb8e42072a36ec71f0395017636f805c8daf1b7402e46d58dae0172364c6d500b90036364800c8d8b1b1400646c78d8e0032361c6c300191b06360800c8ec31d843b988251f691f1634187c4865f1a1c19743378d0e0cda198c68706610cd6343833489d31a1427444e58d0a1392273c68509cd13ae34284ea8a63146c29845338a3614ca366c5b90d9942060249080a0a7149482947578b7e1d5a84ac0eb01513ebe2f78faea127175c7de4f85843e3e127bcc0351ef13df601a8f7c9edf056c7b74207808e081a1e4c04907910f3602483cc878f01241e343c580920f121e5c049079507ae01b81ea9ea713ec7a940ad806602b20ebc52903ad0e36293838c825700d40954127806a049a064c04301911576292855c8f1700d43c540ab806602aa057c033015d04a601a8128825b00d4096453d8a4614f22adc5250ab5156629285588aaf14942ab41e9806e07a20f8c03703e107b601b81ec83df00dc0f743a180720e821cfc039073d0e9601c83a4874700e41d143a780720e9a29fc5230a7d150629185409faf011c7eb46bf8d7e003204ac0950b5542461e4852707121922847c64902224222846c5a704860904324908b892a125c01350898b4e169404d8fc0a083410418650879c663ad41ba8e8ea10b114424150838ba2152a840c387078d41fe1318261061941f672683731c1141ee2db81dd04951ab615a835d1fc117562ea86650d5939c66ab82571ce141e683c83751bc2061c68350799b1a06146f350779a3a366c0c58e36a0eb05840e34cef830a062c6774df7872a36846fb81891a411d5e2f084770c311b4e3698756a0e70b1c12590718ea21cf63f8873c9cb7396c6cc82c31d6941be1fe8f2ca00f06246274743a00e1d0a836cf2906f1)) (q (ReplayFast.packedGroup 6 0x430e2e6851d0aca430a92ac499093606041a482410486009a929c5690cf1494632f92509e5b3cb44ae52518b961a9440f87bb0d4617c490886bd24a23cbe1a58f2f12a949467b689650ad2197c9088678a49f06041a1524d88d20ff42264f818a4a3e02925c207061942fe90886610ac642fc33c52458d761a6a85fc80d0f9e49144b490bf12d6492633785df06d63f6a85fd2110cc2158c9048955055e16dc85f9248a41316dc18e81dd241142fe1a989570ac619849088659069642fc80852498ba2158c33092111f6a491e40f87bb0cf149162b085c91f8d490e113829aa483484433e523f855e19d4187523d8a06256a91dc50d12b548e6285895ea46f03cc14d52359f6a162c19752338f7619f2918cfc7245f19ec916c7bb0fd948ae148824aa0c70c748315229821e1272913c16509d53f1e2d98fc6865b163c19687f8a44b107c2308612a44715ac2ee86128e3f1f8c38f5221a25a25aa90fd04d0f6948762e583532335486e1a98237232d41468288376a43319bc8e047f38f1e1fca90bc5cb0b6211b42fb5215846e0cba909c23712794846326895ca41f19cc32450bf9042207c82687bb0a6219ec0ec90bea4034804410520d85623d7c173815b024d1f1e3e387eaa2fb45f440f520b8ad2482629892050cf5481e2b4852ea40b1f1c40352038e821fd2900c7cf0bf147fe7a686a4a3fb3ee435251fb855e3eaa8fccf9323e147de08581090c911bce3c286f284ef17a413b51f5a3da1b22223c5970b42110221fc4470b3610fa8f9c43b085616aa8f8c159024d47be2a381f6a3db1bf409844c18aa213041e451eb8b3a16a422140a78316029a08fc0fb030a047a8f4c3ef0af615042be85bb0af5479e32d8540a3cb1e1438351dba3b615f28f1c0f3091147862198488a3bf03b424351dd80f2476e03a84d8a29301d48a4400b8262002c0fa51d982be071a8ebc16123a6475603981c6a3a7058426f51d18ece0de28e7c0ff024d473607782a300ea071a8e5c0e920e947261ea86d8886b19cc2f482050ab1109e21384350b55471e10a802f007a052436d43138626190418551c589761362086c10d0c91470e07c811ea3830abc32441d183a207b2171c22b00423e4c17191bf8a6e07b28dec4c109b946ee25684d8a373040409351b785fe0bcc32451b58a720e8a8d9c42d073d46c61e3856b090d46be04580aaa35b1bf43f751ab83f21cb439151a980fe02e405191a7a08a1baa8b1c11d22c604ca8d2c2b9004d02ee03f80baa34711c437651a181fa05dc09987010e1914d629a83a28d4f3c9c5f886a6a33f1da43b387591e4e1a9a8cec6450c7a0c428cdc68723321f8c3ae88210d4d4666313862f232f3ed47a3832ea32b08a40f55193828e330407e86ed0e0204ca8c8c1c903c207e429585430af5461e3cd8806a2fb1eec33d4c478cc612ba23ac67b08bb18ac19742f5836e11dc2f0840508be11dc2f085bf08ea185c22e8c4705f20bd48294c47845a10142d58263230e45f4623518780e60a6a623c405230e1a246235187880a116c21e83bd074511d620285bf08ee178411881b708be0f8c8c38477080a17840db845f07860efc2a8856b0a0611d28c7c0fd0261410e06880cf1c2934f60ad82d9064d330604180b898fb03740698d3c88eb10142f085bf08ba16ac23b845f07c6460c1d18441011a0d7417883670c921274010824488e31c04098405588e2015423a4c758ce6157222ec40508ee1784292852308ba08c42bd83e3208511760db85f10bc211dc2df845d0c2e0bd4224822d0a4614a420b8cc118fa332c10883db1846034c23987970e6207ac63a918b839207e222ec477080a1784821918b0b7e11dc202854308ba12b440d843d0bc21a4465585aaa31b158c5f4518b8b7e11dc202854308ba12b440d8441087a169c0468689015201cc623518980e201bc19347438e860dda22ec4770bc216fc22e86170a860f8c1189187a2fa15ea8c2c64d0c9e2b7a8c0c6651fba3f0c2a4517d8a46101432b8c4785f20bc4263918088bb150c23b85bf080a117403980eb08820bc440d8383230646141d1425f8472097a40dc3dd103530763dd881e88bb0bd4116860d009211dc2df840522fe178417882f722fa0c9432c807b1e321a4422e85ab04c60a6a22ec1c70b7e11dc202917f009201ec1ee90c1079e105c2f8852903d60bb409380f70202329c2248c4708ba3072623c05108e61e5c3808137188d30768c38c11182e304c60e8c25007a04cc10880dd006242828c3c0d308e61e5c3ca87010dd204cc05c8083187145f617882f90a8608b423b85bf080a0c9c03b9181077a460c8be84c6a30b148c26351838d12195c1d1843ca3030124848881b0d1210f2135c26b01ca0a6a8bfc039006611028bec5270a120f228bdcef11d8a0dbc75351798d5645de7a68514a2eb12343fc5173875212d28b8c1930e2e1e8a8b7c2b51eb545b60ae812ca2d70ad48a351698236459e24684a49f2b3e5413d516581d202ba8b1c6f70dfd3c8e0ec8f22a2c30384057515f8bb23ed28aec65906960ac434d859d068d456e2318a88a2b3046c164515788c62daa8aac2b5061d454e3678512a2a3085c36d514fa2561a448a6512b856a0d7c895912ca29b0ad41af8342a22b16d488a514b85520cc28a4c06f0545451e1ad823d069145161c4849ca287) (ReplayFast.packedGroup 6 0x4cac726820b042e39a474682fd26621554996908b1ffa446c744933382c64c3a998ce85265639341058e6905fa085c74682b9021236ec02d8057041203dc00d8019002200840118c851d12058c1f7931d095a422c09986490e0614d43bc8e8306fe0ed42a1857b22364c3a997c189262d4cae99582fd0cea39a41088e8d263a3a22996c3e307914cae642932b04120b447ce8e88a657125c994c4d71d114c9621b80aaa63b058c8fbc3ef09b947b68f686f48213082464281091cee0bec17f8e690422082c746931d1c9904260848c85041e085410e8e691c9a3a3418491f6a647105c07480aaa3ef4b7c8fb4109841203fc99182e500420424174865b03d54c8e9928e8d2646082464282fb0ce639a498e820b1c994c9e07480a8a6474c8c74693258422087473482fb1ced4c8e1048c85264647dc32d93210af54c8e07f81090c6a0bfc174532187de3a2298fc417083a02ac680531d821600848fb82d1237d446e157911aa6370e0c1ee839ea633036420e80a2a62f0204051471d828e1c740995315846201ea989c07f019a02e2178c2f905e21922988c22b1ee94c3e1188326a61b022c054530b82024b628e4c04123914c26008801900f54c1e007801700f50b767c9812685a30b741688648a60b01bc03984e0a37700f40a286c90dfa46ec099530387d6114c25d83c4a60310dc1cf52ff846215ea97ec5e70ab1047e0a5811ea5f7023404785aaa5f30fac97bc15725eb12fc26c51b587d246d2979c25b016d490610f9240a5e3112c05c52ef80e201e4055801f073d4bb61bf854707654bae07080a8a5d300cc074807aa5cf0d443f852e58cc61234326867d100a12ce3c184b2a5c70d4c11b86a6a5c303ec161811c84a3091c05242498492161412852df8a6e0bba36bc03f07aa151c36b92dd8e6a07e296dc14701fa1c7409852d982ba049a7b3c0731ecd4b5e10581c903c14b5611882290a79099624384830b7e1112049c09304ca03227b5c0f31ed546ce1f291b2a5a7020c05b42df85be49fa053c0d5014d4b4607d811d259f1bd43848176a327033c8c9525989fa1a82649c48f24b130be6178c92a59b033c61052cb9e4e1aa2844c14501f204c257ec63d0c8a0c54824813d2111068e31e86450346067418a4afb8a46149457d856515f94b2630685749863052c6184c5398a6061c60151ada35a1b22963c0d501020282962cc9306ea3212961c15d09c14b0609382e8a3ab01dc8ea51cf85d20c3c0a8c151239d4afe07792bd82b2071a95dc1a504fd30be61782c318e54ae60ac80e9038d3276642837319394ade21980aaa56b30bc0c28c52a567056c8dc4c0781aa037460352b19342158c4cf52af8036049a948d29119654ab6601818b185d49ce16d9272a557142c35e52a981120322953c50d0d7920f61f0883ca54b4a4466a52a380ee4a8a948c5230a4a4a42951c079064d4a860ac812ca5234a444f1c5650ad2278a94fc10102551b8e37181c4a53b148c29282310af601dc19352738a4614a4939529b8a4614944ee856313b52f9e5f38be50ad22faa5f3c5630aca2f9a94ccbf10e954a5e0a381328253006c0945295937e158c4de52938c7a190c292852709aa114c1e352918a4614944f2c9e90ac62792947c6b70d794a3624884e6a517148c29383a2a173148c29290b92032326241ec5250a4e12ec1e44839907220f403d4835906220d403d5289844a0c3281dc63d0c8a40ea943c1c700ea054c942c63d0c8a1494294830f06220d9c10352838c7a19141b5830e992f31e461a82c3192d4a060df8c68a4ff056c0964331903a1d64198527d9816062c619527b8a46149c1f383a2a3c303b48f0527981da120a93bc72d0d9149d60bf817b1f8149ce11481ec993331b464c8375191d49c61b586b8a4df148c292807700ea15e2936c071038d49ae1fe84e8a4d30fb430780f3090d499e32b86a0a4cb172c3554ffd87c63ff2269c03d09a634e2931c5970b3a09ea7fec2251ff9355e1c183a29a9f130c6a2c3e109b9134e26981a11a85134e01f8d45060a0bec6ab83711a9d132e26584d30c9149866a683751a9d497e38d86f7023949060e681e8988f12446235237857609041a052078a8208ac29d4a8188da11a454051ff8c96481a87bc0f121ed448632f91ff0a2542fe077907492cf08c40af832692cb088491b461da24225ac30e895f12ca255432f831d2482201479386a50bae14244ad4965856218744af8831106a0d2c32c8963127a25944b38671222206c48844965a24225ac32f861d12be404485f881f104625943dd86cf0a4649042898f8b06e248e61ae8ecaa243187491c4fb38696448230ecfb312d218744b592218bbe497a797c8050cf91876333861d0d4a207c40e87b10f7648844b087e702ca3cba910c7bb03023cbe7f1866724223cba30ecfb312d248442c4861d0d7625ac2eb895b0a0625844b184910cce488230ec61d12d60d94286902512b6174c4b3461d8bae256c28189612422171c30e896309221624910c4e50f663f4c7f387bb10461ef4354851306e219f230ec6672441186e30e85970c35200e28e8802a4bf1aec896525d8bbe44b292ac64724a93cb61fe8f2ca4b71ec480652598f5e4032928c6911c813ece4b1925112d624f4286895b08d23ecc288525789ae385a7d9c5b308d217343e187cf1f65))) (q (q (ReplayFast.packedGroup 6 0xb7e16f82dca20f07a488381eaa3db084429681c903bd09ce11f8273012947962aa83c6a38b17bc22f51c381d64c328ddc0ed086646ba7b5c0f120e902661178f6a812f026404b85aa818703b406151b38bc210142df85aaa3470f7c1e3427d998203f48d1427584fa168c13a45958c4e18942ca51b1956a3c6c5f650fd8a1a2c62861c4090b8a14d431c86a09ffb17049334e879f2219642ce86a09d0b20943554e69a09a14ca6a3c0e926191dde33490c28e0f17742ab4535833613e2262c1452385130615c8110821b043c086412180fe0482171c07524d9048606680a28213170c29e405980b201d403c82e2820b07240fa410380620f5c36d4059821203dc011805901fe36ec01e85351c26051c0818e870982351c0678e89024203b4680802b098a3a142a992970e061b6c1e881051d05154e2568f66898b040c74384c51d1113060818e8701ce01640818e871d12048600c801102ba0fac03d4105a3663a2a081c5351c26016407f8dbb020a040c08480f70036008c26087071a021ddc0188e830aa60384090455380b214d470980dd01fe36ec0a381011bb603dc6a385531d0a468c3c045538eee00c4741802307ba0e7c3bb80311d0603dc084805901fe36ec29a8e130046040c08284c10e0e154c6804777804601640818105098214d470980dd01fe36ec0a387769a9f0f8403d478181064bc2260c3cf07b60f4c74684c11d091c1e01580dd028e1c1a260cc8507ae3a0c2608e888a6b01643c08d4e898314d426086489a9f4b0c744478180e64af402c46e382b2150e07881c683db1b8c051405980b23a22090d3251d15042e27884fc818710bc055405982423a342a18e8707b6042c70980dd03da3a141f080591afa00b4084802309760f1422487811b76041c0ab8ddb2612030c6a3803b21fa33023c0c0dd24f11dde08480f70e0f00f48fa454383da3a14262c023260507b60f68e87098a4be46dd44c5803635f40858e1303da3a1c26283eb00b203dc00c80110042150c065807b0262058c37f8e770dee047415f82c303d239322a1cd7d02423a341ea804100b24792262c18b1a023a2c138c0ed256d07b60858e1303da055c2628dba83db35f4016804102423a341ea810900b2042c70980dd0daa1ddc36d86fb01ee006c010827126120f9c741837f263e0e5c295852d098a39346dd81ed020e0afc6ed818502391316020810902423a341ea80591afa00b406e8ffc84e301cc13887071b7509c60908e8d07aa35f40858e1301ba00b408480f72375042e02c81211d1a35f401681090a863a1c0858e85033606946ed8d4701a6020c22591c90dda02e2085c3e102c2471202cc1211d1a35f4010814300b2052c0a2814d1c2636ec7448e77020e042c6ed82711a02062404087811d06353c742837f098a3a1c2a1c3eb0a851e061f38707827e1372262cc85083a4c643728773072e14ac2968e4d03da0b4426284d684e335f40a28dbb029a39dc744814b1c2601640a181211d1a006c00c802125d20f841f383eb1d0a3a0c743837f04e24c8c38387810eee0e5c295852d03d63932383d2ed05f639a2138c44b0366351a0a9d1ed02390486744812104e239346be83ef02a64bdc6dd4153828a03dc0a9811d057e0b0c9998e7682a71c1c37a41219afa04848d88152a60305842704553886e3a2a0a9c117005a042407b801b0046384c0c2818b1bb6340474581070aa636ec01e93211d124c0474181531d0e0f5c36d8703252e12b426b415381da02a2090c2711c9a35f499081531b7604847445279807a479601681091ff9154e06580dd235e10cc7434121828a03dc270855302c61bfc73b86f7058604828d8d32105c6058474441538032041c6ed81850312384c680815325d10ed61f784e084e309c46dd8e8902ae0fbc13892f51b750b8e2708e8884e3008c1718e8504e23a0c1da83d71d124c0c743454382c203c498443b585c63a146be8145007a00b40848e89076a150a7fec6c90e0f1bf42a94543828a00f4016810901ee004401080231eea058470985530dfe1c0c37b86db0a8607b415f81bd0239154e07b81308a87058470983e301ba033c7438d4708aa46c21dac0f7019647d2171c2e307a209c474142e39afa05140168e8904e23a0c26b837f07de00f408480f70032004425681330e0e1bfc38185430eee1de436d83b10196112403d81611c2615ec06a80dd0a5634047438397082e49e2159d1e5076909c601191b482133ff473b821d1d1a4c847fe8e77043a3a3410a8e4d041e39a40848dbb00b6015c029820901ee00840118c8504e2040408282e31bb618d42a9920f04a619d42bd83c90a5614e47428e8306fe04c437f87030eee1bbc1cb92d3082e351c8b08d01083a07a4743812301ce4c22138cffd1cee087474682151c9a083c73482090042321415991bf266e081c15c8e8904e2192499cc67509ad09c61298ffd1cee083c73481091b76015c02980f7190a18fc0878f991bb609c46a391a325a54cde74480231ffa39dc10a8e4d043a3a348da8e83041e39a42aa8e8506fe150c26b81091b76016c02b80f7095a1c1e1da87850e0e04ca405c16125d10ace7fe8e77042a39341078e6904120acc405520f8042081c15c920ea66b153c10385e30af94cc629c857aa657006c054525fa4be07127fec01b003200440108023190a) (ReplayFast.packedGroup 6 0x43b43ae875b0ebe2fc439e879d1fa61d9c24a84eb06f602741f8818b088a0e3c2544de59bca4a7c6c547d78b9e1d1c3e787d721fe3f1a9e4c7470f9e09742fc90ff83e643fa9b3c51d0cc24d9a363c7290d8d4f1e3269232a757123c9d553c585220dea20cc4190bf50fa68f383e90a794f0e33184b087d30fa41cf53c1880a110a9dfc5cf1f8d13362df84cca77b44fc0c753bb8ce2414a9dcc09f0b7209329dbc07500de0a6a9dac0eb01554ece6ca8d15031638ba9d8cd011c26062c6be53af845a0a6a9d6c1ab061d4eae1fe84ea9fe717347f953a98aca17e29d3c65b1e954e9618e8e76a7470ff411a85b30b9e4b029d0cd811bbe06246824439885210e42d5539d8ca20e549ce939f891e4e7a905c5af24154e7e1fb84eaa73b487c299539b81d602ba9ccc6510b5e15a4247839507ee14bc90f84eaa72f173c2fc5395900e1d341644f4b8b8614ec7a5853ca7270d747404f4186b63d029c6d38d1c254e469ac9369073d4e3e1b0934ea71b34040c38ddaa6df198c33e4ab79c3236040c28dde94bf2adc9b78a5ea717362c6f281891a154e2602483c1004d4e1e15a8fab0d5a4e161118206a707452480452c18aca4b029c0c0ed261909de1028276a6ff0dc470c537d83c616aa9bdcec106de3a8a55bc29105062ada899c6732265387e70f836f06e2385a9bcc0732029387e73c83731c3d4dde0a88f8ca6eb0f8c7cf537386de3a229b8c06f0191461e8c38678871703cc15241e38716127209dcfbf02fa05e415a834b0b82195c29190491e9e04ec012849d1fc2080c0f1536f851627f2903c647067613e20fec1fd248215f429e4f9fa40e15f429d413b8b82195c9ac803926d2148c324810d1f920e142d5849d02760c3492093351f3d04ee32b85c126d24b540f483271f3e04ec99a8314a6d34d6403c83e926d14db615a83490b52090412184f926b218fc24d849900724dae8248026a6d307a429e53638cc217242b2854b0f4a19ea24ac5b30499078e15a90490a463d3c9448495006e4904013830d062a078c9b153678d0a123c3fc53658a7a3ce42a052898a7a15041f48f39216a4a229b1c139064d4d862c184eaa6bf1594917535da45a19e29adc0e505491dde32687769e9707947a553598a82481c0f450c99f7a1244864881ca6af022c05652c19f8e46563ef87e89ebf0ac496081011ebe465417452c1856248340f5807504524b029aac23107c615fa9a9c2050ce610d4186855f062e19ea9a8c55f0bf14d3e11e8f90a69b0a2c90041d7847608040eb534b8b6e3fe29a4c18706f53fe61418ff920094d1e2b4917da2fa499231ac5bd1fb618d434d52018b9616bc932856924014d16141823520f54d0e11b922aa6833c6c21a933f87c60f123b8c5d905161dc435553238c6213aa917d22f0bf1485615492148e1f1b143878176a323082c8c8520f8d064c8a36bc2110dad48263299208a30717148c15091809242423c3c3f70f0d1c7607e871c8b233f5c907432d8b220cb28f4c23123d1476e1f791daa333161c8cc50a9891e42a285ec6512179430e27d90c2a5c30534970478181a61e02128c0d704a14bb61ec92eca237148c88d5335844a4cd28d4c0cd235147be10891eea37b0fbc8de50b78cc242da0e5c52103951b7629086dca56f03ac95b52678456499a8f2c3e323c93a1e1a58e86a37f08ac8df51ff8b5e47fa963c187258d200e2e98802a44716ec91140bb819a02ea99ec22703d5410e069904298fb037c63e47f78cca1fda3f7c1450fdd1526332854884cf08841334fdb8bbe3f6a99dc22d0f99255e30e8956a5d702249754d5782b246e2049c0e50125134e01d84d287bb0f746ab52a981c24aa2869c3dd21a53e1601b8f84a66f17bc063827ea66315ac35e53238a3a3cd47ee53218516175298fc35f1e910c2e1858bb70b6628e297bc75f20c73f4c2754fc58c9e418a2eac35120a24b9a2d6c571218116160b784e88b034c6c2ab430b8b02161451c85b90b6e2d6c5d986570baa1aec5dc865f137616b454c828306aa20247da8317063a208456e8747055e09740f98fc5164e0d741a5830b02a20ba27e2c5811f6a20743ac858525e20ccc5d58165081213ec78ec4f90c7e41022d6c5e31472175435d8bb90cbe16dc5d985230b722d6c2c085ad0b0a23fc47d8fc51756102427d85ab047a08ec11f8b2706a63ed440e87590666059478e4fc59472178c2ea86bb1772197c2db8bb30a4616e45ad85810b5a161447f88fb25e22c9c11e85ab20521a9440e87b11f8a16142c0865f25e22c9c29186570b0613ac245849122de2e8a978c35302de1d8419945d58baa2ee42ef8a390b722d6c2db8bb30cae425c5d58f6d1fb22a64978912d164d4bc64dd8a390b6e2ecc29185830b0a0ca40b78351069a0ccc3af8fd309d6122c337911a8bab16b451c85b916b616dc5d98657218e4bdc5da89bb212e2eac7b685230b024bc4593834b15ba19942ea8a990bc608f42d584250c26157c327831d260745f435252f78ad6488c216853a8bab0d542dc8b5b0b6e2ecc32b90971756160c33285d5100220740f987b109ca12443568ba2a5e3160c2c2835302de0ccc3af8fd309d14ba61a792bd8cde1ae2267cf1b040a133a7a2c22d1e894ade11382a485bf056c16f4109873e04241d1527981da02ba936c3df08a60f2a933c3e92661)) (q (ReplayFast.packedGroup 6 0xa4411b8b79123a27445b7809f2772341439f829d07d241fc3c785ed06d207942d58fbb1f3210345c94b798cde1f1c88d848b055e32e44ce816f27f22a1c1b4947f061a445c5bc81f30f6a1f74a084cb9846e0a442d9866f0d0e0abc27e83f71e464b044ee836b0a160c3c18684d703420814760829d26fd2dde3378a271496253465c8f3906d21ecca38830f0f52198c09784b08f8f237c3e38b6f28de2f523e3c2370b661a1c3e3899d16ee05bc28d850d222e2d4c3da85cd28a51f1e11b85b30d0e0fdc96093f127321f1c0b7850d13594fc615789db17ca4fc47919203155d237e5138a4b14aa25340b7939882070abc27e94950cb22c3446f8b39131a28649eb809f052217047fe8d05070a4e6c14e83e91a160b8418f810303cd525e3a087b8a92b0d947435493a3d609ea2eac2830ba9524676f94591d65523e2f2948e84ef4b5413b8061064d07f629184d728d612fc25d82b706263c6c9b481fc84ef518496a92a304ee0c9c29e8155248207a415b8314a91f0a441a883770fae1db2a46c4691925522e75194591cf5482e18e920aa9132bac533856929110d661da83ef06b13cfe1b18f3ea91316bc9cb5487825e0c5c9725485a1664f92a41c5e50aad4d0e2d99342a9031434561539785164e5a3e9c64d0ad216bca408681062e0b9c3e982e8a9032034403904d0f3614c425281d902260bb2a3fc237052216cc21a8f1b0abe4c6c2a081d927c648ac565873b055e1eec26793e516cd51f676c86911e0951d6141947495231434548547b8a1a2b5aa3cca59053a2acc1a8828328ef0daca3ace930d223a02a39c7cf0f854d762e485650cc24d72a38c50b148532e61fb89f706d614342408cb9145d4b0628e85c92581518e1459462a3ff19348ff856921364134314880d0cf151be8ff85690f8e41345c9880d27ca141c5e2546d863a4c8265cc4650b9a16c4343835104720a2c65c87df0fd23fcaa35cf8b09ad51a62319464a8cf17ec2fe85c90b9e157c59d843514ed2c6e2868b1aa8cb1ebc40a54638b9e17eaa30c039006e15023e9c11303b212943e98530a8bf0d8c9a7509b8c9a0e5484d91fea24b16c47f985f91632157c892545d8f66205258fc50d163d4f5e59c8b45168247fc9eb87caa06f19343ce87bb0d0219f42af8629206d42f624790bca8b7135c7d59459a54642ea92fc18524bd515e1d784aea78712349e154558812110aa29c3fd0fc504fe09f8497022151462b58434a23f147488f4f598b76185c7ac853ca89f4f94a16d42d0941513633a903ea8970e54250544986ea378aa23c63d056a0d747df817d209205e47e054458cea4232a21d2eb08bd510611a8283277150fe97d80aca87b179c2ab462f8b1e18bc197543b825e07cc18a5439a6fe39eaa1bc52d072d50d60c48cf8a867046c4685431847a50be0c08fbea85b157c1c7853aa85705947df5429875e3c5aa13c1d904954d2611b829121da4d2424a542597e23f9c247816f27b5508e0c284a4a84305948764733808e01242ae41f583ea1ccc38153a98b924ea2a0fc32103d9507603c8206a8371bfc3858174a8330c749b7541794a20a0c5555415872a12a29bfd37f1d25504e0e68206a82317242b286610a95063e0b2818e83db020406a818703d9503e1b783751c6d503607d811ca4bf03ec0a5925ea8171594330867aa7f305bc9fc865aa097173c1a882370b661d745f8873d0e8e1f3c3b3824b092a097c2fd85f906ee0dec10a80cd02420f6c0a7904a831b0dc40c64f939f2604aa0ebc2b703ad502611f823b004d501e3e98532a80b05bc32d540386ce44caa00c113094940de81b853aa7ff1624275465b86a208e419945ad8cb616b29fec3af1dd111d611c835106ee1dac3b487bb0eb211d29fdc48f02de0ccc9fcd0d70ebd4fde18e9158a7eb08dc9dc809f21da0dcc0c753f38d8a1c0a682d2db1a094fc61a8823927d94fbe2dc864d03ba0e547e287d10a653c8e04f823702de3ce40c887b502261cf479182eaa7db05bc79c902706654fae2498648a7d3174c3ef53e7804a0e6c9ac4277a0164b5419390b504ee055411f823b234a44ca9f2c64d0fe94f8e11b824b20e23f129aed35d1f8d4f862bb812ca7bf0d347fe53dd8f621d649edc4eb27b3164c199536f8c9a4dba9b3c64d26cd4f5e7f38814a7ab3ce47f3874aa7a717bc20785aaa2b30aa48ac51ff872a47fa9e8c0591c26049c6be8059030a062c6ed8d0126ab022c0c151e786ce0c4a6eed1e7071e377296dc0af22ca02b4037801b0116049c55b52318cc248c2901c43526aa3c6a8c3cf05083a349a79cc16f273d3776326853d05d6157c08991868feb198c33c4763a40617ea237c62b0591108e6de8e171bba3a7c06e92da87d314f42a0822f26363c6c79c4399821a060a1acc0750afd079e6c0939b19d1040e1fb809f052216cc089811705d607640f281e704921cdc39f873d0e823f9c3c7876d0fea4e7c2118421030a0e3c237810306f6441c3b1855f272e0d621c2c2d707d2479c29e8399070a42d4339911aa30f461c253520b8b6607742b4920b0a6218ac83042f985f20b7a0c8d39f227e06429e7ce8b273634529e6c5af0ad217da3e3c5cd0ad216bc1ca846523fe1f1c2fb5051a0a248529e5c291046e43b43ae875b17e21cf43ce8767092a12940c5837aa1ff05bc2478291046e) (ReplayFast.packedGroup 6 0x3a221c2c3e9070a2de4247864d055e4e641b5906f0f661ea43dd8b1b0a16273433184af26a60ebc4f44b1b92a225a41418b1a963f4dbc28589cc870b0fa42e28d05037e1b2c1c28b1e8d971b2c8374d05870a26421f4c3e916f234126ddc351051650947f44d05855e523432c864d16220a449ae8b1b0a1a26c42858f1b26820e247b84b1b855e196414e8b1b0d223a8c645946a9637196415f8c851d12016490c84d709724b646dd8d7d02a703e40a28152962314344a247d98a1a26ba3bbc37d0bea1a021f4d48d0cb217143268777037e19bc157838507d20a449ae87d9062e1e3c14e8369061a08142868b1c8f1f0a44157878f0d223a8c68284d68f1f19643c782e88fb319341be876b0f7640dc340856916351e3e1488e1300b247c23bbd48d0b8a1cfc1c2c2af0cde19641a5835f070a0c5c8e7473f8a1a26121c2c65906960e1239cc34b28bd063632c81910f1e06345ec866f055e292c2d982370e7e0da43bb83171f1a0c340a881f3040a0bac39c8bd68eef2f6414885b30a1a142c5c98bc50b9a4dbc3bb880d17ae1f3c9a884348e7f292c5ec8291155211d614e835128ed0636326848f031a277c0b782af14b208dca3c836909ce1ecc3dc87a90f76407c19a862b0a1614349a98bcd1732515c5f5418d891e19643268475062e1f640b7866f055e06341b48f8d061a139c0a881f3040a1ed4175873d0fba0764a08934314ad0636157816f062e123c32c85c5053a2c44148818d0d2243fc6ef834f1f1a0654a1c418d846e16cc0b7831705ce0ba40ec811324561cdc39f94250e2a06323ecc3170cb219bc1578e7b06d23e34186815103e608144a682eb13ba16cc11b873983b217242b286610a9648ac39c87d89cf70abc18b896306a20a2c14e836b1a0a135c7484475891e19642e2864d0cde0abc23a816f1cf60da427387b50f661ee439e87bb203e4dbca058f230b660a4411b824b066a0764315867b26a615a49448be49e47295c2678a429cf705bc1948659053a2c441488e7b0d2239dc6ed832503364f4273dc66f1bbe322c08681832432362e00f850b09392c469fc89f6923b0b9c16f82ec88eb0abc337864d129a11d44b183690fa627742e4856524611f4e8998f1b099e04bc1d492e5138d11d64a6829108ea1594a4789dc8733025c1cc478f8cb21e3c48c891d17b22ce41a582b1292a3cfc6c58aa914960a7414585b3046a016490681d904961cec3dd936f0f8e2f123c7c659032217143c78b4506960ac41c283170fa51e3e32c819116221a443c783170cde0abc1b591ce9b170c5c348865905621f4e337835f239d1e3e0c88b110d2217143e9878e95934d8c5a147d3891e19642e2866f055e1f4c1c28ac91b162d0439d876b0f66148c1be836b0a1a473c58c82df27560bb40c381d9049228621c2c35f229a48dc0b283851ebd362e1488a189a0b0dac7d54b11a92a171432c8a190c9a4d745a18aeb062e2c441b8836b0a1632e626b8eec962319ac1b5850b1f1a135c65c4aeb95921ecc83790fc959319343dd90370d0215a45a0478f8cb226341a5878e8f8f19b41af91348f1f0ac424787d313b619bc1af914d239e059418b8385a06e1ecc88b419189fa0e140c8878f15d61f1c58881bf1e462b22588c32909fa25dc18e834d29212bae27e8aef13ae0c7408d81bf1a091f1e27e87c7037e2bac564cd8b15912bae0df864d08da47fc2d885190f861f043e7874f0f76518c575831d023611be237867c95d719bc55e8aeb14ce0d7c7fe823d02751f1e4cd897708da47fc18e89d30cae170481b87c10a211e3e3e38b790f1e268ca3493988f8f1e3c3e389a316222b340df831d02362e5415a835f28b649fc6d447c78f1e51a49cc81bf1b1651ea3c7d48d0f1e1f1c0df94811b170c7408d8d05972a49fca2c8da8972b3b045bb8e20832319340c888df091e079c4ce8acb02de28ce9fb874b1fce139a46fc64d13a22ba418e93f70eaa20449b7850b1789079e32681e715ee277c9ea93f683cf0ca427e834d1ffa237c1488e8b279e402c04f8eb3063a25e20c8c4fd03ce2bdc5bd8bd913be2d1408d8a59013e06440b2916b15660a741418d0483cf13f40f3899d15960c7408d8a2705221e2493f900b1b011e2673d93e11b15079e27e878913a22ba408d8a4b0522027c68293e103cd1e2627e878927be4f5a3c4c4fd14661e225b8d00b275a45aa519c2b5091e426c5198291013e4f3c682868b2736302ca358d269467281c52a831d0cae170481b87b320de143451747898c9a25344bc920b063a276c32b85c1206e51721c2c4fd292a0e145a88b710f12268c5bc8b728f1328cc52889d7037e14345ca8463173e1e2428c4a33a8d228cc9cc816f037e027c9de8f38a73314344d94a338a1a28ca5b8cb11167a51a458f4b5196f62f6452c8b4513be28960b78f390f6a1ee439e8717203e4fd21c2c4fd0cb219341578103070a4e64512935d16e21494286848116a251ac2348f04a73313f4791c46d0a1a142c24084d71e0932e60d08e40870b0e14a46878f0f8e2de60b781bf16152dde982907496171b2c88b47c78a1a26521c2c4fd292a0e145858a17131616c42368291037e519ca398518870b13f4a4a948d070a1e3e236946487d3143450843858a1a2c12081c2af0cde13f432c81030f8e148c2e08ffd223651841c2848b16ee)))) (q (q (q (ReplayFast.packedGroup 6 0x175c5474dbb8bc63fb26c5c07f019a0292682c3e709c12e561a9835115692de6110829a963714741fe93e895db17b47f6439d900e4dba0aac50502a906361418ea682ab4924576839d0fa62de40aa86850d4606347ec8b95225a0a7426785e50bd6323458d811b14d2281c57a93a315a92e56247846f157d05569248aed073a05543e94b798fa61a8c0c68ae91672274408d8a4b05222c6e7ec912b053a4a7c6c147d397b2123c4ef846f15ed0e763519249031a3f6457688df091e0e743eb87d2873b49245768b1b0c9a0e7258dcaf717b21f5c4ef4aed8d4649240c68aed16352c7e7248daf031634b258dcb1b163e3f642e28fb314f20a2c50c829d191a3f6453c868506d614348128b1927462d0a58dcb1b16712c7e5a28b1b8b8a3eca576c66f0d4649240c68fd906522c7c5768659053a133c6479219163605bc6f0810d1b16060a58dcfd91636258a576cfd915660d4452c829d05062bb258fc6a3249206347ec8bd915520a742678b1b86a22bb2588c4cf1d512bb61b58e9495d7196484b4a338cb6452c53449e986d64af2491c66f06d64152440c48d08dd18be31787f890ab15ac30b4851965e506455f47d98932126ca0485aa84cb01b401c803300ce09948bf47898b7e11dc9e047778c9a512a283c47704ef101422041fd89ae3b2a0c6c64d032217140c6838503fa09dc2838aef063a046c3ec846e8a0f06fc3268777140a16cc148935d15da1e2421a855f0a261f0c3e087cf0f7617f49f2846915c2141c5694789940a0a442d981bf14ce173c11a85130f861cf43e7824b29123f1c0ec865721e909de0df848f0d9609dca3d846f8c9a0c7408d8423894a1e8c3d08755101e11ba13bc1bf0d961ddc2118b0b02ca05bc8b5827688471ddc0df86cb053a108c3c4828b056a0d7c428945b1d4521468a7816516151dde326831d02361ddc3ecc6290c624e5433e47c982de2c2a3bbc1bf0c9a0c7408d84a50f461e743d086d10f82203c3bb85188f13108c6dd82768847143453042778a1a2ae20fec5c50c9a1e244bb89d712960c74905935d13a6275432b93e70cd6108c1b487c904ee0c340fe82b5069a3ac2211c9d7129625dc90589d30cae148c1488961053a51b44c582b5084651ac3c7c6911d451e263c4897f063a1e3c9cc47898b8a1934a468851063a1e243ec8329069a52443448b1124164d7428689af1362142c9f393408fb352342e2873f063a5234247864d1e8245ac345816509ce1ecc588903724161f623c4c31d291a0a743c4831d12ae0a2c42a86912915215673b94591d112146a4684748f9307cc102936313a91e3e83787b30f762c7a3c4d321247511d62868970870b0634326838517b22ba446f8b391496482c5ea847506c608f47a4866f027511d65ec8ae9063a274408d8a4b05220a7423a4385831a0e1457b89df063a046c3eb8b450f120d8c11e8f490d2245ac0b2929f03361f223c4ca5915660a74141847588ea1a443c78788870b123c342818d032219341c28329069a0e740b787d7140e16cc11b84e70a1a142c3da8ad509ae17341fe8ca90fc50e76194834d0b8a25e44a6831d264216cc14890512416258c9f1834f13b60764337865727ce09dc2a0853d0a1a142c73b839d26823caa3ebc16f091e193451947d3a7f229a21c2c18d070a06423e4cde51b3635b480587c786e636023c7d27f1b01133e148828b13ed11d673b927f270635f21c2c48f0b8a19340aa847506d20e141a6916b056a059427387b30f3a129408d8a0726ba2bd40d59132870b3d041c244758cde0a7423a868b0d220d3415a835f099e0c5c18e830f14d20a2c7518c8b09ae12e47a744cf899e516c3b5ceed06e63a8a267cb95231251648ec8e4088eb11d418e8abf14d2108c14586891d1511d62e294910d122bac211c2b506be4c7c8a685a7033651ac7168ecb07d30dcc7444385957e0c74a48868915d505562e2864d10b621744bc898d063a2534148920b26ba276c4ee85230cae19ac15a835f0fa651ac14e8e891cf2462495192d500f6143409d815502be121c19e8422831b064432c818d070a0fa44eb81bf099e2cf4337847506d2144c3e087bb0ed61a4428584d7178e39049b781a1062e3e323b5c369055e19bc8e7850b062e4dbc5e344759556505c23a44cf924a248c32c834b05623cfca0b829d1d121f1c26b43e9870a19642e283e9099e06fc33782af0ed60da428987c30f821f2439e87dd0da21e3c2d98291046e092c1be81d9062e4ddc175478f8f7619343c7830d062e502c81b9203149d1e3e0f982052822293a3b5c1bf0c9a0a74428876b0f1e0d4418b850b0fae4dbc550485193ea0d4414594768ed708dc148837b0eda1dac3b4873d0f3a1d6424a90ed065e062431884a48faf06fc315d153101d133e32c85c5082e193433782af12964d744ea862b12c20da41028f1b099e44cc18683a9290e2712315d35d13aa179411b82910cde214442a835120961f5c197880d0c5619e42af85692906274c286850b21a614ea3b7c6b703710fa61c2864d07d206fc33782af0ede0da439c8a170a264d743e08b3b0f764d4c267866316591dbe32683e9037e0a7444082910f1e0c5c1be91530edd22063378659142e220443f89f506960d7c8a6828b2222066c92b43e98cb2262c1a582b11e7e18744a5829d05164d744ea852528d6) (ReplayFast.packedGroup 6 0x2ad4141874526de06f49f24745900e20443ac879b0da243b42edd42306f506f6190831f062e055409d84d7179e27845a385c51bca2f6c27d8a5b1cf62ad414182370812198c494892d055e193428181bd17361d143ad85db04ba43b478ec1f302ca3c720dec7a90f3a123425884af07aa3ce48768bf10ece0dec0de86c90dfa42242524f39825e05940b38eed09f204c40d3863f0e060c4436d80cb037a2de470b4e7b82aa04ec26b8bcf13c22d1c2e28de517b613ec72ec3671dd904461b385c50cb213ec3508663091a24ac49782af0c9a4f949a9855f17da46346ee8f4b05c204f424d817b0221379632c848d055e19340b793dd284a201c3cc936f27ca129425083170abe044c1c782eb0a763e148c68bed1bbf19cc8294d7588ee510c3c44d73843e081a5f2cae320a22cba57ac5d91bbd203615a835b1b7641247e0453f931a41444bc42cd846a4d2a09dc50102750b261b38f8c827719d40aa864d0b8a0b2415a82cd0be21af47d9853f0cbe0504356835d1f5607cc0238223062e462493f9363064e01a40af880d02763ce473d413b86ba17c415a8f41047a44cc09d8a5724162f92406cd7322662bd229fc5f10d7a0ad457c89e1023614fc1a78fab24fe402c52d82911b050b3616482b50cea0554166865f101a1ab41ae8fab008e088c18b918924fe0c9c920806902be397479c8f41047a379409d86bd15ee277c89e811b1ae93ce61aa927f062e0ca49d78d7312ae046c79c87c70d2235bc1b98d828f8f1f1c6b64f399b3244d43448d949cbb0d749208e7b1e8208f46f2813b0d7a44f472e4e7b9ae643fc55f4d73940e20245344ac99aea1a446b94abf8c3a20244a6480d8592152e2e2865906960ad433a86ad06ba3f3c7f18047246e4234a308f5e859b0b240aa8bef059a2be44f0811b0a960d3c52d892b056a1ab47d58de50446462493f8ab505360a0c6c18d7d0b5b1a446c0454b859a278457c811b0a7f0ad429f8ab506ba3eac8c4927f14b64ebc1418d7e8a7f0d6c8b58f41253e43f46ce42cd925624bc15a86750cb20d2c8468fce85931934166853f0cbe172c1968b39091e152c55f831d0b5a0d3c1aa8a790282263408d86a5103e1d3c3dd82c928160a9c8998b428b5b197c2e2864d24ca4d1c8be881f1682157c3ce86570a760e3c8a1898c8a970b3429f832d1672123c2e286750c9a0abc32c81411432152c1a783551f1a3f8453c831703e60814564454b8522172c32692652402208440f8b410f9e1e74a168fc6865b197c1a9926510422074412873d0da21d643d884170c9a152c24793db02de0cb44a68291092a0deca0f83768a9727449a48a4a8a7f05545a38bdb1e7205545ed848f168e0b3433a864d055e27840a093f9156a0d9c7c68fe122660c5c0f9936317d90b362a585c50c9a16b479f865f101a2ce455f8a79091e0c741aa85d91f6a207c3ce874f0f7619ec2af898d02360b3425481d9071e14b429f8b40901b197c8288ae914d208e42ec92f112f116b62a5864d0b5a415459c88e1168a237424785e3101a0d3c0a08f8f1686452c8c492a3223e3f847bf815f1cf6059482590109cf706e40638b191cf6404288fc683223d452e3418fab223f0a9c88f881f2021203655f8b3906ce20344c6927f21ff046c6ce8d8f21fb1a446cd4f8f86ce05042e285251e3644cc15b82b927123f347c750f5a48214f2406c36702823eac18982a7040a20345a150558cbe19341a9905115d2123c82a831712f205bca1293dd100a207433d8fdd0abe10d457a505586ce05047d58313054e08144068af4a0a30d4c32f831d05524f1c48cc75b123118ce3b486330ff6407c48cc81f246920367ee936710391da62c791988b5b3cfc2a5c1550a963d240aa854b028216b459c8b4714f2123c32f85d91f6a208440e87470f62203432f8768901b0abc33a83110bb220342c984e4901b07cc12e828314311da618b8809143116b62a581410b5a197c3b4880d091e05bc9ee881d1f6a162c2c484ec901b197c55482390bb23ed44108747101a0c5c4048a4a901b0abc33a831103e609743fbc28314951da62d6865f12c617647da8821103e1d1c3dd82390c9a1da418b867c8ed30abc33a831103e60974141894c8b5b05545ed8ab513c208e49fd454b855e19d40aa814106ce44cc7c68315062e07cc3b4854b168e2d1446e8b430b5a2d043d2c563216e1e943fb454b855e19d418a81f31f1a0c5c0aa83531e462fbc4958bdb13c21984247816f0b5a2fa48c690b7101a201c3ee87b127fe152a2d6c5e304020c9433a82af209216b4828911a8ed30abc33a836702820c541008f8d064a412489986590b8a05543b48b39168e2d0c2478fdd103a1ec4284900d16311da63b48919091e415484dc16f27ba207489c505583e60c5c4ef885b13ba178c7ee8821103e1f743dd87f7216e157c94d89db21821924828cf7f21160a64060491983e60c5c5ec891917ae178c7ee8821103e20943ee87bb0da21fdc85b83770abe2f5414090508ed30c5c0aa864d17de24ac5ed89e117da178c247816f0cc24f743b4880706ee19ec140855f231a4146860861708fe3dfa825c485222d3fa63488dd49e932e545a3835514f13cfe0aa8b4717b63ce657c87d713c13c8e1a78353172a44cc5f64e7ba4b620726f2c0470b7e178c8b5823d040205e4a238fea9bbf)) (q (ReplayFast.packedGroup 6 0x4b8c18b8737284e0b9a428c3530cbe01545b7848f133a289c0b7823721da4bc43af858920c51f5e14892008f6f1af42de9258899f17641a9865f046e202414192e3233e0c5c190837b0e6e0b9c0ec81ed04910e9e1028435018e183413a410380aa040c5be8bdb168e27845128a5a83cf2df47fe8eb317d24a8c1ca83a71da5040e1c281e70f6e040c5a28055161a16c459c83f70d0a3f64a2e8a791432133c14e87bb0b9e08d49608c8d10a21f845a187eb22491ede02a8b0d167219343db8b4109fa431a0f3c3851246040c46f87d700aa079a081c05502062d423ebc05515961f5c4ce47f78cb242623dbc5b5072a0fdc2ef85bd102a1ed4826878d0f6e3e1a3ecc38500aa13f477247b78abe48923cfcfd3102918ce1c2805509fa1a721c2c6bb070918be2678a5905062aca1cec0e923b10a260c09146837b13ec35041558ff61ec4882413b8bc211dc30b41118d0618ca02ac13b09ae0154088835d037a18bc246826505123bc41aa87b70276135c088815504ca0a2466785c5047a0e72132c5c506ba0ad4204942f030213ec121824109f2140c31f8499093609949b54289822201540de862f091a1e7c1aa82890f6f1e542378a688513055435e81110276135c1ae85c505123d023cfc1110276135c1ae8ecb0d223bb23cac65f12f20c7455f462f837a197c088805502760554571890d063a17145218809154645ac11e8181288e0e76287840521d506f60aa805515f204ec5e7848d08de2782088c055027604440de865f17ca0d4c1aa848d10a229e44028f270f0640442578b43065b0ea478d41bd80aa04ec26b8155179e2be45a385c502270aa4343831d0cc61234326936f100e1d343fc8fc50a3614746668ca903b22fa45f686bd0d1615ac29e411180aa04ec26b81110cbe044c42888051e4e06f47da85d914f1044e08880550a7e044c27d813b17ca123432f84d70c9a41440de8a69047217647da86a7103a1e643ac8a331dda0c7ea1181a71c8106f61b3834d1d95044e09d811100aa2f94089905115d21edc29f41138cbe214496588048223015409d81550c9a2f3c57c8b47091a198c18e82a9073a1a1c3ac862e80ab04ec088805506ba044c1aa865906963a1c7a08fcf1fc648dc27d88b1115a2a8c121816502f23d7c5548f4b0fce157ca42417f830205ee1a58fe2822701541ae813b09ae0d2c76540bda1ca1f9a02ac1110cbe0abc0aa81bd091a171432c811306a60d5447088dd14f2015420484fb15d61af42f184b302f605fc93a84cd0476009c24c85030c922c643399093168650a440f40558222044c1a9835514f20d3c32f82af0276135c0aa864d017a143c50c80c71aba01545a285cb26ba1a945a1881f0f764d4a02ac449082e17c423b80551e1102f653c834f0d7a02f42e282898d220a2205ec5f1082e143c2248477018e3b646a8805580aa034c3ca86e901790a262f18cc90a1e10143c480c71aea4bec84a845b040a09d2089c6590b8a06f424681110cbe0abc09d84d702aa0a244c6811309f62bac35e8a19063e29e42ec8235050620247da83171042207c3a387a90f7609749f281f3096212bc0978547062219cc5a1431f8812237447083670bc632ec26684b3047e08ec0bd80270932140c3248b190ce62d0c22d93fc82271964246865f0c9a2ce43548821103e207439e879d0f761ec4252936f0fce13940898189062e164c2c182eb03b2093c50c4289837a04440aa82890d7a2bac19689df0f6e2f62144c1bd091a044432f86830c9a1da43cf86d70fee08e42ec8fb50d4e467c40f881d0f3220143d487fb0eb24dbc9f282ad0cb60c7c190942306f60a2414184b1095e221c44187d88fef1b5c3b4848d0cbe1a0c32688af115627dc11b9139103e2074412879d0f521eec3fd87590da24dbc9f282ad06660c7c190942306f60a3c25884af0fb304c41ea90a08f3f1e7c27d813b09ae39723cfc1bd091a044432f813b02aa19343cf86d70f6e2aa411c85d91f6a1a9c8cf881d0f321d6432d94230fee0dea36bc48d0cbe258c2ec8fb5103e1ea43dd84af26de4f9419085d91f6a2094368881d0eb220843a3823910b22534197828310024074155837b019e1b5a3cfc5e30d52207c28787a9080a031c23b90db08bd1d1640e8fb4837b044432f82af027605543268b2f06a617144e381bd081213ec57586bd148608dc3a28aa30bb220241418fb5062e208440e87470eb2097478e865a8e8b0d4c487890d0cbe0d9c2f184b302ca43b43ad901f0f7620949a98fdd179512ce80787d909f106f61a9813b178a123c84d41118276135c0aa811106ba296c495892f0b8a19647d9834b0d7a3d047e78fe3246e2ad412181791ebe0a0c7a5860d1d11044609d8155179e19642e289e1168e198c24682af0c9a04445f786bd15d62f6c0b793f914b64f2c9ae874523623c8c40283a9025e12ca088c13b02aa2f3c5a38663091a0abc0de834f172a1e7c5ed8111100a1e0c408c503096212bc5cd812f075e3c8a088c5e30cc60abc326936f27ca4d4c18b8bed0222463411f852309991e7e0aa8b47037a04ec5e786590b8a27840b78745100e1ec488b4745972a0d3c331848d055e19349b793e526a60c5c1b7855f17da46346ee853b14b607641c7823709421e7c3cc873d1fce4d8412541bd827605545e789e1168e12343268a5b1cf6) (ReplayFast.packedGroup 6 0x2b49ab916500de032c00d8e031c8a049c92f8dac875b123426b865f017e015432683531de20d9c36b83ad144e27dc2ec82390d4e1e6440284a127ca0e3c1ca855f0a7629521d6c3530bb617641d687768bb708dc54385b90e8a140c54743ad846e0d4c14185d925c6467c3cc85da863f2cbc52183530a061fda0b5d2e30e6d044606080bf00aa140426b811126ae05ac5868811143105ae26b835303623bb2088c4d7017e19342818111143225345218a2f06a612348498eed1bfe207c3ce831e822302fc28184d700aa19340888b0d165e263458c809f091a424c6ff8d27103e45943ce94231c81044605f850309ae197c02a864d06a608dc42d87f7091a044415682ab02d616e404f87451dda349c1b3939b151e0a0c96d416b891a0d4c32f805511d223ac5a985d721264b8c40f881d100a1ea43ac936f096212bc876832102620eb40b593f28fef08dc5b387f71719216e11b835309ae044c02a899d138e1b5c2dc83670e8a3bc434780bf10b621744d686d7081e17bc25940c1822602fc02a80c126ae040c52d892f16fa24ac4f0809f24ea1f5c26b88839a4e1a446954811910626320c6c5bd0d761a62060c113055e02fc02a864d031a0d3c2828501168e296c5be89e109ae2f3c3438b95013e123433180c10d22380c666832b0ff21e9c40840c19e22349c35e80af015a4e6c2f180c0831b044c05f80550a0a296c5be89e1013e231c348850109ae3bc469583672736063455a48c794b601545be89e1013e02fc28084d71dda349c1b3939b156a0a0c75148598b720d4c42c48c5863a197c40447d98fb22df242cc2370e891fde2dc8744899f387c75b4113822602fc15a84cf069e493a267c1130eb6133a3b4cf270e6d133e26b923889272df45f489e10d9a2be21d2c65f1155044e08980550eb6135c50c8b0d131a027c68980af015a4d5c8b2806f003637b47168127067306146c94113822641441a9865f017e01543268339140e196415783a509ae290c2468ecb06ce27dc11c85d90d4e1e6440284a5224e19f21d2ca27092619d43eb911b0a4e0e9452a4339822641441a986a3017e133c35e8cb71eda1da419c87d7892619d4319476995ee1f5c57944cf846e044c1a9876920a2197c326875b09ae133c2dc87f710b22b8c53488c5118e12342ec82831e6e044477192e31d120fe41fa82ad05561cdc3cc86110d864ee412684a11db21b9498c48598fee044c1a982370b7a1d6c26785b90e8a135c32f80550cb20abc42c8a8f12c6178404f8581995616023fbc3670fed22be01b803505d91fde08983530eb607f2267c4d720a20d4c32f8055159619641578ecb06ce2a1c2ec84cf0eef3ed47a390ec8e8b175c1f9919a8c6719648e04113817e0154319810316fa2d1c52d8b9502261af47b6833917d21d149f78af88227296c02a8b7d0b7a178c089863d0cea135c4f0809f0b0350fc68941138b7a02fc02a875b09ae2f3c0898af90cb2160427783a68eb7140405f4633817e01540818b7d168e296c3198af90cb20e9c4f0809f0e8a135c19c86bd0d1a32ac68980ad27364bec74485e305062ad23a2c4930cea1602319c64d242a1d6c3a793f713c116065be8659055e446c3248be90a4e0e961ca83a5194111bea2c8eb48673135c77141038a0a02fe2c086330206197c05f80550c9a0ad43fb84fd08de1d140b2833926ae4e7c3d98fd30f76208c3bb93530f2a2144455c35522bd1dde2c087f7017e1d1419c82b500aa040c237863328b605949cf8fd3104613f43bb88ab2022295a455d3571107027c69347778206197c2c080bf08de18cc3a28165273e1ecc3dd879d091e19344bc89dd063a502c3bb936f0cf6277c4ed89c70abe16f432b90f50d591d16081865f0c6611bc02a80bf09fa16048b587951f7e090c056885106aa1d12428ca6913ee0c7408d809f1a1649fc674446f80aa1604319848f159611bc4ce47f78b02040c05f80551e823f8c1ae929f09fa1e547668d9506aa046c53447d98cbe289c5658a87063a20223e9c5d1241d1d1685386a88c67040c32f80bf00aa292c2c08ae9063a202455484fd15d2292c5b789d1013e046c8b5929f26ae33a22c0c1030d4602fc02a834b0cb218ca1c2c0ad26ae090c7df4103817e040c1c28bdb091e0d2c4f0846f15f10e1608180bf06960e1402a84fd017e49747ec829d16221f4a0f3c5dd0b01040e08187d900aa13f457c831d00aa079a081c0550cb2040c319c4fd074f1a7480186a08207196431940bf817e2ce402a8b0d02061d142ec85cb0ba2175c53c83a716891d1602a8b0d0cbe14fe7e58814874f2d0c58c94511e362d041e190cf165d02fe081865f06a6414442880bf15d2123c1d3853e817f040c42883530cbe015432c84fd0e8a08dc2dc80bf0fee431c2de8b510522487490083f717a91d16525894d091e0e9e0b793ed27ba162c3a240bf8d461af41a987690cbe08dc2dc80bf07ee4fb479b919b12c617442eb836713ba0e9c4d640bf846e1a8c35e805509fa0d4c32f864d13a20abc4418111055a0aac05f85d90ba2175c5548bd717260d9c1d340bf9236245c2dc823706a64b8c8cd873707f20fd41f994410d862e4c55486ed018e0d9c05f8d548b0315ac2c0853a910f031c13a4883891618c4246832f178a407c33a88250c923f742928bd690b308dc2ec88090506))) (q (q (ReplayFast.packedGroup 6 0x3b467688efaa14b00dc988501d846a407275ed0a5017134861ca8d208183030475e4d4f8092353a909c0eb01e647aa5cac09f172a43b2907c6bd212d21460f98850a41b46248ec41a9856a45ac11e85e9040a44cc0d4827e8da74b9c3699344a40b0a0c74a51b18316343a3b1c5b10b9e0a143b193b8817f15ac05f51a587be0f228ccc6bb1fb13e9e3348fa69e8f080c63a4bcba42a3d1c5e5475f86a6199c248816f09d61d7c9ec51978a4a148c2bd5191a04a081a22ecfd310461ee480f845ca31b08ac0f542bb857609041a4517fa5f6425289fc3f7227d45f62038b4aa2e71af434f513f89d244fc78f51639e4e3f9c24893ff1f793e9e2e98fa69d0b022c0134761a03e3a1219bc6310c520d5c3b08336a2a7196401b803505d5247632c891c8df73e142ae86fb0ab145360df8e408f1f1e3c7444ed18d223b428a5c50d162944f64dc8bd11755000e07d8002a24f073c12251259d3214b47275123a5f602a25bcc0e504d22de288fc1bf0d95446e21a898ea22b04bc8b9511183023d5a885c24f01ae092a882c179271143767f390dc967741bc242c485167543fe2e585d915390a8607582a097cb197c52b8c1d17c943f6793845d86a61172690c09f1a41117635586a90b161172873d43b096943861c790e6a1a3123ca0a50038e6a1ca48c84ddd86ae1aaa384c36b204913362f184cc8df70f8c115857e8007070c0df811d0dea1bec38486db000605da5a5c5bf1b752d2626b8ef0968712fc26b465b91563d1c32d4b3b8bae1a921f9c46307e64342463c8c714ad2cce40a921f20052ca607782a4963b0fb498a4b0f863a193c33d498f931e2d0a3c3c5b9013e1e1a53dc2911bb9263e5878b33131e3f9c7938a7b1692276c5a58b2921c22c748378505167543864c78a7b16922c3c5998f2713b614345a54a7b931e3c9c5878b330cc649245a590930d4a2c7453d90e0a1eb06fc72250e586aa1dc286cc65f0d492c3e2858b4b161e436432f86a5103a1ec428090e5167543ae79388aaa1cb41bc59450e18a062cea86dc01d0042060a86cc50b1696175c587c509163929ee2e885d7163a172c5a485d914f6436458790831fce263e3de8513037e263a86cc5c70b12101423b90cf0752311c79c87a6a19f031c22f50cb8b7a185a005c7010e62002a855c07f016d429e0ac8f7c9d770dcc75d50a1880a11dc21e509d815a4d5c12183468e431a1484184910e41426e30192faa13316fc8a38645205236ea7fdc4770bc23fea831c23d21d54186248900ca0bf4abc84a47e387ee1f8a82acfb12482156258dc6851635414e1ec9436a097170c9f3503586aa4d3242ac5bb10a92f2e3338bcaa007194488a454d8cca1532283c5bf0a0d3fce2d394469f0f19447c34fcf8b6e448a31ac6bb0c693f2e2db912303ba41827d2c5b70ac6448c90290b689070fac2414f8f8472484a7b4c66b2905163e3d987b90ff6407c2c783349e9711842214f3f8cb24272769c55f1da53ce63d887e4929b1e743dd894c9e47123c2468bc89e3b1704a304f178ad22f949168ed38b9a11a42fb4eb78b82195c326879d0f7639ea757c38f0abe427a73dd42d1f35397607c91629bcb08e41974ddd8b623fca6aac5cd08d24f32685c1a7257532ee2f0845e996f11a42fd4c8d88da16c42fd4bed8b9617da42ac5dd10a914ee2ee856b0a7610b430b4be98bc2442a363c02f0d8e4b5a34ec6590d392f96325925292331eec48c4ac388da2b0a5edc5d722411d7e80f88250ebe3f4c24893ff1f69200e2b2880297af29440b7895097ab0ca41a64bcb8bae3ed25cad0e10ebd2536326894c96a713f4a4a4929880a24a25a8d097081213ec31c81b109f11fde2ee87f6892717742494b478c9a459a5a0c2b105da04049064b398b96175c5cc4b2f808a010c0dc4b1195ea1a9257cc78500191fde2dd87f695e70d2c7c8859d1f652afe32690aa94b7432c3f34a578cbe3fda519c5d9144b1f9c4f0c4851f79277632c834b2221276e2e58fbc93a3025c0c141558d0a1a9440f81551039263682f907a92f319cca1e494d891a513a497c1dd22461f44165492da1161352494c5e108ee35d41ee843c837b17140de491b855208dc0ee833525320b2a48bc6751f25243e2ee8673092523a633188e8921b06146d648eb86ae176411c919691d3193424686df2069238624284e691bf1fec3d984e491bb12947d284e4918f15a432f885d8c9a491a42dc5a904f52146058827e90232fc43e547f78ad6185229ec48f02361934154816f0a7a13ac2c9858d1ed20cd23ecc6730e0d1e5678b881e8eef16ec29d439b87360e323adcf2717e248d22a6c5d10a991b5e933838c8bb73d0491b82068a7b19343d9879d0949124e331848d0f521eec25790d927c9044e2ed8aca82070adc8d240c18d223aba05fc6570a790156060875b00aa25345038881148501563ad811301820d3415a80bf00aa040c24986d7285e0a2412187d9015a027c26b8d2a8927040c08980c1069a0ad405f80550d221a2c34786d7285e06041ae828904864db43ec80ad0926027c68e835510a11b5e081811301820d3415a80bf13c20a243ca45db95ee119456a43ad815a4d5c04784f8863f49e49cd8618822319b432440c182260d2c15f8113017e015432c80c102221a5c348850109ae0c7c1d68b0d1432263404f8d2b015e) (ReplayFast.packedGroup 6 0x226021803301123f045ff8269198a14a4291933d0096032c3228c7f08b20324129905b186a312c09e80f7194216943218525187230f461f8c4324a609c40e4837f23de263c27c8bdd0e5d312e2928527234530d65ff808901961164064825318fe010c0198fc101ee09a466285290a464cf402880531896320462a8c7901fe30d40c28cd50c22325c08e86f50e5a041264bc5290a464cf499d8c9697bb328401885230a4a072429686c102e62f72662c3ed198931fe5ff8089008600cc7e085290a464cf407b827118fd447e1bf83b0991701440984c7f97fe09a40288053019631dc63f81c908b2032412981f583ea04c25ffc0db01ba447c5ff8c87011209c46454c6f8412086c10b8c6ea513148c2929288a5b3182c24352d587a61b6a93dc3d50db53286650927b199131be291852903d631ba966cf5d21111c760c3871c99933324840d081199d4b2e36a904525890396072822d05494b160c39316a58326dc4df83af134d03fe02280fe97ff036c06a8bfea577037496652b1976a158c5d94b0184d2068a57dc52515f6158c2b48b00a55f0d4c4c7529b84d218f43228314a51706b418a4f8984623e227f9c59f0a46166429285751fe6186272ec1451cb9406630992a48de31cd43784cc58a4614943079018991f33546478cc4a34f01840e34e8580ee4a2a083c045020e3a12050d1a70141440e0219102a3c718448f14cbf82ba0fac26f4ca1994232fa5f3c5230a4a2f9a07fc0ff1f8132f629185252561328665e869119414a6631e86430a1e06cc26a52898c1615d2943c43324f149d695780a8a4cf0fac9614091808602428d2c5250a4e4692742c5290a4e00cc7424269844209a47eb525d8172118c0e2525781f6495a92dc349069949660449094a4af052c08e511f819e036c60c4693844a1a4a818c043008e09fa3a4c749008e167c2d3836120621d26322911e812300d429485270122040401342958e920a52929cc3f1896151c621516fa2de318a927c15f1f2d45be62d854718d5447e8759146a20b08b41c550eb82f205f47e048119f9e204490a50818d2232aa81fc63d0c8a148c29283ef25fe465c03a8225207e137a83bc3ef1fe530ae6158c298316061c614502f8b3e166430a86191932401e11886929fe708bc8cb4ff1a3b24a1a705c2471c15329e6018ca1083a329a7e1c225040d30ae8038c2a9f5b0fbc8cb4f95991631dc1238c0a9783158c5e04e0d8c7a19142928529061e099c8ce4e0b990a1a446454d3d844a3f5a2bcc5230a4a01cc0388578991f17d46474cf9a58a318255ac5230a524cf2549c30d033e0c42496cc770a5a32f23e3c59f0b4e3e547eb4743a60a0fac24346ada86621aa349c3ed232d19962f18fac8bb701545dc454d87d613821c3c3eb205d090e8088fc30a99075e92981d706ba3fc40ad816311161ab41118675056a41240a08349249e04fc12187c683af1ab4445817d0cea0ad41ae90490d26422c0e6820109163fc4111814124a6058c0bc87c70bb60e1c0b2815f00de0c5c0f9850106524ebc98681d70e86255c3328055037e20343488e0b1c32091c67c480d9c1a33ec1238e1a8d2719d40a0925300ee0d747f881630d5a0ad4824888b02fa05e43e382230bb6057c7f9916f09aa14248409105270e1a4c69e86951b762a4a3e3c67504064e2449643878a161ab41ae8ff10446176c19e817902fa494c0ad816302be0c94037888b1fe619d415a90490a02050498681d70f8e0804845802722de13543498d3d0d2a0e1c4068a938aee43aa3e3c329275e1f1c54989c3153e2ee414181bf1c352a4e87584fd1d4e0ca452f82832366255c5568ab5223e2a4a3e3c6910f1e0a0c4ab8a6f153e41dc08d87c6a4a719d41ae82b50d5a3fc41118327111641244ee50eba1d63aa2332ca9b152e174433288e10d4943ae8758ef2a49f451c15d8206a20b009410183c6a1d70dcc7244e37911224c4480864d26b923ee02a88fa91170d747f886ad04460ad403483270cb2222a3a1c5d906aa0a0c3a1904e8f4b0a0c14888b683af142c1ae8ff1062e1ab40f98675056a412428081d713de493c71b887f0cbe1e94a22916f1f7e05f451b908b0c9a080433e89f521d6201271bc9ef0d5a0d747f88223062e07cc33a82b52092197c3d2916f091638dca228fbf02fa422c1008f2f128e27c40df835521ba4742797c65f0c9a43747974e3780d20c9c445c34b115d1e9629285231fe622243d2888a83af075c4f7c0551471075e1ae8ff10d5a088c32c832702c6057c92781d721ea27ba0ebd24f0d7a16f40eb89ee9a7b1ab41ae8ff10446050433a86390d1613547f192370bb605f488249ef8a02252c32f8509128e2cec4a241d7837e1ab41ae8ff1044619d415a904924ae075c348913500d222bc19341d78d5a0d747f882230cea0ad48248c690d423a1c71b916f1a7a490419383551ada01a4a228fbf02fa422c0eb89ef023627c2927c6ad06ba3fc41118675056a41244488953037e493c4ee9189064e47640b1925324af1a243458e2ea4a7224433a82b52092494489a524f856a0d744a981bf0d5a3fc4111867520922bcc50692a323123e248ec8d6f023628fa923ce370d2238927adc1031eb548e63d79082a46b34946fe81891b4d205e3308816a463175c86c522d8bca19ac399522587fa43223b8c1bf0ee1)) (q (ReplayFast.packedGroup 6 0x19f4283880511ae14be793923089532f541579153062e0cac1a9864b0656197c25486a885830f7c001832b120223b4326865f05822324196834b11c60abc1a991530d520c5c254d233103d0b061ef832b120201a403582bf20a20c7419388e31e820f7c0338035006600dc01c806b10be046c6718d711b1a091c3488d7b0f0a10fa10bc40909f61112014c55f086a23ba001c00307be2404014943111b2192c195865f0e560d4c354881f0f7619ec85b855f120900a642383df120216d419588f707ee00a446c8f4122d6222c1a5816511ea21f446091632192027c0ee87370b16093a014c8f7108e0fdc0b784e90f6a1ee439e8717203e4fd443e400387be0cac34180030052197c326821700060cac01483df0582230c48f86cd10fd0b06195865f07be1a0c40a87b30f3a0b04464853d0236238c5a3888b12210b0640a87b30f3a1ed4826864d072a16d455f852f21a2157c08d84351195085e034806700d601b442f88531072146c1ca848f102a2ccc3d9879d0ff60b042544029865a0d2c008800f03060f7c034806700d601b4014821712422224471848f07ee05bc11b835309d9085e01a803300720e546fb8691006a00cc01c8da31a4606246fc402990a620fc22e881480071ab4034806d09c2000c1ef8035006600e410b80291b3e339c1ca809f111100a61ef8039023600a4464421787be00e442f8029872a3b42001c06900da138402a84e307be019c01a8029006e00e403582bf055e0cb48a9869123b2391466784ef09e218cc339857b1e2636b477d8e671c060f6410b814b00051ab60348067006a00cc01b806d181a0abc8a9893723b213847208e631a4e36a4356818b048e20a249bcc0d00d6019c1ef832b0d4600cc01b82a5126e32846698c0b18ee382c1ca8888926f0abc32c86bd126d30361ef806900ce00cc01c806b00da303443a88c91a4220e2606c035006e00e460683951cc236840ee811b1051303601a80331112217c04f811b19d11ab63568f110c223a8a604c8c90ad22332603c03d2145301679d8f4d24612ffe3148ff697fb0c749174bfb8b7615025f9c51b208d2c068119082931b06fc8119060927335b4a1a8dd691a305bc48d432b86562344498493780d201b47888f8b09b924c6435806900ce01b449584e1038e43d2484cce51ad2061c6b048d1865601a401b806d09c222441ef893712121a441968e5703ba2342489c31d1d812426495806900ce21ac0e3914c8d5b00cc01c890886571ab41958011001e14140c14909a30e3bda195c32b1fb122be1d78f6486571aec195449f863a3ac2195c6ad115e01a4036890911ca0da427083df0d0e193401a803900d601b42bf8935086a146c49c86610ac63e6c6d58ef91c023bbc403849f06561fe2484c8af00aa01ac036890912261f04034806d09c224c42b48e01006634a404080351b5603ec0c480371cca00e477c806900d6144c288814b26321b9437c811d25c20afc1938ec2926310d41ef8e36922722bc3dd8931122524ce1ef88e2926319842b28f9a92271934489855f0ad210d41ef893092271fd4499850b122524ce035806d086a24261ef857e920b10d448248af80d601b439586bb07be241c480857f0c9615a42d78435120a19842e4922f052221f2395c317063a230415791528d5b1cac35647858c220a92395c06b00d219bc15a836322d606ac1878739064d1ab67a0834b121201a401a806b00da234419386ad063a222c26e8d88814301fc06680a121551c9e4c68fce88ab0e5449d43df8cae3c72196c659055e22ba138c047008616a42d0827e814b035c12391ed0e561c9c3b286e520a6002405241ad82f20af48a3412980e201d409480a8834745b432c82dc81ef01544dd40b3891e0c747974053903e1eec798404b865a263a006c00d01ee012c62280d325d63042025c089001a30ec07b804b08664592025cc49001b032c7f880f7011224cc04481ad189e03f41388089189e03dc01980cb0a4614a40d18c1301a2020c62e933d198a3164025800d009246941ef84550a8d012e29481a30a4a099c0dc400d99420224631837f18d6012c029803118b645bc0e4800d0d821e1439792ed016607da0d6c08901ee06b45808c64835b022406980df182631740d6929a960346ec6344271811203dc00d827118d124ce63280d325d6304a0d1c0330a52149c88140f781ee068c06b80cd183202240d28c5c8347383407b80cd0112032c0d1826923b2304a0d1ce0d12662c0407b80cd0112032c6338bf30346309a5f9c22d0b3e169c3088d0b0545151e31e86430a8e1352580c0f7160203640448c6501ae42fc6434b01819641d41f580f701ae033404480cb1826317422c84870c2231b2499c0f701ae033406c808918ca30845808c868a8f0f7c94940f781122fe406581c702c23022044c08901aa24cc60380cf17e62ffc1348bfd198a303407b8c050a8e2fec02180cb18120fac22a42b385661fba5fdcca10a46149401b89310a5a2fea499c08901aa033c0d98bf281132ffc04492592575022606780891266308a5eec611220924ce067808908a6307c6508bff198a30942948523267a30542968033019614941f592f917ba305c2a3893308a930d60e4805325b92f76023845488a7114c62544559e8a383207bc45518950226044863d020e2ffc32282692515) (q (ReplayFast.packedGroup 6 0x16fc29d48298cb22d02408c6531235079e2dd81e68ffb193c90547fb8b6648aa3f8d40f26fd1e9600183ef045e40f23c2c0f902391de632c92de8ec3037496a472b883a099a393ce3306e23ad2310c2b706d608ec100862104fd1c861a58f408e2f17147c047098caa45a2373c09f19ed1b360a7867c8cf7205490f8f8685d7196417546218cde06cc18a45ad8006040c7f0457f80063e647f5453d80062c72128c24704a2001c0ef43b180564b2a004c6ef0ef202e400483b08993132432445378426095408242d18452192416891bf0a6e15fc97f85dd1e8d12ae01580cd0d91128e0ae8d04893b19d40a084d488370ebc62343df80e601c42be43c586264474187432d8006026430785768547031c2f79058850b0fac8f1426781aa4b120d1c15d034509762d786631e2d09162369238819316cc11a8285049501b65de81dd0ca616dc154823700da3f3c49787cb0faa2fc43a08335049e06244e1406d977a157c3698a9f086a2f02035c653046e1c9c7e5836f102101a600190291fd9019e6cc818b1a3100e600f8023030500d601a8e3906de388a01ac3751d7500ce0179150802b11b42328b18802712ac31084a280230c3c1338310801f16a42204003801e000c034806d09c23b8a001c00f08360f7c001806900ce01ac03686bb065a15fc1518327002214f44388875111a0c7414585691cf90046007806b083601b41ef86bb0afe000c03382a3065a1e947468069064e4e94604400f88360f7c034806700da071c00786bb0d22138447d8e4100d601b42bf800320ae06fc418885f1052219c2b482831d49003e00a80030026003c008834b048a415c32c841b07be019c035806d232e15fc2de85df0d9a063200ac41b0022000c82b825d00ce1964019803900da0f1400a85970bd61a64243844709f900564f4841a8023106c0088015006a127428280c8893b01b41ef806b0af601a41938933117a263c18e849c819301a403684e1006a01ac00a80130006081c20d866f0022019c019800f00720dac28689230d72142c06482a3090e111c2d683511ce23a9a21fc66f0b2e49c201ac035078b141420d40358d2201a403684e1002219ec20d86bb002601ac0018015040e0c9c033803300720f14243843f06d60c4c0a080350b590f16286841a802b106c1ef801500da1b9c35d90cd0e1214341e247098a16106a01ac03503222304483872b26411b9e384841a8b5b0f7c00188b31126225c45188a71132146c32582a90b5912762b18ec8802301ac034832708361b9c345800300220054035866f056a0d7c187830d1fae3d3c264850509391b9e0358069064e106c00180130cde44b415a835f0bca492a366c6190ffa16aa356c653223116b633187208953046c6d4441b806a24ac43581bf00d2019c0e3841b000622ec44890570506384c3488e18893f38743488e20883700d449842c18cb2486212ec5bd0bbe185201ac3df006a127c32f82c110422074412873d0eb21b441aa841b126a09744728239111a43b49a5886684bb106c01a849f111a231412e88cc88370f7c24f9035083624cc44488c504ba232220dc49f206a0d5432f82c1104a1b4440e875910421cf41ef88892692217a160c8ab093d09761a5832c810b06246f04037855223aa01ac49f06aa1764254865f115620843a3901d104a1b4440e87590d5a000c82b8283006a00cc1ef803711920cb41a5885f12660dec79285ad21da033c92f8ce0806f127c1aa85d90952197c45588210e8e407428d85b71e6e02142de82350506097441286d10e7a1ab4001905700d2019c01a806b00da0dec126824b019e00dc6be832d031620e201bc035006e00e4035806d0b5a0b0474c912508363aac05190030dcd0b061f8803300721a44222884308360b022d6c18b0b5a360a356c4a9118a127a254c4a9093e0cb443a865f00a622aa2e3c3570bb2171a33dc06b00d20c9c48988bc8b8f1d843f844a9893e0d542e388750cbe0c7445588250da20de425488288b8f127c2ec8003069620a483288770472467c1579153062e0de4254c1bf1109127e001849f065a21c4001849f095201a4033800f002601ac036834b106a225c12290650cf6000c2de80330072171c2eb85d1113a22d42838525115a22642d581bf172a103c0b788a68cf7000c24f82af22a60c5c1a58897046e4194033806d00d601a441a919f06f206fc45644a9893e000c1ef88b3116e21c4254834b112e0d4c3d2920089530cb424fc4a90006224c034806b00da0c9c270849e8953000c449806900ce01ac0368871106a228400183df1166077401a8037095117e641087cf17d914f61ef88888657172c2fc42c180723a5c3488e82842f172c7e3402985023eba001c00300520cac32f83df10fa222416088790052223443e832b006600e410b887f0a0e2cec43d42c1918e0caa014c003058201ac0348029057e0c9c0ee80370a7a0c74728453d806e0c7472a86911ca512a608d8ac8842f17140198039042d00a6014832d117e12a47a088bc89530cac32f806900ce01ac03683530d5220743ac90ed02ca3d4c461816f107100a6325832b0cbe12a445f834b11aa0d4c15786a922a6207c18b87bb0cf642dc01444a980d2019c035806d095214f441c84e111f6071c0df92511c8914f61a5864b0656197c0198039055e454c5f2831711ca) (ReplayFast.packedGroup 6 0x31d61af915498c751cc2fd4c4f98c635a2561cc7718e9036e06d8c7e822717c408984691585036e06d8c4e98ff313c06f80d719ed31f633783c498f317d4723403b807a00ea622c0db188930fe61f8c4498ef0dd41b98d8698eb35fc1b88d7a987f037c61f44ab89561ba405d403b807e00ec69b4c65808e088403d4c639c3a0b0c7044c5d8356135262dc59d0476441a62cc04700f50f5662c8f0d07aa3bf262cc3db07a63c0a62acd4d2352341a172c227045a0b92627cc4f01aa03746814c4f99e6036470a4c4b9896313c06c80d319ad313e67b80cd1a81312e06a80dd019e337a622d04318fa3522621c227045a0baa4fac291051627d261ec5e90e652a0675f83751c7d09e60a58c3c812b08fc04a827893bf17c454089df150d30fe0688d408a5b091c2964c3d828a36d261dc1471abd30e6148828b10e5309e29485990c8a441c1754c25808249ea611c25504b234c2610c66f055e0c3260fc5bf214130660ab84de982f12b43794c158b32169422046f388961e043798866982704044e84345868a009a608c6570b824dd484f4c0d891e3cba604c055176d2fce88690d897db3c6c9a090d3004a4d62484cced1211001612b800497d3061c0c28cea97ab35342258e9c8f5f085410c8e4e810b021468345878f5e41820aac58702a92f0624890b120c124c6498923093e30a444f8478d8e92418a20fc5b10f9e1e3420f8eaf0bed2e5632a91428a7b196429286732381057e0af80f10a7901a6322806896831a446ec438780860e1a0e7c1cf03d12c762d2859f08bd2c6622587810de60eca586c04907c63e22582c437235d2bf61f692d89593039c02181630a792afe32c90ee94bb123c3268e7a8ebf11743af4379a0560de40a384b094ab17bc8674a4d8b321a623b1c23508da1d8a522c1b9018e143a51dc46d0f0d28c620285e708bd286e022804706252826023822500f527ee2e585d913f5280684284fc93f3194432a8afe925f24bc71249df95661194547499d88da118c4d9493b93be267423289ac8fa31ab43e8893a8a5b14b44934015802a44bc5a24015802a2c342348b0493bb37846fe85f51c0d26361238d1280db2b7c51f806d1655253e2ce8597206124de4b9809f1401232e9839309030521c608d88708b0b1d643d8816f0b0a139c2c988ca926b4634173493190461b3c7b0492b88da45da494c1bf1031249e52a892914ba197c495836713f222ac41186cf124d24ae52a89311436253c4948a5d06a606fc49a8a45126e1d9c793892a926f24c450d892914ba0d4c1bc8317063a47ec5044935929e06fc4948a5d1262286c499c353103102f633380bc926324a452e89310696282418e893313f245ac0b281d7148a06045269163100a4dbc51d493392620d2c504831d1252297432f894f06aa22ac41286d106f206fc52a49319252297432f82b51e8248dc1a189f906aa22ac41286d10d8e253c504831d1d5a0de48c48f79261a24be8d88d8e925724a489c8a5c9253295428585050a1a29145268a3120c23f9c3de892797a2253a490c65906960e9a48fc2a9065d246e86e8798922711a44c64911923a196403a822905ba0ba2035c2a900d50af615e81790685241e326867c920b3adc3e045fd8b6211b42fe49038f3a44da20cc5cb046e0a441a992e302d6466c3f48418920301dc87948fb845608c417548f785522fca3bbc56b0eed239610288e491eb19d4339881a885f16f42ef86bb0c250e7e217839e91df00ac06b86da91bf036499746cd81ba19f433c86cd2065161e2c4858711bd23b607e81768f3f435c47141f58f3e238a05bc8e30d521aac7e9913080170abc1734007805a052c06d86c8800b083400586ed016e001400381f491cb179c63a83bf018e0d9c13f823f0476040c013813d2805238e411913891b305bc876416b846e172c148816b0929235e02a8b8491ab05bc468c1bf1fd2375a2b7c5dd0b7a16aa0ffc1ff0ade377a3f1c6850fc50e36203838c919b02b4057801b225123260a882ea90c7218c4818031005a004a431c92710c600ac01688c8919718c419a48c9837e45c2463c17d004d230e1659071049d0e8601281cf08720e8229bc02f007e49dc29b47c781fa1ba437e8c8b25a5113633483af0ba60ff424887910899000e00187c681ff000c07f438780060e1a3a4c0030e91230600190ea917f000c6a748bd80063d6a45dc003213122de0018be88207000c08148b580062772259c003096522ce0019388915b000c9d348a780063d1204cc0030131228e0018afc9143000c92a489d8006442244cc0032269225e001908a9127000c84648918006423a446c0031f91222e0019000881b000c206488980063f32442c0031efd21fe0018f74804f000c013407b800601ea43ec5d70cce1a947a68f3a90f717b42f2820690f33f648c8487780060fac8104875829204c241cc42f25dd1dc61aa877083231a8c0c847618cb220e2128c0410ec1084e109825090e3194c46841c9807e072241ac5e110690cde2ec833690d719548ac45b58b6a4e723c2c1450f0918862f6862090cf0f4488f485f830a495a082c20b0209214e06792d2908f149c8be4843819a42aa09fc2b9027d20fe32c90f085cf196417342ed8cb20bb2174c65905d120e615791ce8d8f19647af41c983921b1a41ac4051ae920c62df89288a77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb22d0ccff1c590d16650838f068915ce2b9857100f5166e2cd85a10c2d133e2678e1f1c6a0dd47484d298b3a168c30b4d25a76a00747a14cc59c4a331470e4c819902340268fd4491bb5347607d92cf10bd33fe76583711d6133ee0399196979f198c5e7442781e6109a674c21d239133760768426931b395c4c68e88884f49e4871842699b349040e79336991f384471d4b558b8a51522fcc5f924c902860508b5498df426c84a44b38bc612ca62ac64d094d31362d592fb224d311632f930293c3172c4f084ea985343e40a991669847414457048f78d0e23da5fcc5cb14492bfe5738aff15b22b3c1f98ade97df02845f7448381ce120a303c6010c0d2e862cd85a10c312dfe6cd8df3031234725bcc35520da22aa5aacb7f08c62e8258ccb1904aa096466c4b1999fe337246ecc231af2095c69a47f18fe223747104ac38b3e16647f98612946336fc0a98d8093bb05048f349198cbe0d4c15489191e610556247815491df058c80446078c0e16aa46ec7f1185250e23a1c3ef07d6185a164c675059100061e8844b0001080e10180268e3b123c46e45f586c20a7214bc297053201ea2e1d2e7204e41ba2bcc1bf132d150679387c4827716fc09d44d386a23792244c48f1f5241ba235cf271ea9119686e87bc878716141a983c287ab0d4c1aa8a7c8787207405b43b586aa0d444c9435996f20c4a003c0070be209b2169d2eb037109b62bb9305202a1382050c0a108ca11a45aa42639a523bca006c26304da16aa003cbf90d22001c1698c8f07d64b0c6508031095a3dac25f800d19aa313461b8c6d18de0f6401e814723590b4e00385f107de49bc2bc81c7217102862368464800f02840b083b5000d0ace7ae884285270f4c159410b87a62c6206dcd9d1a3e06246fa4085810a360a050cbf90142042c2f8800707de0ed403a857d0ce2055c0b1806106b22fe405085c30d2a14040d88d650732153c18940a189a6028206bc3c31461029e02a8b5a8143001c5fc85f101420d64019843708761a542a080a71f1502860a0800707de4b0c1da80d702c6050c2f884ad1bb2386c6b78e2319f636dc83587ef043200f40508703082e23bc480846b0525035e5fc850109fa001c1f783b50282058c961841720f20282053c22b05a5028625680a101b6386c67d80d7014d036e06d8dc11a0e12246f040db81b60dd468684891bcd036e1ba8dc2814312b425d80db0526029c1ea81b718aa0a4414580a087ab00d45618dc11a0e368c6f042939a4a373471f8ea11aea37f2053cd6f19f637646d08db6800f001c2f88742800f001c5fc80338a0213f2003c14109a612b425d80a70bea00f49828d7b19ee05143f787030dfa472c67b8ce9005a0f540198293000d04860c489dc814f134c25e8417260a068c83a84ad0bea33dc3f786ff208a340c6748c45014e1c740908291035e3532269c69117f100263f780090e05000626986d900021b24376877f0172219c6ac40339d423aac06e83db0d9200cc108821d1c9e39ac73f82d7248112266ba85f101fa4a5c37f904504ce105c244848101ce11246cb4d7581fa4a5c37f904505224b1a38ecce9095a277438e85f5028e03f409986ff208a361c963471d8bea051c38e80fd1aea04ca6d1c71d0fde35d62368d749b431fbc81c932e9b3f03f494b4d97a32635326c4c103061d1c7606a871c883316c420c41a986b606a263ac20b231530ee3378c748adf052c61d40bf8b7a02fa1cfc3e5073d101e292856e8737101c1cd457f943615fa5cdc5cf27912df6067925c876303541d84465973611945be4d8785223a826bfc1630a9935ee0ae9274949b18dc5264d75a072099a6b8c0f1090d1d0e284874297f314242f88d71218e0d643a18bf898ab3a845ea8c54814349841ba80a11a19342e01a8d0b1d2935c62f892aa918318ec7d5433b867623043244d65867623047c548ed810623b267fc25719fd216e2f7885b2389358e054807103d535867db8fb90655357e145829113e5353e6ca8e2f030a37ba6a4d1fd0bf535062d785b3124d34de092830e9a6300740544d2d9c9234b40c38e049a5f33ac70d4d2381a6037c6a6406780ce38ca622cd2319d12fa68348be9188a3592694cec706e23922691cd03031633da690c16309b1345e20291c49a17386c1b88e7e9a0b18dc3228643112133c60c48d1899c7409463e4c45831633c22facdd31b8217d46e64c3f988a30fa068c0d119c5337e66f8e2e9a07341c69785f51a4931f67ec8c7c99ef33dc6c1443f887e1a6267bcdb10bea369a5fccf0b1d5217d478a448987d6122249ccbf9127133ce6fd8da5030a38f2677ce3f1b4e06146fe4ced9b5e39240c28e0499d7360c0c28de099d33dcc70d42d385a64352673c3751c5d339620285c50885338e0a48004801f16740074ce18562427266fcd15030e37ba66bc43513c52fde5fb8e3099a716642d2843c998b0dbc70943458b32169422242bda46e0af41a24c97855e0ba2186d24121aa0c32645c365073130ae95a8c6098530dcc75c4bf999de358c0c38ce897ef345c0c58d9697eb30ac5fc8c2917ea06145fb4c879afa0dd46c24c8186ea342258ec1632546137a41ec83d163931fe086850513a124ee2f8893b133a11a44ca468187c20f2a33fc67f0c3e1a0215bc2b70afd31de206845e8587393473b82c31af9) (ReplayFast.packedGroup 6 0x46c47440a781ee00a60148333244200a4286802906660d940b48af3204a3f6402a862f17462edc5da830b15ba198c1a380a682d30154014833302d20ffc39c8a3917462edc5c28bb506162b7414886630b9a029a1ffc4ed02d300a4199866b0bca015428281a90c5e0a745d58ba3176e2e1454c830b1472198c2e6823502d2525456e864f063a1ff49178bb30abe41520b4c6850d22320c0b4433380524924014850d1b0a00a426d85050cde0dac02a8723164e1244331816f0a7e2e645f5833307fa0ebc15784eb0f6a1ecc3ee87a907fd14fe0b7849100aa235c1fe84eb0f6a1f744018bb4866705bc5cc8af707fa193c154833289db01545d18bb706162e145da8a99100615943ed87ed272d136e6c280290a1a00a433180550a0a149426d9341086a3c6c01c83890abe0b041a684ed0d0a12445db830b164e2e1451c8add02de0ff42e682370c9e0aa4628871e89db2f645c98a4b15d217342d982910c9e2ff226dc5e50cd6141402a872309222c9c54c816f06a208e4a0284ed0eba160c1fe8b9905162e6a1ffd0e71f4d0d1e2e785c9156100a601480f68667163c27540298052176a15dca7b0fe63eea0f6c2bb116d05a61fe8fa320c100a6199802902d20d2c9c7805517462eac54c85d91fde28920b4c16900521964199834b037905a6014865f06660ac40f6834b271e2dbc0b48a4316ce136c551416996de05a424887110e6e14fc0b28347068608cc1a786a9103a1ec483383ff150d14fe3f38a251fa6162c2ec882313ee2a1c3548f1f06e64ee20f6c65f05620a24281853e805300a419985410b2a07b43a4823d06c2211c5a591b307e209c445d81650e46361424884eb1fa6208c849901126822e5a0f6c333005215042ca875f03da01543c3876915b91e1e5218a0713ee199c1aa88ab103e20943dd86d1063a2c3c1bb855f050204ea0f6c41703d91da64628a9883db2bd43b4878703da2b8a3c3c1ed118a2a8a0f6caf50cce124486481691f7a28942c9858307fa1cdc3b3881f151e1ea41aa828306f20dec0f6824c8ed3290c9128a2e8ebf2ba455488c5149516560c084fb0812403c5a58055153228e44628adc8a8300a419985410b2a18b62de83610e9236ec13881ad047a35ac28745958b7a2dbc2ca82330b460ffc55189f714d22a1c24881690b72027c1fb87870e6e093412790c908c20a040ee85d11a521864557933115610ffe2ec83550d56208440e88250e7a1ec436883ff0fce124486490670b063fe4513459596de1d7c5218b6715462f1411a85b907ee17641aa87410b2a18b23afc66702d21cdc3af881d0f6250ac3f3475f91561a9435489f7150e162c7df93b902ca0dcc89f4541805216f419981810a8205b63a481ad06c205b46dd45418a061d7c5218bc515462e341aa85410e6d1d7e333853f9622208439e80551b1d13360ec80be87ff2f1452141c98e9206b41b08b4b246e09c4444416d8576104a0b4c6671e4e1a942ec8aa909224372064c749047a1332014c333005203245e6866706964e3c5598d09057e1a94410881d104a1cf43a387b10da20d541ff8bd9176e445c864816d02d2164c2c1840114b218bc82782cd0392092a1ffc34b271e2acc32c81bd16f6510452c40c9866600a40bf834b271e342414e862f01922a8c1aa939281934e3c7f1866702ca20a451283ff03b22aa4064876911550fee9c28314805300a46c240a7863a193c9af40298666199c1fd80a715ee2f642488a590052171429f86a5103e1e745db86550236129229fcb391a121256202878c80532f64248866716f643741fb87372192162c59c8d0900524ee2053c3fb0cce0ccc2e580a715ba281c57486a50a7e0a444108a2521922b2c39e859307e20ff42e2849515aa061c3c690e514d1029e3af85cb014e1c8c2488fbd1042207c39e87cf0f3a27bc2d985c50b9645ac7df862f046616a419585fb092a41ec125855f08c202740ec84411f620e3c5ca8bb2814f172c39184911f7a20743d89067014d1d7e0b28bf90e450fee1fd8c08882b222c7df4413882a104c3af43fb866601541fd48f9830213ec88881a7201e18fc7c98ab687f7060447f8a3905220d74a17916b1fc6222c14e8a990d220fea3afc271004d1c8e02a8baa87ff289452543fb86aa3a52199cd790bb60ccc02a8ba30ebe2eaa199c5db1b0216f45ad84fb081201545e788ff174623e447e830b06a6140c51c8b85046e175c5e59093233e1a9c8cd881d0e6e0ffc1fd875906660cbc0b28167055612cc35f8a990e460a0c40082cd25ae092a5adc05506162d6c51c8353046e361a6c7ca9916b6510451c4d878e8a140c5c24d819b02361602a8ba29b03199c02a8c090b960d4c7da8821103a209439e87590da24d2451c4d7b875229522c7c6870b1d35e602a8b2687770eec4bc4439815e02a466e91f3087216fc047843c9aeb0abc18a4bcf8cbe2f3a6b7c23d053535ae45b82010545359621286069ab3141c2874d359b3238cc0c28df09a1f24e43488908990f321c0c28d1e978b2d9ca208aa296df2f143338b6e9a13172c8a0433186a60cc43554b6f96de292c5548d0391561da4a204b198e4e3b3a46ec8dd03162c6267bcde91b1e06246874c15a4c63fd22b7cd091b0a06246f1412199ee048468142798ade09e46b548a199420e3c60a44f9914213e267fc645156a)) (q (ReplayFast.packedGroup 6 0x2c5c29f8b80881b140c0df890312322c1c4988b14870b0e140df840d04ca1454059c787063a197c0598b79152914561c2840d04ca13a60df890309d22a5c4628a3689d3199c3b8440d870a063c3a48b4b01920d8432e83f104e222ec0b2840d037e14542748fe71e7914565ed8b8a881b1d245a5836104e222ec0b280c904a616f40df8903081a458c7b1440d97b6233a1c2c515069a06fc1c2840d078602cc591440d965a308c20645358b8e0f0c32f831d16f229d228ac1bf0cce240c1a6838514b2103648c8b24870b13ec8618e2e8503018c03083271435063e0df8281031e2c0c29a8af10c722b9c3b18acf12262b6432e8a6f0b9e0a2c50685b31546118414e8fe5081a2b7c2d88b0b0d223fba0c7c281031e17d45e9418f8502063c0df86390a6a0e14553828b1fca0a7435e85b0870b14547d782a30cba08845b68a49070a405c594846d0dcd14565e48b9108d214543df87b11fa249aa0c7c2810a6a06fc0c787110e26240c317476388da2c02317c4910ec62d8c3178a3e8ec72a2c51d89fc8e271d8c5564711831e0a0429a8639037e2a1c481835d1fca0ad452f829d151e28fc2e785b31546118420685b10d220d0c0cd8e128b63386c0cd92a1264e0212206ce19264e33920c7c2810a6a18e40df840d031e240c8b58165251a3f9c3de8aa90a29063e5ba846d037e14543df871322d61e340c7440d850214d431c865d150d0a0629a8639037e10343888ae515c2172c2358ad10502439453242819f5e0a0432e8ac70b621d9a388c535081a199c3888aef0ee3124486e8f3c8e23276c41186cf17a119762e28494881b18e432e840d06ba291c3888aa5053a0d54a3a87da8e2318e45238535178e06fc8b58165227e2dac2e284950a1d103631c871102f2059432e8535037e1dc4401840d15422a1489f89f2881b172c0df87c308d610345118a2b0b6211b47d78281154510360df846b0b960a442d9913f1546239c5a78461054623940f9820116d2090c2068d7a8f872d943e18a4090071dc40df87110cba2214401829d152a4a7c08d819b1acd221631c85c5092a14d428747e7852216cc55147c38b720a443b3c46d15451c4632e85350c721dc4388916b01662a52388d16b1541197629a8639037e199c48187c311a61d9c0b2865d0e2228945198a89227e27ea388caab16e6340c528465d82ca199c1b08711092228943f385d10f66221432e471182ca06fc4928b7314a23c7c388850f1e4e2394808865c8ecf06fc48186670ece24aa469c5350c7217144698165175e28942eb90ff092a2e1a47cc3550ebe3ca48af48d38cce14d431c81bf175e1d9e24890dd0ece45ac54e875f1479233e54b849517051f0e333805313b514d631c85350f862f4c27c8b6d0a06292415d8b9089f324545738181037e13ec2048ba909f20d3c53d47c38a6a18e40c087c306ba45ac35e8aa5148e0a743ed47c38a6a18e413285cb030206fc55787c322d6357a3e1c5150f861f3c6468aa30b66288a29ac639119e14d458185f5837e2a6229ac639121614d44678503144e2b6229ac639119e242c4698181037e13ec2048f530a6a13e43458a0d0bea0a4447c490b8c72233c0df890b12062d8c2818b89057628fa485c639119e06040df84fb08123d4c29a92070d160a24481829d14be242c47c84f8919f06fc4ef8ab1119e140c5038ad6919f233c0c084fb081213e41a78818956306fc481850304ca2d844988b8693bf276c41186cf037e1dc428a850304ca50c44ef49018d7a3db2235c4690a2a1efc3de87b108d5150e4808542955f140c4f74a7b89f6046c24d8a7a8f932b0456f87c915e118e635e84d7069a3b8a29ac4fb212e102431c84d70a6a3912315c62b1e6122be33488ae955311b45b1492b975e24ac5ac4aa398c6145254cc90317852a3e4818a9e950f06fc4818bb11786244c5c44a7b9ada069c6cd4a69837e199c4998abd14b31244521d0dd1ec524ce0df8932945f2cac481c9030e1124ae49589da944f06fc5038b03141a0aec5674a07a126208c36785151ec2044c56649f7a8fa3c224f7c9ef169e11b45c749ef88d2455a4f0cf111b5a34ac27889798312380a47fc4690a2123f66d48e410316349a24dd29f0256126c7ab4415830210522c3c4690b0d03de34384d7176203dc474cca911d2331a2c7c491055205bc2c748e98d2233322e3cb2d0b8e2a823c6c78d14a51d8e5298be30ec62dd22c7c58f2519235e01c8a1b030604f46c4488b892227821e6c389079922163d48330863f02b4057927927360c7c00f801d00e601c430d85dd272215ea205d0d3087a102c7c180730151214655b8c7919e5211e18a830f25462212414c283148d200e6af8aa48fb70d54902478d813e2dd23c3caa115c2231452042038ce625e497e83bf04050cc615a8330890b1214935444f8ba6113a3b4caa716da5104524444f875e1e4c3ee844f10a23e9a317c62f20cd1d7e1aa90048e47006c9b8471f8ad2249a317d4972881165601c92288a831504837458b8b660a4410b93a90abe446a2b6c419145515067e98823246105a62eb81688a7f414456844ed8b82195c5f6416982de05a204ed21d0bf602741f88f4a89b738cc68c81871be10ffe0a889088777452404c43478ada0eea199c673187a2392198cf1b222a44ca0b4c3fd08ba4c8c19840f78552) (ReplayFast.packedGroup 6 0x30fc2568d691b6638ac1a08145098e0c0400243459a2237ac0c383848683375469f8e270de638a219ec0c10d790c7e6c9818b1a2502ce0598d1e800b34fc6d98e0f000a384a050c0a117dd0c360c58d10824b34fc712825b1c1d044e04583410305032691b90da8183142c009c0130a0a00a406480131246004c28681bf024a03240608fd9061a044c14e913a861b29b45328a6712262982092c013241a0b8c06481a1034e338a089ca0b140627fc4898a048193030401480130a1a1aec0648481022606fc1c291d713ed044e08991128193004c35d8029037e0304092819b01920c34292852315f615d4635430d8d16171400986b30d5e14141cc810d067a4df4887412580261adc3598029063e049432285a724b5049600980290d661adc18f86910b8a0d1409287f122fe343c3c5830c824b004c35b86910b8a1acc3579189024a448c49c4345802600a435986b7063e48340d0830c863f06fc26b8cab1bda38b476f920d254213a46c98e890312344c119c0eb0875078e2b7823306de33da0eac1891b2903060098029037e075418f81b10356078c0608507061b30ec1a640c183c60c7c94f81ab0362004c0ea80290a0a030435786b3061a171434592830a310c360df8cc5189e089c18641e389ae075401481bf1c8a462418f930d00260304282802903aa0c7c0d781ab253e462433786b30a2a4a8c28685c50d761a443458487068a04341cc8f4f03c6110a28ac1bf082e35a46d98d3f21121bfc38190450dde4c3428a431f80260dac18f44a980ea31f218fc029037e075418f84a90a0e004c895834c863f12a40ea80130052030435786b30d6e2cbc18f878b0256008c00d8d88863f06fc18f85c51a1e1a44634917f0fe112a626b81d5005206fc72280130cde49fc951918909ae075401481bf0a1a030435985350d76343c3488487267614dc09c82fb261e156442883cb0952323c5df45379a1e4bac3b7453598c224246a7843b8876448a28ccc3b0731145667a8d8b1086094c14193af2761141e3938e24863f31846628c4f1212353c11381cf23e504968c4878b02b6049442341d5802603040cd81a1034e0752161ce8519a5063e0c78df083ab0b8c1b0920d0cde0c7c189830f1876075431d82b910f221ec444840d0b8a1aec1a6831f0b560b8c90691d70a0e098418684e90585141e8eb91cd09d208cc27cd2fb264d13a6758842386de3b2a206c15921590c7e2cc85a519423fc41c790f6846735f468081891bb5063e6788d9882db083429b40c1818200a208dc01506a205b2060c1bf023608cc060831f090227bc0c7920d063a3afa18fc31f018308cc08d81bf00261aec24089ef070a483418e80c0870b38f43488e2a863f248c009418f890227bc71f416da2b62a4208dc50d002503de0ee85b7049d004e00980288167061c6404013837e063c059801315ce03dc57885130f821efc3ce87a90f62311c84187e520c20ea456783f115b211dc65d92eb0a0e2b7c8c290e0802702cc119831d0026193c5d4811b1e46108a009c0b30466004c0c785bd09f205b42818b6d172229243b48fd5173d08ce5e887c10f763cca07bc013031e16f40c080f709f63f8c3488695063e135c0df8e452542278207bc013030206fc07b823286c3017c8d3423389ae37fc72091652542349c0c9c1891b5103de1328013816606fc07b80130f9103de059801301ee140c5738adf091a198c5678ad915fe241479d401381ee02cc0df8233166e2db418e8ba9023621ac3a986cf0e2a1e8428c8193083a004a119c0b304660d844408b2a86c346141b08a9f063a198c33e90e925cd0d8638487a30eaa0c744354233831e178c07b80b30b7a06fc26b834d0b0238b49508d9302362d8c04f8a3e81ef02cc0df82330f9208cc05981bf01ee2cdc5e4816f17922c2c5d440f7816608cc0df86630c9e28bc2c780f683db39040d38eec8193135c71640b3816603240f68361158e29942ec83550d56208439e944114050d860f680b30192063c1c284e9037e0d841aa881886c3199c52c8a6683db02cc064818f070a13a42de81bf0e9206b41b0823d1b7609c42068ae1158e07b4501440d870a063c2de80c9016613a40df85150cce296420644e98b7a06fc0b6850309d22b1c4988ad089d306fc40c835517b62982064c0b3031e06fc06484e914ca176489044e9837e199c28987c10f7a3c9c80888ab14c6243c535440d97b62b4a064c3850166063c0df8749169603241b0865d07e209c445d8165081a2b8456885d717e510362898bdb0f7a458c5694385816610345348384881b02cc0df85030a262f6c3df87bd15721d6487e438595760f0c5704233837e13ec1a690c309ae3902059c18f070a08cc20681bf09d218b405941eda27e05940f6850e89d3063c1c28233081a13a40c7838504661034316451586c21d246dd8271047a06b46b5440d8b7a140c0b681bf0a2a14d4498840d150914d6546840d863a197c5bc416d830205b2119c1bf081a08cc28a8534846710340df83850d06145429f831d0c9e16c458488db165a0d9c47283f7131e285428e85d120223e942dc8c45103a2cc43f0855f1f6208cc92093368b63197c18e82a906a61d6c8e8453f837e0c7429f8931162e0f0c5c54515837e199c315440d870a103428185148a7f2c245a7835320da48c228ac1bf17b6))) (q (q (ReplayFast.packedGroup 6 0x3c641e3418f918e0af2089c25904aa044a010c88303923912009c01303ae063c0cd82231ef200848c4834d261a019a0c7c01303ae07a401082c3069a063a0f4c223073a004c0eb802103d104360869354858749fc11142b780ee15ea111c0130042088c17181a70342066c33a81d71f564a1431d840d069a063c84291648447008400981d7056e06c411142b78026075c010834d03d2136a111c34d163107a61a6812d1a69061e7118de7030e34320f1d1bb00cd07260c58dac825704ac750413f921a380a000cdcb1b9234e40008dcc82573a746a68e990de63782060c59d20b9024e70181871a550086009813f039200840cd80932766075c1a64093a53e008600981d7069a072409f80930042004c49c924f0181024e0e4813f0256004c28480210f164afc66f81b901261a2c1a683490c8219147c941c980261424280833d0042182430181c9045a078c34492a31f3a19d40eb80230d5600e41e3864318b9078e01081c9249e04fc93f8d0e8393004c280833d004218243018689039206ac70686aa8393004c19e80210a021a2409f812b0c12184430181c91a1e03bc0d082e306c20a6c27e88a10cea3eac1898261056d072601092bf0f1600840958359037104fe01080eb067a18243088603027e07240e3939b058645fa060c12b018223041d341c98042470c00992eb025610ea09fc0130a120cf401086030392475485f81a1273608cc29385250c8618f409f41c9867a00843018691273608cc09691c3185504ae01081a7036204ac0e48d0f02b640220e4c02102560d9c07593ae8257004c33a81b5036200840d38e0d0256072466f89390d163e4a0e4c021034e04ac0da8e0d002619d40d886891f26343a095c021036a383419e860918dd008600985010041023e00e808f080e081a052c5551f85008600981d7069a02940d3920d00420cf40098fab0c7616f435040a58026075c010812b035e06c4052834d0c55029619e82810026075c01c86750042030404588d7069a16b48c482231f3a0294766914d1e9104ae00981d7069a00846a7927f02563acc6738058827f0f1c26a412d825a04ac037932a8227237469d40b38c023372052d0e32059008e29285dd0d550086009850109fa0cf4010860b014a228401185ff0b7e004c28086890d550296011833d0042004c2ff85010d124c3421b85bf00e601c402f919723e602cc33881130731008e00981410046475419e801300420294980868912ce0d8430585ff0b7e04fc33a88a10a12069c1878647056e13542d8800e827f259c1a040a58042008c8ea82e3067a17fc2df919709f1008e19e80210c16008c45087090025008e19e80210026008c0a08437085617fc2df8689014a0d9c16940a58cea011c69e85ab25f63e4c0e9813f1f86225c01385550719008e0098141067a16fc01085ff00261a2401192fb0cea0294399855d0782040c26340a580260cf42df80210bfe029434886890cea008c7c9842b0b5610dc05990fb067102ce0e78bfb0af5029633a874325460f8c820864709a9008e94e919c8043008c0cd802323aa0b8c010833d014a02cc23f86e323b21a440d381e2816716fc30b86390bc617741038025039a3ec41d140a585c616fc07484330c2e178c2ee8d31040d008e009833d0042008c05285bf0a021a44344929f0166180433a81d70a6d044e19f8892816714042df859b1a52185c31c84070bc649047d881d70072436ca0e83a2814b16fc21986170bc61774280930d00e2081c0eb90da80470294011878b1a1d008e0528021067a004c02385bf0d12343c8b6812b025a008c00d849700ea16442f186170a8e22f2052c013028210cc009833d0b7e185c348859f0bc604ec9548689122e00840dc83011f160ce2010c01302820cf42df80130226178c30b847f004247644ee40218226008419e85bf0bc6185c2168433082e004c28086910d12427c0e4929f21b64ec40f780a5255a1562010c33d0b7e044c2f18617085a10cc20b86911a1e04ac096927f004201d49c681e901660292089c113067a11fc18f91d90683069c189431f822610cc1a081b1063d0d0619e811308fa10cc00993bb0276343c095916d0046125c37341138226069c906831282270d040d88113063f4a7c348831328b20c7a089c3410362004c280833d0b7e185c69486910d12044c0eb808b002614042cf93550072006445e4341867a04ec1a081b92552343c095872302590d06009833d0b7e185c2cf83410e13343c34489168683004c19e85bf0c2e10dc348859f0d12245c00981b7067a16fc30b859f0682321ca2c83388ddf1774a0940a59c4e029471846e7878e127235bccfd1aee062c70746ab8cea075c1cc40a59c1e38240528cf48c7316fc2cd84408c5f4e2c5bf836f274118b607e8c0683ab34540ea8dee8227191c24b8112814300541a980a08c574ecc94f8cde8beb37fc69381871c81171e0d887f08b630e0c8f2458f9b5206146ff45818b8a4d5a2b7c3d31dfd14fe29f8f0707b23bd22a7c54f07bd0ce619c8e2c8a0f38b42838dec8ab319d41cc453f87ae0f6c77c45158a2a3a2229bc399255a31820c4cded1a2606246c94339867237b229ac0e71eed14666298c60863f0c7c71645159d6237146a880d11cd9141e0c38d1289d305bc5eb8469145910ee0a081b8861b364418683848683) (ReplayFast.packedGroup 6 0x1aec0c68fdb03622fd494383690541009e2cf8599004e1852008c08b0d76004205fc06500c6465a008c0010c7a19142928529002200042cf85990c2a1864047c6932339022e0008ca1071e16942cc80130116023c16c80930c221a4421e939b06b1024e6368c37030a062c62b91c3181d023e0008e0d01170004650838f0b3e169429185990a4a004c047869101160b641ac8093219610f497f8073015d024e217900f0c7a169432185990a4a149c93c84770392143c6bf84d4811700042cf808b219618f43229285044a0c42045c013000218f47c68001011e06c40008ca1071e18f4009928506ce01c403a81cd21f6151c93a808a811f167c2cc86150c321a4c803919c804f401c30c4001800200840d381a10336004c32c82af0cea48fc7c591f9073a023c69589791b590086000802123ae069c0d0819b0026009c286801d05b20e74049808f1fb1024e00e91d9055e19bc18a839d05b20b5c8ea8d7105c62ca48eb808f005244ac4f488790a9e00947d881210746111c06d811b2469009e00082e300422ca48eb81a70026009c16c86bd22f5021612192ae804f000401086bd05c62ca40d381a50342004c32c802724c61a64042850f08fe2bac8b24085a3aa0b8c15791330afa2ca413a86bd23ae19642f7827b010a45ec42d82fd2121021617180f10a8610b48ec8c5b05d5009e0108001033600a435e801305c606840d38027073a476407892351652021452f80db03760d2c1ea85f32241009e1578f8d09f20c4a010d249000200841ce801305b2475c0cd8027011f1a440c94027800200848ec80f1249e0e7400982d923ae03042de83fb13c2143a010c00123ae069c0d080131f1a0c4c31f802102b23e5c013869126f63bb2013c00102b23e5c37181a7034a0b8c0098659182a16448f840218002069c0d080131f1a19cc31f8313003a0abc17183610336130417594131f0a07942f185bb0042074c2d588b70826143a010c5bb0026079400081a7034a0d840cd902d047e4c9c01380210d2218ba010d02d0b52178c60a861524da1b5a000c093011e4bac01080010026343c16c801325d6343c0db8151247d024e04792eb0042022c000408f811e142c049408f80260abc00980930042196404781b909a21322047c093002619647c580010d221af405f8021036a196433a836702da0b6416e831100ea01bc05490e3011d02fe00086910126008400986591a1e0b547c585f481270084000869109ae024c3b7815102d9024e00080210116135c34786910026196435e816d05c22334049850f106a20c405f845a8127233405980930c7e126427982dd00ee01bc21e81090bfe448a0b6c58f1c81024e7ab83ac8117135c34885f48043008400080130cb20d2c347833d0d7a06c40d5850121b6008a010c1af0002004c32c869106961a3c19e86bd0042022c16c810102a246e42e38603276e024c0e991e68117135c009834b00021a3c32c833d0d7a0084348820723864d5c9c08c3f035609e40d88eed1d46087c04582d7059e192417e88f51e0a398c739856f02d9022e9ab842903624c340d580712386022c81684070626504c1e2864105d5022e98680732702470c04585a31a5218cc32082eb0a720e846b1421f983e10f427b850e840f000434884d711f9043e65d8259265a34a2049cf7b13a1008608784f50aa22742000c013004200040db92eb01262fa416c82d51f55024e00092eb0042135c049401d8cde3e32000c00100422d0c0a8813e800300840098659040e098c10f8f3f04ee0b6416a82e128d6131c21b92870b8a12b40dc867506ce088c16e807700de050c9db80a9224630fc00e93350a7e380c2ac8ec50f5e18b4000427784c600840098659055e14da131c02103720dac10f8207004206e40098b511e7e143c943844908a2098c16c84d700523b1421d8e0303720d9c14e8c3f037e350c13e8db684c7135c09f421f802619640108be905aa098a103c021043e1404103421f843e2334009821f05aa008432c8263a8d6024a10fc02117d202bc7b3813e840f081c46684fd19d9081e27e8d2c839b0abc32c82eb062207347c2821f0eee081a010c01300420b6416a826303623eaa000cdb9042a0002131c02100260b648dc81510362098c81284a884c700848dc806f261a01d403b810100260b8416c86590696098c2788697093613f4287803913a23e048d984570afa042413b40218aba13c4009865906960084986810d0cea4c1487a80288043004c01085808b5b01542ed8353164d008632c82af1f1600822c0c4d70041008e32c82af0d56008c33a85e30719157600986590d32160458f4559806200bc72f45518bc2143a29bcf8b027d13e6339941305d5126e2d1859d09e2304a049c0931c89074e110826103a614f4103443b829e10ea206c4bf0819125e1ce8f8c8327349c0c98dfe88ff14048eb89e084c706c4131447d82a206e2217cca1071e4d5c9c08cd2854310bc150861888a316fc2f0917f0ead10ee0a48db4881b1d0c60c43fb8bc216ac2288618878f148c29285750d7a335463681bf17cd0e361fd830e86b349f4634434188a2181a09fc13f1c890cfe0df8cc4867b1abc3598c7e863f13ec24d43019ea21a62161cf6d080e4bfa15ece131afa06146ed42599a52154465d4007800e135a111c675062107a627e869e8393)) (q (ReplayFast.packedGroup 6 0x4a1c55a85a70c8a009c175834d0692333c31e8b4321f609ac68240278006004401192870d22024c0798453000218f42cf85a70c8a08b40908101275e3f6c1a4827f069a116415f802702c60e1a013c0c92532138c61b8c57031a303a011c0010022167c2cc86912031004600185250a464b2483b8cce8007004431e808b02b204242cc859f0046185c008808b02b218dc013869b251e0b8c0e391d52572066c07180031145022e0088023004e022c9438cf924e6043a045c023004e166431b869b0b32167c30b928f011d009e2cf859900021a440e440238a46149406d8011004e046c2cc86370d364a2429285230aea00ec083930b09e2024404b808b00460adc7be409781ea149429185750b3e1694321815b04622c3404b810c820f0044013811b0b3218dc34d92890a4a148c294918d19420e3c28c8107011647a40138caa8237166431b869b0a461494096808b02b64bfc0399274804f148c29285750c7a167c32285990d2218640138693152605b2084c0f1034247640d38d3681b70b8c8ea857a811f32746304011a102023c8e58010811f023c2cc859f01b6049430b81090325036e29185250aea04240e6408f8d2242042cf859902361d0c06d86151586009c047411b8d22000408d41098c8a148c294810903dd073632282ed00264a420e4c615254900460cd801083274a1c087c10f190904960928cf8831b0204968418b8d22333a0b6c5250a4640bc2ba409381264a92092c6450a4614a48c682ed25390486116863d0c86191431b82f704d62242084c10905d1046e29185250aea4a9203ac5231f2a249a011c64500ea008a089c2e70f163832087cca10a46300c639852d1965043624e850e821332841c785990a5208a4883410799420e3c2d285990882148c6538c73133e25bc0ee8942820318f4023826905f63412064cc3118cd026e8b0883c8117191429185290d2224d2011c22b05ce3df2008c63d0c86191431b81a10115002e0da8342800b004c32c8001007600140a8800b000a06ac0008d4f002210cc21584fb028206cc00080130cb2143c65d8c97236e04f48a24011800200140d580130cb2353c64b91b709de13f2005c005035600041ff4005800a004c32c80010075001600080051fc6004400080130cb2026c00580230b2e180c34d400b8026001406480010cb2002c15786751f160b7c19c40ff80aa4ac2064c4d70016026c00880ff000a0004009865905a60bc417c84ef1a6a0bd4287400b8136004407f842b0002004c06485bf055e19d41648223001624443778c4c819303fc04d8005002204042f183670192479a080c0010026002c008809b01fe10ac2df8c4d0bc213ec28740ff813600140088001002619648b084fd037213bc28084d705e206e431983070a2903260dc826f23e5026e00980010cb2026c2df86a0813700040028d4f119a0042033c01900c2049a011c0eb046602ba002c0110002004c03382b1035e06c40c08fa1271e48dc2ce90e32702470c03780cb23721b1c982883f04f221549c28023005206fc00240678022004c32c81b1035e019c8dd84f121b600e48e184fd0b7a10ac08680230a1e043c8d940678002004c32c83a6807716f49224011800200440098659055e51ac2834011800206c431a8001036203fc00980110076019c9a793b72371019e080800100ce16fc08084f123724edc2f189d080cf16f427881e90c06274201dc013000206c407f84f1002206bc06480670cca00ea04bd0cb01ea21fc65d406789e206bc064849b205a00ee9598f8d00160c4c3398d72802303fc27881b10002004c0d7801100ce1844186860d17ee0f6c2de8603012e0b9406482af00460bb4287802900763e440bc8d6f220e16a402f8cbb0406206a01dc449192e2fdc32c839905fa00ec08381bf1ad236cc0a2809a820f1adc497812504b634cc0c58cda8023041c00093b10026196403385bd036203fc0d7892f09e203240b282af192e008c1768323064a143c0f585e100223e4433285a902120bf4089811b219603d48528cba823711dc23d847900f621cc454889b037e44fa084c38d0a76079a008c5e1012e0e6417e8275224e16ac1a0859b01ea0042083c001002616f40d880ff09e20324011802881ff004c32c8001074e4ecc0d892b30039026e35b8d3f19ea08442554011a1b6232c2b881ea800300440d08011034e000431e8013092e000400980110336026c31e81a705b23e3204dc63d0c86191432c808b86c206944484011800218f42cf80130022022c1e3809b0d221ae40a885230a4a15d417b8ca1071e309c667807900ea4bd204dc5230a4a15d4668928117cd022e00880010b3e169c322801301162ad404d92eb01d6054462182eb05360bdc17d827e813716942d381ab17ea026c07f408b800200442cf85990116041c34892870c31041e650838f0b3e1694322859900261964526818d02a2041c30b843d11f633ec0574107820e403c944927902760504287408b80020044009859f0c8a148c2cc852901161a440138615231a232204dc1b30135036e2cf85990819022e0a883588023000400883c70b3e022c34889e88117004c04582d9000200445268359251e4bac21781b881170004706800101161a4464c408b80260004008863d149a4a3c7c64011800218f42cf859900261964045801105b2) (ReplayFast.packedGroup 6 0x4dc0048ea6826f3a9c039907480130024095c4ad23a5002675381a11b82066c6f080fd034e3a540d28d4d03760c340b0831500121184078807b18b239ac13a825b116222943e381370a2e140425e8509096e1bd450d8fe103d21c143e088a9113e0c5c1538013112a1cd43a78c93098a0414162400982c20c3400488bf09763d9a004c1a51d42348c0d08dc10336353474e812b06220f4c00484a31b050c561f583e707c204aa188c1a517a90c3687d8ea68617105c27e430785fe063a17cc3ed14110bd610e8c2485e316fc2f0818d0ead0bb60759242843f136c10f939a85d70eac2b3918085cf08dc1a9865f1f6a466c40e83f907ea1d64876832f05560ab4387405580aa00a2053ce13000a0a72014c0a7164e26ec0eb802885bf0ac414440a785ce0b7c0538bb70d7a15a45d985c105d90b7e0538bb706520c2c1738bb90b5a197c6b0829114710b4e20c82d282d312dc26b40a785be2b7432c80a717720bac01d40a785be2b744dd80a7032614245d5816917090bb616f8add0cb21a6c175c00113750b7e15f82de85cf142c05342df802626ea16ec66321f21a14326848d0f621e6c16e84e518520aa42c687f885bb12343d8879b09ce13945a3808701fa506c84442d38b9616cc11b816b052243b43fd83770bf60dec10a83db029e0ec2168d1390926207a164ccd92482089c4434295852a2db4164865f16ce2664009834b271e2a141aa88ab104a1b447928a22852b266414a8b67037e000400a8e32859f491c71c42c996122d9c4cc83c316ca06fc5ed8503169d0b0e2478a42852b2d9c35d850d090227bc4cc8001002a06fc71541d58cbe217489c40a183aa25844ab815912d60d4c9088833105e028415f819312be199c354881f103a20943ce87a90eb21b4414a895909f610242e28f8f065e18c415582ad06f2257487c8f6502a604c42538703071e0dfc21e84450d8a03b403e80a8852b05644b581d512c2255c1a9893d1f1e16e43a2923c81430564050896a83ab255c0ac896b06a6238c3d687a11fa648440ea895b12ba123c05b84e5103a164c3ac891f0a12257c3338c2883ab05644b5895706a6238c7e98f2c82b348ec0ac86bb12d2258c2828961291a25720acc5051246258c4ae896112d21434a46895a814325744aa905112ad005600a80590026069c0cd91010a861af476e80a10a12475c77140a181423b3a00ac0590026069c0cd81a10a0a142c286802909fa459400e801505b6075200ac2e3165245942a191011db637bc7458d151cb2005412384e881830d84002405982b2001402c924f034e004c8ea91d901e2030431a86590f6d03065d080c10586186a0acc505000a016492782c922ca06940cd85f1002619641d391d909de032c0f482fd0312344c7448d511cda0b6c106898d0529016600282c9034e004c75881591f2e325c093842300b105660ac8c9685932ddc002429584ae0a5442142c18de2210a15bc6671f7a12443ca42a18b9a1f7a13cc3fd111509de32f8663139d09ce33989ea84df27644da89eb139e09ae1d78bc084d3122c91342638abe10d44ea424393ea505a119c28b13e1079e32b867303cd08ae3f9842083c7078c69a42298326004a010c1d71309000e0018020844b000c6b240058006001210fc003046502ce00180b2840f000c21c42038006109a0f7c00318dd07ae0018cdc83d3000c319400d800600320f2c003287d074e0018c8a839b000c1cc4095800602520e4c0030afd068e00182d08223000c088419380061f5a0c7c00303450636001917e8317000c9f5416d800624720adc003116d04b60018aec824b000c9e94121800609ca08dc00305bd044e00192fa821f000c16e410d8006132a084c00323f1041e00182c08203000c8f940ff80063e2a07ac0030b55036e00186488193075c4db40bf900a1b3204dc8ab012f45ac30e409398864d6a048c3531315023e91b818e8113233426d4075830a3472019c60f0775009e0a082c8804713ec5aa40039992000c0198cd1004642fc01185230a520b8c8e581eb004d00ce81f8cc88047008c030806509c23322013c00319420e3c49680748047000c6348089199232841c784d7260a43ec2568027006601ec1f58cd30a4a148c00190fb1f5a334407f8cc31942008c65e839508c610744d7809b181500ce65080031f5a33441ec8031028605740b181571866325462480f9043a301a013ccc9000643ec7d68cd10046148c29292948047000c0008cae8007008c001805f23b240ea011c00300c20194270800300be005c05480230006018402f806300ca169c32280010a323e840084023817e148c292886101222192008c4f11195000e01180110006166431b8027011e000c0118645002600cc55a82e68067009c01180030b3218dc5ee869a804f009c01180030c8a2ad408980230006009c0ad905f114232ac01984d6811f1a6c3089290811703cc04740278006008c0088cff156a009c2918525011630bc706897b12fa2d0c048c5631995022e4778caa804f1914291852900264cf417640238006008c0778ff08047009c01192670315009e001801100464a1c3488027036206bc049863d0b3e1ae42788ab50c86191431b808b05d60cec1a6408b800603cc2cf85a7275e09fc17d808b011f0fac453408b99420e3c2a38d5909f9009e34880030046)))) (q (q (q (ReplayFast.packedGroup 6 0x1af411c86591f661a6c86c8821103a209439e87cf0eb21b4400089471092096c4c34239842e17c435186bd05220024136900b1d8a0c740098972842f004c4a34003800617c410b823915060a2c14e826b8d7a002211cc037160e1c841ce4037806e085e285802900062d5c2868b4d0a0a0cb448989968007000c5af82170a1614142868b57065a09ac5a64217842e2a0c5b1835500062d7c7ee88230d9e00a42bc8512842f0e7411c8b07042e141401b423985be085e10b8b610b7a13f455f4217960e085c01bc03716c5085e8cc8b6080070e745b0800316c600dc583899703170d2c02c40038316196401d8003132d062e33885bd0cb2142c5b18037160e0ac455f818b09f900de10b803716bd085e1d682170ac615945ae83ab16c100de1a983ad042e157c32f8435150608e42ec80370cb622ac8cf86a7158a207439b8759132e0e8c5ae82cd14410eb632f8353103e457c1dd8a82842f0d4c1d6865f16c23edc41087cf042e28821ddc65f06a6207c7ee8fb516be175c1998b4c875b1eec1d58b5d0c96197c33c43ab873a079c5af83531fba20743ac83a3932e0d4c1d1832d11b228821d1c3a300023ff21d1c35300520e8c541819306ce135c77886911d950e8e1a982390bb2467c7928a20873b004c4cb439987ee11b420f43798282500a196c9b900020cb41cc8bb0865b0de454b839d164a0d4c19688230d9e44f2196c65f065a3ed21bcc02906f22ec451b85d9073a2c941a8865f1f6a20943688f2513710b9e2dc82e686f30de41d18adb0cb200ea1d1c39d164a51b49248bae873b26e41d18bb10cbe0e7454b88ab104a1b441aa8a371e4a00a21d1c0130cb20e8c01d8378874726e41a580128743090c185439d93721c840094399a4920de65d7850d170626e401481bf062228da1b0c6230c3e486a196c5d10bae2eb41998b8285c717646ee42a39e4e295a14fd08321663cca14bcf2b216a39da008c0110829023e008808e81170044045415f8022057a144c01118ed00ce0088032850300442b94271802212ca0e3c011052d01a600880688307004443b415b8022202a09fc0110f49040e008832c818300447c440998022056a03dc0110205019e00888b480cb0044456406380220262030c0111139017e0088898809300444464047802201ea022c76b1c81010e1b88e4480330704289401785c647542be401186c200440d880190092005c030806500ce136409f40118086006400b806100be018c0328b2f0022137c788404380c6030402f8045053e00640218008808b012400982b1002e011c13882a30512143a00cc39d00320122021c0c106f100661408012802f0d8400c8017008601141cc83a109fe071c0c1876e838f071c1d0c399073b030435e4399809200041b081d70092018402f806300ca019c69a85011195078e0f18ee4818303040244395968237521c6c5cb1a910e1e232851086ff2f7c35243799872223c14188b88503011c022866f06d635d2138c36304e1071e337835f038d09c6138894f0259071e15a9048809301241a78047008a071c420836b06ce21bc05085d90472197c8cf88ab11d6196c410881f0c620a9c3a387a9105a4074404875f062e088c18a84b1109d071e1ae8049838e210403080490032005c0328361165e060c28285010a0613d4437884f09be21141a982810a7a3ba41d78864838f018402f81c7165e05940c0885706f221bc32f837f090a21121bfc047054614240508a33109d0de6916850b0a1a2194427884504d719a413543778b9a32da1acc29d14be00221a0d1dd1ece0a6a19ec28312a10cee4148aa486730a2c05043278ef2036a188c4690b9a1f9a186c5c908d22c6c7ef416b8f6a20845ff84e4813b172c2d98291046e4b8c0b587e901390c2e14e800885ab17ac82a42d383e6200212dc5cb06a60b4c7e3410d821a104208fc2bf064d041601f90ae81630b1437240099d4e002470d81051b82051c0588d4d035e378407e811f0dfe04c208fc11f02ef4ce40c7411f8e161bdc82281051b8202c46a680091c36096c75081af1bc203f46c18d2f023e217c32a82d51a0e020446f872b215205da16ac0b125d6353212dc00901623534186838702c6342c05881b71a99041605881b31a9902c60588de11d4e00249858d83020a096c25681ab0362370472e82bf28b2342a12dc4d71d4d071618591a8816302c4082c0011d1d02e6162870c816300240828dc11c36051c067827d0012386c0828dc1028e033c12d81c5016202e416a8e7f05b23a3a16ac0b10cb204146e080090172386c0678317026e421c38182d505c2393c8e384671d423a9c07f8cbe84b704146e080090622386a058c0091c36096c0828dc1002602c418ac147019e0dac09b827d0dfe1124385850f09c623b2058c165016202e42568ea702ba0c54270425b81720594058800908f902e605c8dc1020b04140da80091d2a342c12d82fb1cd50c4638c86fd026d02e66c180fb0012386c0a581651a5e041404180cf06221bb438680b902ea05dc19c86ff0dee047c2e1940c8673002409b8e1a8623002470d82c58e0204da082c0091c36214c3768701020a04dc6e04105820a002416282fb1a150b161828105816204141b38274820b39ac0048e1b10a61bb439881051c9e02840b280091c36004c67582e11d1d04de0a3918e8013) (ReplayFast.packedGroup 6 0x23c04b89ce811f27344a4808f021a0562047c5f104a60a7411a84d7052216cc4e38c890a1a14144d489c506ee023c3f4410d8b6603dc0888fc7021a1fac31386250cc2272c0d48989046e1f84286850513520ff44e241118b9a14344d4410d81ee3f1c3f687bb1f3626da07bc55f0aca10d44e540c9938e025e52b88210192025c05040c98d4617c41298949016f1af41364097816e272c3e785cb021a157c2b089c9213e206c04b82951292032407b9012821b1f3c3ee85cb242e152414a83a9129216cc06485f701ef26a4230840514a903262e58469202502de3e789490b6602dc28189a91da610d205bc7930b9627141998f1b13520ea492640978f9e172c2369013129101b640380c9100901ae009809713262604088852b13f201b4035895281471b7c402890680d721b4434841703ba16dc03593e2812f004c4c080970a560c74051895303ba3e944f581ff03e2075c26b8e630d22395a051c013012e260418e852b12a607747d289eb03fe07c472a8f9d1ccd025e05b801313da1ff44a9408f8d0a0ff4150406b80d61b4c11b82a9091e146c342828d051e028c3e886ad07260e443a8874b022a1cf45f886df023203dc19a817b011e05c43728731012e1b0a051c28f051a01ac2db836f0636485408a875d072639a204bc1fb0db901b608680b70ca614ac28d8685012e01b4247816b11e623c45148b130b6e0774154823710e205a40b9907b2216093c10d8115011e028c08c86e50596204439887510e9605c48268bf10dbe14cc90a83910d861b7412a81fa82e70aa40ee848f0ca61cec3a788f70cee0b1a08ac871046e0aa40ee85b7091e194c36c86c90dca1cb40bd81150472093c39d87370efa23dc5f8833502e61b4c0fd853303960e4435f41fb8a8a07ea11cc871011e028a0bdc237055207742db86531022230c0b980a282d3123c1ec8168811f0204201808e82d714ac04b806d016e05ac009895282d707745994097816e004c4e189a512a6077422a85b50faa05943a09345012d0436088867b0026269205bc0131301023e247823705524bdc19a4067a76e3192030c977118a252a01dc28312a500a6196806100ce0d2c9c7803b011e2a741aa8a3d005202dc41286d11e4a2702047c03b00ce0d2c9c78659065a16f4350816b02ca05e427e808f069e48dc0eb86c702fa15ac1aa8a9514b62a6a047c0670cb20d2c2de86a102d613f401d832d06ba19641a580b710421f740b2879f091602f40bc938f056248dc04786c702fa0e6c2af856b075202942a4810d174905ae0bd80668077019c32c834b047200ec014816b1fce1ef45e889c2847305ac7f387bd00c200a45e889c082d70cb40308067069619640eb8fe302ca4a345d4803b174d019e1968067002625cc0eb865f136e3ccc24890dd1009019e08880612442004c4e0406180c205ac033841716a505ae030801300520cb4033824501250186134811104d20cb403082df047205ac01442df802626f20b5c5cb07ee0e640b5426980c217c40968927177a08e432f82910b6600a4236838c825b0d2c480406180c200a2088c013138501865f285f100c228fc35e87fd06b21c8456f406180ce0cb4030824503ae28d2030c5af0522018439c80670ad204b43fe893680c30a4403085cf046a019c2d7851b0d0a0fdc8ca8c8c80c30a442b487fd14c619641a582b100ce0fdc12285fd152a1fac336811100c21ec4134417d82fa019436342d59676193424782d505850a5e53c82df052e29d453f8a73014206fc89085130b9617443e08a7d0617243c4c742df8a0a08ae53b80a1052e29d453c84910cc606fc5e88a430f7e29fc3d8900d04550a5e14b850b14fd0b76325865f091e0b0c85e82d5a1ba02fc1c34297852e142453842978a0229dc2a08a7284db17c4148830a84571434538418d88d226120b4c651280e1282096c3f708da08ac2fe40c98f060b72053c65f2272307448340698cea07a2033c2390006019c00989c3005201a40ac866f12e651b44c3828b128e16cc3fe89bd014e0ddc9df93a9134e157c16a89be814f1fb43dd8f330191024e28589b680d317b44b9864f063a17144a385b30522024c4c38363025a08f4034834907e210242028165065a269c1bb87ed0fd61eec3d8940b09d626fc3149352812725cc4a387fd137a195c82582910b660c742f885c506524f8c1a681d90a1a142c3108fb126824da414b40678472000c32c80a71386251c2d9829100ce1ce44c382370cde041c157848b012606f40b6832d03b2092c39b8fe7201a09b2049c9470e72261c08381691fb20da433782370bda0a4400180290d221e3c15789470b6619642f885c50aee06340878c4301260a941c5921328aa4f0413f832d134e081418689be80cf251c14885f10b8a056414e8067157e261c1a8836b1d25019e2f881590cde251c148829d001200a427d832d05be0d7c033850d136e161c4d342df8d22251c148898706a20dac740426d8a1a269a12dc66f0d79029e12d85f104da0ac41a586bd0e72029a119c5a30d6a3e42053c233005206fc053836503360d0a136c26d1656284c2d9829100520b7c3b687cf06ee452a16fc029037e284c14893c506fa0d3c18b866f00021d82136c659005206fc136832d059b00040de426d8b0a406a12dc6590b8a000434d42398be2000c2e286a30b96)) (q (ReplayFast.packedGroup 6 0x4a4600402582ba018c641802518362b241ba8c90804b05740318c8307de00fc62080250182282464880d118f50096290851d01da30040128c7b04ae0b040fb402581da300401f8c41009a1554012847b07bd00962aa91e50d02009425680a504a60acc09a404f8ef61dd439a86e9009e0f3c02d83d707b20f446548ca51962328c0288c83021630b402e80e701da306c60088432626094c12b844918f6479401280a480bb148428e815d14120492028c04f07a2328c1ec8cb107ae32941e787750dd2183c656926923c214d42248c012626306a027c04f18be1dd437e803f1882014406580d501d501460a48c2d00621d94654803f188200f4026805d01be320c10c820d00a2324206fc03f188200f40268765006201741048ca9029230b40ae804f18be1dd437e8183194a037c60d81af01d704dc62840df99520524616815d009e317c3b986e50eea1dfc01880ef1946037c0758c010e564c2c62840ef8a3e147407741498eea042e37e803f21123102077c44b0765035606a930d1801013e3ba8031009d037e3b2877b007e310401e804d0a3a0f8445f820900ba037c6418c65044e31ec61a8c7080af14741eb83d907a232a46528cb11946058407882f9214a31ec63a8c70809f00fc620803d0a42147c0cd81a518a2306c07e80830d7d00fe6548157007e015c63d82fb1922013c10e84b923ee32c202bc03f041e082c1088057192231c465886750972130c17983ef0345015e107821119224c74658403f82a230b40168157009a148428e805718f600fc0fc872d01de317c0a081b31836033c36483cf09b903be290851d00ae31ec0fc872f007e0544616802d0a3e065462880fb02921b0202bc2fb060a324464d805718be065462881570a3e14741b78c8301de088445f8183033a328c652810b1835015e1828c9b05f60dc4648404f841e087410a8c7b196231c41818309064d0136290851d00ae013462f814b029e051c6168c9118820bec3c58c7b2356013a0a4c083033a306a027c5210a36013a026c04d1951013e15f82db009d01360a68c41029232440a28c2d009a014663d82fd031d013602b85210a3a07e439787310dda01340d28c1a809b1c940a48c91028a30b402b85210a360134041807f18a230048538f6f057e013e0f08c70809b0144027804d0a42147c97986c1193603f40cc8c50829b014402b85210a3a06540cf819d18a2326c60d8083029a31ec0fc86f125e5053617d8309192205340c78c2c824b07e463d4111837e0d4c8bc40f785c60cdc470400781ee044420b85f1000e0564240805502d209748ff89b7024a3b6a0b4c505082e05a427e8ffd137905a602a948d09fa3ff44e94159800e17c4480805501ee056460289e682b347fc6aa89c30a5e1fa2003c111082e17c42408006825b02d44a34007800e27da092c4ff09f904664a580b513b103de08c80f7136904664d6850b1352091428289aa8223105c49d40f7816a2512062c9951f4e268203dc5e9040a3c6c1bc827f0782031403d40b7a0224aba05ac0b50be21a8c05b855f19ae15942af865f0b660a442e58fb103b203dc0648fb510421cf43e7824b046e162a07bc55f1f6215942f886a3047a04b41ad916b086a05940eb942f059203dc4ea82791361032621a92ae816b16cc148832b05461fa2053c53d086a3c6c1bc833307124cfa047c5c9245d021e4f3806b13b101d603389cf011e019c92489ce80cf252406489cd0b7a262403a835300ce02d420780870d22029c050827102ca43b480f88251fba0ccc4e540a780ea11240534087816a138c1a9884b109a26dc26b90511d9625d432c81bd052a0b9c1b385d90141019e06489cd1312019c4e48087139651443fb856b244625946ef408780ea272404389490cbe17449718361100a19e2043c5e10b7a157c7d8909f0c2a184c7fd822701e602d414d8435024a4c6c26b89cb04c239d2033c5bd129201d42f084491096213404389cb068e04442af84350c2a184c6ef80f300cd04461a9865f02222014793915f022904463258678810f16dc3258353046e17442b18fdd0fa64b8c8c0881d07021f2c3ac90c50a6243b4197886703b6021c1568af880eb26a432f8075052a21644a4407586a6175c7da881d0eb216f44e380b500ea13ec20489490142508413840b582220a544e38097016a2732088c9c70232025c4e68989138a1a0c1fb81111352029c4a480a10b7208dc19989cb0a3a174479a90108233271408c8295138e197c4db8c0d03ea0dc41614119938e171408889a9092a028405380971399029e05389488223271432f8110822b0ccc05040b5882e271432f89c70be2212c42682d5136d029e08a80b5014e271205ac65f1156207c3dd879d0cb216f405a89c914ba26da05ac5d90cbe1a94410874706aa407414182350e7a146c2db80a7138a1f8c8d4824c814f140c4d44075929248c44108283129217643518747014e16e42db82951392046415f89b706aa0e9480e881f103a209405a879d0f621d64368906f138a13ec490827713121d7c0ea84d30cb6157c3188075213e0e3c62a4119929204564628974814f25243a383550bb2413c39e86a304ee029c4e28111967626da053c6a304ee07cc1aa8235109a26dc60281d5014e0a542af82110642377c13289cb1312093447c82eb0762196a086c9cd138e) (ReplayFast.packedGroup 6 0x22c4bb804f130214244ba83f7219217642e88032801f003c4bf804f01022602007c04f1302003c808897d21b2176408a400f903a1ec440f808b12ee003c4b7881512e5003e02789810cbe16f43dd879d0be2022c4bb800f08ee10143c48c1f106a0bc422d83bd07720f744b9918314b9022e281806b80d625bc4b8804f1302301402a4081816a24fa035c04f130214044ba89712462207c3d4865f12e6135c18f90f900d6054c35e8dac80d71ea4457890f12f9013e4b9804f00d61aec4bf406b8a161a8c32689750cc602049f28807100a1e6c3c18c28809f11d402a892312fe142c4ba846906d614148128977089a25f2019c11512f9003e4bf85e712e6193438b847700d61aec4c0865f001e4bac046803300c6013c06b932723124c144ba8e1f05a1003e0078023071e25dc247891b094101ae4bf897300aa11dc224883710760bc4911802312f625dc16e850d00d502062af89810aca25f47b4856912f625cc326909f071e14344b890d3091213fc4bb407f8bae0ebc15b407d9fb201da038c0710cb21a642de869d00020d9c03bc29d00f20022038c6590d3216f42cb8f3f257a01c403b807b9346250c05a89a480e30abc32c807101fe3c42038c07100ee015434e834b00ea01ec0038503048a046203dc6590d3216f434e834b13da26441a98ef280f3028419c833c80ef000434e40718cb210fa037cd5f0675018e30481ee80bb0d9c03d405b855e029a02bc64b102d014639c8012809f16a412c404d8d0a0552019d0e3040d00b6037810e804b1814101401b80363b8a00fc0d325a5006e02b80331b8e01346cc801b00ee01e41f083ef1dae3b948448ee71dba00cc6e3804d1b32051401686ff0e061bdc00f8c2505ea086c75a8e8f249e013c0128d34809f047c3c2401f81ba034c00f8e3280374c0400d4025809e1964009401b803637c40d88ecf09c2058c393401b9dca38cc0268d99030a015c76e80331b8e009468c805500a212b46908eb506e202c49668ecf11be06dc231801a804b38cc0268d99030a015c76e80331b8e03e40a2802d004a12b40998e5d0e060afc25d8ed704a20c6423740259c6601346cc81850066371c6908153210e0afc72d802505d9015e02680571ed6078a02bc4d7095a3db41f5804d1b3200cc6e384e121f6058c72e8e5b057e0bbc0e8822280a3367c37f9045028e020413391a1082e138c27e404f89e22802026c1771dc500fe04889d88067068477181b3035637c4719804d0066354c0278ed700a23664016814b01f600fc17b8ecf06e63a3c0458edd07a61e0437686f9023a0afc99982fb1dce0414737404f82ae013c6a24051836a3b3c1838726809f12fc771404d819e06cc6a9403f836a2c62019c151035634d2018c0fd007a03748fa4025844e349495b81cf0bc6040200fc1a51aa5006e9898d52801b32a400d8025003e306c0068c9f090610b465640258036007c22c8c1a803f147c290803f188200c461680f9004a00f400f8c0100fe1b0437f9088803f003464f801b073e007c00d800d0186327a018cca902ba153400d4025801a327c00d802d185a00ac6008ca901da0f940ae8839008d006e0068c9f0a3a32a41f3801b005a218c616815d031e19c426e401b803606bc012401b804a329401f8c41183600c461680f9003601fc6008cad195232940068c9f007e310421b8b052636328c2a9803280634c2c6544025994a00fc6208c5101fa009460d808300350096628802500fa020460080e1001a00c464f4025804a317c01f8c4101fa00f4290851f0d821bfc09b4031a64a32b2012c00d193e32a41f38ca5007e310401e804d0a42147c0b0803118a203f40278c010056036404086c10d7e1b8402b8c1b01c6011c10480510daa30b41e98025265d015e01f8c4101fa006a028c51f0a4200fc620803118a203f40278c01005600f404086c10e5e329406c800d193e32a41f3804d00e2082436a805d07b632c2027d1cb195100c60068c9f19520f9c095803f1882355c61680f9005a00f4290851f0fde1bfc38186c1009e0144600807f006101460068c9f1952355c616802d07ce329401f8c41007a01340ad81970412306c06986da809f003464f803f188232946548d57185a00cc651931b082e0e0c3f786ff208a1c14394851b07b632c409f91b5190631c41098d47180100ce28f851d052500c60cb8c1a804b105c98d8ca28037034c0068c9f007e310401e804d0a42147c360801b0dfe11242258133194612b4869401b8a42147c75e400d9952006c65283eb001a4c0462f400d803632941f5800d21763242006ccad00363294027851f0a36009420b8431084a0e5c1ec8cb106ea0dc46418c9b001a00ca012c01b194a0dd40288c828037147c28d804f07ae0e5c20e8c010036472c62f401b8a3e146c02783d7072e1074600801b185a00c420b803f188203e401e804d0a42147c8b08c1b260a02ac8d7807d18a21b040c2871b0dd62df200dc04f0a3e146c0ae802519620f641cb84170a9a329420e8c01024e063c00d80ab0cea3d9a028c285196900960ae80250a9a3292012c0511946146c28f804f004a0e5c20b815d083a30048dc8c5122c2306c60b91f680a305748de818e804b0fbc0ae85210a36016c1eb83d1194a328c0318c83004a317c02b80f10e5e011c852872518e207840ef82bf048e))) (q (q (ReplayFast.packedGroup 6 0x12bc33e803706ea00bc0158249104d00de31182ad0fea19f409882f50e05008e011800706a60ca4280806b057e00dc32f805300ce44e440f879d0f5243e40a98b4680a7140426b8023000e0d4c02a81bf1032014c14a84fb03d9014e2808503000e01540df8bdb00460d4c40c865f09ae16f420b8a2b013e23e454685e306ce079468d4037800e14040118329011a019c4a3808d0046001c1a980890f8a20743ac881f0f761ea42eb85010cbe140c11b885906c20cbc87680370fea18c40b284fb0abe12bc7ab83a900a64b02046c00700aa02240df8bda8113001c280802306a6015428189a712522e02035c01300d5021e006808c80a718fc38340238046014c0bf806d801a003a029c5010046001c281898500ce424c4c3881f0f5222bc185402380261964166802300a6208c3678bd100a9014e003801320220e9405840238316004a003c05500a614142818023134a001c4f689c3136a01b40c989cf07e6279c0f389eb0cc60292036c05300d7140c006806a8047099428280230b8a13ec8b9834d00c31af4038402380a61414280840909f6171428184d7001a01ac038895300c2008c14180a104e20d9c0d784f5033609d40f482fd099d008e27d80530a0a0034281806b00e2018428085c5136a008c97580b30816352c74f844b1d35008e27d80530a0a0034281806b00e2018428084090b8a111401190d30c163a6c3ec802080c3018c308802280a7004c0c981bf0026196426b8001037a0054716404f8ac217e2010c9b513d60ebc4e74011800a1af4044400d80221434282806100a6003415f8013010e26ac4d980211352135c027894520160a443c7404f802201b43318f33100a1e0c0278ffe810f01b40eb82b5002219bc282836500a60afc0098087061e04bc0868f33100a1e0c9e18028810f01b40eb8011089201542828053057e004c9519189163a402c2438087139a2714a468028810f004402a806d0a0a0d9402982bf00263ccc403880f0f621b3c043846913ae41bc01440878a2e3bac1b98e9e80db014c00682bf002601544c8808700ea3ccc40786cf00da23fc4c2408780a6003415f801313220154008873f002614044c5948d130d01860298011057e004c03e4053a4920042006c2bf00220ca4029831d0baa0034030850d00260d34050850b09ae3ac4276920280c31aec068400d810e0aa4343832900220afc009864f00c201d41a680d10cc63ccc00686bb100e45d44e04061810e0c7402980550022143411b82a90c9e0a442d987fd20e6023c0ec850500c2195c04d4061857e01845ce948d1775026e2f884d70b823ec49b28231045e39e2043c50b002101b6286801080a7014c008831d05521a1c19482bf0026193c28584d700ea198c24688e90145014e15f821680230afc009806d0cbe0044029805d83ae197c45580a100ba02dc89c4011857e0044009806d063a021c03389c5181a00a2043c2bf002601b432f80111e6624644028f270f0622ac9189139202202841a78087135626144d884910661021e15f801300da197c79988051e4e22ac050801106662754957829f0cba2682036c011057e004c4ec831d1386021c2e08657206e1ecc83789b50a1209dc4e7806d120d012e0148b2a8023015415f80130096060404d89c30022140c15a826503ae3f8c2778695136a036c4d28277139e0294139409b8cbe060415f80131e622014793809a8097032c28089190a06012a065c501057e004c4e1899305521a1c18e864f04ee01d426b8f31091a201c051874d0a3614746668fc513ce27ac26686bc8097197c79888051e4e1e0c4559231052e2c5458b8f652022012a047c661011d030e24f8e2280c3004c069898b0196035418e865f0026252c03080c28197032c910801313a6252c3fe89d681a7034c06ac01313a5034e069924900aa004c28689d71356142c12e89c481a7246406540039382001c00140d1869a006a067c12d1381032e00989d8818702847d282632411023e2b2808e8183004ca4a8920817f331475683731ced02e67d8809081630a5c02d898e809b193432f804d091e303415390dd062e0ba43cc9400814f05644d94083a51a25343d9405f9336001c4eb40318cbe123c59d8c0d0c9a4374161838706e2029a005c01b0562020c00580b9000a017c0418dc505620d0c0db8e2d1bda00c46a8408380be3b7c0c080b08063051c19480fd010600c2058c4fd02f2017c76f860b0162089205cc2b1016b03c437191d905d102c6120817c80bf0d74880930b06ba0fac158865905d2058c26f84bd00bd011e1918325008d02ae1a9894080bb01741bc8f1b047608fc15c88b2814f07d405f40a5891a1ffc1d78790812b08fc04a812104f502464f189e4811b004c007408b9aa2034c76c404f825e30ea019c65f11c61eb43678491017a432420184b10066144a018c17508e21c32007c08b12ee003c4b8804f130215044b9400f811625dc0278981001e015428489750cce124486e87bd006225b44b984fd0b8a144c24a80a10bb20d5451990c911c6100c3d690f9006703f405c8174806300cc4b78405009e2604045897700aa14244ba84910cce43743de8449106e25cc288851308c2037404083a907a6295405085d901ee0d5c17188e310421eb43a390f9028e00c413e828704bd02063338f65056e1e9c2c48f388067) (ReplayFast.packedGroup 6 0x196400e834f095a001c35e800b0abe182c2ff8025076a028404a805b00561a4401080c7110e216c0f983a9265a116c1f18039015a42441848a4523ae02144ec89a51386461c32690a8804312b4003802f13b227ac4da80210922174c409402f8032001c017402b80320d3c006800f004a0ed4050805b0d7a17fc331801d095a001c01585a904f6031c137802f86a64abc4c5807f130900ae00c800d001e00941da80a100b61af43058663003a12b4003802b06a64abc4c585d100fe0adc6bd8984805719641a783b50142016c35e860b055e001c137888709ae29543c783e306de424417e8eb0804b0064006800f069e001c1948721069600ba005c6bd001a003c00e8019069e00941a58f91001634a2012c0190d7a015400e8007076a02842f184350c2e118401289d913d611344da813b24722692012c663019217441bf401d801a003c32c8019003a009401586110c1a018c30185bd000e0d3c01b869106960ed40508435007a254c4ec899313d608dc01f89a50b72420c3da87b30e7a1eec7ac805713cd00fe3c4844323d626d41f8844f0f56106a01ec019003a0094015860d076a028421a861100c616f40038353255e262c808807f103a26143d893c12106260a01bc05500320074012802b095a09dc3068063000e00dc1da80a1086a00f41a992af131640442e8807f09220e1c026881f144a432415b8a430f520fdc1e9806b096100f632c83a704ee001c1378449018e135c6a881c51a2500de00e802b003216f41a7800706521c84017d237220202841aa802f13b100ae00e86bd004900760128019069e1aec14e866f003a1ce415a8b70803b009435d85771f2e12b49bc84df0cde0a742f68019069e001c006800f0cb2016c795802b003a07342e0868d00670244787402b801a003c083848b004a1aec9bc8019069e0a7432c805b1e560abc33186210a1a19bc256857709be3e5c2f68007025e06cc09e84b10f561e0c3ee8805005641fc61085a103e61a3c0e4805f00660312015c1070cb217b418b82fb0cfe09fc048859d047e3e7c03290de803b1aec00e80e50edd009600c834f004a00ac95e8025005612b401b838b020603cc7bb8221044e3ec42ad91dd01223c4a01bc025053a12b401b801926f200ac2bb8f97007a0d3c063845f0b524cdc256800704020a2409e81ad148a034402481e909be0bf40218ec4807b00dc1a78041077e00f401f4041a6f20a7419983c8807f206c2bb8f97076e3cac26f8c1101223b141b88e4a807b001c2bb8f97053a08b4152807307920e2401e8a4500722bcc805403d83560bcc17f914703d2034201bc0070a1d00ae14e84ad000e17b42f7850e804b12b400380250bc2177c287402580320d3c95e84ad0b7a00dc3098025003200f406883b50036028426b843501e6001c78988830056143c9368449018e11e47808d5d038e011c05d80cd02863b1467486ec806f00641a7803f01424af401b83b4807f040c1178019069e12b401e80d1007e4af4038800700b615ec1f1850f018e345c27e403f807a034400c82bf053216f41a78055095a001c1408571008209dc02381390626098410080f507e2143c04c8123007e1f943d98fe70f521ef47ff851302a60dc46c64041a5d2006201ec019069e00de579806c806701548418fe70f7a1444286899c803300642568b49003212b4019869103f900ce00c84ad197100be0b2834b0cb2001c02580830d8d006603386670d52208439e80370922238c3d680331fa613942c98583005e0062019c041007a12d2017c02f0056093c413401980aa019c0198037017a05c44718fd30922139420184010b261b3c00c86670d5220743ac87ad065e0aac36086ff02623ffa019c03700aa019c4718fd3092213942c4803280d701540e180cf0be211cc1628796806f001c4a5806700aa199c354882106ce028414188250da2207c3dd87a90e7a0dec1ae898b006e23aa033c00700ce0dac4ec4067895a001c033836b12a60d9c05082830a1e069c0da81b700d601ec0448e171a960c546de408980121af42f085bd001a1d0c26f815d146101ee4a980a105060024348932880d7001c0db81b5034e143c14e834100d601ec7228dd1062a357203dc691036e06d40d38d511b8a0c54716406b88920034007807100c618446258d5b19821bb46e782c51c81019e24884e70f72407c1ae836b12a643b44c94023998a02fc1b883751d0100462ca8106800f01ec009819300f6004c32c801100460154281800703020d2c158915d037a427400a848113de0d12003c07b00ce004402a80070a0601ac2e284fb037e022458b8311142902262e5809d145611a4088406b80f6001c03385cb00aa00440118503052a27bc03582bb0222285203dc067002201540038501012d01ae2b68b1680cf019c0098193000e01ac1a980670026196402a81bf0022008c3518503171e1f1441186cf1ec2483c14a406b80ce004c32c8055037e0044011806b166a0d2c0de8ce1002a291c790829480d708a4033c011004614044e6405385a60282008c06700a6008c00386a30d7a01ac00980710002005427880111a6901ae0298023000e1a8c28180a700f5019e00380552126208c367887d0046014c00386a300aa2f4403d40538046001c35186bd0b8a13ec2048aeb0602060406840378382070c31886230962)) (q (ReplayFast.packedGroup 6 0x142c002800e8003000c00491d5010e196400391d30022066c000850f001a1abc3598109031203a4005401180120014286800f8d7a003600180870cb2000484280148013000c000800d0a1600340048087000e0042006c007010e196400286bd14020e9a004c009002e004c007800d000a15dc04386590d5e043a009c003001e001414e85ed010e087c038400f810e196400280030d7a42149cd84da801b021c002800312120b943e64009800a0034135800d0012000c00b938d057a021c32c86af0d6600b4005400d800600340df8054801b000c006800100350036009800d000600740028019072a05bc007800704861a440108be306a6007a010c00325d60db43b7827505f60cfa00ec007001a001450e82830456000c5a281bf003a007e1b382ce803b001c009800d000a2874141822b00062d140df92eb069e0dbc13a81b905f6030a00cc005001a004c975800700322874141801d045500660438071000a004c975800700aa0064121801d810e01c432c80050006009435e400d803a000c02a81bf001a376200ec28b0522004c001800700aa06fc00f81eb0042007411585ef0bda28442358a1e8043021c001928700e203b493c81eb08c20a4432c8005000e05bc12185ef0bda17a48ef8afd14a6293c86083531a82013c493401f8006001c02a801325d6021c32c8005003e00840b78243004600961b6926300021a82011c00500c2021a010c08700e2000c0df8291000a38f423492a71421007e0018291000e01540df828b25d60084346801f003a08ac0118a1f0a1a142c50889131429008e975846b142217bc0f280231a2d007e00181bf0522001c0b7801f070900860438003004233bc54082d90035008614880070516008400e822b143211a42368a11141e143468b8a1f004714241d48a1301022852010c2910006001c0b7800f003f11a4516850d14a614244998a408027007c0018087002600140038be909b60b64685818706ea37640b783670741007e00980050006007c1488b45037e136c043800317d20b84406401f810e00140018007143a0a2c1158be909b60b641b380348027000c6878013000a096c08d40138026007c0028a1d05160084003822b06ce008a010c0070456000c68780870d220b641b387f0803f00140098291168a001c141822b0d7a000c0df8d0f010e0db400b833f059e33d416d824720f900760028007142e0a4459e401380060014003801300aa06fc00c82430a160db400b8e2509ae009200cc8d50005005e00080028027001435e400f800a001c525829117b100364688002801702bc05485c5022500169248003000a069c5bb800b001a000c00083531d95003632f8003000201540cd8013034e44040dd8007001e003450b400f8cbe000c00080550336004c0d3910103760134509800d91f20a5c02d898f0ba24482005c003000a000402c8b7700aa066c00981a7220206940d081bb000e002c59f804b091e19345858dc51aa2144c36587c116421e7423b84a50116045c13e400b80062ddc02a80010336004c0d381a5034206ec003800d02de059c19682af1d9637146a88513016a0d443e08ed9155a1eec00f805b0dda2f8438088750015003600180011bd9000e006850b002e000c4a4400d802e000c4a48055003a006400b8021065220ac41380ab001a197c89c800f103e01a43dd894709163e6c75b871f0061008600e8019002e2504006800f069601344a3401d802e001c4a5401992a6005e00b80191386000c0494019802e000c00389b7065a00a44c3845d003201a4245900d0a12269a00cc017001a25ca00bc00300320034007801d002e01d44d4834b009a14344e740178a12142c006800f055e007400b89b4803b003400786590c9a006400183fd20de0abc38e8fd3104648c400e89cf1cba050401080ff1b9e1a446e2402181fe374200ec055291a000c28589cd244201d200cc003000e2714285800713b2003400782af0006271400bc65f001a003c02e881f0f76241c18b802700a65132005c661120d000e00c84ad000e00740018021005601dc004800b1f5e143a005c00b0522005a015c5bd0042000c00e8019069e12b40048373005602842f186190c2a00bc685931d1c8900be1a78f6b02be45ea015c35500750086001892300f9005e4f683531321002e05589528007003400784ad000616f42e0868f001602442ba84d71dc1002e2de86bd0d1e17042cb82af0cd61bec0b64003895a135c0058019001a003c1578659002e3dc4245866b0bca015400e834f00423a1c00140218cc61a4401281bb0a261f043d487bb095e0ea42ab855f26e619fa001c019003a000c00e8019069e0112001c50d0d760d3c02a91d51ae2000c050807906a23a7c0c68990800714342f286bb000e00bc01c81910005005e00586bb001a003c02a801d00320d3c256801700561a441a584d70a1a041c35983cd006e00bc019802123aa00e486f40219c3e008416b80b8807347540d293271ae2524a019d09f006500de00e8019014201e41a88e9b131e0ebc4c2402f8bda0252015c4ad09ae12b402a8019003a002c331802503764754289850d0f820f2c3dd8e8906de241c9608ed4804b3a241b98e2c80433a941b98e42802f19642af8575002e476c70f8317046219fc9b2880f05ae1b3c1f4851280170064006800f055e) (q (ReplayFast.packedGroup 2 0x42140058233001a00147c886b103a500160008241010e0d2c00686c7001e001400080870696000c0058051053a0024994400f801a059404386590002002c0018051001217140038029000a01bc0418242801b021c000800b0b8a453c55f400b800a0004043834b0cb21af48424009810e152c000c0090002) (ReplayFast.packedGroup 0 0xa0004001800709fa0302002c08700020d2c32c80070b8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30999 : (runProg 6 (evenMask 217) (s30999,get4 s30999 0) p30999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h44 h46 h60 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124 h126
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s30999 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3841,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z954 91),(R (R Z5078 u86 86) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1888 53),(R Z5989 u30 30),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2893,(R Z7390 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z180 1),(R Z4160 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,Z5247,Z1182,Z1182⟩,⟨(R Z2077 u112 112),Z6442,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7643 u30 30),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4566 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),Z5408,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6819 u30 30),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3425,(R (R Z7826 u44 44) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z641 79),(R Z4798 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u1 Z1672 1),(R Z5708 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2721 53),(R Z7114 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R Z5128 u86 86) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1948 u46 46),Z6078,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2917 57),(R Z7440 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z249,(R Z4214 u106 106),Z249,Z249⟩,⟨(R (R Z1232 u86 86) u96 96),Z5277,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6538 u30 30),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7677 u64 64),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z464,Z4628,Z464,Z464⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5541,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6859 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3481⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4844 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1761,Z5749,Z1761,Z1761⟩,⟨(R u117 Z2744 117),(R Z7148 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3996 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5157 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z6193 u30 30),Z1973,Z1973⟩,⟨(R u121 Z2938 121),(R (R Z7479 u44 44) u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z310,(R Z4274 u106 106),Z310,Z310⟩,⟨Z1296,Z5339,Z1296,Z1296⟩,⟨Z2223,(R Z6654 u44 44),Z2223,Z2223⟩,⟨Z3319,(R (R Z7723 u44 44) u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4754 u78 78) u86 86),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1495 u125 125),(R Z5566 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2611,Z6940,Z2611,Z2611⟩,Z3534⟩,⟨⟨(R u32 Z777 32),(R (R Z4864 u78 78) u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1805,(R Z5782 u106 106),Z1805,Z1805⟩,⟨(R u126 (R u117 Z2784 117) 126),(R Z7237 u64 64),(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4028 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1156,Z5197,Z1156,Z1156⟩,⟨Z2030,(R Z6310 u30 30),Z2030,Z2030⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7542 u46 46),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4396 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,Z5382,Z1331,Z1331⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6736,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3372,(R (R Z7761 u30 30) u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z590 68),(R Z4776 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u79 Z1593 79),(R Z5668 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2667,(R Z7058 u30 30),Z2667,Z2667⟩,Z3596⟩,⟨⟨Z888,(R (R Z4888 u78 78) u112 112),Z888,Z888⟩,⟨(R u68 Z1853 68),Z5831,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2835 117),(R Z7342 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R Z5082 u86 86),Z970,Z970⟩,⟨(R u117 Z1905 117),(R Z6010 u44 44),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2900,(R Z7401 u30 30),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z202 65),(R Z4166 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1190 32),Z5254,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2082 u112 112),(R Z6473 u44 44),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u126 Z3196 126),(R (R Z7647 u30 30) u44 44),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4586 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1387 91),Z5523,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6829 u30 30),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3441,(R (R Z7836 u44 44) u64 64),Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4817 u78 78),Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5716 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),(R Z7123 u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3672⟩⟩,⟨⟨⟨Z35,(R (R Z3978 u78 78) u86 86),Z35,Z35⟩,⟨(R u68 Z1010 68),(R Z5137 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,Z6106,Z1957,Z1957⟩,⟨(R u57 Z2921 57),(R Z7446 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4224,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1242 57),(R Z5285 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R (R Z6549 u30 30) u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7684 u46 46) u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4669 u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1447,(R Z5546 u106 106),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6876 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩,⟨⟨(R u79 Z742 79),(R Z4850 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5760 u106 106),Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R (R Z7163 u44 44) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4011 u78 78) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1097 u30 30),(R Z5164 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,(R Z6218 u46 46),Z1977,Z1977⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7485 u46 46) u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z330,Z4290,Z330,Z330⟩,⟨(R Z1311 u30 30),Z5355,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u111 Z2228 111),(R (R Z6674 u44 44) u46 46),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3327,(R Z7732 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4759 u78 78) u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1499 u125 125),Z5577,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2634,Z6976,Z2634,Z2634⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R Z4870 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z5795,Z1815,Z1815⟩,⟨(R u53 Z2807 53),(R Z7271 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3764⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4045 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,(R Z5201 u112 112),Z1161,Z1161⟩,⟨Z2038,(R Z6334 u46 46),Z2038,Z2038⟩,⟨(R u57 Z3013 57),(R Z7568 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4485 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,(R Z5390 u112 112),Z1337,Z1337⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6744 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3382,(R Z7777 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z606,(R Z4780 u78 78),Z606,Z606⟩,⟨(R u91 Z1597 91),Z5675,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u60 Z2677 60),(R Z7072 u30 30),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3615⟩,⟨⟨(R Z911 u86 86),(R Z4894 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1860 68),(R Z5842 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),(R Z7353 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5104 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),Z6034,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2905,(R Z7418 u44 44),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z212 65),(R Z4186 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1197 32),Z5264,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2095 57),(R Z6493 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),(R Z7655 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z436,Z4598,Z436,Z436⟩,⟨(R u91 Z1391 91),Z5528,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z6842 u30 30),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3451,(R (R (R Z7845 u44 44) u46 46) u64 64),Z3451,Z3451⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4822 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1720,Z5724,Z1720,Z1720⟩,⟨(R u53 Z2734 53),(R Z7131 u30 30),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5142 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1964,(R Z6150 u44 44),Z1964,Z1964⟩,⟨(R u57 Z2928 57),(R Z7451 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z281,(R Z4228 u112 112),Z281,Z281⟩,⟨(R u121 Z1268 121),(R Z5293 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6561 u30 30),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3244,(R (R Z7692 u30 30) u44 44),Z3244,Z3244⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4674,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1470 u30 30),Z5553,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2582,Z6888,Z2582,Z2582⟩,Z3501⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4854 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1787,(R Z5767 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2756 53),(R Z7172 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4017 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1102 u30 30),(R Z5168 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u111 Z2005 111),(R Z6253 u30 30),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2954 57),(R Z7512 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4310,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,Z5364,Z1316,Z1316⟩,⟨(R u111 Z2234 111),(R Z6694 u46 46),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3339,(R (R Z7743 u30 30) u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4764 u78 78) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1555 32),Z5655,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2647,(R (R Z6996 u30 30) u44 44),Z2647,Z2647⟩,Z3568⟩,⟨⟨(R u65 Z845 65),(R (R Z4876 u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z5807,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),(R (R Z7286 u44 44) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4122 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1172,Z5224,Z1172,Z1172⟩,⟨Z2051,(R Z6361 u30 30),Z2051,Z2051⟩,⟨(R u121 Z3039 121),(R Z7604 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4509,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1368 91),Z5396,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2325 111),(R Z6778 u64 64),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3388,(R (R Z7790 u44 44) u64 64),Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4788 u78 78),Z618,Z618⟩,⟨(R u32 Z1612 32),Z5682,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2704,Z7084,Z2704,Z2704⟩,Z3619⟩,⟨⟨(R Z916 u86 86),(R (R Z5063 u86 86) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨Z2859,(R (R Z7361 u30 30) u64 64),Z2859,Z2859⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R Z5108 u86 86) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1928,Z6054,Z1928,Z1928⟩,⟨Z2909,(R Z7430 u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z219 65),Z4206,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1218,(R (R Z5270 u106 106) u112 112),Z1218,Z1218⟩,⟨(R u121 Z2126 121),(R Z6530 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7666 u64 64),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z456,(R Z4622 u112 112),Z456,Z456⟩,⟨(R u32 Z1405 32),(R Z5535 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6847 u30 30) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3469⟩,⟨⟨(R u79 Z734 79),(R Z4840 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1741,(R Z5734 u112 112),Z1741,Z1741⟩,⟨(R u117 Z2738 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5150 u86 86) u106 106) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,Z6170,Z1969,Z1969⟩,⟨(R u121 Z2933 121),(R Z7460 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4240,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5329,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2219,Z6577,Z2219,Z2219⟩,⟨(R Z3259 u125 125),(R Z7701 u46 46),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4694,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1476,(R Z5559 u112 112),Z1476,Z1476⟩,⟨Z2602,(R Z6916 u64 64),Z2602,Z2602⟩,Z3528⟩,⟨⟨(R u79 Z752 79),(R (R Z4860 u78 78) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,(R (R Z5773 u106 106) u112 112),Z1796,Z1796⟩,⟨(R u53 Z2763 53),(R Z7214 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4021 u78 78) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1137,(R (R Z5174 u86 86) u112 112),Z1137,Z1137⟩,⟨(R u111 Z2012 111),Z6294,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u126 (R u121 Z2979 121) 126),(R (R Z7527 u30 30) u46 46),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4382 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,Z5372,Z1326,Z1326⟩,⟨(R (R Z2290 u106 106) u112 112),Z6718,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3353,(R (R Z7754 u30 30) u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z583 68),(R Z4772 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5664 u106 106),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2661,(R Z7015 u64 64),Z2661,Z2661⟩,Z3591⟩,⟨⟨Z864,(R Z4882 u78 78),Z864,Z864⟩,⟨(R u4 Z1834 4),(R Z5819 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),(R Z7306 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4142 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1178,(R Z5228 u112 112),Z1178,Z1178⟩,⟨Z2062,Z6394,Z2062,Z2062⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7638 u44 44),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4561 u106 106) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1374 91),(R Z5402 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2346 u125 125),(R Z6789 u46 46),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,(R Z7810 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4792 u78 78) u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5688 u112 112),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2715,Z7098,Z2715,Z2715⟩,Z3635⟩,⟨⟨(R Z941 u27 27),(R Z5067 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1881 53),Z5970,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2881 u64 64),(R Z7376 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z958 91),(R Z5079 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1891 53),(R Z5990 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2894,(R (R Z7391 u44 44) u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4161 u86 86) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1184 32),(R Z5248 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2078 u112 112),(R Z6453 u30 30),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7644 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4569 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1381 91),Z5414,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6823,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3427,(R Z7832 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z650 u78 78),(R Z4814 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5709 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),(R Z7117 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z5129 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1949 u46 46),(R Z6082 u44 44),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2918 57),(R Z7443 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z250,Z4218,Z250,Z250⟩,⟨(R Z1233 u96 96),(R Z5278 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6541 u30 30),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3211,(R (R Z7678 u44 44) u46 46),Z3211,Z3211⟩⟩,⟨⟨Z469,Z4634,Z469,Z469⟩,⟨(R u91 Z1422 91),(R Z5542 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6862 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩,⟨⟨(R u79 Z739 79),(R Z4845 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1762 u106 106),(R (R Z5754 u106 106) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2745 117),(R Z7151 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4002 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5158 u86 86) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,Z6206,Z1974,Z1974⟩,⟨(R u121 Z2942 121),(R Z7481 u44 44),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z316 79),Z4282,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1302,Z5352,Z1302,Z1302⟩,⟨Z2224,(R Z6658 u46 46),Z2224,Z2224⟩,⟨Z3321,(R Z7725 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z546,(R (R Z4756 u78 78) u86 86),Z546,Z546⟩,⟨(R Z1496 u125 125),(R Z5567 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2613,(R Z6945 u64 64),Z2613,Z2613⟩,Z3536⟩,⟨⟨(R u32 Z778 32),(R (R Z4867 u78 78) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1808,(R Z5785 u106 106),Z1808,Z1808⟩,⟨(R u117 Z2785 117),(R Z7247 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4029 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1157,(R Z5198 u106 106),Z1157,Z1157⟩,⟨Z2032,Z6322,Z2032,Z2032⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7557 u44 44) u46 46),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z365 68),Z4398,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1334,(R Z5383 u112 112),Z1334,Z1334⟩,⟨Z2295,Z6737,Z2295,Z2295⟩,⟨Z3373,(R (R (R Z7762 u30 30) u44 44) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4777 u78 78) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,(R Z5671 u106 106),Z1594,Z1594⟩,⟨(R u60 Z2668 60),(R Z7064 u46 46),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3610⟩,⟨⟨Z894,(R Z4889 u78 78),Z894,Z894⟩,⟨(R u68 Z1854 68),Z5834,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2836 117),(R Z7343 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z5084 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R Z6014 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2902,(R Z7407 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z206 65),(R Z4170 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1191 32),Z5257,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,(R Z6478 u46 46),Z2083,Z2083⟩,⟨(R u126 Z3197 126),(R (R Z7648 u30 30) u46 46),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4588 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1388 91),Z5524,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6835 u46 46),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3443,(R (R Z7839 u46 46) u64 64),Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4818 u78 78),Z663,Z663⟩,⟨(R u65 Z1703 65),Z5717,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),(R Z7124 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3979 u78 78) u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5139 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,Z6110,Z1959,Z1959⟩,⟨(R u57 Z2922 57),(R Z7447 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4225 u112 112),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1253 57),Z5288,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6550 u30 30) u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7687 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4670 u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1459,(R Z5550 u106 106),Z1459,Z1459⟩,⟨Z2560,(R (R Z6877 u44 44) u64 64),Z2560,Z2560⟩,Z3496⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4851 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1771,(R (R Z5761 u106 106) u112 112),Z1771,Z1771⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7165 u44 44),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4013 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1098 u30 30),(R (R Z5165 u86 86) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1984,Z6226,Z1984,Z1984⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7488 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨(R Z1313 u30 30),(R Z5356 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2230,(R Z6682 u44 44),Z2230,Z2230⟩,⟨Z3331,(R (R Z7736 u30 30) u44 44),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4760 u78 78) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u126 Z1533 126),Z5580,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2635,(R Z6977 u44 44),Z2635,Z2635⟩,Z3563⟩,⟨⟨Z833,(R Z4871 u78 78),Z833,Z833⟩,⟨Z1816,(R Z5797 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2808 53),(R Z7277 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4046 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1163,Z5203,Z1163,Z1163⟩,⟨Z2042,Z6342,Z2042,Z2042⟩,⟨(R u121 Z3036 121),(R Z7577 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4487 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,Z5391,Z1338,Z1338⟩,⟨(R Z2320 u46 46),(R Z6747 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3384,(R Z7782 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z607,(R Z4783 u78 78),Z607,Z607⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5676,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2693,(R Z7077 u44 44),Z2693,Z2693⟩,Z3616⟩,⟨⟨(R Z913 u86 86),(R Z4897 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1862 68),(R Z5843 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2846 117),(R Z7356 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z5105 u86 86) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z6042,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2906,(R Z7424 u30 30),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z213 65),Z4190,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1200 32),Z5267,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2121 121),(R Z6494 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3202 126),(R Z7656 u46 46),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z440,Z4602,Z440,Z440⟩,⟨(R u91 Z1392 91),Z5531,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R Z6843 u30 30) u44 44),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3452,(R (R Z7848 u44 44) u64 64),Z3452,Z3452⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4825 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1726,(R Z5725 u112 112),Z1726,Z1726⟩,⟨(R u53 Z2735 53),(R (R Z7132 u30 30) u44 44),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3983 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z5144 u86 86),Z1023,Z1023⟩,⟨Z1965,(R Z6154 u46 46),Z1965,Z1965⟩,⟨(R u57 Z2929 57),(R (R Z7452 u30 30) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z291,Z4230,Z291,Z291⟩,⟨(R u121 Z1271 121),(R Z5294 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2213 u44 44),(R Z6562 u30 30),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u111 Z3245 111),(R (R Z7693 u30 30) u46 46),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R Z515 u15 15),Z4676,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1471 u30 30),Z5554,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2585,(R Z6891 u30 30),Z2585,Z2585⟩,Z3503⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4855 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1788,(R (R Z5768 u106 106) u112 112),Z1788,Z1788⟩,⟨(R u53 Z2757 53),(R Z7192 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4018 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R Z5171 u86 86),Z1129,Z1129⟩,⟨(R u111 Z2008 111),(R Z6254 u30 30),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2955 57),(R Z7518 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4312,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1319,Z5365,Z1319,Z1319⟩,⟨Z2235,(R (R Z6698 u46 46) u64 64),Z2235,Z2235⟩,⟨Z3341,(R (R Z7744 u30 30) u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4767 u78 78) u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1557 32),(R Z5656 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2648,(R (R Z7000 u30 30) u64 64),Z2648,Z2648⟩,Z3569⟩,⟨⟨(R u65 Z849 65),(R Z4877 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5813,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2818 53),(R Z7292 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4124 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1174,(R Z5225 u106 106),Z1174,Z1174⟩,⟨Z2053,(R Z6362 u30 30),Z2053,Z2053⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7623 u44 44) u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4511,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1370 91),(R Z5397 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2332 111),Z6781,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3390,(R (R Z7793 u46 46) u64 64),Z3390,Z3390⟩⟩,⟨⟨Z619,(R (R Z4789 u78 78) u106 106),Z619,Z619⟩,⟨(R u32 Z1614 32),Z5683,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2705,(R Z7091 u46 46),Z2705,Z2705⟩,Z3620⟩,⟨⟨Z917,(R Z5064 u86 86),Z917,Z917⟩,⟨(R u53 Z1874 53),Z5954,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2869,(R Z7366 u46 46),Z2869,Z2869⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z5109 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1931,(R Z6061 u30 30),Z1931,Z1931⟩,⟨Z2910,(R Z7433 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z225,Z4208,Z225,Z225⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5272 u106 106),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2128 121),(R Z6533 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7668 u44 44),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z459,(R Z4623 u112 112),Z459,Z459⟩,⟨(R u32 Z1406 32),Z5536,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6851 u44 44),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3470⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4841 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1744,(R Z5737 u112 112),Z1744,Z1744⟩,⟨(R u117 Z2740 117),(R Z7141 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3987 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5151 u86 86) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1970,Z6174,Z1970,Z1970⟩,⟨(R u121 Z2934 121),(R Z7469 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z304,Z4250,Z304,Z304⟩,⟨(R u121 Z1279 121),Z5331,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2220 111),(R Z6582 u44 44),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u126 Z3292 126),(R Z7704 u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u91 Z529 91),Z4696,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1479,Z5561,Z1479,Z1479⟩,⟨Z2607,Z6933,Z2607,Z2607⟩,Z3530⟩,⟨⟨Z758,(R (R (R Z4861 u78 78) u106 106) u112 112),Z758,Z758⟩,⟨Z1797,(R Z5774 u106 106),Z1797,Z1797⟩,⟨(R u117 Z2780 117),(R Z7228 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4022 u78 78) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R (R Z5177 u86 86) u112 112),Z1146,Z1146⟩,⟨(R u111 Z2014 111),Z6298,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2981 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4388,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,(R Z5374 u106 106),Z1328,Z1328⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6721 u30 30),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3355,(R (R Z7755 u30 30) u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z586 68),(R Z4773 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1590 91),(R (R Z5665 u106 106) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2662,(R (R Z7027 u44 44) u46 46),Z2662,Z2662⟩,Z3593⟩,⟨⟨Z871,(R (R Z4883 u78 78) u112 112),Z871,Z871⟩,⟨(R u4 Z1837 4),(R Z5822 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),(R Z7333 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4146 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1179,Z5230,Z1179,Z1179⟩,⟨Z2066,(R Z6409 u30 30),Z2066,Z2066⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7639 u46 46),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4562 u106 106) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),Z5403,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2382 126),(R Z6792 u64 64),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,(R (R Z7811 u44 44) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z638 79),(R Z4793 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5689 u112 112),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2716 u124 124),Z7107,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3639⟩,⟨⟨(R Z942 u27 27),(R Z5069 u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1883 53),Z5974,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2883 u64 64),(R Z7384 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z961 91),(R Z5080 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1900 117),Z6002,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2895,(R (R Z7394 u46 46) u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4162 u86 86) u112 112),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1186,Z5249,Z1186,Z1186⟩,⟨(R Z2080 u112 112),(R Z6454 u30 30),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7645 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4570 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1384 91),Z5521,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6825 u46 46),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3428,(R (R Z7833 u44 44) u46 46),Z3428,Z3428⟩⟩,⟨⟨Z653,(R Z4815 u78 78),Z653,Z653⟩,⟨(R u65 Z1694 65),(R (R Z5710 u106 106) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),(R Z7118 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z5130 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1952,Z6094,Z1952,Z1952⟩,⟨(R u57 Z2919 57),(R Z7444 u30 30),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z251,Z4220,Z251,Z251⟩,⟨(R (R Z1234 u86 86) u96 96),Z5281,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6545 u30 30),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7680 u44 44),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4636,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1423 91),(R Z5543 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4848 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R Z1763 u106 106),(R Z5756 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2747 117),(R Z7159 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4008 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u86 86),(R Z5159 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1975,Z6210,Z1975,Z1975⟩,⟨(R u121 Z2943 121),(R (R Z7482 u44 44) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4285 u112 112),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1309 u30 30),(R Z5353 u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2225,(R Z6670 u64 64),Z2225,Z2225⟩,⟨Z3323,(R (R Z7726 u44 44) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4757 u78 78) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1497 u125 125),(R Z5568 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2622,(R Z6970 u64 64),Z2622,Z2622⟩,Z3539⟩,⟨⟨(R Z780 u15 15),(R Z4868 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1813,(R Z5789 u112 112),Z1813,Z1813⟩,⟨(R u126 (R u117 Z2787 117) 126),(R (R Z7252 u30 30) u44 44),(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4032 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,Z5199,Z1158,Z1158⟩,⟨Z2033,Z6326,Z2033,Z2033⟩,⟨(R u57 Z3010 57),(R Z7559 u44 44),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4406,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,Z5386,Z1335,Z1335⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6738 u30 30),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3375,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4778 u78 78),Z599,Z599⟩,⟨(R u79 Z1595 79),Z5672,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u60 Z2671 60),(R Z7067 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3613⟩,⟨⟨Z899,(R Z4890 u78 78),Z899,Z899⟩,⟨(R u68 Z1857 68),(R Z5838 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),(R Z7349 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z5087 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),Z6022,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2903,(R Z7410 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z207 65),(R Z4174 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1193 32),Z5259,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2086 57),(R Z6489 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),(R Z7650 u30 30),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4594 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1389 91),(R Z5525 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6838 u64 64),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3445,(R Z7842 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4819 u78 78) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1706,(R Z5718 u112 112),Z1706,Z1706⟩,⟨(R u53 Z2731 53),(R Z7127 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3980 u78 78) u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5140 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,(R Z6129 u30 30),Z1961,Z1961⟩,⟨(R u57 Z2926 57),(R (R Z7448 u30 30) u44 44),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4226 u112 112),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1254 57),Z5291,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R (R Z6553 u30 30) u46 46),Z2189,Z2189⟩,⟨(R Z3237 u47 47),(R Z7688 u30 30),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4671 u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1464,Z5551,Z1464,Z1464⟩,⟨Z2576,(R (R Z6880 u46 46) u64 64),Z2576,Z2576⟩,Z3498⟩,⟨⟨(R u79 Z745 79),(R (R Z4852 u78 78) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1776,(R Z5763 u106 106),Z1776,Z1776⟩,⟨Z2753,(R (R Z7166 u44 44) u64 64),Z2753,Z2753⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4015 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1100 u30 30),(R Z5166 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1998 u47 47),(R Z6230 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7502 u30 30),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u4 Z335 4),Z4298,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1314 u30 30),Z5359,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u111 Z2232 111),(R (R Z6685 u44 44) u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3333,(R (R Z7737 u30 30) u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4761 u78 78) u86 86) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5653 u106 106),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2639,(R Z6981 u64 64),Z2639,Z2639⟩,Z3564⟩,⟨⟨(R u65 Z840 65),(R Z4872 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z5798 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2809 53),(R Z7282 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4047 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1164,Z5204,Z1164,Z1164⟩,⟨Z2044,(R Z6346 u64 64),Z2044,Z2044⟩,⟨(R u121 Z3037 121),(R (R Z7592 u30 30) u44 44),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,Z5392,Z1339,Z1339⟩,⟨(R Z2321 u47 47),(R Z6769 u30 30),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3385,(R (R Z7787 u44 44) u46 46),Z3385,Z3385⟩⟩,⟨⟨Z608,(R Z4785 u78 78),Z608,Z608⟩,⟨(R u79 Z1599 79),Z5679,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2698,(R Z7078 u46 46),Z2698,Z2698⟩,Z3617⟩,⟨⟨Z914,(R Z4900 u78 78),Z914,Z914⟩,⟨(R u68 Z1863 68),(R Z5846 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),(R (R Z7357 u30 30) u44 44),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5106 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z6046,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2907,Z7428,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z214 65),Z4192,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1205,(R Z5268 u106 106),Z1205,Z1205⟩,⟨(R u121 Z2123 121),(R Z6518 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3203 126),(R Z7659 u64 64),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z450,Z4620,Z450,Z450⟩,⟨(R u91 Z1393 91),(R Z5532 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6844 u30 30) u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3456,(R (R Z7851 u46 46) u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z732 79),(R Z4838 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1729,Z5728,Z1729,Z1729⟩,⟨(R u53 Z2736 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5148 u86 86) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,Z6162,Z1966,Z1966⟩,⟨(R u121 Z2930 121),(R Z7456 u44 44),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z297,Z4234,Z297,Z297⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5297 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2215 u47 47),(R (R Z6565 u30 30) u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3246,(R (R Z7696 u30 30) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4678,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1472 u30 30),Z5555,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2600,Z6892,Z2600,Z2600⟩,Z3505⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4858 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1789,(R (R Z5769 u106 106) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2759 53),(R Z7197 u44 44),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4019 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R (R Z5172 u86 86) u112 112),Z1134,Z1134⟩,⟨Z2010,Z6286,Z2010,Z2010⟩,⟨(R u57 Z2956 57),(R Z7521 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4374,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1320,(R Z5366 u112 112),Z1320,Z1320⟩,⟨Z2239,(R Z6710 u64 64),Z2239,Z2239⟩,⟨Z3351,(R (R Z7749 u30 30) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z580 68),(R Z4768 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1562 32),Z5662,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2649,(R Z7005 u46 46),Z2649,Z2649⟩,Z3570⟩,⟨⟨(R u65 Z851 65),(R Z4878 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z5817 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),(R Z7297 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4126 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1176,Z5226,Z1176,Z1176⟩,⟨Z2054,(R Z6382 u44 44),Z2054,Z2054⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7626 u44 44) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z384,(R Z4554 u106 106),Z384,Z384⟩,⟨(R u91 Z1372 91),(R Z5398 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2334 111),(R Z6783 u30 30),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3412,(R Z7803 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R Z620 u15 15),(R Z4790 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1623 32),Z5686,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2713 u124 124),(R Z7094 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3632⟩,⟨⟨(R Z938 u27 27),(R Z5065 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1877 53),Z5958,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2878,(R Z7369 u64 64),Z2878,Z2878⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z5111 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z6070,Z1937,Z1937⟩,⟨Z2911,(R Z7434 u30 30),Z2911,Z2911⟩⟩,⟨⟨Z228,Z4210,Z228,Z228⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5273 u106 106),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R Z2131 u106 106),(R Z6534 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7672 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z461,(R Z4624 u112 112),Z461,Z461⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5537,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6852 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3471⟩,⟨⟨(R u79 Z736 79),(R (R Z4842 u78 78) u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1750,Z5738,Z1750,Z1750⟩,⟨(R u117 Z2741 117),(R Z7144 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5153 u86 86) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z6178,Z1971,Z1971⟩,⟨(R u121 Z2936 121),(R Z7475 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z306 u15 15),Z4258,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1280 121),Z5332,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2221 111),(R Z6614 u46 46),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7719 u46 46),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4751 u78 78) u86 86),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1481,Z5562,Z1481,Z1481⟩,⟨Z2608,Z6934,Z2608,Z2608⟩,Z3531⟩,⟨⟨(R u32 Z772 32),(R (R Z4862 u78 78) u106 106),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1802,(R Z5778 u106 106),Z1802,Z1802⟩,⟨(R u126 (R u117 Z2781 117) 126),(R Z7233 u44 44),(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4024 u78 78) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R Z5182 u86 86),Z1151,Z1151⟩,⟨(R u111 Z2021 111),Z6302,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2999,(R Z7538 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z352 4),(R Z4394 u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,(R (R Z5375 u106 106) u112 112),Z1329,Z1329⟩,⟨(R (R Z2292 u106 106) u124 124),Z6722,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3357,(R (R Z7758 u30 30) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4774 u78 78) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5666 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2665,(R (R Z7030 u44 44) u64 64),Z2665,Z2665⟩,Z3594⟩,⟨⟨Z882,(R (R Z4884 u78 78) u112 112),Z882,Z882⟩,⟨(R u68 Z1848 68),Z5823,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2833 117),(R Z7338 u44 44),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3789⟩⟩,⟨⟨⟨Z175,(R (R Z4150 u86 86) u106 106),Z175,Z175⟩,⟨Z1180,Z5231,Z1180,Z1180⟩,⟨Z2068,(R Z6430 u44 44),Z2068,Z2068⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7641,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4563 u106 106) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1376 91),Z5404,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6808 u30 30),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3422,(R Z7822 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z639 79),(R Z4794 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5692 u112 112),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2717 u124 124),(R Z7108 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3641⟩,⟨⟨(R u91 Z948 91),(R Z5072 u86 86),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1885 53),Z5978,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2885 u64 64),(R Z7387 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,(R (R Z5081 u86 86) u112 112),Z966,Z966⟩,⟨(R u117 Z1903 117),Z6006,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2899,(R Z7397 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4163 u86 86) u112 112),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 Z1187 32),(R Z5251 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2081 u112 112),Z6470,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7646 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4574 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1385 91),(R Z5522 u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 Z2444 111),(R Z6828 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3430,(R Z7835 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z654,(R (R Z4816 u78 78) u106 106),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z5713 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),Z7119,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3977 u78 78) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R (R Z5131 u86 86) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,(R Z6098 u64 64),Z1954,Z1954⟩,⟨(R u57 Z2920 57),(R Z7445 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z254,Z4222,Z254,Z254⟩,⟨Z1235,Z5284,Z1235,Z1235⟩,⟨(R Z2160 u44 44),(R Z6546 u30 30),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3233 u64 64),(R (R Z7681 u44 44) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4653 u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5544 u106 106) u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6874 u44 44) u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3491⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4849 u78 78) u106 106),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1764 u106 106),(R Z5757 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2748 117),(R Z7162 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4010 u78 78) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z5161 u86 86),Z1088,Z1088⟩,⟨Z1976,(R Z6214 u44 44),Z1976,Z1976⟩,⟨(R u121 Z2944 121),(R Z7484 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4287 u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1310 u30 30),Z5354,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u111 Z2226 111),(R (R Z6673 u44 44) u46 46),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3325,(R (R Z7729 u46 46) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1498 u125 125),(R Z5571 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2623,(R Z6972 u30 30),Z2623,Z2623⟩,Z3540⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4869 u78 78) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1814,Z5792,Z1814,Z1814⟩,⟨Z2806,(R (R Z7256 u30 30) u64 64),Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4034 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1160,Z5200,Z1160,Z1160⟩,⟨Z2035,(R Z6330 u44 44),Z2035,Z2035⟩,⟨(R u57 Z3011 57),(R (R Z7560 u44 44) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4480,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,Z5389,Z1336,Z1336⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6743 u44 44),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3378,(R (R Z7768 u30 30) u64 64),Z3378,Z3378⟩⟩,⟨⟨Z605,(R Z4779 u78 78),Z605,Z605⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5673 u112 112),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u60 Z2674 60),Z7070,(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3614⟩,⟨⟨Z905,(R Z4893 u78 78),Z905,Z905⟩,⟨(R u68 Z1859 68),(R Z5839 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),(R Z7352 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z5103 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),(R Z6026 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2904,(R Z7413 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z208 65),(R Z4176 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1196 32),(R Z5261 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2089 57),(R Z6490 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),(R (R Z7651 u30 30) u64 64),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4596 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1390 91),Z5527,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u111 Z2448 111) u112 112),(R Z6839 u30 30),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨Z3446,(R (R Z7844 u44 44) u46 46),Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4821 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,Z5721,Z1712,Z1712⟩,⟨(R u53 Z2732 53),(R Z7128 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3981 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5141 u86 86) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,(R Z6130 u30 30),Z1963,Z1963⟩,⟨(R u57 Z2927 57),(R (R Z7449 u30 30) u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4227 u112 112),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5292 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6554 u30 30) u46 46),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u111 Z3243 111),(R Z7691 u30 30),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z493,(R Z4672 u112 112),Z493,Z493⟩,⟨(R Z1469 u30 30),(R Z5552 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2581,(R Z6883 u64 64),Z2581,Z2581⟩,Z3500⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4853 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1782,(R Z5764 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2754 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4016 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1101 u30 30),(R Z5167 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2003 u47 47),Z6234,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7511 u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u4 Z339 4),Z4300,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1315,Z5362,Z1315,Z1315⟩,⟨(R u111 Z2233 111),(R (R Z6686 u44 44) u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3337,(R (R Z7740 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4762 u78 78) u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1553,Z5654,Z1553,Z1553⟩,⟨Z2646,(R Z6991 u64 64),Z2646,Z2646⟩,Z3566⟩,⟨⟨(R u65 Z843 65),(R Z4875 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5801 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2810 53),(R (R Z7283 u44 44) u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4048 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1167,Z5207,Z1167,Z1167⟩,⟨Z2046,Z6354,Z2046,Z2046⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7596 u30 30) u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4494,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1340,Z5393,Z1340,Z1340⟩,⟨(R u111 Z2322 111),(R Z6775 u46 46),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3386,(R Z7789 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4787 u78 78),Z609,Z609⟩,⟨(R u32 Z1611 32),(R Z5680 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2699,(R Z7081 u64 64),Z2699,Z2699⟩,Z3618⟩,⟨⟨(R Z915 u86 86),(R Z5057 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1864 68),(R Z5849 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2848 117),(R (R Z7358 u30 30) u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z5107 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨Z2908,(R Z7429 u44 44),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z218 65),Z4198,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1215,(R Z5269 u106 106),Z1215,Z1215⟩,⟨(R u121 Z2125 121),Z6526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),(R Z7663 u46 46),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z453,(R Z4621 u112 112),Z453,Z453⟩,⟨Z1394,Z5533,Z1394,Z1394⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R Z6846 u30 30),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,Z3458⟩,⟨⟨(R u79 Z733 79),(R (R Z4839 u78 78) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1735,(R Z5733 u112 112),Z1735,Z1735⟩,⟨(R u117 Z2737 117),(R Z7135 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3985 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5149 u86 86) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,(R Z6166 u64 64),Z1968,Z1968⟩,⟨(R u121 Z2932 121),(R Z7457 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4238,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5309,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u111 Z2216 111),(R (R Z6566 u30 30) u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u111 Z3247 111),(R Z7700 u44 44),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4690,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1473,Z5558,Z1473,Z1473⟩,⟨Z2601,Z6904,Z2601,Z2601⟩,Z3527⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4859 u78 78) u106 106),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1792,(R (R Z5770 u106 106) u112 112),Z1792,Z1792⟩,⟨(R u53 Z2760 53),(R Z7201 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4020 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,(R (R Z5173 u86 86) u112 112),Z1135,Z1135⟩,⟨(R u111 Z2011 111),(R Z6290 u64 64),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u126 (R u121 Z2977 121) 126),(R (R Z7526 u30 30) u44 44),(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u4 Z346 4),Z4378,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,Z5369,Z1325,Z1325⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6716,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3352,(R (R Z7753 u30 30) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z581 68),(R Z4770 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,(R Z5663 u106 106),Z1568,Z1568⟩,⟨Z2660,(R Z7008 u64 64),Z2660,Z2660⟩,Z3589⟩,⟨⟨Z859,(R Z4879 u78 78),Z859,Z859⟩,⟨(R u4 Z1831 4),(R Z5818 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),(R Z7303 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4134 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1177,Z5227,Z1177,Z1177⟩,⟨Z2059,(R Z6386 u46 46),Z2059,Z2059⟩,⟨(R u60 Z3061 60),(R Z7633 u30 30),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z387,(R Z4558 u106 106),Z387,Z387⟩,⟨(R u91 Z1373 91),(R Z5399 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2336 111),Z6787,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3413,(R (R Z7808 u44 44) u46 46),Z3413,Z3413⟩⟩,⟨⟨(R Z621 u15 15),(R Z4791 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5687 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2714 u124 124),(R Z7097 u30 30),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3633⟩,⟨⟨Z940,(R (R Z5066 u86 86) u112 112),Z940,Z940⟩,⟨(R u53 Z1879 53),Z5966,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2880 u64 64),(R Z7373 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z5114 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u46 46),Z6074,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2914 57),(R Z7439 u44 44),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z248,Z4212,Z248,Z248⟩,⟨(R Z1231 u86 86),(R Z5276 u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2145,(R Z6537 u30 30),Z2145,Z2145⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7673 u44 44),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z462,Z4626,Z462,Z462⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5538,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6855 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3477⟩,⟨⟨(R u79 Z737 79),(R Z4843 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1760 u106 106),Z5743,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2742 117),(R Z7147 u44 44),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3994 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5156 u86 86) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,Z6182,Z1972,Z1972⟩,⟨(R u121 Z2937 121),(R Z7478 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z307 u15 15),Z4266,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1288,(R Z5333 u112 112),Z1288,Z1288⟩,⟨(R u111 Z2222 111),(R Z6626 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3317,(R Z7722 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4752 u78 78) u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1490,Z5565,Z1490,Z1490⟩,⟨Z2609,(R Z6936 u30 30),Z2609,Z2609⟩,Z3533⟩,⟨⟨(R u32 Z774 32),(R (R Z4863 u78 78) u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1803,(R Z5779 u106 106),Z1803,Z1803⟩,⟨(R u117 Z2782 117),(R Z7234 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4026 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R Z5189 u86 86),Z1153,Z1153⟩,⟨Z2026,(R Z6309 u30 30),Z2026,Z2026⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7541 u44 44),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4395 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R Z5381 u106 106),Z1330,Z1330⟩,⟨(R (R Z2293 u112 112) u124 124),Z6725,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3359,(R (R (R Z7759 u30 30) u44 44) u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z589 68),(R Z4775 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1592 91),(R Z5667 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2666,(R Z7048 u44 44),Z2666,Z2666⟩,Z3595⟩,⟨⟨Z887,(R (R Z4885 u78 78) u112 112),Z887,Z887⟩,⟨(R u68 Z1851 68),Z5828,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2834 117),(R Z7339 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4158 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,Z5234,Z1181,Z1181⟩,⟨Z2072,(R Z6434 u46 46),Z2072,Z2072⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7642 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4564 u106 106) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1377 91),Z5407,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2439 111),Z6809,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3424,(R (R Z7823 u44 44) u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z640 79),(R Z4795 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u1 Z1663 1),Z5704,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2718 u124 124),Z7109,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3642⟩,⟨⟨(R u91 Z952 91),(R Z5077 u86 86),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1887 53),Z5982,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2890,(R (R Z7388 u44 44) u46 46),Z2890,Z2890⟩,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30999 ok30999)
