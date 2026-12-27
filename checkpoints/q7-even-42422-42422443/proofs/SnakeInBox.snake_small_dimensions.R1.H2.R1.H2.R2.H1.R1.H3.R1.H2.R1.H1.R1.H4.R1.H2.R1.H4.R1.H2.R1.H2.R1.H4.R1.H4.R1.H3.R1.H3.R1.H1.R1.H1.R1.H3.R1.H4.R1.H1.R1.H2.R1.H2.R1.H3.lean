import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s22893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 88255274414894044227608580) (lf 9298086841542593069086) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646665) (lf 5903651734897633214476) (lf 1646665) (lf 1646665)) (lf 16980517101)) (node (node (lf 11476770955) (lf 1134993976576671774) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 954862082686812212) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226540187664) (lf 7010456383720266088468) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2056371)) (node (node (lf 7748434236364146507923) (lf 139646903238732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 9372026971011221946454) (lf 12550824083) (lf 12550824083)) (node (lf 1777879) (lf 6494001599448057430048) (lf 1777879) (lf 1777879)) (lf 1148555360443678910)) (node (node (lf 15944730714125) (lf 954858784151683100) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 137999447474208) (lf 4228341791) (lf 4228341791)) (node (lf 128108608413863) (lf 114362363281476) (lf 128108608413863) (lf 128108608413863)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 9371729710346070769708) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 7231916387398939181068) (lf 15638012101) (lf 15638012101)) (lf 7449731119)) (node (node (lf 1171471) (lf 1080958477495304236) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1035930175722324026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 101165002326036) (lf 14295916691) (lf 14295916691)) (lf 16980549861)) (node (node (lf 5838725143) (lf 1144030862645379156) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 1130488178395004942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389304397) (lf 855787294299766820) (lf 8389304397) (lf 8389304397)) (lf 3260685)) (node (node (lf 52229017165839) (lf 1144013269854748700) (lf 52229017165839) (lf 52229017165839)) (node (lf 140200551866543) (lf 1022425978204897318) (lf 140200551866543) (lf 140200551866543)) (lf 128108608659625) (lf 3162439))) (node (node (node (lf 188423) (lf 8926101532) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 9371900847131911159852) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 5903633721598635327502) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488510795824)) (node (node (lf 1140973581) (lf 1144009971790233646) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 1026937269984591948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307415701) (lf 720658410059857942) (lf 119311307415701) (lf 119311307415701)) (lf 17114783975)) (node (node (lf 3825410069) (lf 1135039056419192944) (lf 3825410069) (lf 3825410069)) (node (lf 466969) (lf 16845537300) (lf 466969) (lf 466969)) (node (lf 14497218720) (lf 101166881374256) (lf 14497218720) (lf 14497218720)) (lf 3326231)) (node (node (lf 105014166282395) (lf 138546787221532) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441185969377509408) (lf 15235219512) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 909355) (lf 3277145))) (node (node (node (lf 1187973) (lf 138546786828295) (lf 1187973) (lf 1187973)) (node (lf 11745468587) (lf 1080959575597350958) (lf 11745468587) (lf 11745468587)) (node (lf 131405666967751) (lf 7010555459613533536270) (lf 131405666967751) (lf 131405666967751)) (lf 974931)) (node (node (lf 14026940557) (lf 1080966174076698682) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 9371900865823608832078) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748119) (lf 91269800181786) (lf 119311441748119) (lf 119311441748119)) (lf 2072827)) (node (node (lf 1269787) (lf 783720896249823260) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1022407285701640218) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598382910851810972958756) (lf 12348801080) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3440941)) (node (node (lf 2214846481) (lf 1080990361923141660) (lf 2214846481) (lf 2214846481)) (node (lf 8412670170696942895236) (lf 15235416144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056395) (lf 3359079)))) (node (node (node (node (lf 155659) (lf 3424627) (lf 155659) (lf 155659)) (node (lf 125906229469349) (lf 9371909846634584522782) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416069) (lf 84671790792716) (lf 5436416069) (lf 5436416069)) (lf 16980484269)) (node (node (lf 13624270987) (lf 837764097616855084) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1144013269854945332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948559) (lf 6125039689778361270292) (lf 16174948559) (lf 16174948559)) (lf 9224480056518695862450)) (node (node (lf 83418980732527781374738436) (lf 1026933973664432206) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716797751741530132) (lf 9372026978707803340900) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564368537) (lf 103364831199264) (lf 14564368537) (lf 14564368537)) (lf 3416479)) (node (node (lf 2214830101) (lf 1080959575597105180) (lf 2214830101) (lf 2214830101)) (node (lf 1040447) (lf 1022418281489170468) (lf 1040447) (lf 1040447)) (node (lf 9076870068535266394278) (lf 936857580453101638) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506491))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487942) (lf 7822257251347178405932) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 12617613324) (lf 1663051) (lf 1663051)) (lf 16175194287)) (node (node (lf 81605370723245044590043142) (lf 810743599364210734) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155307) (lf 9298086856935755857978) (lf 105015240155307) (lf 105015240155307)) (node (lf 1744981) (lf 104463537258516) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 118208171532435) (lf 1144031962157006934) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825623079) (lf 1022421578547707918) (lf 3825623079) (lf 3825623079)) (node (lf 6376054863) (lf 7674638259462424887334) (lf 6376054863) (lf 6376054863)) (lf 3244303)) (node (node (lf 52228882915351) (lf 963872580610506780) (lf 52228882915351) (lf 52228882915351)) (node (lf 139650796044462) (lf 1022418282294476848) (lf 139650796044462) (lf 139650796044462)) (lf 16175145189) (lf 3440975))) (node (node (node (lf 1237127) (lf 116557158711324) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 9371981911925203976236) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 7010438366023221690382) (lf 1695823) (lf 1695823)) (lf 132506789224625)) (node (node (lf 2214731789) (lf 927840488210939956) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 1144030862041055308) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098997070630109332) (lf 103364160110614) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16577798329)) (node (node (lf 5973155865) (lf 1144052852877934716) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 1022408384944848918) (lf 1531963) (lf 1531963)) (node (lf 14497218720) (lf 855780692532379696) (lf 14497218720) (lf 14497218720)) (lf 3178785)) (node (node (lf 87421577519247) (lf 1080977167783411740) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 1540195) (lf 13624713411) (lf 13624713411)) (lf 13355938164704931299370) (lf 3440987))) (node (node (node (lf 1253521) (lf 774706006386376734) (lf 1253521) (lf 1253521)) (node (lf 12550791339) (lf 9371900848231422787630) (lf 12550791339) (lf 12550791339)) (node (lf 936862535504150670) (lf 104463134605326) (lf 936862535504150670) (lf 936862535504150670)) (lf 13651122103079349665842)) (node (node (lf 1543675923) (lf 116553870311431) (lf 1543675923) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 9298194954321929224270) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 972895731106496662) (lf 855787293628678170) (lf 972895731106496662) (lf 972895731106496662)) (lf 208915598835820)) (node (node (lf 3959676955) (lf 927836086473162780) (lf 3959676955) (lf 3959676955)) (node (lf 139100906021045) (lf 124807187480602) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497435301) (lf 13289095238) (lf 130307497435301) (lf 130307497435301)) (lf 3440943)) (node (node (lf 10805829785) (lf 1144046255204073500) (lf 10805829785) (lf 10805829785)) (node (lf 47834058006599) (lf 16846094424) (lf 47834058006599) (lf 47834058006599)) (lf 1941613) (lf 3506535)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 9371981904228622581790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 846764700271378444) (lf 7047094345) (lf 7047094345)) (lf 8523751535)) (node (node (lf 42334217805837) (lf 927836086473162757) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 9298122882434240004148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948497) (lf 87970862596116) (lf 16174948497) (lf 16174948497)) (lf 8389566517)) (node (node (lf 810731505810817156) (lf 1144027564110495822) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995733) (lf 9372081028500401651824) (lf 103915996995733) (lf 103915996995733)) (node (lf 6375956507) (lf 6789149506826970382372) (lf 6375956507) (lf 6375956507)) (lf 3178761)) (node (node (lf 18144022454295) (lf 98961147199516) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228341807) (lf 15235055652) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243941) (lf 13959413840) (lf 62129454243941) (lf 62129454243941)) (lf 3408193))) (node (node (node (lf 172037) (lf 86870344319004) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 1026915279751970860) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 936825694615896076) (lf 13893198019) (lf 13893198019)) (lf 17114718415)) (node (node (lf 96217938911371) (lf 954858787440328750) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155279) (lf 9298194943326812946490) (lf 105015240155279) (lf 105015240155279)) (node (lf 46734814781461) (lf 9932881940) (lf 46734814781461) (lf 46734814781461)) (lf 8523800663)) (node (node (lf 963857191877664902) (lf 1144039658604183652) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11437512784544570687526) (lf 1022405086275698708) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 6375989279) (lf 8560118003799113007142) (lf 6375989279) (lf 6375989279)) (lf 3227925)) (node (node (lf 34636696838159) (lf 1135009369000722460) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228325425) (lf 1044959919931719728) (lf 4228325425) (lf 4228325425)) (lf 16175145129) (lf 3211601))) (node (node (node (lf 598041) (lf 125351036682245) (lf 598041) (lf 598041)) (node (lf 15637815465) (lf 810743595539005486) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784527) (lf 5903651735997144842254) (lf 52232238784527) (lf 52232238784527)) (lf 1085498367919390896)) (node (node (lf 5436088337) (lf 1080962875541815348) (lf 5436088337) (lf 5436088337)) (node (lf 7583703085) (lf 1135024762163740748) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 10067099670) (lf 1761367) (lf 1761367)) (lf 16443449529)) (node (node (lf 14563877015) (lf 86866519113756) (lf 14563877015) (lf 14563877015)) (node (lf 11584834533905444192282) (lf 1022421579084578838) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892579) (lf 108863462883376) (lf 1892579) (lf 1892579)) (lf 3178789)) (node (node (lf 720663361889681550) (lf 1080980466318344220) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14161633475) (lf 1044959920871243838) (lf 14161633475) (lf 14161633475)) (lf 1941707) (lf 3318163))) (node (node (node (lf 1646745) (lf 927828393717252126) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 9371972905825460846638) (lf 1417261) (lf 1417261)) (node (lf 1071970524325265550) (lf 7969885230639977381902) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2007251)) (node (node (lf 10403094675) (lf 125351037075461) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9371909876321398472788) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 7969849208440028119066) (lf 1777753) (lf 1777753)) (lf 1139548161054703804)) (node (node (lf 86871821664394) (lf 1035922479140667420) (lf 86871821664394) (lf 86871821664394)) (node (lf 1135011022429913260) (lf 15234973722) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003056068993060733092) (lf 15570796648) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375413)) (node (node (lf 11208532131) (lf 9297942726354516951070) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 5903597691702104670220) (lf 127007486189767) (lf 127007486189767)) (lf 7584194605) (lf 3359083)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 6912598055) (lf 783720898263105580) (lf 6912598055) (lf 6912598055)) (node (lf 14564270279) (lf 90169349013516) (lf 14564270279) (lf 14564270279)) (lf 7449927759)) (node (node (lf 774698310208405636) (lf 1026915279751708677) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 9298239976024551850036) (lf 26941189316623) (lf 26941189316623)) (node (lf 696403) (lf 6494001592850987663380) (lf 696403) (lf 696403)) (lf 2072821)) (node (node (lf 954862087250813060) (lf 1080980467727859796) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025301) (lf 1022418279878557708) (lf 134702591025301) (lf 134702591025301)) (node (lf 696349) (lf 96768029491236) (lf 696349) (lf 696349)) (lf 3293449)) (node (node (lf 18144022421519) (lf 1026919677798285340) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216705567) (lf 124807187578918) (lf 69823216705567) (lf 69823216705567)) (lf 62129454227497) (lf 3547567))) (node (node (node (lf 1220741) (lf 95666571690012) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 7822347323339725979692) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921869) (lf 127552744914956) (lf 44535388921869) (lf 44535388921869)) (lf 62129722695761)) (node (node (lf 7600842263877932630150) (lf 1080959577006932014) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 963883575726948428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704818709) (lf 7010456384819777716246) (lf 5704818709) (lf 5704818709)) (lf 974935)) (node (node (lf 2214797335) (lf 1135033558995271782) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1022424877485293588) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 7231979452087373643814) (lf 69825364418591) (lf 69825364418591)) (lf 3162391)) (node (node (lf 86441664369572614550798358) (lf 117653516156956) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1441185969377509408) (lf 124807187726392) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 893003) (lf 3424599))) (node (node (node (lf 1187975) (lf 131948911755269) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 9297996778346138517550) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465358) (lf 6493974567954688507918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 958563)) (node (node (lf 11879456911) (lf 954865384510095418) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 1144040757645852748) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232641372183) (lf 846764701210902554) (lf 52232641372183) (lf 52232641372183)) (lf 135256306548920)) (node (node (lf 12416458905) (lf 1035914782559158300) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 137998776385558) (lf 103916399648923) (lf 103916399648923)) (node (lf 64328477483045) (lf 127555160834096) (lf 64328477483045) (lf 64328477483045)) (lf 3309861)) (node (node (lf 855771350710796430) (lf 1135024762163740700) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926090784102505085681668) (lf 15235317828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958091) (lf 3424613))) (node (node (node (lf 1812045835) (lf 1035914784640122910) (lf 1812045835) (lf 1812045835)) (node (lf 11068532859376786292772) (lf 9298239972726016966702) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843434513) (lf 5903633724897170210836) (lf 62127843434513) (lf 62127843434513)) (lf 2023635)) (node (node (lf 12013723795) (lf 131950321729612) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 9372026969911710318676) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205720621080) (lf 10335535130) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 1720444884563509310)) (node (node (lf 837756402512576650) (lf 810743593928343580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150149804) (lf 1022418281220735008) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798886) (lf 127556100358206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408183)) (node (node (lf 55528894341157) (lf 963857187447865374) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 666609716973174796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389501005) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 9371873817837565493278) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 6493947545257412608012) (lf 5436416071) (lf 5436416071)) (lf 16175177901)) (node (node (lf 13624254603) (lf 783720902088310828) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 963869282075770932) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226405969936) (lf 693635712783958036) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1859795)) (node (node (lf 1220629) (lf 139647037456460) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9372081014206750490710) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 91270202834976) (lf 14564384921) (lf 14564384921)) (lf 140204511772862)) (node (node (lf 1946378261) (lf 963865983540641820) (lf 1946378261) (lf 1946378261)) (node (lf 8523341883) (lf 1044959918857977888) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 13154107460) (lf 131407143297191) (lf 131407143297191)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 783718705347707014) (lf 810742496027377708) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 96766418878476) (lf 14564335817) (lf 14564335817)) (lf 16175194343)) (node (node (lf 43433863667727) (lf 1135001673023848492) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 1080966172667117626) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134467) (lf 855787293226024980) (lf 14430134467) (lf 14430134467)) (lf 16980549845)) (node (node (lf 84023517438318590189256710) (lf 1080981567239487574) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 1022405085873045518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704884253) (lf 12617809956) (lf 5704884253) (lf 5704884253)) (lf 3293453)) (node (node (lf 52231030448159) (lf 102259682131996) (lf 52231030448159) (lf 52231030448159)) (node (lf 140200551866527) (lf 1022435873809694758) (lf 140200551866527) (lf 140200551866527)) (lf 16175145191) (lf 3260743))) (node (node (node (lf 319495) (lf 9060319260) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 8855401020266358947884) (lf 11879653543) (lf 11879653543)) (node (lf 5436448781) (lf 6124994650483552600078) (lf 5436448781) (lf 5436448781)) (lf 132507192074449)) (node (node (lf 2214731791) (lf 1144009971924451374) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 1035944469373550668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 87970996813846) (lf 134704470204565) (lf 134704470204565)) (lf 17114783959)) (node (node (lf 5972893717) (lf 1135039056553410672) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 1022401787874983958) (lf 12416622761) (lf 12416622761)) (node (lf 1769632) (lf 103365904941104) (lf 1769632) (lf 1769632)) (lf 3408159)) (node (node (lf 88521357582479) (lf 139646433067036) (lf 88521357582479) (lf 88521357582479)) (node (lf 1597507) (lf 16845832248) (lf 1597507) (lf 1597507)) (lf 811083) (lf 3342681))) (node (node (node (lf 1253509) (lf 138547525812252) (lf 1253509) (lf 1253509)) (node (lf 11611234467) (lf 1135002771931103278) (lf 11611234467) (lf 11611234467)) (node (lf 114912858267791) (lf 96766553096206) (lf 114912858267791) (lf 114912858267791)) (lf 974899)) (node (node (lf 11879587985) (lf 1135009369605242938) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 8855401038958056620110) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 7010555466210603302938) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 32437673631771) (lf 810742494416699420) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224218816401005428890) (lf 1022408385213284378) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 127555697705016) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457325)) (node (node (lf 2214830105) (lf 1135033558256893980) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276495052932) (lf 16846028880) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056363) (lf 3408231)))) (node (node (node (node (lf 286731) (lf 3539315) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 9298185920734395400222) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 6051252709085342334988) (lf 5973286981) (lf 5973286981)) (lf 1135039063399366828)) (node (node (lf 11476885643) (lf 94563100622853) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 8412670159695316156468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448465) (lf 6493974571253223391252) (lf 14027448465) (lf 14027448465)) (lf 2007157)) (node (node (lf 83418980840614172431630340) (lf 1080977169192976462) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716796102272647188) (lf 9372081021903331885156) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777865) (lf 12617777184) (lf 1777865) (lf 1777865)) (lf 3514795)) (node (node (lf 2214830093) (lf 1135002771930857500) (lf 2214830093) (lf 2214830093)) (node (lf 4228243487) (lf 124807187562532) (lf 4228243487) (lf 4228243487)) (node (lf 9076843046387410583718) (lf 8560226107782356140102) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 927836086473424940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 104463000387596) (lf 5302231115) (lf 5302231115)) (lf 17114718439)) (node (node (lf 96216999387275) (lf 837765197128482862) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155303) (lf 8855392020763685584954) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972369477) (lf 107762072190996) (lf 48933972369477) (lf 48933972369477)) (lf 16443416757)) (node (node (lf 711652314142883974) (lf 1035953267547095140) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228325415) (lf 1130507969604599822) (lf 4228325415) (lf 4228325415)) (node (lf 8523604055) (lf 8560081975002093977638) (lf 8523604055) (lf 8523604055)) (lf 3260687)) (node (node (lf 34636696870927) (lf 1026922976333217820) (lf 34636696870927) (lf 34636696870927)) (node (lf 139650796044446) (lf 124807187660848) (lf 139650796044446) (lf 139650796044446)) (lf 15638241481) (lf 3457359))) (node (node (node (lf 1368199) (lf 116557292929052) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 9298239971626505338924) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139599) (lf 7305586271203111387150) (lf 44535523139599) (lf 44535523139599)) (lf 1085498367919587536)) (node (node (lf 3288473613) (lf 954862085975212084) (lf 3288473613) (lf 3288473613)) (node (lf 3288719401) (lf 1026938369496236108) (lf 3288719401) (lf 3288719401)) (node (lf 9002984002601856041108) (lf 12617695254) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577667257)) (node (node (lf 10268893333) (lf 774706000279355420) (lf 10268893333) (lf 10268893333)) (node (lf 1414164371814629418) (lf 1022413882503069718) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 827491) (lf 104465416306736) (lf 827491) (lf 827491)) (lf 3211553)) (node (node (lf 105014032031895) (lf 1135020364117164060) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 1859772) (lf 14161584323) (lf 14161584323)) (lf 1958125) (lf 3473755))) (node (node (node (lf 1384593) (lf 783713205506916382) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 8855401021365870575662) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 7305793436785970806798) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023669)) (node (node (lf 1812111379) (lf 117653516156933) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 9298239990318203011150) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108004270019068054) (lf 103364428546074) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139105000128748)) (node (node (lf 102815008776339) (lf 954857684640038940) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021037) (lf 1022421579353014298) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 13960183888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457327)) (node (node (lf 10805829777) (lf 1144052852273938460) (lf 10805829777) (lf 10805829777)) (node (lf 56630687948871) (lf 2056286) (lf 56630687948871) (lf 56630687948871)) (lf 7584194661) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 9298239963929923944478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 7010483400919983849484) (lf 7047159881) (lf 7047159881)) (lf 7584211023)) (node (node (lf 80999653353768227677749252) (lf 927836090164428844) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 9371972909123995729972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080978823360086160) (lf 6789140490831622602772) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 7852564565)) (node (node (lf 954846693886673028) (lf 963886877416013908) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916265447589) (lf 1022399588180606988) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558297153620230170) (lf 7010510435711887654948) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3211529)) (node (node (lf 18144022454287) (lf 927840484519739420) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341791) (lf 16845668388) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243913) (lf 127557308317776) (lf 62129454243913) (lf 62129454243913)) (lf 3440961))) (node (node (node (lf 303109) (lf 86863432089607) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 1080958476085723180) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 114358605185036) (lf 13893197963) (lf 13893197963)) (lf 17114718383)) (node (node (lf 113811198828687) (lf 963865986829303854) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105904783) (lf 9298239979323086733370) (lf 105015105904783) (lf 105015105904783)) (node (lf 5973385285) (lf 127553281785876) (lf 5973385285) (lf 5973385285)) (lf 1040503)) (node (node (lf 963857191810515078) (lf 1144039658738401380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437512784544570687510) (lf 1022408384810631188) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 8523603999) (lf 101166210285606) (lf 8523603999) (lf 8523603999)) (lf 3277077)) (node (node (lf 52228882882575) (lf 1144016568389681180) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228325409) (lf 11811971120) (lf 4228325409) (lf 4228325409)) (lf 8855486620552901755048) (lf 3244369))) (node (node (node (lf 598057) (lf 125353251864604) (lf 598057) (lf 598057)) (node (lf 15637881001) (lf 7896017207143898185774) (lf 15637881001) (lf 15637881001)) (node (lf 52232104534087) (lf 6493947546356924235790) (lf 52232104534087) (lf 52232104534087)) (lf 1085498367650955440)) (node (node (lf 5436219409) (lf 1135006071070359604) (lf 5436219409) (lf 5436219409)) (node (lf 7583703081) (lf 1144031961552699468) (lf 7583703081) (lf 7583703081)) (node (lf 52232775721031) (lf 6051252716781923729434) (lf 52232775721031) (lf 52232775721031)) (lf 15638143161)) (node (node (lf 10805780629) (lf 927828389891653660) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559987) (lf 1130507970141470742) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 114361021104176) (lf 1859779) (lf 1859779)) (lf 3195173)) (node (node (lf 855771900802187414) (lf 1135023662652096540) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1613893) (lf 15235268670) (lf 1613893) (lf 1613893)) (lf 1941675) (lf 3514795))) (node (node (node (lf 1646761) (lf 954849991347306526) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 8855473078959908634670) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 108861181181966) (lf 1712209) (lf 1712209)) (lf 2007219)) (node (node (lf 12013707411) (lf 125353251864652) (lf 12013707411) (lf 12013707411)) (node (lf 434227) (lf 9371972926716181774420) (lf 434227) (lf 434227)) (node (lf 12691760790363645214744) (lf 104463939911706) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2089087)) (node (node (lf 102265185853586) (lf 1080958476085461020) (lf 102265185853586) (lf 102265185853586)) (node (lf 138551150198964) (lf 16845586458) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 107764890763326) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424565)) (node (node (lf 11476983971) (lf 9371756724247253647390) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 7674485122781442850828) (lf 127007486173379) (lf 127007486173379)) (lf 8389501029) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 7822203208151649861676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 6494001588452941152268) (lf 15638012103) (lf 15638012103)) (lf 7449927727)) (node (node (lf 79174300680324) (lf 1026915281966759980) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026184060967) (lf 9372080995515052818484) (lf 61026184060967) (lf 61026184060967)) (node (lf 712787) (lf 91269397528596) (lf 712787) (lf 712787)) (lf 2007269)) (node (node (lf 1237015) (lf 1135023663256404052) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 1022421578413490188) (lf 103915996881045) (lf 103915996881045)) (node (lf 1024077) (lf 7231952429390097743908) (lf 1024077) (lf 1024077)) (lf 3326217)) (node (node (lf 34636831121431) (lf 1035926877187244060) (lf 34636831121431) (lf 34636831121431)) (node (lf 8523341871) (lf 1022421580158320678) (lf 8523341871) (lf 8523341871)) (lf 13282128667113555558440) (lf 3227973))) (node (node (node (lf 1351813) (lf 98964972404764) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 8855364991469339918380) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 5903624714399380570126) (lf 42336231399437) (lf 42336231399437)) (lf 62129454063665)) (node (node (lf 7600842271574581174406) (lf 1135002772535476270) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 1135020364117164108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974708232082422267924) (lf 84672461881366) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2089207)) (node (node (lf 3825410071) (lf 1144040758115811430) (lf 3825410071) (lf 3825410071)) (node (lf 466997) (lf 1022435872601735188) (lf 466997) (lf 466997)) (node (lf 69825364353055) (lf 104464745218086) (lf 69825364353055) (lf 69825364353055)) (lf 3211543)) (node (node (lf 86441664369572064459407374) (lf 125351037075484) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926021652528) (lf 1022421581366280248) (lf 175926021652528) (lf 175926021652528)) (lf 892971) (lf 3178841))) (node (node (node (lf 1253511) (lf 131950321729564) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 9371783754641110941742) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644899552838074382) (lf 7010483402019495477262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958547)) (node (node (lf 14026940559) (lf 1026922978548154426) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849709) (lf 1135039055815114828) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 7010483408616565243930) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1108019664322756792)) (node (node (lf 14563942553) (lf 1080950779503951900) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 16845553686) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 12617973816) (lf 57731139018789) (lf 57731139018789)) (lf 3162407)) (node (node (lf 1318945) (lf 1144031961552699420) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 16845930564) (lf 125908377182403) (lf 125908377182403)) (lf 1958059) (lf 3457381))) (node (node (node (lf 1812062219) (lf 1035914784774340638) (lf 1812062219) (lf 1812062219)) (node (lf 11068532859376786292748) (lf 9372026949020989390894) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843418129) (lf 6789077440436839301140) (lf 62127843418129) (lf 62127843418129)) (lf 2023603)) (node (node (lf 14161207443) (lf 138546787221509) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 9298185951520720978006) (lf 12148170915) (lf 12148170915)) (node (lf 14564384981) (lf 127553684439066) (lf 14564384981) (lf 14564384981)) (lf 1720444884026638398)) (node (node (lf 18143888236565) (lf 837765192095219740) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 124807187529760) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 7674737355146901635140) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424567)) (node (node (lf 88253503491431971867082756) (lf 1080950779504328734) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 81373255860236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389500973) (lf 3375473))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 90119) (lf 90119)) (node (lf 125906229436579) (lf 8855401012569777553438) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 7010456379322219577356) (lf 5973286983) (lf 5973286983)) (lf 16980484325)) (node (node (lf 10403045515) (lf 783720902222528556) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 1080962874132234292) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448521) (lf 84672327663636) (lf 14027448521) (lf 14027448521)) (lf 1859763)) (node (node (lf 46732801187861) (lf 954876379626373198) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 9371981942711529554020) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384921) (lf 96767761055776) (lf 14564384921) (lf 14564384921)) (lf 140204511707326)) (node (node (lf 1946378253) (lf 1026916379263352860) (lf 1946378253) (lf 1946378253)) (node (lf 516143) (lf 15235022880) (lf 516143) (lf 516143)) (node (lf 135805189808295) (lf 127556503011396) (lf 135805189808295) (lf 135805189808295)) (lf 3440955))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 9371756731943835041836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 101164465455116) (lf 15638077641) (lf 15638077641)) (lf 17114734831)) (node (node (lf 81604190059559036492267526) (lf 1144008871808172037) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 1135009369000869946) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 972880883537870868) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 118207768879251) (lf 1135024762768031830) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 1022418280012775438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389304349) (lf 104464611000356) (lf 8389304349) (lf 8389304349)) (lf 3162383)) (node (node (lf 17044242358287) (lf 927843783054671900) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551768223) (lf 15235072038) (lf 140200551768223) (lf 140200551768223)) (lf 15638257865) (lf 3342663))) (node (node (node (lf 581639) (lf 113258623778844) (lf 581639) (lf 581639)) (node (lf 12416524455) (lf 9298122878036193493036) (lf 12416524455) (lf 12416524455)) (node (lf 5167947789) (lf 6493929531958414721038) (lf 5167947789) (lf 5167947789)) (lf 132507057856721)) (node (node (lf 3288473615) (lf 837768495663366196) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 1080980466318344268) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109380) (lf 7305658333195195957270) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16577781975)) (node (node (lf 3825475609) (lf 1144046255673950320) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 1130488178931875862) (lf 12416622745) (lf 12416622745)) (node (lf 1704096) (lf 12617908272) (lf 1704096) (lf 1704096)) (lf 3490079)) (node (node (lf 105014166282391) (lf 954876376337989660) (lf 105014166282391) (lf 105014166282391)) (node (lf 4765294659) (lf 124807321976894) (lf 4765294659) (lf 4765294659)) (lf 811051) (lf 3359067))) (node (node (node (lf 1384581) (lf 139646903238684) (lf 1384581) (lf 1384581)) (node (lf 12550774955) (lf 1144009971320061998) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967695) (lf 103363623239694) (lf 131405666967695) (lf 131405666967695)) (lf 811059)) (node (node (lf 14027071633) (lf 1144016568860000314) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 9298122896727891165262) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415255) (lf 96767358402586) (lf 135804250415255) (lf 135804250415255)) (lf 2056379)) (node (node (lf 2080612379) (lf 837764092583575580) (lf 2080612379) (lf 2080612379)) (node (lf 9224227823600260169882) (lf 1022413882771505178) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132933) (lf 12752224318) (lf 130307766132933) (lf 130307766132933)) (lf 3359023)) (node (node (lf 2214830097) (lf 1144040757645852700) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276696404100) (lf 124809066037336) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1663147) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 6641602578041397330052) (lf 9371972897029367824414) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 6125039685380314759180) (lf 7047028805) (lf 7047028805)) (lf 1957999)) (node (node (lf 13624369291) (lf 94566926090284) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 9298113875234985246772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595473) (lf 846764700808249364) (lf 132505178595473) (lf 132505178595473)) (lf 8389566565)) (node (node (lf 83418980840616371656237060) (lf 1135020364721520718) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447603) (lf 9298240003512342544486) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777817) (lf 104464342564896) (lf 1777817) (lf 1777817)) (lf 3547567)) (node (node (lf 1946329101) (lf 1144009971319816220) (lf 1946329101) (lf 1946329101)) (node (lf 8523341871) (lf 138001327095844) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 114362497499206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 954857684640301100) (lf 1384489) (lf 1384489)) (node (lf 630859) (lf 107761535320076) (lf 630859) (lf 630859)) (lf 16040911055)) (node (node (lf 113810124972175) (lf 95666437718062) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524477583) (lf 9371900854828492554298) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933445) (lf 114359142055956) (lf 5704933445) (lf 5704933445)) (lf 2023543)) (node (node (lf 7895918115861830975622) (lf 1080989263820882020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825524759) (lf 16845488142) (lf 3825524759) (lf 3825524759)) (node (lf 6376054815) (lf 96768163708966) (lf 6376054815) (lf 6376054815)) (lf 3293455)) (node (node (lf 52228882915343) (lf 1035930175722176540) (lf 52228882915343) (lf 52228882915343)) (node (lf 1144019321196232862) (lf 1022421580829409328) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15638241449) (lf 3490127))) (node (node (node (lf 1630343) (lf 117653515763717) (lf 1630343) (lf 1630343)) (node (lf 15637749925) (lf 9372026947921477763116) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784583) (lf 675618015739559950) (lf 52232238784583) (lf 52232238784583)) (lf 1085498367919587504)) (node (node (lf 5435957261) (lf 1026919680013271092) (lf 5435957261) (lf 5435957261)) (node (lf 3288719377) (lf 1035945568885194828) (lf 3288719377) (lf 3288719377)) (node (lf 1098995421161226388) (lf 104463671476246) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16443580633)) (node (node (lf 10805780631) (lf 810734797835190300) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814629402) (lf 1022418280549646358) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 843875) (lf 107763951239216) (lf 843875) (lf 843875)) (lf 3244321)) (node (node (lf 105014032031887) (lf 1144027563506122780) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729795) (lf 2056380) (lf 13624729795) (lf 13624729795)) (lf 1941731) (lf 3490139))) (node (node (node (lf 1646737) (lf 810734803271188510) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 9298122879135705120814) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656526) (lf 7674728318260832927758) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2056437)) (node (node (lf 1812127763) (lf 117653516156935) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026295952) (lf 9372081009808703979598) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076770979996205891734) (lf 12617728026) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1139548161054703804)) (node (node (lf 102815008776331) (lf 963864884028997660) (lf 102815008776331) (lf 102815008776331)) (node (lf 139100905971885) (lf 1130507970409906202) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 14497054808) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522863)) (node (node (lf 88521290481808) (lf 6862963501421172195358) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 15571116136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389533805) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 9372026940224896368670) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 87970325725196) (lf 13490512069) (lf 13490512069)) (lf 7584210991)) (node (node (lf 81000833945388945089052676) (lf 954857684640038917) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 9298194940028278063156) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 7010501419716539875348) (lf 1728595) (lf 1728595)) (lf 7852564533)) (node (node (lf 7822230218758660702340) (lf 1026937272199315540) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 1022405085738827788) (lf 103916265447573) (lf 103916265447573)) (node (lf 696397) (lf 91270471270436) (lf 696397) (lf 696397)) (lf 3227913)) (node (node (lf 34636831121435) (lf 954862082686615580) (lf 34636831121435) (lf 34636831121435)) (node (lf 8523341883) (lf 1022413883576811558) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243881) (lf 14496284760) (lf 62129454243881) (lf 62129454243881)) (lf 3473729))) (node (node (node (lf 565253) (lf 94566925828124) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 1135001672419475500) (lf 7046766631) (lf 7046766631)) (node (lf 113263322349706) (lf 118756651761676) (lf 113263322349706) (lf 113263322349706)) (lf 16040714415)) (node (node (lf 6420178585566483398790) (lf 1026916381478387758) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 9372080998813587701818) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385237) (lf 5903651740395191353366) (lf 5973385237) (lf 5973385237)) (lf 7986798679)) (node (node (lf 1253401) (lf 1080990363332509798) (lf 1253401) (lf 1253401)) (node (lf 11437512784544570589206) (lf 1022418280415428628) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 69825364418639) (lf 103365233852454) (lf 69825364418639) (lf 69825364418639)) (lf 3293461)) (node (node (lf 52231030431767) (lf 113254932774940) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228259873) (lf 15235153968) (lf 4228259873) (lf 4228259873)) (lf 909421) (lf 3342673))) (node (node (node (lf 79791760605869320014184452) (lf 126450682527749) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 9297969756748374245422) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 7010456380421731205134) (lf 52232104501263) (lf 52232104501263)) (lf 1085497268139327664)) (node (node (lf 9731956877) (lf 1144013270325116980) (lf 9731956877) (lf 9731956877)) (node (lf 7583703057) (lf 1135032458745249868) (lf 7583703057) (lf 7583703057)) (node (lf 52232775720983) (lf 6125039693076896153626) (lf 52232775720983) (lf 52232775720983)) (lf 135256306680024)) (node (node (lf 12416393365) (lf 954849988058529820) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559979) (lf 1022424877619511318) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859747) (lf 118759067680816) (lf 1859747) (lf 1859747)) (lf 3227941)) (node (node (lf 855771900802187406) (lf 1144030862041055260) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 55531042054213) (lf 16845881406) (lf 55531042054213) (lf 55531042054213)) (lf 1958115) (lf 3375461))) (node (node (node (lf 7379454317793767374980) (lf 963857190736281630) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 59926403915789) (lf 9298194936729743179822) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434573) (lf 114358739402766) (lf 62127843434573) (lf 62127843434573)) (lf 2056439)) (node (node (lf 14161191059) (lf 126450682920965) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 9371981933915436531796) (lf 3959857203) (lf 3959857203)) (node (lf 12691760790363645214744) (lf 114359544709146) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1720444884563640414)) (node (node (lf 102265185853578) (lf 1135001672419213340) (lf 102265185853578) (lf 102265185853578)) (node (lf 138551150198956) (lf 1022407286104293408) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273252903) (lf 891817186132803646) (lf 57731273252903) (lf 57731273252903)) (lf 3473717)) (node (node (lf 8338730055520019054755) (lf 9371783745845017919518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 6493920523659648335884) (lf 127008023044291) (lf 127008023044291)) (lf 7315693645) (lf 3457387)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 7895990184446622285868) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027399365) (lf 91268860657676) (lf 14027399365) (lf 14027399365)) (lf 8523735119)) (node (node (lf 94567463469188) (lf 1035922481221517356) (lf 94567463469188) (lf 94567463469188)) (node (lf 34637904994319) (lf 954865381221695546) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 7010555462912068419604) (lf 14430150867) (lf 14430150867)) (lf 2007253)) (node (node (lf 5838675991) (lf 1135023663390621780) (lf 5838675991) (lf 5838675991)) (node (lf 6936804533563976614036) (lf 15234859020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 630813) (lf 7305739405685070168100) (lf 630813) (lf 630813)) (lf 3195149)) (node (node (lf 52229017165847) (lf 1080962874132037660) (lf 52229017165847) (lf 52229017165847)) (node (lf 8523341855) (lf 1130507971215212582) (lf 8523341855) (lf 8523341855)) (lf 13282160193960214593576) (lf 3260741))) (node (node (node (lf 1613957) (lf 102263507337244) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 9298086849239174463532) (lf 3825606697) (lf 3825606697)) (node (lf 5167996941) (lf 81373390077966) (lf 5167996941) (lf 5167996941)) (lf 13577312605488510992464)) (node (node (lf 7600842271574514024582) (lf 1135002771930857479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781442908838841073806) (lf 1144027563506122828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307530437) (lf 846764700942467094) (lf 119311307530437) (lf 119311307530437)) (lf 2023655)) (node (node (lf 5972893719) (lf 1144040758250029158) (lf 5972893719) (lf 5972893719)) (node (lf 3825639465) (lf 124804502634516) (lf 3825639465) (lf 3825639465)) (node (lf 14564335777) (lf 107763280150566) (lf 14564335777) (lf 14564335777)) (lf 3227927)) (node (node (lf 88521357615255) (lf 126450682920988) (lf 88521357615255) (lf 88521357615255)) (node (lf 175926021652512) (lf 124806918553656) (lf 175926021652512) (lf 175926021652512)) (lf 909411) (lf 3211609))) (node (node (node (lf 1384583) (lf 138546786828293) (lf 1384583) (lf 1384583)) (node (lf 3154468875) (lf 954858784151928878) (lf 3154468875) (lf 3154468875)) (node (lf 114912858300615) (lf 720654012013346830) (lf 114912858300615) (lf 114912858300615)) (lf 958515)) (node (node (lf 10805715085) (lf 1035930177802911802) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 1144046255204073548) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215151126) (lf 720660609083113498) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135255501242552)) (node (node (lf 14564139161) (lf 1134993975837704220) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 1022405086678351898) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 104465953177656) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375405)) (node (node (lf 2214846493) (lf 1135032458745249820) (lf 2214846493) (lf 2214846493)) (node (lf 954873085387358340) (lf 15235334214) (lf 954873085387358340) (lf 954873085387358340)) (lf 1859787) (lf 3506533))) (node (node (node (lf 9597722763) (lf 1080950781048127518) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786243596) (lf 9372080992216517935150) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396576851988690042896) (lf 6493947549655459119124) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056419)) (node (node (lf 12013756563) (lf 138547391594572) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 9298194958719975735382) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 7010501426313609642016) (lf 14564384981) (lf 14564384981)) (lf 14093884494345342271550)) (node (node (lf 18143888236557) (lf 95662612267036) (lf 18143888236557) (lf 18143888236557)) (node (lf 516155) (lf 1022421579755667488) (lf 516155) (lf 516155)) (node (lf 131407277777095) (lf 891820484667686980) (lf 131407277777095) (lf 131407277777095)) (lf 3473719)) (node (node (lf 88255274378863047984037892) (lf 1134993975838081054) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 5903633720499123699724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315497005) (lf 3408241))))) (node (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 9298122870339612098590) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 693631314737446924) (lf 7047028807) (lf 7047028807)) (lf 15906676909)) (node (node (lf 11476787339) (lf 810742499852582956) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 1135006070465986612) (lf 103915728511117) (lf 103915728511117)) (node (lf 132505178595529) (lf 6051252713483388846100) (lf 132505178595529) (lf 132505178595529)) (lf 1728691)) (node (node (lf 83417800140907063963435012) (lf 963883579015348302) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716797751741530148) (lf 9298240002412830916708) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777877) (lf 101165807632416) (lf 1777877) (lf 1777877)) (lf 1148555360443678910)) (node (node (lf 18143888187405) (lf 1035923578652311580) (lf 18143888187405) (lf 18143888187405)) (node (lf 516127) (lf 16845635616) (lf 516127) (lf 516127)) (node (lf 9076870068535266394310) (lf 7969930297422576746566) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473723))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 837764093791649836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 855787292689154060) (lf 15638143177) (lf 15638143177)) (lf 16175194319)) (node (node (lf 81605370651179753903570950) (lf 1144008872278605868) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524510375) (lf 1144016568389828666) (lf 97318524510375) (lf 97318524510375)) (node (lf 963886882651390098) (lf 12617678868) (lf 963886882651390098) (lf 963886882651390098)) (lf 16443547861)) (node (node (lf 118208171548823) (lf 1135024762902249558) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 124807187382286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389238813) (lf 11006623780) (lf 8389238813) (lf 8389238813)) (lf 3211535)) (node (node (lf 34636696870935) (lf 954865381221548060) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015844126878) (lf 16845684774) (lf 105015844126878) (lf 105015844126878)) (lf 15638257833) (lf 3490125))) (node (node (node (lf 1171591) (lf 113254932381703) (lf 1171591) (lf 1171591)) (node (lf 15637749927) (lf 9371972904725949218860) (lf 15637749927) (lf 15637749927)) (node (lf 100344827885064449117683724) (lf 846759202847375374) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057856689)) (node (node (lf 5435957263) (lf 98964972601396) (lf 5435957263) (lf 5435957263)) (node (lf 3288719405) (lf 1135023662652096588) (lf 3288719405) (lf 3288719405)) (node (lf 972894631594852500) (lf 96767089967126) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577798361)) (node (node (lf 5972959257) (lf 1144052852743716988) (lf 5972959257) (lf 5972959257)) (node (lf 101716906541208) (lf 1022405086409916438) (lf 101716906541208) (lf 101716906541208)) (node (lf 14497218720) (lf 7231979457584931782704) (lf 14497218720) (lf 14497218720)) (lf 3522847)) (node (node (lf 105014166282383) (lf 963883575726948380) (lf 105014166282383) (lf 105014166282383)) (node (lf 13356277955) (lf 127558584074344) (lf 13356277955) (lf 13356277955)) (lf 614443) (lf 3391835))) (node (node (node (lf 1646725) (lf 774706006252159006) (lf 1646725) (lf 1646725)) (node (lf 11745452195) (lf 9298086850338686091310) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074416656582) (lf 12617629710) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 679987)) (node (node (lf 14027202705) (lf 116557158711372) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328744) (lf 9371909873022863589454) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108004270019068102) (lf 101165404979226) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2072701)) (node (node (lf 3959660571) (lf 94563100622876) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665325) (lf 1022418280818081818) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108474179749) (lf 13154877508) (lf 128108474179749) (lf 128108474179749)) (lf 3408175)) (node (node (lf 10625473221738958618640) (lf 1135039055815114780) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 15235481688) (lf 1630279) (lf 1630279)) (lf 9224444023323630321834) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 9298194927933650157598) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 6493974566855176880140) (lf 5973352521) (lf 5973352521)) (lf 7584211047)) (node (node (lf 7453250302387237781643) (lf 94563100622855) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 9371900851529957670964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948553) (lf 7010483405318030360596) (lf 16174948553) (lf 16174948553)) (lf 8389566549)) (node (node (lf 117110136316053) (lf 1135020364855738446) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740181) (lf 9372081023002843512934) (lf 101716973740181) (lf 101716973740181)) (node (lf 778267) (lf 10738188320) (lf 778267) (lf 778267)) (lf 3383707)) (node (node (lf 1302559) (lf 837768490630152220) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 1022421580024102948) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 13288325190) (lf 1908841) (lf 1908841)) (lf 3375425))) (node (node (node (lf 106501) (lf 86863432089605) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 963864884029259820) (lf 2751782949) (lf 2751782949)) (node (lf 647243) (lf 7674737324360576057356) (lf 647243) (lf 647243)) (lf 16040911023)) (node (node (lf 113811198713999) (lf 927837189676056622) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221927) (lf 9298122885732774887482) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704933397) (lf 118757188632596) (lf 5704933397) (lf 5704933397)) (lf 8523800679)) (node (node (lf 963853893275631750) (lf 1135032459349426276) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228177943) (lf 1022401787740766228) (lf 4228177943) (lf 4228177943)) (node (lf 8523604047) (lf 7231952430489609371686) (lf 8523604047) (lf 8523604047)) (lf 3195157)) (node (node (lf 52231030431771) (lf 1080966172666970140) (lf 52231030431771) (lf 52231030431771)) (node (lf 139650795946142) (lf 96763667791920) (lf 139650795946142) (lf 139650795946142)) (lf 16175145161) (lf 3178833))) (node (node (node (lf 598033) (lf 117653515763719) (lf 598033) (lf 598033)) (node (lf 12416589993) (lf 9372080991117006307372) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 82472901722126) (lf 44535523106831) (lf 44535523106831)) (lf 8892402629997261095088)) (node (node (lf 3288604689) (lf 1035926879268028468) (lf 3288604689) (lf 3288604689)) (node (lf 7583703087) (lf 1080981565829988428) (lf 7583703087) (lf 7583703087)) (node (lf 1098997070629994644) (lf 7674737329858134196246) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16443580601)) (node (node (lf 12416393367) (lf 837756396002066460) (lf 12416393367) (lf 12416393367)) (node (lf 1414164371814563866) (lf 124807187447830) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876195) (lf 891809489551409200) (lf 1876195) (lf 1876195)) (lf 3277089)) (node (node (lf 105014031999119) (lf 1026937269984591900) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 138001460740158) (lf 14161600707) (lf 14161600707)) (lf 2056429) (lf 3539291))) (node (node (node (lf 1384601) (lf 86870478913566) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 9298185929530488422446) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416623758) (lf 882783598598979598) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2007267)) (node (node (lf 10134659219) (lf 117656804573260) (lf 10134659219) (lf 10134659219)) (node (lf 1080961228892078224) (lf 8855401042256591503444) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1108004270018969750) (lf 7305766421785276301338) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 139105000128700)) (node (node (lf 837756402512576650) (lf 1026915279751708700) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916332548268) (lf 137999044821018) (lf 103916332548268) (lf 103916332548268)) (node (lf 8707908163813707907236) (lf 1540190) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309873)) (node (node (lf 2617548835) (lf 774706002426953758) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 16846225512) (lf 118211393167559) (lf 118211393167559)) (lf 7584194637) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 9372080983420424912926) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 7010501415318493364236) (lf 14027399367) (lf 14027399367)) (lf 8523735143)) (node (node (lf 81000834017446539126980612) (lf 954857687928700972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 9371981916323250487348) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839167571) (lf 90169885884436) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 954862087049461892) (lf 1035944471454072916) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 792710506875322380) (lf 101716973625493) (lf 101716973625493)) (node (lf 1024085) (lf 7010555471708161441828) (lf 1024085) (lf 1024085)) (lf 3260681)) (node (node (lf 52229017165851) (lf 963869282075574300) (lf 52229017165851) (lf 52229017165851)) (node (lf 69823216705583) (lf 1022418281623388198) (lf 69823216705583) (lf 69823216705583)) (lf 62129454227529) (lf 3522881))) (node (node (node (lf 1155205) (lf 95666437472284) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 1144008871808434220) (lf 3288670245) (lf 3288670245)) (node (lf 5436448843) (lf 9396011020) (lf 5436448843) (lf 5436448843)) (lf 1974385)) (node (node (lf 7600770206283894702214) (lf 1035923580733145134) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 954876376337989708) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972254741) (lf 846761402407534614) (lf 48933972254741) (lf 48933972254741)) (lf 974951)) (node (node (lf 1677910037) (lf 1135033558861054054) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544167936022) (lf 1022421578950361108) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 52232641437727) (lf 12617826342) (lf 52232641437727) (lf 52232641437727)) (lf 3326229)) (node (node (lf 52231030431759) (lf 116553870311452) (lf 52231030431759) (lf 52231030431759)) (node (lf 3825606689) (lf 16845766704) (lf 3825606689) (lf 3825606689)) (lf 893027) (lf 3424597))) (node (node (node (lf 1106053) (lf 126452763508764) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 9371756733043346669614) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 84671925010446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974965)) (node (node (lf 10805715087) (lf 102263507484730) (lf 10805715087) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 1135033558256894028) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 6493974574551758274586) (lf 48934106488855) (lf 48934106488855)) (lf 135256306679992)) (node (node (lf 14563877013) (lf 1026907583170199580) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559963) (lf 1022431474689376278) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 11811930160) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 855771900802154638) (lf 1080981565829988380) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 55531042086981) (lf 124807723860036) (lf 55531042086981) (lf 55531042086981)) (lf 2056431) (lf 3391845))) (node (node (node (lf 1006739467) (lf 1026907585385365534) (lf 1006739467) (lf 1006739467)) (node (lf 11068262641749675245580) (lf 9371981913024715604014) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62127843434569) (lf 9530228750) (lf 62127843434569) (lf 62127843434569)) (lf 2023651)) (node (node (lf 10403111059) (lf 131948912148485) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 9298239993616737894484) (lf 483379) (lf 483379)) (node (lf 1549287205854838808) (lf 118757591285786) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 1720444884563640382)) (node (node (lf 102264984453258) (lf 1144008871808172060) (lf 102264984453258) (lf 102264984453258)) (node (lf 1135011022429913260) (lf 1022413883174158368) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798918) (lf 12751454270) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522869)) (node (node (lf 1351717) (lf 954849988058906654) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 7010429357724455305228) (lf 127008023109831) (lf 127008023109831)) (lf 7315693613) (lf 3539307)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 9297942734051098345516) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 7010555458514021908492) (lf 14564270277) (lf 14564270277)) (lf 8523735087)) (node (node (lf 94567664820356) (lf 1080958476085460997) (lf 94567664820356) (lf 94567664820356)) (node (lf 91276186993368266130636814) (lf 963872580610654266) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916739) (lf 96766955749396) (lf 14295916739) (lf 14295916739)) (lf 2007221)) (node (node (lf 2080563219) (lf 1144030862511161428) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424759972) (lf 16845471756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1024029) (lf 101166076067876) (lf 1024029) (lf 1024029)) (lf 3244301)) (node (node (lf 34636831121423) (lf 1135006070465789980) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911243935) (lf 1022424878693253158) (lf 105015911243935) (lf 105015911243935)) (lf 15638257893) (lf 3342661))) (node (node (node (lf 122887) (lf 5100503045) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 7896161321232462676012) (lf 7046897705) (lf 7046897705)) (node (lf 5436448837) (lf 5682272792713718054926) (lf 5436448837) (lf 5436448837)) (lf 13577312605488510992432)) (node (node (lf 1187857) (lf 1135002772669693998) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 963886874261880908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 7010483406417541988374) (lf 117112149942421) (lf 117112149942421)) (lf 2023639)) (node (node (lf 2214797333) (lf 1135039055815114757) (lf 2214797333) (lf 2214797333)) (node (lf 466985) (lf 15234924564) (lf 466985) (lf 466985)) (node (lf 1769680) (lf 846777896827027504) (lf 1769680) (lf 1769680)) (lf 3277079)) (node (node (lf 88521357615247) (lf 131948912148508) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926021586976) (lf 1044959920468590648) (lf 175926021586976) (lf 175926021586976)) (lf 909387) (lf 3227993))) (node (node (node (lf 1646727) (lf 138547391594524) (lf 1646727) (lf 1646727)) (node (lf 3959775243) (lf 963865983540887598) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300559) (lf 87970459942926) (lf 114912858300559) (lf 114912858300559)) (lf 974947)) (node (node (lf 11879456909) (lf 1035930177937129530) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849681) (lf 1144052852273938508) (lf 132503030849681) (lf 132503030849681)) (node (lf 103367511432038389123694614) (lf 87971265249306) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 134155989614776)) (node (node (lf 7969822190145161576596) (lf 1144001175226662940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029082) (lf 1130491477735243802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 107764488110136) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391789)) (node (node (lf 2214846489) (lf 1144039658134208540) (lf 2214846489) (lf 2214846489)) (node (lf 1026930679425286276) (lf 16845946950) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1859755) (lf 3539301))) (node (node (node (lf 10403029131) (lf 1134993976442454046) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 9371783757939645825076) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 846761402273316884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2056403)) (node (node (lf 14161240211) (lf 138547525812300) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 9298239994716249522262) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 90170691190816) (lf 14564384969) (lf 14564384969)) (lf 140204511772910)) (node (node (lf 2214830107) (lf 927837185984806940) (lf 2214830107) (lf 2214830107)) (node (lf 4228341807) (lf 1130507970812559392) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777063) (lf 936856480941473860) (lf 131407277777063) (lf 131407277777063)) (lf 3522871)) (node (node (lf 88255274414891845003001860) (lf 7896134291938117009438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 82472767504396) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175177957) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p22893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ac452c838d0fd92e7637186e507522fba45fc6e30dca0ea449c88bf071a2e72764cea30f0d2e365c686e30dca2ad453e837f161e25243f64b8d8dc62524372855705be0b6c03a8a4f068a0dc410a8a9b03f22e32763ceb10ea616c43718ec7129219242f085d70a1a140403a8b0301b211b45f5852915d93b1e3a986490b623ac42f085d70a1a140475f8bea9d6f1bf475b890e9d8b1ec4761c8130e393afe295852f124e2b9403a80d908d92fbe1c18bd4923b056c46fc0e300e91d4e1008eb10cfa19d42eb866d0c9a192c36b8753049e039c46f8bef00ea381402685891d7e24e247fc50711fe145448e48df91be2fbe01d803d17de2e4c2ad8bda91bf039c33686750dae093c162875300ea38142eb867d0cea1624026868d0be619b436b83390dc61b9475f88df127a0e0c1dd8ec19cda1ba275fcbef174e15d45ef4b9d84322e72758c6750bae19b42d7864b08461b5256ac0e500e908061008bcc8ea719d433686d502ba1b5a100c66d0cea080436c8eb115aa145c28387528fdb086437186e507521fb275ec05503fa37c66f887128fdb08a45ce420184021b4c5f485af1d622b5475e84a90dca1fb45a084b717b60f9601e83e49d7b19fc372866d0ea613243f6c31506e51d4e28d8ac08b3b1c5440687b2881b015438b87f90f8213e2100c6750bae19b431b864d0c961b5412780e7084605745f78ebd04e20a1c1408b1f172600bc11d840d0b3a1fb4409875304020c0c1a3440d880e10345ef8bdb009a00f403a4ebd8dca0dd275dc5e30bae381403a804705851d564068754926724c449980749d6319f42eb86e50cda16a4758864d0ada0a041b84eb99b3a0eea75bc8291d463a3a0bac5c10df905ce0ba801f02e52b564ee851d15a93ad62978ae49d6319f433a869f0b521b5c189856c827704ec0a484dc899f0d3c7588512898f131c33884ce9d670f3c1e384c49cab1b8c3198e549d631e2c3cc87ce9d5f1b8c360862b0e013a4635c8e909c431b847104ead901e1ee2755c7d30f593aa60ae824f01ce01d2753c7990f153a963be8ea390061f9a714c5c91c521e1a713c3951c4d3a8616382a29d3f20843c08e9d8dee3a6e331834a9d33375440a4e9786fa389a74ac3811b453a4e1f58bdc9c7317c471c4e2b8a9a38aa748c121066d3a3e1f585769d1b164431f4e8b90461e3a744c2c7077d3a1e21080749c2f385c02a4e8589361372739c4fb1ce53a0e31486509d031fd42e44e7f8c4a1bfa73ec6c30dfd1c2638488169cf711d43204e798d1a1c3e38788150dd139de13485e69ceb02cc2364e5f9cbe1ee2739c49d09d51f1641187c49ce3187437d46f18dca1bc2737c6250e0939b640b88190f2139ae35986f89cd303dc0994e678d661bd2732c6a30991398e24f84a10055398637283a30e0d13be70e876485d7094417242e785d601ac17344e989de19e4274439b8c3e1acc1cd86f69cbf203c4134e5d886610c40154e5b8eda396635786170ded395e2a6857a9cab0e843804e53848e09042b64e518aa2155411247f18e1e1fc42e447f38b920a843f988190ecd393e2e4881510461fc23e6c54f0ce6369c6f782470ad91c2e38587cc9c9b20643e34dcf9b9e1f1a725c02702e139261b586090515391e168863e9c8b38c44134e438aa615540154e418d6214d437a4e3f902e20643fe4e3d9b361fea71dc6110ded38e616886409c6f153c35086050ad938d60598269073e0afa3b6ce1d10411c36386876c9c6715e43b48e31901e1f92717c25b054138b612b82c9054136a66d485c89c570fac2bd4e2990061fd2713c2f70695389612d82f706a1388e24b84da9c431a8c3754e1f893610bc2894e1d904620523b5c8030ed5386e3b5880310513866111862f044d385e3fc87168aff0f1c1fd42af809615fc1578224864f00ec12081f104210c7618e8673064d385639780f590261d2a079c0f501e61a22709c2f906b9384601c869d0d3e0462707c41708c2124a706c03902aa01d26ffc581083637fa2c1c5510b06179a705c1f1041d382612182410515381e37282650bcd0006006800109720f626ffc04b1bfd3816025824500e9380e0788110874f0e9c31983aa9c0303c40aa81109bff089c01483fc9bfb05640f64dfb809a106c03a4df9850e0bba6fbc6e5075537d61898346862f03c418b81109be703740f64099806e02626f8c8130ea537b60258dec9bdf090402581f1044d37b6113801500e937ae025824304511e8640887a09bd31e0c40c87429bcf037c04d4de58dc2181435086ec9bc71acc1ce86fc9bc3109403a4ddf902a1c3c3c08805069617143344ddd8b6e16ec334834b1bb7202440787849bb3141c2a14dd78c6a11c26eac8230f01374e17b86b306a237466dc86f69b9f1c244124db38a961a542fb8db29b9b0cec1de4dcb85f20c926e4c54f0ad51bc61af83610ce6174c3784dc78732058c6e2c259069d370e41683bf0f2f1c343cb4dc1883e1b526dfc16906a106e609081b89b7b1a446ddc5fb0dd136c61a6865d1b6136e64128db790321e0a6dac2f5069536ce0fc85629b630d3c2dd86e89b5f1c9440887ae9b5b187c12b86f71b5717244128da990321fca6d3c2ff044d36961e384150d361a741f04da382d20d3a6d0c2c70c3e0e346cfc3bb0dee36763c78d9b904620826ccc6a30de1365e034806f05dd) (q (ReplayFast.packedGroup 6 0x1364274892496e71adc45181f911a617dc01c845311c60bdc3f687810f0a208c40787d5101212543fa891a892b152c349855d0cd2125425884ab0d120c3465247f5807200ec01e84cb0d0e0dd4192445380c2004402b8269073e0af42f3845f016d10a62bd85a3126e00f4241892f0ed21f9445181f911a61a7c35b85f70c52163c2a580390076033c3248b73064619ec17c88ff11c609643f687870f16200c3cc87e70fea20b45c38701128e185c37e82010b920f9c214845308ce24325c3c7e5114618a41548e7f07552dce369854691ff0dec1c48701128d0aa6154839f074a179c4718947085209643f686171c511fb612c8e968fcb00dc01d82db04c20a323c1c6950a9617dc16382570abe09e43ec880f0ec11da62bd85a3126e22ec30d858f007a120c497854b019e1fb435b82190af21f8c3f287e71032203c40187830ed21df45ad88d316e623fc4518681858e1a025b9c8bb00c200dc01d8065058a0b94150825504b60a441b388e296b70bcc19d833096b31dac3c34b419bb619a258fc61b0d6e086471982a48fdb0e343f686bb128d2476411876491ff00dc01d828d04aa099474b88e28af715ec01d8b910af600f4241892f17b2156c5f647ed86f60e344a387ad8c4a1c022bdc57b007a120c3d6892e8f7f00ec01e8d111a62156c69747b98c4616223d6c69f11a6018c01d803d00ca0cec1a38d631a3e156c6af457b819e15ec4a387a98d7639fa3a9cdd50f1d15ee2bd890d0e9b189c244864a8e2b152c01d803d1a2a15e42ad8d3c8d03095c150457b8af614d449286758d7e140436a457b8c3a00f4241892f0a961a043118629126e22ec357838d0dfa20a44138803101e1f9c3dc857b0daa140433a874c8af71c5410c857a8d031874325847311fa10ac34084570f521eb440787d30f7220ac3a686d50d5a0e2437e474d89e21404283892512361ac4711468187ce1c5436a85870a021a0238ac6bd0d7e1a0649b867587d62492241c54f090519b63f2880f0f51120e34d85a90ad512064808521123d033e0678039007a19fc336848309020dc428a891a8baf13f42734481807200f433f866d0a420dc4240459d90061f6a241c039007a23f41b885170903146c47343718a0e132a193c6e30dca0ac41d642018c2e15da0fbc80d0e2a01520a3c4810b3a0152067c4830cda19d475887530b62175c067865104021fb419389070b46163c3408637170e051c369874d00ea055c0fb85d70ca20dc416d87be916701546f881fa83ef1a342f9854b064607dc2af86e90fb2203c40d47bf97861b8c37283a907662f523a6c2e30dca0dd45e6414797c619b433a8907170e034436c8be9081e051c24087b3101a1efc27c84f7095213443a683fd004e0f1c5ed84b716820554089474d97be134c5f544838cda19d475887530b62175c0678651064e241c2d1863708922f8c5c380d1123a1b645f4840f028e120c1ff874d17be0364022844d00ea38340a78b4116b622cc47f448397c62fa420784490cfe19d426884f70f7e20343d98483163e1d3427680d9165b053c03a4b1f87f615fc0118bdb0882379c58f491d97c62474282807501b22cb42288bea923b11241ff874d01b2201a112c2ab0449241e48e87170db123fe07484d709ee048c46fc7bb0e73204439c48b38dc61b940c783ab16b2066c5e748078a1a01d238bc15911bd0c9e2eb85e1008e013423588ff0da60c9c3a687168edf206440386688e9b2f8c5ef844f16591c5e33f8049009a19d4276890717d2135c5ef432780922d6a067c2010ea616c475886490ede124406788b30cea19b436c867f1c1a1322067c6750cda1dbc36c86490b4616c42ab8bb717d222cc03a8e0d026a0d140ac814f16822e1c5ad8031019e01045d3874d044e0c9c0148b9307c208dc5ed840b096e015438b87f90f823ada3a6c041176e033c37185e30bae1b9415e82bb0756063c0e68b7317d605ec26a88bf0e7b079c3a6873c974f1b8c37283a9076a2f52459cbe9176e19fc33a85e30bae0124023804b009a2d6c5968ba7057a2f7c276829909ae22ca409ceb702121ef4397c8130e5d3ade20584f88edf19243698ebb01ca2f0c75b8bb68e5b1dbc3e8872c9d771b4c32485b117862edc47f807502b63ade1db8b8691ff012c0248bc316b60cb45d348bf81d2048a3f6c7530b623ac433a85d70cda1fb432888bf0db223fc75b4df78dc637da38ec151025503d607a871c9d6f143475ac49100e922fe45f86e30dca0e241be8ab49beb0ccc4138939901e1dea45fc7530fda168c2d88eb1127237d445f834506e31b941b88bcc9beb175c3f684910ca124e63a986d30bae1fb432885a30b623ac42f18939117e03841478df5051922fe37185e30bae01d4702804712920af445f4deb8d2a2e7640788090cd124e62f186e500b60d140a78939173a089c0f8837305152fbe3a4872590221c923a6c80d0e992e76371867f0cea178c2eb86e5057a0aec1d580b309d62fac3718b8d15da14a45814b8d8a563ad249cc6e30dca24e23f6c75304023ac433a866d0c923b1c36c87ed156305642a3493987522f52493c2591c4d1fb62d885a30cea19b436c8b8d0c92163c2a5867f0bc2175c3f682df1d7601d46fd837b0562012449c84ed08d6185c3578ebf1d6e249a3f6c5b10b4619d433686d9171a1b946f588bf173a) (ReplayFast.packedGroup 6 0x39642d188ce90130dec72c88cf0aa20aaa3f5c51f10c91f9e35d8e548f7f0e3c24a47758eea1d8e40187628f5b1c3c031830300ca0d1c3f283790f590aae31485a30b120aac49247ad807200ec6918ca7060a356a3b2c507098d1c562d1889c8e1f00f424180cf0e1e1c5433b85510eca1eb45f4880917a51d9633b8e7f07511c5638786770aa20aa401e8483007200dc06787bf0e2a1d943d683a30fd61f9c454886b18160d5c41b81dd16632cc458a818116b91f9e2a887150eca0e8c3f347eb80c601840f647e780ae0194728855100c21f9c5d28219119e21e41b382e5113a215c16381dd16ed1f9e2a88b9918160864467476597aa076c3b247bf8e1e1544154803d0906033c5d386770aa200f42418e7f0f7d1c3e154803d0906033c3f5870f17d61bcc02b801500ca202411183a90f7234ec3f3861f0d66086437b892b104217cc73c4beb8e1e00f42418057002a019411187b90e2b0e2402b8065002a088c38a87e7916a22dc2f9868d09291c5601c803b0e2a233c34f82f918161acc19183670672368444e47158c3e00e401d86af1cb22084414882310061e3c3f387150d3e0be4191833917d6076c1de4715919a086438a4c0b807200ec34f8dca97d7396441488030fce1abc30f8039006e086464d8c1d0e2a340c0c388528e1f1c3c02b8065002a088c3dc803d09061ea45f4c05700ca0054111803b007a2304498893b075223941c2854b0c361adc10c8d391a26096c2ad8e971d9215e2387c05700ca005411187b90e1e076c3d48765807200ec46088d512760e1434f82f90c360864192832306ce0ce44538257058e0a841dc8e8b0ec91c3e02b8065002a088c3dc8bd50d761eb401c803b07461c3c454886b0d3e0be4192835716e620da387c05707461894032801504461ee401e848300c200e401d8be90d3e0be4192836705ca19342c78beb04321c3c429887703ba340a5f5c879113a215c16381dd1a091c3e34685f30a96186c35b82190af21c3c3f04be9919e086468183a310da077441d4be399ae322c0c08c0e97ab015c03280150446018401c80370076230446a893b0d3e0be410c832506ce0b944538865058e306c64c81871a011fae154803d0906015c00a806504461ee43f58ba7974e076c5ea4bdf8c4e12242374bd58d222f541c6861f0d660cec37b8bdb9b3a0ef25d3c063060601941a3805700ca00541118691174e2f5645a88b70be62f0e1c48494974f00e401b833b1a0e32846128d33030e2e9a3f5c05700ca005411187b9007a120c06787a90f7f018c1818065068e015c00a8223118224c43bfc93b070a0bcc19d854b0c361adc10c87bf0662163c3bf85790f321faa5d3c21910ad2e4e12d8e96970f096c6da4b7383ba00e401b8b3a8f73168c35e87b89677324460a818119bd2c6e31384890ca124962d186230c9923fe3748e1d1d3d204e6bc855b1ae51eae40187aa90130e341c188aa8feb14ac37a47698e1e1e022bdc81f0f2e0eea24ace5b0dd10c7625b881285530aa433b85d50d061a14337857b0b4624dc2c7803d090624bc0318061007200ec0328067019e1da43f288a31bda1adc47f878311a60c8c36984cb123612ac47187f510be125418e44ab8d2617dc2a587ed05ee1e043c28823101e1f54404855d0cd212c42558b3a8feb19dc34180630026015c229839f10be21fc09581dd168e13ac09089248f0707e45c9470183f21e0a18ec039006e2cdc58d818716f90aa601e8483125e1da43f28629055215ec2d1806300c200ec0328067019e1c043fa88d30d3e0c746f6849511c60df41ba8d208feb228c2c78b928e031da43f288a30c520aa42bd85a3126e00f4241892f00c6018401c803b00ca019c06781f911a61a7c6f6831d092a238c1be87ed0f161e6441687f5064619ec38047f59146238c3f6878110461e3c1be81db006e0ce41dc827306ea309a24ac061007200ec13482f905860c8c1b281bf1bf90c763b487e5055200e401d8453063a1da43f288a30d3e0aa422988e30fda1e1440788090f02208c3ea82f70af6168c49b86b7007a120c49785f70b1e00e406786d30d921254263891a88a7018c030839f03d910a67528b5a855300f4241892f0ed21f9445186290af6163c01d80cf08522dcc5c988d30552114c471837d1a49114e01c803700760be419186c910be23fc64a8cfd030e305a154c03d090624bc2bd858f0ed21f9445184291726234c5b9806100ca018c2d180671bda17dc314854b007200ec06782a90ca2114c47187ed0f02208c3ea855f0d26246c3fa831d86ea0c723fac6d30fe90aa601e8483125e15ec2c787690fca228c2148b9311a62dcc2fb86290b4624dc2a580cf055221fc5d38b870d760eaa5d3c039006e00ec17c832506ae217c0ee8c0b190e06046694b938bee152c34a82f30676157c18387db8fb6200c3ba4b738bee152c345869f0abe234c3ed82f30676200c3ba83068ef70de41ae44298ed21f9445186290af6168c49b803d090624bc0318061007200ec0328067019e07e4469869f1bda10a4328877b064619ec17c88ff11c61fb43c58799105a2e4a380c70116e52e4e73f8b739cb2251a3bdc8a303f2234c34f86b70b1e152c19c86d30d9223fc5b982bb0e0209a44a388e30c2e0bdc3f687870f0a1e2c401880f0f321f9c3bd882d04020ccc37e83e70236))) (q (ReplayFast.packedGroup 6 0x9a41614dd3810a02d26e0c0f71b4f053c0954da58916151a6cec4a5004e0fea6ccc2530b6535e66cb8d73849e0d1a133c2bf0582099c1134d6382aa04426afc26906b9215e07981108beb17d442b4d3d810a02da69dc633184d34e628386dc9a6718cc6894d318c0a3882697c0db017534863188d1298bf317c0cd8c4e9a3f1a6436b4be984a216ca58fc0f70255129627484e7094a04aa2aec58f0ab922fe28086d890af0f5c2ae48238c62309a40cc2570fdd11a62ec846890230f1c1fe480f8b961bfa406c6310dfd0226023808885b30b645f4480b8a9e215a2b5c54f0ad520162a68b1e90071ad47474801872a374a229c67908a51fe602088be8403153410042258096089238bc24f0e2d1ee635f87b88f9b012c3e647f78c2a38b23f0c3911c490c5e0aa83168faf037c6fc455d8a961572083c031020d15de2a6857683fb00cc0fe41ff806607fa0fdc03303f50f6601a83d8812f00bc04b4093805e024a04ac02f0129048e0208122821700c408540a5807e0292053c03f014d02a601f80a88437010c10d410d80620432084c03102110fb602283ec8af315342bc475f90321d7a3e9c8190fad1c6e411871a8f47208c3f0479d8ff21e723abc7f90ead1c863fc87208e571fe4395479b8ff21e8a3ccc80d0f351cc640687308eef1e643bb47478f321d1a3d3c7d30f4d1d163e987448fdf200c74047d9900620023b9c80f0ee51ede40787b68f3f203c3ec478d8f1a1e7a3e1c78d0f851ed63c687b48f4b1e343d247d18fa21fba3acc7d10eb11d6e408875a8cd3202c334471b900a19a22e4c7f70b91015638d80548e331c6402a47138e260152388c71100a9198e299839902d20d34333834f0b8e198c2e086fd0f8f209440c87c70a25157e2a5855e8ac3152c2b045638a96158a5eac04d17a91c5630187148e3b012438e40cf8dc2033a68ec6e31cdd34563718e7e9a271b8c73e42af84860aba688c04b1c31340e3708d989a03153c729457f809a15fa67ec2651c91334e31a8e34995301247344ca58c3a3902650c6e51c25326e1208e0a993300e47004c95848e37fa645c0391c05088e0258222844f012c113422b809608aa1fec04d07f90fee02683fa87f301341fc43ff809a0ffa381c6e30e051c1637187048dff1b8c37f47078dc61c1a114c04b0451083e01d820e990f012c6d343658dca0d92377c6e10ddd027601b809c813700dc04d41f58aaa07d208bc039022d044e01c8112822300e408840b9808e02e205ec047017916362a8858c825b0124096412f809204ba099c049026504c602481308177011c05d40b5808e02d205bc047016d027e01b809e822b00e408a412b809204aa08cc039023115b62a7856c8ae3153c2b8458b8aa2162a2c4c5510b11161e2a88586841b00ec106421580760852108c03b0421084e01d821287bf00f41ef43dd807a0f721f1c03d07c50f8601e83e086bb1b941ae435f8dca0d7a1b0c6e506c10d8e37283628adf153c2b745738a9e15ca376c6e10dd91bae37086ea9787011c5e144838bfe120a3f2c6030fc931e601e8da49877172c613c6e30d761bfa044c0b5010e02242f34c25984a0b3c1688a1e984b29e41638a4a879f0ff42a983cf0d112ff65fe8c79030232d260ec5df04de09b43448c1b894612940154c178bbe305a18ec143006a0c7260bc5dd011e390a5f8cd0b1ab60edc6a243d187a210d400f84a697d70cec3c181f91a3a15d46884bc381b6117c5e14be984c2036c07082bd1bde0a325eac45d079a0fea5e9c66f0cee1b525e1c089016d2e9e023804b05792dce34d85a90da917de2fb81f904f11b7e36f8879809a13a243bc6af0df9215e2aa85df04220a32284c69d0a121b6238ac2e30e29208635786b115f9205e0e385468ad71a6c6e0856a90271afc27586710db1202635f869d09fa1b6236fc6bf09d213ac1e783fa86e31a741b846dd8dba19ac36f48078a16201a3b4c7691382146456347eb82a2053c36c47b98a0a13b23d6c67b0ce61ea636a86d702ba0d1a3c5c50d0a8d1e066288bf1030230ea3bdc019003605c23b4c51d0a2a274a38ac627091a1942243c6270b5e121c325470f8a9a186c35b82190af1160e01c803d0ec9114e33884e10db10aae34685f30dd10aa62a887b8854f1c3c3f28629007a120c06784530e2a0aa446d889b04b20e0c3598e270f161e644168e590dee24ac30e85510b461af42c489251212192c2c382a708ba160a154c2a90e2a1c3c3f284530be61a3415583890be61a34374881510461e0401d803d092a34943b485a310250aae3f286e9102a208c3c0837b092a1da42a886bd05551da644e87ed11b91c56154870f0fca114c06787a9007a120c4728931114e17cc34687690fd9114e38782a9007a120c01c803b0fce1fac3bd869f05f20c8c19c84530e2a00e401b8853071232a40c68c2a8e2b1f941c4868d0be61ba440b88190f2200dc01d803d1a4a30ac24a83bb102609cc38a445380760be434f803906460ce4605803d09060dec1cf845306ae1eb443b8b7310a51eb62f9868d0dd2125440b88190f220ef41dd82c5124a21e40ee88568ef70aa438787ad0fce1fac01e8483119a17cc346877b0d7a2f0c467477b8552033c38787ad0fce1fac134803d0906233434685f30dd2205441188210fca20243bd806300ca19cc1a383890dae) (q (ReplayFast.packedGroup 6 0x154402f805d0b653df65df83b717613dee1258210970b2e145e083b717693de612983469eef03c403f8e429eeb153c2a88f7380e201bc2d94f7180d6038c06e880a9d4b1aa47524f2982a23ca27b7c0ef02213db639b87c309e53dae1e383e08f3b1e743e04f6981de052c09745858b02161436a4f6783e208327b2c573049a37227b1c15719153d8606b8dd283b3012402381d89ebf126c2894f5d8d7634524bfc6b30ded249615489250c46090c4bf4f5b8e120aaa7acc6991d89188e31185a30c953aee3008e7986d23b2a355c49d0d5519561d18d1c8ca719542e58652900715344014e618c623982723c7d912f136966dd8e3f12f11c6e17986b90e35262e3618702843708ec10d497d87ee1b1427341038206262c28d897c8feb1ac43fa4d138eda1bd24c2c3890ded26062c8860f12f1040e34c810292ff039c172497b8dee17041a5427985a209e24bcc5f11c8d25863128d12887b10f413d47df8fe21d723bbc1eb1b49157678482f31cf1040e08189810a2a25f2081c5071c4217a4304860512c226142ae897903f2040c2b1c4c5098e19e42508d630db1040e4c2897f07a635d42b184c90fbe040c3bb82f3061515764c286ef12fe0da44c1897b07a635d43f684c90f0e0c542ce855d0db925fe345865712fe261434686930d2a262c4c089790dc2141c71086ef0b9a1824300836912c226244bd87ed06fa3a9c41689831aea132418886890d7638ec4c64d758cf2127c36a898788420f7a4c1c4c5098e19e418a86d892ff25f4345851b1316181475d89891c4237944c0869712f216a424183690e9a15b44bd897f0626347c36e86bb0d7e1af420f898d130638044c383a9070614bc1f58d749d77146c4c586050bde38846f289810d2e25e4216836906da25ec4b082591d763d644c64ebb8d763aec30686fe9d77197432c87ef0f0e3aec1a54f598c220e0c3324f5787d6329429a88290f56115a7aac169024232ea26ec65d0cae196c34589391d5a0ccc26e833909e21b623a9c75307753d4e16883ba9c531a1c3ad8e2906c53d461ce81b89e9f19ec18f4f4d83ba0e3c6e186f69e970be46e5831f02aa044a3e9c7d30ff93d266cd86f69e4b38f437a4ea58c0e3a92781c5b1054e01d2366c6cd1e490496012801f024a3c0a07dc12f01ab03ec07c868880fb01f406a809a9e8f00940e18e529d7b035c0df81ec821712dc074810a8eb70bfc13683628ea3054c0894005800a0252388c025004205da322c15901ae3a1a321c6450c86179a237c6a90ae511a6234846e8437010c01981ef1d7a086c3ad87510e22165c0fe4f45884a108c0398071068e1a7c36a4f4385da093c12886dc9e83106c1ff4f3f8cd619e42644f3d8c663cee1d287049d7b00cc2c985911d793ce607b871c9e6f3bec089869f01e53cd603982ec9e6737347368f318bda3cbe34886e89e5b1824765475988c602e22b2c56507bd03f607e86888e6b03a4084472382121cec3fc41fb8482088a029c4c102250146028804f00a607ec3ac87350e463cae083800901253ca6271812e9e4f1a6c2b64f258d8e1a22791c0f102253c86280812e9e3f3b8c0844f1d80fe026a78dc7590e691c9e03b80a7012a3b0c3934f19820e1cec0914f1780fa035405b4e9d9b36375474e4f158f221e3c6db8d9b1d39199632f87ef0f0e20a474e465f8cbe1994789c6f71e2336e41a5408181023c3e070809a9e1b09241084f0b8496083a784c2f306760c1a743c03d1d0d3c1e03d80a69e0b12d40844f03983613aa080c10100553c0612d82a2902310544084eff83de07ea141c283041d3bf615880d905c902f61b180bd06bd3be61328ef91d893bee0ab81189df319cc1b14ef781ba027a77ac14d02611cee397873a9de701fc0b84ef1810a05c2777c0d5013d316e0d28c5a9ddb1a941b482f90dda174c1b14eeb820a0c2276fc3871dbd3ba61b2830102653b9e1d082691caa3b9633d83649dc71c8439944f59c2e13d2770c0ff094e008c0b84edf82421ae476c44f58f8213d276ec6990da93b16304836b0dd9025e76280969db703dc0964ed986760bcc1994ed78716095c7454ed58bb60d92769c25b099d1aae35586889da318b436283f70b0d157e0fc86950abd3b3e1ce8e6a9d9b171c1a84ecb8d4a1bb2764c6990db13b1e0fc83069d7f1aec28386d48e1b39742f345c98e1a17221aec7030e0a19ec1ae4e238c5a388a680c69b1a013aee1bd87029d6f1aec381480581462012539c61f14e53ac60a5812a9d4b082c2b64e9f84320a8240cc62110313a3e2c785889d17028c31082a29d0b07dc3944e8182421ae47424e7f85ee0d3273ec151026139e63bb86689ce30914114435d8bb60d72737c4c9098e1a9c1ef4e698b8e144a72fc2c70775396e1ab81729c3b14ec70e4e53829a04aa728c20b1c93181c2b94e4186ae0eaa71ac2f90d1102f613483ae810f021c05e4e3384ca3282716c26d1c5309bc7314e2582b201d2680c6bd1a01388e1fb84669c3b0e3c7384e198d8218ac37f4e139cbe1372701c58f07ce161a680c59f0b17161c2c585cb0c5e340470182228edb1db43744e0b8c5e161a701c1f10ad938061e383f89bff1ba474c834c9bf31274262426b83223332055c26b01560afa6f8c3df098937b6079830f02211e361ec878d00a9379e30286a10dd515ae2d5856a9bb7) (ReplayFast.packedGroup 6 0x392e0118e4aa0570e7c81547b580aa1ed423e504180da01c40f64a4da08a4104526459b8822166a4c0c24920711f4e2c88b0e8abf17ac2c889810fa6157a3d1c7a30ff504b60a8812ca093365c823c0e303d9411616882c714f5410e024804703ad41061678a20a07f3d940398421041a15b281ec5f104f540ee24c876ea07303641774f658ae63d94106503785b6334a73ac6351ce940d61c4897ea06709a41cf8364a06301fc04e4f0b85f240c40788dcb1e160c82818c2f91e96083c037824b02260c82817c33105421dac3be4f4f8cd63d3a556c37d07122ab2816c58f0c7d40ae1348ca0a05302b4234502781de04b22e4c621058e095c2e44e8b8d66366c6ea86f70b823a5a573c61515cd080e10181f48b9310bc2e48e8aa04b00943ad50238c220b446cf45f7858e095c2fb502184b60aac74c8e96a03f1ba440a8dd507061acc74b85c10ed9407629981690df61be42e085bf0cc2133a80dc41b07f13a361678e8c804b008401281708fbf0b2412b87df04f51db63b686f69d6b123c75a50198b221c3a781c5af1e053e8e2f690189c2b04fc7d1479d88161e726bac13f1c2904560aa8114897b12f46ba4ffb882e0f724c1c69f130530763728c1c879f01341e74dd18d6637426f0c0c11bc138fe2f68e3e95cf17b4573473d81da1cf27dac07b1f693d5e29c8ffa9ea314e47a8412580c60492758c0ef1d61197e30e8f568b7b16f432f480b8b9a202a4bfc61112fd402e209900a95ab012456a4fb9882a3ee213ec13d04f91c9e06087268c8b094c322410b827a042a2b2c4250ac9118620d84608ad310742b4405382ae014a7f1c2471fc53bfe1178efe9ee317347b848038c32200a77cc36b1df10a0e12482828ff304dc3fc42018d5e0802112c24304490c5e01c83168faf093c3eb4f6b82a63c8a728c4151ed538063548e5097ab105470045cf882e2f52067c5cf019d15fe20a857e993700ec64d4dd1872a37447134dab8a9a36ac72c5015859e4052803c2cf0af63cc217ec2fd200d40663b6897ea02f0b3c6cf4f6d82863db280ac37f0ea62e1a809c1dd077940462da85bb1e25130e1ef802301310386070809e897f12fc2618688a01f010409e81f6a01b189c176464f8c4e193c782c5d108d903ae075814303063c12805c14909f1001e01a879903ee001c1ec4fa389723e8a804c0e11e3937862228726811b09446f0408b811a022c2f3457d81ce094432482e8886b023421a44618afa11841fd500785f600aa2b4c56907bd07ee0f881fa95ab053456a479d8f3a0f6271ac6e51c690e9631983a50e0d401606c80889c7f0b446dd8e3f0c812b9e167863e941319c433c86d888a713a435f845309cd280e5738a090a52280a573c52d0a622b9a801c15303d90b063008e2085730b042ed82b8a00318541514fff8d321bba7fec8251b6e39fa7fdcf510e8e20b46f14ff78a723fda1f0c5530a9e0f827fcc0d71a793fde7678f510e8a20aa7fac0dd00fe026239ac1370e691c667ed846887930f747ed83c908cd166e38c859a81ff0fe47db83fc81fb03fc07e4ff3888606347f8c077018202521e2c3c51fad3fbe037806b03d903d607a80949fdb106403a4feb882e118c1fc44f79c2e1f0427b45878d7a161a7f4c18f03d93f9e09187410f8613da149ce170e9e079a144c2890ba60a4a364c6c90d113f960ad847e8f3b1e742794fe38b02089a7f0c42107c13f7e20d83fc9fbb037404d4fdb878e10541ee4fd980f202527ebc40307d91cf609c81910e7a048a7eac25300e93f4e12283469fa317442384fcf837a3b6a7e6c0770182029a7e5c5a90bfe19327e4c41907f13f1e07b812e9f8b09346fd4fc388fa1ecc3d787990e4a0f6400680a69f83004c00d80749f7f004400c80749f7b03cc0894fbb888a0252708c3c907bd002600480948633044470880f2861f1afc35e83fc822b045418783190d113ee61e3881107f23ede31685889ecf0c5464c424184823d9a7dac1a5053202926e9c1cd1ba5014e07880529f671a8c3774fb182a23b6a4a9c9530a5e257a23fc03701ba01d204bc409018e110403b809708fd117e22f84650bcd2e1e1bf8b869f5f0e0c12c8e9c9b3f1acc1c4833b1b3d3cb61b68f2c87c70f2c1f14fad8bfe1d323b4c7690a3e145c28d89b684fb135c091427784ee16ec13e4fab81d6060c7d4c143096a3db67b6810883ff08bc0f781fe9f4f094c125856c8997127427e869d09951c8e09b80e90352060c3914fa58e7604227d1c1891c2b079c70a81089bc3039c6f04fa1806a102c70b4f9f8d4a1a84108428b85160a4406f809a9f3b00ec01b829097572ee41db8baa9e1b153c2aa8f0c9f37052c0778112916707bc4594f2b83ee1c4c38f872f1e552ce6018803516713e6606c82b105d91cfe39f812297af19246cc4b3d97ae12dc59e4f97829a07140f64f7180c23dc27cac15302313e4e09e84d511bf048c46f84f29f2303c408b4f8f8cee19bc36b4f6f82963dba07ac0f503cd3dee33786090dd52d862a785551ef52cbe5b38b61060a2cba7c6c46307f53e2e33b868309d53e26056846c9f0f153c2aa824d04211f465ec84b717cd1c663e887188fc70bdc1be870f04b61f8c6db834a88531adc1c2870f043210a241cc837107201d27c2c41d07bd3dde01c8f769f07055408c4f81904a36dc1a64f7f8a9e)))) (q (q (ReplayFast.packedGroup 6 0x39b4414876304f7062c13d4e0fa096181c2cf81fb1e4d1c9e26984d719a1170622184510e4d0ed61da8d6488bb105c707849308ba179a152c04d1fd90a7e15285c1053d0e4630d8390a16f1ac485b4dab8c2e09642fe8daa86a30b1c6a541758a56126c85b8ecd06a220940ba50f38cae1bda80fc6b10a721bf2715c6b51c550d3e1c1852b0d62126c0b38513216e0d3a727c54b0be6393c1554f118d1a407a47fc38311fe43cc32e8f10a1e71bdc32b88fe97270e544bf4b598bda1ba237cc70b10561f3c75383830df10e461c88b9304322d641504f498d3e07ec1118245063d0bfe126820e84db0bfc1368364980302446004e6d8c3e3a24736878f0cae3d223f9c257058e1fca878c273162938ae30c8e2aa00f0e1480350ef8c3e0e3437e50ed8d3e00ec01c8322845f010c11745c987161722875c49b02d2144a0ddc1bb0a2543a633385129cdb36ec7368e8883771f3c3a381ba8fc3106c1fd44ef8c2a1f8401f84eea12735342ad8d18a0ef036415690929ff306fc7fc4f35829a13aa166c2cd1c2d391e72388289cd70e24735428f82e63c74132828e9e03037c78e4e9b84ae36a237cc6fb0df2170474d4e2784b641da5a0c2f71682389a277c25b059e0aac27782a29c5f164440147ef9e6a039c24947e1859e18542f5854b06fe096c155881d102a207c3b587d90fde37543cb8e2f1e02423c82687e107760efc11a80c70896165c78381451d0925ee359897a9cbf397c6dd50e7808a010c853470387461c0a400c2591001439640e87d915cd438e283869d0db14386038806f0b661b722b5c69b0c4a1aec2b550df88320ff273dc2cf1cf53aa635f86da8ad717fc2d48fcb16e615ac3258ea90dad437607182ee9dc73b8c39a4179810a05e286dc61105a23d327eac4251fa943660598e751bae12141fe500d8a02151a550c6b313090fbe1f78468935b2a8428e89ac91670e3c4d9422f845e22ca802c077014902ee06c9005201a02ea86bc6990dd543560a98c8aa1a70ed46ae408f84d2023a137c09d206209bc1b150d18c52098416d90d08007237c00184f4a1a342ac15e4e99898e127c1ef46639d321fb2120ce37048216221ccc3990cc53ed60628fb4824b016c09250a78d5e429a2fac6930be9191602386449d7f1a7475f4dfb9bf601d40238468a19f182468150cd8d860e9e37f83a70e05432e302856ca19312cc65550c78166375a78cc0e91e3143166db90c384b60d2a73dc5ef1cf543064bb8f2d134142fe1e383de9d9b36dc7268ecca17b184431e470d8c4e1c3246fc13d11bd11e623c8456866f010c02083369d9b3b3428946ef8c3e096c3f746a58d4a1bba85dc4890a8942e627d853ea03b163c3a646638cc636e480e50b79d4e20b43c4870b093614ac37e85bf0a2542d627586c50afd42ce3008b1aa163187429786fc8d53187c354497b85ee0e544bd44ad895e12b465542858d8a18bc2c4427f84fe0a142f346a98c3a299a102c5ff0d520812857c0f902653e8e3088fa29e97093c706432585f20c940788f4a8b1737247ed858aa15b09646e84e03885618f47018456a15701f414642678572091c1334dbf829e04ba2e3c3691942174c73c45c38b8e170c5a08dbea0c70e4c17b816920c542a66e787f49fbb01fc7ee4f13872e187c12d8f128fe3058c1cc8f810ded1886310842b0fe141de2179076a14f185c72b50a581c2413c32850a39f5e1d72850c6010dd5409e2fe9026840b15b41024e9f84ae0b1c74f50278c3a10ac3324e5f9cda397a0a5c14b204d427e1c6876c9daf0b1c76b47f38a9a186c10c87f292f7404480f476d8c3e1bda334c6110bda1db22e2c5bd0cd22e74753882712f516f62e285bc811f02c4047509d98ce0684685509b9ada42666b384b7194d425e2fd876ca12b106c27444a389d613a425183faa127090c1724e778dc618cc73b4f3580da3cd2848cd6f18ce06cc665508ba1160d926eec4971bb94136167904c87cb107c1f2508f859e1854320456d807a00ec2b94205840a15b2834c5fb1b760b1c12b9069103942362a68619085e1fba72fc3851cbd416e39887b29bbf095c163905a9bbb0df417b86b91bba377c374508b84ca0de2837c16320dd0d861b2836105f20de2844c3850205421e20882929e431434790508583ba06e2841c10511a94206134839f06c141fe17c9032a0fb0514149507b808600fc15250798ce619ec36d4e999d3236ea83bc6210fdd41d6025804d0b19404e1c390128fef08643fb505f859e417a7a9cdbb1cda3d4a07ac079019205f407a507382ce41ba079c0f3022d41c6393827aa0df0df473f506d8e7a0ef21a7c5c7069d41ae0e081eca0d31d8c13d4e8f8c2a1dac3ec87f71d1e25e2833c76b0fb20a8431f8e8f842e3a3a3a9c25b059e1d4c1a5420385f6080a832c62b0d821622831c7c90f9e2e7475385c506a1098e20f83dc8407098c101506185a20efa144c03b006e0a2221cc4390c8115b6237856d08420f7282fc38b20bb07741df505b812217f413d5059870a0efa82bc06f00d20b92632c24f05c927c650982cf13e1311e6328cc90342311a632c19d0332319282ac1551e45414e13282f906ce0d8a719c3671c6539ee3098e7aa0a31afc2754291851601fc148504f81be027a826c6150c7d412e2cf90458d7a1622102c205005540fe7b2903f07b9) (q (ReplayFast.packedGroup 6 0xca41178bb90bbe1a142a785cd0aa21554337832d1732089c6f782471c120c7c5c58bc7144a2a4c54d8a7f0ab2198a194c22f06762ee216cc0490096100214ccb6316860cb45b342979d621002140c5510aaa0a54115828107522e6c10c822f17760b6419490c30f0e1d8c14b8b0f1ef629244f28ddf15b10a5e2a88555052a08ac14083a91736153c10c8b0520420b62140c22f0bbe1a142a8829705320d8c288821913ca0a041439053152e0cec5b3818516310a0614c82970d0a177c1b182810a2208642a8854f160a0a54235822f0cde415c1738a4905362a5c1b4832309f20cb42a8893b045e19dc2e6866f0dae1b64781857d2216037c06c8c1715b203bc58944f98aa2153c10c8b05161e1a3472f8a4885370cec0fc8b88853315442aa829504560a645cd835717310a6614b8295045e1544235821912760b2c1d78a1113ca2eec0ee832d16fa2d440a69046852f0a5411785510a2211ac10c893b052e0b2c1d79103175a3d8414c8b28852f15442a78219160a0a5411785df0d0a0d8c1b283af052e2ea45b2832d06762d2c54b81c506ce0da45bb8a49161e27940be9110852f15442a78219160a08bc14d8297058e29247bd9053161e2a5c19d8b6709f22ef2288c5510aaa0a541158ba489f314447274401969e0cb45cc42d9935a086452d42cd8a9e154453b8a7b0b2229c2117c22f059a0b642838bd280e701c4039834685b30f845e942cd880208bc2e682cd0baa1934140864b01ce093c33b8f450a9e2f4c0ae82d912651006200822f17a51006166822f0baa173420084230c9510060ae8401059a08bc2ea85cd0aa215542a9866f0c961934376824f01ce089c7e08fbf054e00ac152893d174a15d45ee44ab859640ca235c93d0432230a166c2cd16c20c4c5e54401845e2fb216ccbed17b2156c5c842cd859a15442aa824f044e08bc33b86850cfa153c3378bd30a1614041e78bed17b22e445d28bdd0aea156c58242cd845e19dc2ea85df0a9e17342a8855317da2f645c88bb50ab624c45848b050c760b441678bd317c2291c538815d1e8a0b647028ba5057a15d47c68bdc859705ac0b68e42845f2f2c12982cb1eea0d1c2a785511b3210947bf8f7d1d0e1b4c341831506e208bc3eb8b1c845f0b2c7bf8f7d04a63dd47438347062a0c4c181854f0aa2366421284010da615541138b91059a2f845da8b3901a62f9c5d28b3f02860b4411742cd85963dfc7be82531eea3a1c369868306e21f4457c42cb8da60b2c5eb82cd0cee17542ee86830aa20124023804d127a11ac27689111d2624a2166c5510aaa094c1138ba5059a13e42a785550596194416d855104a6089c88a85af0da6154c2558fe10fa2163c48f8a4115e63f443c18345151d194627c85af0da6153c2a984ab1fc22dd227cc2cb17ae16bc36982530cee19bc01c89070a8d0b361658bd70da60b3425bc0e30a8d12ae341854f0aa612da166c5510b5e094c341854f0aa6383416684ab096f0f7c1b844ab84322bd2166c6d30a9e154c2548fe10fa10b2e2d786d30aa2155412982270baa1a0c2a785cd0aa6194458d849107be1f8425587b91c1a0dc416582cd0432153c2a985af0baa0f7c34182530b9a194424885510aaa089c3698b1b0fc212ac3dc8e0d06e21f4457a42cd8a9e154c2d785d507be1a0c12985cd0ca212442a88555044e1b4c58d87e109561ee4706837116e90b2e59c8ba3172a2e7c5d08b33081601140a184b714d213e416582cd0f811ee62a88049127a230c7c5821912522e8c5a484d7174112ae2a785530b5e17541ef868304a6173432884910bbe2e9c70683710da6163c2a887b91d6a0d1c781893312761f94453891f1d761adc25588e48f73153c2a985af0baa0f7c34182530b9a194424885df174e38341b885510aaa089c15d82bd16361f8436986770d0a19bc03183450fd61ee47c390d1167a2f941d581cd016204025f2c5df0d0a0e7c69e8362967b177c2ea82bb06de0e7c5019101167a2f92868c5cd21a144562ea85df0b9a0b7c15e80db0ca12f5e2a78551084a2f5a5bac7d114d12c765f08b1d17b22dd43e8c7d1167d2dd62208ac8962b2c545bb827316e92d765b28b67076e2d72889ca9b0a3e2682888c68d20d143c61db90f116e90b96032806105c9443e5d48b8904e62c625c7c7a107d92cde5c78bbb060a2cda886c5d50b9a1932885c4c107c12d5e0a681ec96ab15ec15547d38fa62c2a589cb1316ae11045aa51099dde0af2883cb91176a09cc58e4f7d8a9e1544036c06d00d616ca3f0c5510aa61f821f0c41f07c12e0e7be8b82a20b2bc42948ae097d303bc60b4bab97562dea140c54f0aaa0a04124820e884f1b642138be8a2072eec5d683b716f9420e8418864a203275487fc51d159143f62808edc982b43f466f8185182943f60bf818b181143ee87d8c9103162fea87dc18921f5349e6938d5704e630da87dc18d18291d9e3af8766a1170e341678d4a86bf422c1af4f058b963c1267fc039006e00ec64b8c19030e33fa87cc1f9020a325a87bc6070b3e3c9a87ac2c705a222e27f6c4fd0da93f462d785b100e936362e58fd098eb31d422a8d8c9b2336446c7844f18ed197e215865e8d8318ac36090749d3717ec74d4fc580763f121fcc4191e52138c01383f89d43095c7504e6d8d660e245ad476d8bf60e343b682c704ae) (ReplayFast.packedGroup 6 0x1d1e465836911b11cb601b803d187236142208d928d4f00ec01e86a70bfe15ca390c54b1bd514462c185108e271f3c3a386a1870e4212328c7e5125919360d681a51981177e62e81a91881177601c803d0d3e43b434384cc8afb0e1c799457599b6316c65f45119a7614422aac68f1bb9137626e87c88aa723944328039002600442a8c16702ee3212288c91f10ca148c480450d8d36392227cc3d70122308226bc09107ae30b2255c369181511ae46d842711c5113e1b38c0a884f1a84865440184c218247ce43e18096011c2f282c38bb20b0a1bbc415217d0c060b5830120650cae1c7838114b50ca637086e506e50c8634f898f0cd61a6434e869b06e626c44d389ab065626bc798881d1d460ca44d9880d1c320c844d289ad1c5e26a2195cf5d13660ca634e89a71ade0c8429589a886431a7c338866b0a02139c2758d6d18f23dbc84c431b88e614fa17fc2ff1afe113c6be42ff88aa11446bd4287850e413a16ccf1d03a1083e06c820e85af1c4c761817d1fb10a06231857e844f0a0411342cb826e3c6215ec7210125089e1138bd2857704f426b84f48533147428f8aba852f107c1ef42818a0e0f82117c14d1f9d089e2a78553130d089609e8fe68427062c09c81e6841f0ac46e941cf82b241aa0bcc0d71bf9040606881e6818b370c72c40af808e012c161407b80f60c8419583b1174a02bc5da407b850601ec06282810cee08bc871810114fa29942908a68820308bc33b866f0db21b5c12885cd054e438c0579115100e252449085211205031611786770a9e154433784270dad02be2a885550486089a03dc22f0baa177c0628299042601ec1d581cf06520af203dc07b018a0a641098357015e040411785df0baa2e9c342820f057605e44d089f302ca2dc20bcc5df0baa2e9c15d822f0a9e15541b382d702f22efc11282ff05b105e611786850a9e155433782971706089417f817906463ac41654297845e19dc33782970db208940bc815b0a0204c416542d78a3e25da0bcc3b70bbe175411282bd1dde08bc342866f0a9e155417f8323174e0b44878817901ae054c7e88a14859711ac5ca42bb8d0a12aa14cc58f052d083e87688d482030a0c0578a9b128e177c2ea80c5174e01ec11785510aaa0404107835705960aec15f9103044e035c03781ec841f0d9c52789eb045e17542ef86850a9e15442aa866f2066285c0ee8179064637bc10782bd00d601bc77781ed166105e618d8eb102f23bbc58a821181ae400a0bcc5d50bbe15442aa82bd044e01ac03781ed16ba2d1c0d28b2282030a0c4f580af1536251c2ef85d5018a2e9c03d822f0d0a17343378ab506ea0404191828d1eee05e41d58a1702c62daa0bcc5df0baa031414180af153608bc342866f00f6251c0808323156a27ac0e782bd02f20aea0e7c225052d05e62ef85d5018a2e9c11781cf02ce0842080c5df0baa2e9c34186850aa215542a98def06360af415d83ab0162073c0e68100815f15442aa85df0baa031416b82bd044e01bc035807b05060c0c0bc8299015e0bcc1bb81ed0d6e0cec2ef85d5018a0af410b8283045e153c5928b790662064c3bc8a171eb6283216bc07b05060314181817905320de416b8303045e2e142c7822f0cee19bc7b881ed0a1a1b6a1bbc55113ca059450842d786060a0c03d8379060608bc19d85df0b9a2efc7c390aa82f302bc0b08303050601ec2ef868506ca0dca057c3030bbe17540628ba7050601ec1178551015e0a6415d82bf16d637bc0bc8b3685330e7c1b940af8606177c2ea80c5174e08bc2a88555015e3dbc10882bd044e01bc645833b16cd08460bc8b6b056a0a620bcc0390aaa154c04280f1005502be18180c5050601ec2a7855502f202bc0378211080105e6181822f0baa177c2a882bf057a37bc16b40af8bbe17540628ba7050601ec1178179015e0dda0bcc551025605e401d8def1c86021414c4179966e2cbc1ab817886ef3c5c18185d50bbe153c2a885550026007c05b806b044e084440582bb165e0d5c1bb40af86060314141807b0baa177c2a880af080237bc15d822f06e607b41ab8b5c88030c0c141807b045e2cdc16bcb2f059b0d5c1b9429b82d2059c4af42138baa177c15d822517a10316140854f0baa17342aa80c504260bfc3268a4d059a2ec2109c281018a084c2a88555045608bc342866f06460b5c200829b175a2e541d781c508d70cb45a5429b9442100446088c3149a0a6c8834401845e2e1216bca211182230c1178ba9221e29345c2829b82a603747e8910c842728842a78a71045e1554109829b14ad03162008281050629f42a88555045601ec117827106ce263452b833b17762ea45cb83af06ae08c45b3846b169a05fc7998b79038e2c940628fb50e5a0b5a235c1c51ede2de40bd8b3488030a041418a7d0a9e29c42f9868d14b60bdc6ff816713190ca60e38b84864308bc5e042d9a212443a14bc22f1f1d0a0e2e6866f0dd508962a88555048e089a03dc66f0b9a0a045e286ed045e2ee403d833b045e444c34285df06c62ee416c85510cde43b418f8321059637bc14b407b865210045a7822f17720b642a785510aaa0eac0c781cb038a073c5b48bab16f62c9c03d822501862e6405287290eaa0a0c5498a9b14fe3c343468b8b0cc63bfa141c6850a9e155433790ed063e0c841418be88803))) (q (ReplayFast.packedGroup 6 0xb3c12a4141840a01dc4a08255059e081403b894104aa0ab40308039007600f403282ed071a327c1b688d302820c1445183bb0a1a1e5449787d90bd6424c256436d806e0ab4030806500ee0bb46118039193e0954102894121161bcc01d869f0752372c1ab885f04eb06046724141840a01dc4a082550c3e0ab40308037007a019413882570be207e4174892f1a9a308c5d9869b021a1ff447e843b1b51043601d803d0ada15c42f4902c812b0bd4789407784aa1a041c6836d04ae187c16386b3213e20a43b582a120f63a84416879704e20ab41728039006e00b401d803d1a32327c6a68c23176636841df823904ea030403b8141030e36b421d80950e3e1cc43aa81f7021a0f540ff468186da0954163838d0c3e081435386af0d0218042138271055a0b9401d89251a3207e449546818c6e24dc3e082a90bee085c3ae891d0d011a9e12a836d04e20ab417282c7071a18dc1028da1213e20a441687630f2e17dc1df87c1084e15762ae8852889f228c30182a686db095430f82051092228c301836d04aa187c10280370076238c132844f051a225c469455d8072076c1db8cff060a327a1b6c25b1ba1095610282ad117609542ae87e506da1a9c44147e58c023b2a353c205055a22ec12a855d04e20b941b488ab215a081415688bb0c3a42cc457455d84aa0ab410288bb117218442a888830d4e0da42ae46a7855a081445d82550aa2220c45c86110d3e00e401d8dcb0abb42b44554551855a0184032836d05da0a2212ac2ad04aa22e44548205117600e42a8855d11621a9c653455d8c02340a2a8c2ad04aa22e445482051176018c030806500ce154444188390aba0b04458455d855a109c2ae88b48aa30ab412a88b9040a22ec1b585510fca22c22a8c2ad00c2019c0328063107222ac45480390026004408285508fcb081415682c11175095631b82ad1152081445d8427116a018401d806505da095444181f905a2346212ac2ad00c2019431b82ed040a22ec30880370076182467e828d115609546e844bb8b1e156c36d84f109751a9e08288368a4f0ab41cd88828a430bb41464205840a160c29085268b8b1c245ac42058a3e210202bc0570026004400b86a7040915ce30f82c71b3d14463b98f0889af08647364499807a120c154892a88030bcc39043d78d3615c2156c2ad0a2200f41eb84990fca380422784010b8a250449788e30d6640d42a5869305ee232a258c68f16b1100624c83d706da100224cc4b107ae0ab428884990d261a3c26b846b09560be43e090ed0a470ce443944d78a220e248568e8b0c22187430b87fb0f8215cc4008909125a24ac2d1874c8933144425885c507ae1acc15684d710be109c2558853107a152c12c849889af12c42e284d70a4521ce1c482d11d7240d226bc511055a0f5c43984270956236c26b88d690e70e24405c6b304b216f424cc4991681135e01b803d09ad171628b82ac89630ab440583d70956222417b82ad084e226c349851107121acc24c85c4892b3ae437d43d787ae0ab424a88730a4212c2439c49510e6125429082ac911b2344082885a90e7144446387b911f112c63f2888c895b184431f449587ae21cc1eb84b1092a230c4a084ad0559232e81d8824918719441eb84b111420ab424a84ad8d26152c2888039007a1acc1c482f31c76209c2568b9c90e7221c46986518c12435a258c7e51092228a1ebc49507ae07e415686930a96018c03283470961157601c803b21f112c61568511007200ec01e86b30676157464984b11a350f5e138849500c2019432882ef11a20b4446382ad007a0f5c6a646518ca2234c424c60121ad19461568521118d12561568511007600f424a88cd084e120c34d85710a1a234c468858f110e1a3c3088da4892b144401b803b092a212444d865104c21844439892f0c120a3444bc2c51b3d21ce28887b98f723cc2424c2ad084e1434405c88d0a42228a24ac511092a202c21390230f81202e15688f310a600e401b810501222fea400c5e90c0223cc138851100c200dc01e806505de24b430882d10c82182e6a68441184515ce288803b007a109c34d85710f82163c3f54495807600f46de881d0fb21254400869b0c1615ca400c4950a22408c496460b8dce09c41568511007600f4305869b0ae214842c787eb11f1125601e848309291fae30889788a1b00ec01e850c8a470ab447e852310bd0ab62c182ac892b14441c485fb1b7a1a4440d8495127224ac73687e1842e0aa23ebc2c519a51f0601e892f09062502156c2ad0a2200ec01e891509061a6c48c85710ae6163c30388970e8f18444bc860d9c7a40d2156c2ad0b061834155891a8a4f149c424460d91ce212428890d70c0224643088609112e00e401b803b012230645fd81f9030620043a343718d7a168c36a42ad8f820ce401c803d055a141c5048370855b20546cd85110d662614288860d0c22187430b8919120a245c15485a30912192c32985d1055a11b23e0c5830f811f4645082a911391f0640a8d9b0a221acc3e088970fca24641c48e3a8f8320543e086950d1a1f4448d47c18a221acc40f8797102a37543e087d11236249c46c88490712404c84b8b5510e618741628cd312091f466ea87ed0e8f232c46c874718151f0640d877303f20bcc183456f8bfe15ba3dcc8151b3640d2328c6511135) (q (ReplayFast.packedGroup 6 0x372c0f68011055a02d41b382e500ca019c41c8831108a0e140518c6118b231141ab819118a505060b88254812b1aec381402d802e1a7c04a8077055a00e401b803b128e22ec47e8141005a372c1b388a310be17f412b82c70122377c58b875d0c4224340fc86bb1cc107e604a88fd002e00b434f80390076372c1b388a310be024415688bb058e05040318061006e21fc0f681dd181d00b60fc809511c601941568015044622ec03b8947051224dc832859f055200b44a041f9812a0ab445d82cf058e113c4a04141802e07e404a803d1c0200b44a08603028107e615682e482830254153402d812a0ab445d82cf0c6e0ab4030806505da025403b8947125e18dc0328067005a16cc315809500ee309c4a3402d812a01941568015044622ec03b894720ca24dc2c882191a55005e016858f002e00ec01e814107ae23ca0a0c01703f223e415688ad059e00b4030806505da109a016c1f9002e23e40a08017005a025447e90e51e6105061568017115902e646e859111b5005e0fc82ad00c200dc01e80650282005c176860a802f11ac00b81f91216050415688af00c2019c249843b00ca0b2431d88930e5a386405c414188d6005c0fc890b055a22bc167806103f20ab403282ed08d607e403080670926354a05cc50d0b65005e21d8017055a07e424188b908ea184c04a88bb0bf200b400a8065017220743ec863d0b1e0d2205cc5f91e5d005e15681f9090622e423a806100ce11ac2498011017200dc00b803d07f60504253848108aa11146184481855a07e424188b908ea0184033846b0926004405c8480894f00dc2228c2e86171bfc2e5830a8907120c0fc80950a362502241c06100ce07e4235849308ea07e4156806100ca0bb41678d52890300dc01e8c6d088a2fca235c823087701dc0fc8945012a251c15688c1005a3cc440e87d915ce163c030806505da00ec01e843b07ae24c221dc077055a230404a89471e6220743ec8ae7059e109e01d803d212500b615688a9084e01dc46a843b070a019400a82230c62063c0fc88d1059e0254469802d0d76398446284ef0512233482588ce887723240088061055a02e40fc88d111520b3c03282ed00ee235400b806718c638646ab845507f63542213c1f911a20ab445482cf00c201941768011016a21b421388c90146318a213c07711aa203403b86bb11a907e6213809503f2234c15688a9007a120c2d188cd054e233c34686030c8e186c463888704ae0b1c8348e4f08763532213c09503f2109c15688a9054e180c1728887058e3562213c1f9055a22a404a803b007a163c21388cd054e180c1728887058e424a213c03b007a15ba0fcc095055a00f42418427117624bc34a82a70c06228c2fb81f90a221d82213c077084e3d742404427807a00e4265869d090601dc156806300c2005400b806500ce088c1a382a907fa109c235877f126511ae03280950d760a9c3d486030b1e01941568015044618dc235870108521262235c065055a005411184290fa1109e03282ad002a088c154803d0906025401d88b5116e2fac153860311050f561568883051222721c8c2ad21ea0b3c441436d830e05ec601434984464192185c2ad00c200dc01d80650bb6189429042ff8dd618241b7428984b60e4212ac039006e2f8a102c6951d8d0256424809482830bfc6368c6f089a31aa04ac1410b06109c03b8061002e01940338095123e239c48c86bb101a38644828493122e0fec2d984750b2243f46c583eb122502560a08077055a01840328205118224044a2886504aa229c17482c90129095603b82050aa23d648418552840b160c2138013002e019403386bb1c3216cc87e84a70d76347c34c86e10dfe172c2ea86ed0d120c343d64141884e01dc156806300c200540328067126622d447986bb101a24240a0892d092611d470c822305da24ac10c82cf1a510506213807700ca018c03080671eba24ca04ac037007a13e203bc2ad00c2019403b82ed0282109c12a861f071a0254167820504b60a242a88f15077e0eec185855d11990c2e12a820504b60e3430f82ad00c2019403b82ed1d3a1fec01d8095059e00f42f5909320990a26102834904aa0254167838d055a0184032807705da0504213861f0de600ec01e83a91a2e351c14487fb061642b444d430b8bd6156c8264289840a095430f8d9b1f5e149a102c255012a0b3c1c682ad00c2019403b82ed0282187c10286f3007600f414484ab0aa211ac44483a91a2e351c1cd855b1c8d0a2612a8095059e0ab4030806500ee0bb430f830b0512367c1ea430b8616095404a82cf0c3e367c443430b812a095416782ad00c2019403b82ed1a8a095404a82cf055a0184032807705da05042138205007200dc1ea830b08d60db442943d584aa025416782ad00c2019403b82ed007200dc462883b06db327c611908b03020d5c672430b812a095416782ad00c2019403b82ed007600f48498700812b0ab4030806500ee0bb40a0842704aa00ec01e892d012a23842558cfd11a2228438090f5212502560a0842700ee24b434c8255007200f41b688d10d2a2e1c17a87870f0a02542ce87b70ee6198435686b11246216c2658919111a3bac1858339097617d447c436d828201dc12a861f0aa242b44504141828201dc1568061007601941b682ed1a310db610280771282) (ReplayFast.packedGroup 6 0x1d7e3af8bf90306301a3afc185031a320a3aec6990dc2173418c84c88097012c123807481e703cc7c181190d7a43823acc48b090a01d2238c5d10b96011c02684708eab14cc4a947538a5614bc4e3473f840a1f6c6d947318d7e39ca396c9ed02ca2592395cce519ea18ec67d4717836a32ea38ac6bf212a1b52057c5d30b9602ba198c6b30661090635e859f04811c367df8fc102ed0ace1598bc30bcd1aae348897a8d4f32a46664665946214744b74289859e0a22113c689044e13121a3cffd1725091603483468447088c12282470dad10e6308825905a20e0c7d7862b0cca1fec21c469584b223fa340c6170c2229ca189c313041919b61c48bdb1cd5198e16882c714c119863038f2686bb0e8c1ae46598b3e38da31ec1671b890d36333834c8c63185c43b462b84b2184416890a3207912362468f88806700cc28d851f107d188634e85070bf31aec36c4577868638322b0c41d0925111e125834683f30dfc3a940338aee17e401981f921ae182428a888a83f300cc0fc8651112907e61608e211bce18240fc8899111615843ea87dd1b361e9c2238891104640d44524033909218ac6f38621005e00cc16882770ec21e7c2b0851d10a118ae017803311ee0b4413b8de70ec223c43cf85608c5318a47e5462191ee147442c460b8c061c54008874c8bf70b44017803304ed17e647d851d10b915862f585608bd31b746328652888f00bc01a842b0bde11d422345dd83d207ac03a45d79006391465245d5870e0b3c40245838a72048470985828b6716a47d645838a72378a2b0c033006a16442b0457790aa147447a456f8c0e09941b3905304160a422b6ce85014d00460088fd0854b0044152456b802215aa2aec0111bf5156e008870c8aa7004475a455180222b5217ec01105f90236008808c8a4f00447164521802238a2288c011183514360088c1c89fb004460b44f98022201a27ac0110e2d13be0088e5c89db004473144cb80223812015c011005501d60088074897b30a41398d22845308a473882470db912ee280853e8957152c34a82f30edd129e0f4878a89333e7c376448398be06c40cf8cc2890311440d9847d1b5e3f32213c615084d11e60ab8f368427032410941758d6205d21fdc5eb07f510662f98f10811f05b404743e38a5a3a021eac3d507c5041e09b8106816f036c05b405785f2015a009c419002511be060900488d71a7c71a431f8d3e0c7a227c1bf1ec110f60aa81570db910ee34f8f0a884f17c43ef43fb8c1e3a321f6c61308f10c9634f832484f317c413c43d787123a2a1eac67109790f361e38ffa820f03a40834391836604dc07484d9055a1cfa1a5c6bf0d550c8e24e83228693127427e80b48647013402484fd0d7e13b2185c69f06450bb60088fd485cb136439e42d7805e0b5a156c72b0f36029c00683ec84fb03a413e42a78342079a05bc463016d095609e84f483f324fc304889e8283127435f85d6825715dc3368456821b004433c86d51412094c71240b9816618d41cf8dda816b1a7426440778c261f643d584751c05019e072900280cb1afc34e8fec80c7329c0c38c2880c3008c013817680af1a7c1b3831e807b00ec68683b11a0d00ee1db90d28073036c3ac403783963702016c13d0245005e1e68fde802b00440248b2c8027138c794802707f9004600880170d3e0ab401d803d002a22ac01688b508de15c470085ff0026220c45c87ed0b3e1e1c45b87d90c1e0432016c011055a005445582f7006e00b42f9868d1bfe059c41b403780220ab400a837d115500560308015006e1aec008830b1c32222400983d4802b0e1401c82ad005a00dc008801500ca015c46d868d0446018447086151b4a163c83280b880c33d7401b40578072095c163802d055a0054032805700c20aac496822305121262030c017102a207c6ea879706960eec178833921d9015e12b802d0bf6005c02b8f530dd20ce440a90ed1baa0bc41a54057807200b400b865d0d1e1a343a989150672177201cc05706fe00e202bc03b007a005c34f85710b1e11bc2ff8257058e00b42fd801111c2235c30a810d1b4a1ff432c875f087a3a6a01cc02d0072198c01d803d002e1a7c2b8858f08de17fc32e90c30f0e167c751870f126900e601d803d002e1a7c2b8858f058e01840164037802200b400b869f00ee0ab401d803d118223941bf8039114e0b1c01b893100ae15c44a2858f00c318540868da50ffa1974862403980ee005c0318061007a01940338e01126600de016801100ee239415690211181004603b801110ca147c0164011802e1a7c01c803b1b960d9c0a0801107463474009c2ad21ea0e4445040118282005c34f80390076372c1b382ad00c601840328067002220e416388348023005c34f80390076372c1b3814103f2018c009812b00c207b400882ad016a00dc0ee8255110643d468e835717fa1e0445681a5180109560a080170d3e00e401d8dcb06ce07e40ee806100c607b403282ad002a088c01b82cf058e1f4445082191a3a30346448357030233520fcc2ad10d60b1c4334141812a208c00b806100c61a7c01c803b1b9607b4156836705ca004c00881f90282005c156869f007200ec6e5836705ca00dc0ee886b070a09545fa8c1f06ae0db212ac18702fa32741ab8c7c83f3018c009812b002e018434f80390076))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8c756845b08ae0fb440184db09be18e423b8595201e389c846872904be029233bc53f03d615821a7c34f0cee147c58146778a3e2e34572861d155e0e5435986770df91e162cf87851a010d3e1a7851f11472bb455a87cf901a1f3c7539072869f147c1a786f58a3a2a921a7cb8d069e2bac37c880c869f2e3435886110dea2094726834e8ddf0e0c3ec876b04b60b3c84786ef08964002450c20b21ed2036294880c8fff38c43ff904c913f0cec803489d8c5a411244dcd6d199613546b747679bbe1d9c74f40778bde01da095c3eb025522460bf85128c7b059c31e480d82ce387a3edc2ff1ffd19de6dc9072844f19dc113478597aa1f6a3b7c6b905ee2e7237dceed1df51a1e1c18f810df518f685b863c8d0b2244614417b8f0a1dbc609817b17ed061e0c38d048d0733b40bf8d0a8aeb15d40ea45278d0e149a055cd11015517662e885d90c9519be33d86d68c7719c433c86d682472034091863a8c9f33640d48cbc8c8f3d7469d8f428a4f149c1b2446d9d323992113c66f0d0a1a0c113420d84960832218c647086103fe26580fe8427084c44d864e8427189c236864f0b46084a210c4c7083a39ba0a4c4210095050e09e8143029231ea367c0b700463faa364c6cf0d910ed61da8d44833735dc0cd8cd09137106c234489981d2237a44acbef1e0d224e2d286bd07e2382a448c18b1a150f2e1e58f84911b19e426248898c2242a4289488792d6265481189d08d2b17b4308869486870d141a148858ce219e436a45778aee358a3e3c7c72161220e385851281073bbc04e80e1010611b2395c047009a11a2171c2dd05be01d2170c2e105c601d20ebc1d706ae07421a1c34300e919b619d866c87670e644fd4275836a06dc627418184ea327a01dc03b0301061e0c38c9e83030ecc6a0412383021caa004c7490e961ce47618009024506560ca8b8116be06bc5bf42a781860a9a17dce7105f520e633b8838891b189c24644398bde10e21eec41d07b90c4e12583128b5b1afc87e42078b5a081a43fc61520cd09560208254800704f4001412b8c3204aa16bc0c905ad1fce1c287f2832b06540cb81a316d906565e7819516dd0cae1c5832a90ef0e04459483783ae410c07b802a807b00f441b8d4a90db379c1f2486b9aee35841d88d5690cf20340c6863a89db32c40c68c36899b013401584ed078e13323a9c75313b614a44e644ad9c7638f4256486586ee168440848359ede074a400c13f0211198641a880119190bee0fd822b05f60c7a103c2070cc1217e30886b310b73c94320478d8f1a1992420c84119be330c0d48d0e908321040c8819719a11ede3db8c751b21034e65381891a15031e06380d318c52166159808890ab0d5c5f8481d819603346a947d196761f4440e8c8490a70bfc35183728e0b009c1ef42ff85fe0dca381c3a30e061c1433d8ed490a317b42f789c0908b10bc57448419976067467c483f8a0e20f661385cb0bbd20ee6238d0a907319bc7ba86d687670ecc6a54187830e308a41ac801030633623d4c8350f5205fc642417d82fa2f8a41bcd050766350241ac1890f531ea466f4831830230a240ec18718110db628e836c901f09ac66f8cc3034e343231dcc23187218ec619426b84d633cc0cd8cba84d70654135480d993e32cc31d8cac8bbf435c3b444b9993e12e46a641938bbe064c62b81991975201e8498d588c9b0b3c800419383261932402c5a700e920060c4817f18fd1e362c8897086db147c4fe417d8f1a0db40be8bf48fab055c791478d86da31f23b0c07f01e205da031c06318220634646471f8746075a2bacfc703ad10c6128903887fb05447e3419f8c0a3d92002c445000900d60cf8034807f010401f421388d210c41fe41ab80821d8201ac575035631440d88cb4800f06741094005800e001401a81f70e3e11147dd800d0f19001638f80048ec301140218cc4807f010c01f8c4284131ff410483768907120c6348d0d03323332277c0470ec1067e0d587d5033e066c61f430b89de375a127c249049e0c2a3fec04d082a01d23f2c0ed03523e4a15dc04105751f7e0a78fc68fbb0b4416788848fb7181c39dc69b1b911cd63fc873b0e69160e35885828fab32e466d819918a906ae3ea81ab032a069c62047d58aea064c0c88c488fa305f40bd8bfa8c9b06440cb8c4c8bbf1f4432685de8fa3314465a81b319b90e46201844d0721024e77180928f8b1aec34c880f0dd510fe3e28443087e30b23e2cd81088a30ca3dbcd9108a2113463944bd897a351213ac27518451ec617c87b113620df43db8f2d1366259435987c5109226ba3e2c673134619ec71d88290fb21fac2c786d50a0e1f0628a89a68f6f0be43d889b1134614544d38fb3061a18823d8c2f90a36268a1bed08905f20df43d8867b07120e944d947b186fa0be41c3894e8f53060c64847a782d21f146ea8e691b451e7e1688a1a895712ac412479b8a8614fc176c15901ca0bb22a7c54f0c0e179a2b3c51f0a3626ea157c0f11de5000621f8409019a11f43d987b10f323b0c0008fba84ff00c479541f183e20abc21085671936384413f47958df20d3a326c1930c9903ce77d80f28f17059c0ba47859902336c0c38c048f031a642cf82411a0237243168bd48eff0a6c4fa45638d32141c2b1455da05215723b7c18102fa323a3b0c0d900e9) (q (ReplayFast.packedGroup 6 0x90c1c68202818b05d4123814f0a3e015c0b5809104261a043598033184a11241bd820314da29e445e8a75143e14ac2f8849510be147406282990959080e340820314962c343b38ada84071acc10186f710521d8c3b58ddf0fee2b5a109c05702d63094173862d0d7a0864109824394da14ac1c48d4884270e346a4852b15fe084c52242198d7a015c0b585e906f618b413d820304273a3c414839a8407147451a409182ea091c0a7851f00ae05ac61282e7162229f452783850c2a0244587876715bd0246123851f0c5a2c445278adf0106024458b8091085a109a02bce330ade015c1cf82030bd21a043598e3306f61bdc4148ea30ade08641b382fb0425086657f8afd20322bea109c52b0a3a34d410c8ad684072c445858b0f14fa1f4c2f587ff203107ee1c6835083cb122405980b91cea2f7c64a85d8835742ec29f81eb0a1613e410983430ca6176436b824f08ce0c3c013875082d70e7c0598cd302d602e202bce33073e015a0b5cd97048643742ba40578c5a1af483a8e3320a605ac0b681cd00ae1634101830a80af0d9c132862d0d7a41d417c81fb1e92015c145821d068a1d64782414f8a3e091c0ba854d029e06ac12e81e5057e09ee28e8ada84bb0fcc57f41e583ca2a641718a8d0a2a2a1a0f2c1ab10420fcc53c8b0d09ae14ac49c882721dd06ae31682a904f62bfc54c8a790d62126c29590ef104e24e42008e6d160e085c825414f82ea091c28f854d0c2206ac41081e515222a5481a838910521dac75187d9029e29541cf852b1aed053e1678219053e0a8472b80a10b760f9c0a7864083cb05d4123851f0a9a18440f2889719a5079628f84870a9906ae218827b0a9a18440d5901714d906ae316827b0c6e1ac424d852b0355078e307833b05e60b3c1c28429043216542c98b5b205e1df449c825d0ed61e4c14f83b903ca078c2b644878c2214746cf82cf14c510c628e8a86835706ac707837905ce30946a141ab835629bc255903484f718b435e907504f50fce244862705c61cac253860b02320de4041837f98520634653430b87e600aa154c4890c460aa42d186031e0a41dc32942bf873e40dc66980b906f20b746438d5e8533104419f834103ca1ed2141c219070a0bcc19d902e84f70c041cf80b3017218e411081d502da20dc1f9830a848f05d404a851f0a9a091c0ba851f073e2e341c48d76848f147c0ba82470a9a1474568851d14c62e3428e829904f610bc358849b21de20944168e4d0f2e22441418a3485331ac424d8299085e38cc829837b02c21f1a123c51f0a9a147c5c6851d0532091c543427b84f628f2141c38d1d1109ee24d86a914ce1fd41c68257058e20a4412882d0ec639343cb83bf112216e413d4247885e0cec1798e6b0cda209c41287731c9a224432d81890611071e31782be82eb01b44118060814b150c26281c706ee3632030c06102ea0184052851d153d05d628e8aa6814b01b405280610ca205d41418635099e020c12380910a5630da141c01705ce0dfc141851515550a0e12382d1050505d616081750a3a0dfe1738a270cc60a0e2958d56848f145451441ab8c22405a030c06d104601b405280170a3206ac052806d048e018487f81758d3238842838dd90ba218e430c406185ce293428e8ac914ca34c47d9850702ea37641bf853f13063bdc1d48f8500c20a0a123c6091c4243fa0d5c519014a01b40d580178c02005c85941ab814a01b43288167031e0b842438e211a623ecc28381751bb211c43bb853f130607a477b848506ee3e143ac834308da3634030822d0dba3da40e38431070633bc65c8247035630146788ce3080a032c00144878c9a2bba170c52b0f29005e3a6825109121cac2438017094e0b82109c4a70021005e3a684890426121c49284a70022157400b848c8507307c0c28ce280db01b4141851d099f146454e445b87aa116a141c0a50f8a0a0a22dc4c50cee150a141c0a500da0a0c17f8f2d08b614648828af11482059c217849b04b22ab4267445b95c2145455e428385fe116c2b08f2d10920a0a22dc2ff1e5a1464308845b0c79193651f8439157d18f651c8439156d158630e845a85ff1a643ed428395c628ec1c1863c80db029417f8fb3050634c416086a30dc2141c4c183d509920c4418a84bf0dba1af403685610a7d116e0b3842f0a5e116a17fc0a502eb1a8c17f8fb2814b147c37a80a51046147c0ba46398c6a1af483a8638869f1a7c1a746398c6a224c10f85dc802711a400981d087e318b41f885a50b0d087635e85a7043a3eda30cd0c71d6643620bac54d0712059c17b81750a3a2b4210fc21f0b4e41122f4c51d14c5153628e8ade89b7096c1bf864c85c7136c109c48901663c1439584a70426121c17144db89121cac25385070c161ddc00885e888ef147456e434f86861b620a7c47308d103ee0a780fa814b02947ae851f069e228c581434f8dea059c5c6834f15ca1874217845b8df243a4343434f971a1e52052c34f0a3e02945578aa9107e116c79e8a5888b710bc2948ab30c2638644d683eb043238ac3f48eab0636115a052c0a515d61f3c57f40a59e7a063c70c8eb700660dec22d847705120294533447795d2211453a849b02ce14a4769445b95fa0a2453643ed8b1e1cea12fc69b0da902961f586190d6a153424d8529085e20343e587c90f56) (ReplayFast.packedGroup 6 0xa8452f82db145e0b745418dbd067615ea16ec2c502f62b3c1508a5f0862185c56682df05ba23bc34f84f906e110c61cd89f90d663d344dc42a1858a1bcc1cd82950c3e0ebc1508a2f1c66367c54142a18d661db44dc417b873627e40bd88250e120a847988a8285430e6c4fc817b104a1c243598431153e26e486d82ab054228ba218c39b13f205ec4128db708750e6e373843100ae26e219fc84920c22b3a150c56f159501ee03d8ad08513187c3c38ea70ed620b472c82a10fc22b3203dca9f14be096c47688ef11d60bdc74b87871d4e37543b587d9105a1e3c2298acb07362b4c2b58acf059e18542f681f9051201ec26d8ae70c820cfc0a280c30b35114e52f9021153d10c604a8430887741bc4dc443182ea26e2137c6bf0d3a127415d425584aa09bc50a442793d2256c1cc89ae80c3004c776806088373cfc871429b827a03a43fc84b51f49097614d825d136509be299826e880335dc686819d19990fce501852f0a5614cc4ff43f18d36167c303858a879f17bc2fe897287730b3c3cf43b19c96009481f43a78f82268a148c96720462642035c36b00d50a3e1b4902507090926414903480d7409430482651df20a4424c806b04920a3a1c2cde508763bb20eac1d50cc10ade35d83a684a734bc15b82b2802b0194404825300290dbe1d58cf282b3056432140c582b203120a7c159029d03ee0ac80fa86a3056442b434b82b22162159c159056503ce0ac80f283e305640f8434582b20d2a195c15908f10c960ac845c8177056405d431982b2156a045c15901150c5e0ac8e76861f0564235430b82b2117a17dc159063103f60ac80fc85d705647de411582b2045206ac15901a90b8e0ac86cc8113056404442d982b2381a15fc1590bcd0aee0ac8688855317b485e429f8d7e0d3a14cd0351465084e34f82f904250a2e17c80bd204a10ea141c6110c2e2c3213dc9391dbd093e127903882bf14cc0af426f8a5a2c020bdc39d12fd057e2968b02829714ac5034035875a0cac01a814b02f5043e087815e84bb05943bf42558a5614cc502425182b205546f686c8848f14cc29689da83733954081409f870e06e204ec09f209e01ac04e42459b3625fa055c64f032e067465b409d80fa027404f82b9004202aa121c383129d08a63478668802b005440440838a56020a113c3851d3d080e2218202843f18bc10f422389aa0952086c6710219080e066848083c7101415d4001831a00020ccc0e9033235d20b5d0090a8905660ac85070b9a177a0acc5cd21ae19f41138768825330ac69282731a95031625f8fbc815b1a8c6f38df08027004c0b581e302b202b47bc85ac815b004c35f816b03c60564062850103d608740248129038a06f40e18f7909fa19d4339835f01590316009816b018a029435f81e302b20374280821d038a06f47bc898b0cea19c4339869b09ce0d7c728837321362ab4101421d8d7e13a40c384eb009a1c5408642138a1a0d9200ac73100ca050420d8014824f01f416c40c58e6201940938f78815b0dcc5e680c5015905ae0b58213002508661ab836e84271afc2808ec882d7004c0b582130092049c28084530dba0944046841b0bba4032109c1ab002505ae00981e30d7e14040d586d9037a0714339835f06e605aa101cca3030633a20f2cced0306329a0f1c01303af14042a141d5a012018a0c4cc9f031234120d5c5011025061e335867109d5000e0208002814b3dbc35f8e73014906062288c70824b0e243598df51541045e2d28804814b046408b8efb0249004e052801282fb1c0c0ba40ad815a33b20b5cd651ab60ec46a2414f82a6215a070c06b048903160a98318815b20c465340a5812a05d203dc2cf20b100ce35b861b0505004e048801300f600ca041c49b111101ee16086a31bce158c283845a806702440ba8f591092061c28c851d158a28b48118a80802f005c0c5817f1805005e66b8185181d004e048817500260da417c8ebb2056005c13782e70b8e3bb47d981c1064a2fc418b8062802f1a7c762401381223ffc0ba80911eb2004c019801700f607a405283571916053c00b82e70026020c6a584ed071a0312041c08309d902960f48013014a3e540888d310ac6141c0138f850a7d02960a7801705ce06043af8083818a0b3c163852b148501ee0ba801300f60d6c1aa88350fa101ee0ba809100f6004c6ec8f9121f501ee00987d11ede075c6ec81191f0620e40704013810618b4009403382ea02447ac814f00f607ac01f8a4d05ce00cc2e9835b1c423e540c0407b82ea02447ac814f00f60d6c1aa81d503a602b47b7803f149a0b9c0be403f8912180431390b305d6192a019cf59029e1b940c7869902d602941ac81bf037a435c019869908923c146c684850a7a0f3c11486ad007e14745328ad915ba078c54440a58d3207a40c38e211a62158c28383d50eba029477241878a3243fa0b5c62d07e21af483a85dd0b4e0874111889c80f705d40488f5900f6053e0f2816a80f7024400b817501223d6452682e700f637647c8818680f701ec0be8f6f03ae03867b781d30dca1a646ec86fb01e6205c302845e818b14ac50e8a6b2046294a009cef71dde038481880130a8d024602b8823048d015e0ba8247029e015c244872b0c4e0be434f82e30355015e0ba8247029e147c02b816b05ce30940488213018a))) (q (ReplayFast.packedGroup 6 0x3f746ac8c230aca11840c6808b0536063c0d980b718c502fe11583c70a7a35546ab80e50236054c3fe8149039a0a047f58ce5017e1b143f28e73082639442d08d588293355c6318219045603940a987fd045a0f1c026853d1aaa355c5db8f6b01e243542548fdd184600bc0608223082635643cd85651f8a0524230808b00560bf40fa831f06b605da115cd570a7a355426a813d01ca3544202803b193e062c07f8f6b039a12a463188df09e611540078b8f0f7508662878ce4839b03c40df8ef08317063c801403b89aa12d4074803b1eda06cc0c6818a8313341401480fe82bb0f1c7f540ff99ca03f62878d56817f12a46aa84b31a9a3e6c7ed84e8807712d444c4029807605740148c9f0a0e4152014c1db02ba15146ab80bf0052331c07b8f20805300a407f40bf827e0574211803b01fa06240d081cd0fbe331c165810709b21cbc6a8874b009a079c05f8342839b1a7c5db84d10596331c01b84e109ca352c1be82ba81fb0c0c01d80fd01fe331c07b815d0a0236fa0aec1db0a8503fe6a5803b1932327c0c481a101d203fc3fc84d1065e03840398d2d099605746aa827d063a35446a68c790b0a204207fcc9f027e06240d087390e9204046a98d57054e001c6318c23010a3c3a07ec3031aae00a601d8037198e326464f818903422edc0708073039a1fe426884d509b235546a8815d0da61b443658fd3088e03f47dc80ff097215c44038023005213344e741cd807600dc6638c9f027e062439c8749054e001c0c5c29918c500ee0c5803b03b60c0c5f882190ca20b320c5c03b03b62fc472d803b03b62fc41ab8d41028a06240d081cd0396318c6638d57054e1d243a5872f020e327c0c58e191e7a072c6638357065a34b4388822a83171c941d4829508de1d84611418983b606240bf8ce51a8a3d9c0c58c2300760d5c3b041a18342331c0ce8d56854300bc14c41a1831e355c0d081970346318c6728d4b01ee369c04281db10aa05ba03fc07f1fea38cc0bb429980fa308a145c027015909e613c80650b5a1da2144c50120a109e628082790b5e16c42d184bb0a86154436f4279891214fa11bc8490ed107be28081ee840b140475441fd8c661c1a0bec4b509e501860be806081ab035438e41ef809221e2099c0d5026505ee2fb87750409059e163851b20e1049621c803e81b3367c19d8b9305aa049441683470f2e41b205ecdd502d20e041a687a680f70b3c1688a1900f628dc3198f3b05a202f403d8a37059e34cc50c40bd85a227bc1c382cf143201ec51b8035024202f451383a10d4e3b9a05ec52d09361ae4090838705ee05a476687430ef2027c1db833280f70b444b382d100f6289c1c18167068d01ee16889670c6e0a64416879701b201ec05e803481b3004c51189ef0676404a05ec6e505f20d1428c8a2c80f70b444b382d101b2126c03d8a2b0a6a32944128e4d085e144c0b084d10de602f4030c06100ad0366168807b09a2289c4b380d900da27ba06cc2d100f628ac652882512ce0e0c6db81631cfd02f616889ef071e01ec5158ca5105a1e5c4158745104a1c244138ead127214d435886110de6222c44782d505a607740908edf1ea2288c0b082f9017a0da41de8a35068214945ac865b0b06137c1f4840c80f70b444b382cf14320b141708a2719a627bc0b281dd1fed01ae79682e6807f18442f882590c560b446e28279077619041df82390822051416b403580f62b4401f8a831e5a28bc4dc869f03de2b4c01a8ab90c3a1a948508369159e0e2454f806d05a209644fc8f1520b900fe0f78ad300f62b4401f8a9f1eb228bc8118849159d00d603d8ad103de00d403581fb150605ec5658f59145e2b4c811878301b22b3a0fdcf591cf20da43028fb320560a2a0bdc9b900f62b446988519157d0366300901c80d72a7c0f78ad300f62b441c1806b15063cb44dc8a2f02ea27e40ee8dc71baa1e3c19f406b953e00fe18181ef15a626e4009817a806b07bc5698a5f0c3e00d4567803f202e2a0a01fcacf14be01ec5688f2d145e0b244dc81ef15a60b9c6a281fb06d205d41d6403594be07bc03d8ad10c0242cc31382c500d62a7c0fe803f1372429407180d902ea27e40b9803483fb07bc569839704b601ec5688f2d15060a246da406b80f62b4475d81fd145e01ac00989b883fb01ec5688ebb150618043a6858f0e0216cc56541ef80f61f14568407b823e2b4c0f786e71a7601ea0f7c11f15a60e6c4fc88ef03de2b3c31286bb10461f9c2b58ab914be2b2c2a585f30b9228bc30182d903fa2a0c28b8abf0d3a141c75f858f08520dc456641fda0a60c3c21a849f07a107be4dc81ef023e2b4c1cd89f916b2207c3cb905f0fce297a0f7c11f15a60e6c4fc88ef0d1e1a3455f8acb0d76208c75f856b1caa2ae42c7859f159e297c2ea8acc823f047c54f839b02f70e644fc411f82f62b3c1cd89f9073a0a8408f88151b36387472c8ab9159a12242d18652823f26e41cd89f9023e2a0c150817b159e1acc1558acb0ade28bc3b6862914bd047e1ce86b30d220bcc19d82db05ba36ec15586e90b6a16dc37b8125104e20b408f877312722e743cb8f09061239b48098dcd046e07bc0fe84af1e36200216ec39d0d66206c40a881f1272366c3cb8ed91d9e06746e642db86761a446cf83bb0b6a3b02150c17b159e0e6c4fc839d058a) (q (ReplayFast.packedGroup 6 0x7660ec8f2d1295076607e895f03b207fc75d82c1129e090c405895483ff254407e895f12b610e44a781fb075e171a0f7c3691bc907660ec85fd12a107660ec884912b507660ec80fd12be254421c8e79129d076616880fd12be184432b882f1066174c302895112ae10e44a7836919420dec37b84ad105220b42ac85990b2e1d8c3cb8277077e0eec064907c83a3146c4a840658d7e06240324191859e00320c4c49d0d3a2024128834881fb03f47ae895a81fb18dc3e2895d1c32256415b87e70206227c16780fd129a00344ab856f05cd005e00b829e830f005c1094181802e0d3a0b8c01705d9045e00b811682df005c2ee4149802e149a086c0171e9502be00b85768133005c1a1408d802e1e6a03ac017021901b600b8fe48023005c0084061802e0c6202fc0170aa5017600b847e80b7005c0464059802e1482026c0170a21012600b84f8808f005c27a402b802e383200ec0170055006603a8017808e013400b846902e201644388149002600647968047009a005c23481ef003a01b41b48fb3070900660f781710292006402b8048803305240f7817100b60064048887480b705240f78171008e013400b8469012221c200cc019107e1b040b88017009a016c43d83eb00ba362423a886e80bb005c0268047031213540c0405b829207bc0484059802e013402387b6802f064400b81710093088c440401b8a5607e200bc019002e05bc0a4805b00b20134024805d00be004c82181d90a7a13a438680571c6602bc17487dd001900660b781490a3e250a00bc0170ef6018400b816f00b6016402e805f0e1a07fc1ab84930032052402c809b08e2004c34f805b00361bb403180570646044a030c01700b6016483540178292016c02c804d0092005c29e84e900c207b200bc01702e2052410c836c802f011c024818703a205c40b7887d0292016400c805d1e5a0264177886905a2005a0c3c05b003604440a480191e1e1f420b8c22b0032006c0c78171030d08ae02d80591fd105be0b782238a3e052210cc049008e07420ffc05b00b2006c00c80470092017402f81710e3e1c320b7c21903fe212400d8019008e0124111816f03262202111c1ff029209e40ba421983fe21240a4805b00b2013402381ed02ea2f7c4b08219121d07fe424805b00b2013402381ff03da2f7c4878655043301640a4805b03da0134023804900ae13a429e87b683ff07fc3bd88490292011c024871f04f2015a0ffc849008e01240c381d1110107e6308885a83eb36543938d8e837b39347af40af874202ba0d0cd37065a356a0c8c05900be212486b8471092502be1f080af062d06060c08d8683173ebc3fd87ea831301340238049199e1144625414980b20524431805f03120b04710850708e2124c29f41899096145442141878092011c0c9416385ce042400641498a36210a09ac6bb1d9104be35d8edc824b0b1c4b9411593c2040c4b983cf0fe50426167810281ff07e41dd865d0b8a1e4207ed0190f460fea07bc613085611d422c40bd885e05a405e8381102a36c45ac87890cb6220a077c4e9030e127485a8df8813f07740b1906f1bd2027a075c2e70019035666481911a11031e06a84e51cf902fe3088383024a25e205bc42d0105029e0bf873c80a703bc053812e808719ac44640298eaa254c29889cc801b03fc0218135001a331c01480531a09029e27284e10229010e02181888097030c44a82a6808700346638d57008606f410c4043808635540068cc701fa3ce46724043801a331c0218c9f1ed2012c278853f01ca00346638043193e00547cd404389e2150c02184f1001a331c0248d570f36356420980a709a23eac67280f7037a369a053c00d198e08bc10c4043808603ac672804b001a00ec663404b89e2150a021c4f10a86350405b8c23096a1cdc3e1900b1ab21ccc3ab800d198e053406e80bf014e10942a8804b045a09346968d1900860c140ff8fa11dfe155c6a68271098502fe0068cc70e6e1f0c027817d09a208bc07f40b78e6e1f0c397874b001a331c05380b7009e0324060817d1a0a318c26881c30d9e355c2698d50816f06340068cc7016e341401d80fe816f06840f340a789e214fa045c17500ae171c0094053837a2c7a01dc0f7037a394a006c00d0311003e2548fda801b03fc007800d1a9a00ec64f80530a7d00ee0078d530116318c01d813701d202fc05b408b8076003c6a980d7037e01f47fc8c230892400c40e8c9f026e03a40458d510806110c0c6847d20b60422045c1bf01ae400c64f80e9026e003c03e8c23054200ec0068d4d0082022c40e8d530a7e42e40c6815b054a042411688650e66385c2088d58811700347ed8d4c807700346a6800f09523dac64f84b51aaa107c01d844f1ff218d41e4403b89523dac64f8d57001a35340078d5318c6031c1c88fdb1aa100361e9808b0972022c64f800f1aa60524006807d0002308a006c00f1aa6052401d840918c6031c23e87b30f5e1e6439283d9001a029c0d98d56829311247fc8c6308a2355a05fc18d1e3e3fca045cd571ed612a40078d53007610240e68c63018e06cc2288fc28077110405b400f81ca14f46ab8d55027a13540458d4d0966102c01d87e5193e33940c588df001e1e7422280b79fba308a045cd570a7a355426a8bb704560f1c05f8c9f096a1c8c01d8ce50826) (ReplayFast.packedGroup 6 0x4a41d585391aed02fe3a3858f00d638dc05886050d32063c16882710c6e38840068d97208e26041d88131032501ae1c7818f01621d1c2c782d104e218dc37983bf0776076c19c8d1f01d6003436e867b1cfa02fc811806a817f141c0c781fb0756120c40787d5049d01ae1c780b10e8e163c308899713321ac429c901f0b22209c4cd89391d5a1af403581030c5e382c82283e70242085c26f86671d2101ae1c786110162265c80f88290be20b4412b814900d618b44c940b185a21d1c2c780b103a20e3c05f85911cb220b43cb861110521f6471c8473025e16b44ee869b040a0ce41e081db201904be05881d1071e02fc72c882d0f2e1d1c2c785f105a21efc1dd868b0672081205fc0b103a20e3c09787470b1e0b4430880bf029e03dc1df83bb03b60ce4806820508e61a2c71f40f78c221e443c787091b3643cc6dd40bf81ee1d1a058c12f0e8e163c2f882d104e2184431b818f206a20a4412882d0ec61dac3ec8db70f2e0e240b6813b1da2211c05f89a50162040c12b82a302ce16b40a7413b827605b681a882d0f2e20a43ec88251b6e1d8c75190e7017e1d1c2c886111c7211cc3b5812f2046089c081816d134a264c37282f920560d141b489c50a2e272a0b6c0b31cea11a478285e107ce429c10b80b91356263c0ff87b10689053e4e58ed113c504be0978103071a09c431b82e70c22092412b85f105a21dac3ec82a31c72112c2288baf1031052670e8e1b1dad04be09781d10be214ec3a3858f0c221acc81185ad0a460814345869f1a26267a097c12f0d7e1d1c2c78611154220946db87ed0642140429186da825f0e7c13887470b1e04bc2d683791abe148c2809078825f1d1c2c7812e82771d1c2c79023133604be34f8523040902c61cf830104d21b14705828507ea088400e816d0162061c81981c70ce6365c6b9820480a30344843400b808208e4182827f020e0144399800b057904a6094812f0f8a276a097c0d913ae212409440d98c2226a406c812f215a25b206cc6111352265c17a838301b104d61c18259204d039e073854882673d64075896c825f3cb4094c9d90a3600d208ac6bf0dc206242d640f78b1e16b2050c51513a9027629690ea811f4404039c5150a32270a02cc059026500ce254803320823bb435185070dc201cc0a78153022219e41454073895200cc82085071bce11b202cce7d1d623cfa019c0f3058203cc05080331dda004a019c0332102016403983a313d2270c2f7842d219e27a408182cf0eb60b9c4bb87f313ca023c35e830e811f25dc4d082f3067605ec69f89df041a1962039c6f100670dac1b48013006627a41d18823139210bc3f38eaf022a26fa019c36900260dac03983a3073e0d4c52689a112ee040c179833b02f6095c4ef803313ca1814370826f0f0101ce136807301ee40cc3f3836900262684178830104d20dac351812913ca157c4ef8605033e0f6c3e6809d003a02c4161808e82530da400989a106760dac317824113be1cfc1e9856281ef0da4009836b02c501ce1b4801306d601cc4bb40a181e63bb4009812f06d604a409d839f0292258c09a83890d6640d41628829104e334c3d5893912d22d6c29782170572028407b829082933bb4094813b06020e7c0a4836b05a200346cb8111031504ee094836b1dda004c08480eb026b18446cf896282533bb41b5801312e626741c4833b0ae626241cf826d1aba02741898d79025104be7d980f381e621244e8851d007d03ce7ac80f30fce04ba079c21901e6379c3328af320462a2a079c0f32202088c039412f8c6e04ea039c637104620fc09a812f00e6084a111c5c707460a3a079c5570c6e1b8434c803f043203cc11182d10a3a25aa111c637001a365c82788870026411c87d421986d21a92109c0e11ef2124c55841fd89920f5426340eb8c6e0b44075418b8a0e399209dc3b901d501ae1c5887e807f084c09d8a5d059e18dc075803f03fa2a7201fc06b1592084c10c8ac7007e062c117413b84322b1c109806b15921acc09d81fd145a408c5408369205627dc86d89b683fb08647ac8ac6827704ec4128db7153a41cc4db413b842601ac81a8ac8817b077c09d83c080d7084c111883f017a2b1c09a83390d762afc1158a9d00d60e940fe89f706f61ae409082f706661de46db87ed045f1944516406b842618dc52e82cf202a00340358a80845718dc3f38f5900f603aa05ec6bb042620fc31b8823017a2a7472a8a5d059e00343f784b71e8502f611589f704462afc4118ab70a6e02f4109422b8dce088c04889b68447088c22482130c6e14046998a5d059e00343f784b70c8d036e06d834a8447208c55b409f8a5a027a109c2231589062e308818a807f0e0c474858f04562b0c357861704462b142c88e3b158220a4412882d0ec61f646db8797007e28b47528213136d08ae1158ac1045e2b144248242845f08ac560822f04871064563422f84562b042f5854b0d7a163c1c1822f14ba18bc2c4821705ee2e4c413893906620ce468f422f8d7a0e0c12d82cf172620a443f86ef0c5a2ada115c6bd0b1e1a6c1158ac70c0a162a115c223158a1af434a83f11459088e4248ac70433147c4db421395020bd400987f113ed07fe1f38fdb07da0802044c5db0ba6036c04441d183fe07444ae41ff8ca2252c0ec894d01fa257c424902312b5)))) (q (q (ReplayFast.packedGroup 6 0x1e01b8003801e001c0048d6b030e33b47b590d50006006429e8fb31136007c0e08d65004205d41ae808a804304a41ae902b02060e344ed401f83a2147c503400f800e061c6768019039a4242004cd6f02f611cc29f800700120abc6148d6f1ed6006466584c11ace102410181cd18cd00266b780f1000e3dac86a84730032332c0e081bf0a7e319c2608d670812080c03f8c288007001c0018009001e43547b5869f1bf1003e0018d67001235b42058019199604f42688ced01da35bc0d48fe6801313ec0038f6b02fd000e0038003023e05fa001c01909d210541e38007179a000c61480dd0a7e0f747878ef701020f7c0778021003e181c030832480070064274800f1ade05ec0038153003213a429f80e50ffa08b46b684d1199643547b581cd1ce6319c84880c1000608242098f4f02e235c2003c5430032332c68580c3000e134427d87d5014e33b2003cd0b0186150c00c8ccb1ade067409c80530a8a0024003802701e23fac7e48ced0d06319c224804a800f35bc2a18d0b0186014c00485450982359c0ab80191996067408880071fd63f246338449091600e40b581270d06074201ccc290d0a3782003c5450032332c6858d6f033a04e4011805518521a14003844503a21d2c07a8ec319da3fc40bb8c67205600e202ac0231e1e1512004c5430a8a13046b38d0b018635bc00c8ccb1ad213640538ced201200646658d0b033a04e46148685000e1114004405382ae00646658d0b179a044c3ea832b004e33b40298d69025e0b92029c6bd21bd011600c8ccb0da632540d04019831200641fe817e806f01f4031401989a203240a78d0b00a635ac2a380d109c613ec6b480450806016c6538031027e006402a87a501d500660a78d0b00b6329c09f80530a8e138c6b484ff09f605446b584d11ade08b400c80df025a040484e81a3032e13bc6b28ced001a00dc11e8d5a825b053c02985471e721a0a06fc14f1a16016c653813f00a6151c2718d6909f635ac268818f02021a0c03181cb01be0ed2080c0c9029e342c08087490f4203ae1e28fd71ace0f0c131405b80a6053c2a384fb09ca2f341954053829e150c0a78d0b018613ec0298f3902fd014e0a7815101d6138c6b484d100a6016a075cd0b025e0752029c151029e342c5e68145027e356c0298ca680b7063c064814f1a1635bc0f387490e9e1c942878ced039607246b28c67055a02a4203829d1ae2016c6a240c99ade03ac0c484e3019235a422a8c67039205fa064c0c9029e04ec0ea80eb089235bc2718d6908aa319c6978d33005103ae224814f1ade059c2a1812d01d6009c6b58fc9089a35a2075c0c9029e07540b38d0b1ade3ec40758cec82cf053c06484491ade05fc0e48c6708a211546b58d6903aa105c1ff8e190ea504ee0a784491ade35ac2a3844d02cd03267cd818909f63da2061c0c9018604ec61441898a86053e0a781878a1e35ba0bfcd6f02f7143c676416d8a0239f20b3c3f91ad1053e01d8cec8267356c11c81331a450526653837f1f5104ee03e8c668267356c5e68233047a08fc69b8d4503e235c2097c17f1e4633b2095c405081635a41e38d66823f13047b540eb832e0742059c3c708c215947f1858103e6173c15f40778d7e12741a4830f1edd014607580d9023e014428d89ea802b07ac00a405180ee0144059842b0a5e184c73388290f56115c1f3814080ef03640598051025e146c4ec8ca50cbe20a44f187d90d7a01dc317812a825f1d4c08fc0eb107e047a095ce7b0205047e310808d1d7d03ae3b480d9a1ae181430485cb0d3202cc21580510bde18dc06c8c3b025614f40728493084a19d43a980eb0036047c4ef412b9876181430485cb016610ac02885ef0a861404283812b12ee03ac29a896c8257006c050411f8cea1b544ed86ad0d7a279407bc591025503ae3098977206a20a43d587d908ae42f41f3858f0b0e1e3206cc6090c0a151477b853f0a0e0f9421f40bf98761baa059c51b139602cc3e289cc817b1aec08186330dfd02ce28d89cb003619444b440b18a0e14fa028c51b08ea272c3e289cd003601444b48f2d1325014623a89cb003640d44b488250c123d6471089a5138a0e0c17a86970b7a1acc81d404d9c4614041fb843312fa13a4234804d1e8e403200dc74700d6006c05886b105a218441c48aa11f4621cc07b8829104e197411f8341077e1d8c3ec8939066e17ec0288e388163006c03580b10e8e0b44308884f109a183471c838910e603dc11f834100a20efa00dc0b10036276406c86f3026607ec8118996803709c407580b30d6217c416880bd003602cc134806b03a20e7c138836102c2020c21b89c0817b01ac0e883010e8e163c16882710c6e1bcc0fd800d0522365c6b981110c76062c28a8886816701ac0e88611206a20a441287d91b6e38e423980bd0fda26c44d18475134a02cc7828e21074d02f613880ea80d70e3c03582450f1d01ae058806b017a276428d811e817b0e3c358806b017a08a428a89c0817b0e3c308901f104e3ab449c87470be20b44358853903f2104403580bf10c2217409089c108f60f8c24d80bd081a08fc11a8334817f0e3c308901f10521d8c3a385f105a21ac429c81f9082219a41df83bb0bf6196c32e81df03c208fc80f882712721ac42c18337081901ae1c7818f01621bcc03580bf03de) (q (ReplayFast.packedGroup 6 0x3cc02f40898a3a146401f40819386006c4b3407f8c6e058a03dc367000101de04e8dcf203d018e031806b8336343a031c1b50346330a030c03b1e72150a02fc00f05fd016e17b83930936170c04e849b20c5016634f830d057501561ba800080a70dcc000404f9ee61af428440058816001201ac1e9009e054c01a81d0809f05345ff81a9186d012e1938efd1f320ac430180ba8093061401ac18317f500ae0d681a9189d000e001802b0c4220f2015c02b002607b4072853e8057004c0f680e501ae41047f7805d0006411c2838501023200ac024837f00960b343af825502461b1c01a404986fe00ac00985010a0e0ca41b9804b10d601241af867b006901261ac8ee104aa0b8c433402b8a0e21b417f8f59005500d63af853f21c614041f987190069000e0098002807b057c0a58a16806b10fc01a852d06d900ae28e803f001e3e54015815b007900ae027802a807b3bdc21f800f1bce004c7f7904703da085400680d7007a04146588cad19562fec64b8c3d04e6114403d8096807b288c163807b14a22a143008e82805732bc0c68183186a3fd467b4011846e141c29f802b002208dc2838491091e19240868885016900ae00882370a0e023400882370a0e033c3298491091e00f434e85ff16e63e9c0158f3e807b026434e81fd02aa0bec05787050085004611b90e30a0e3cfc69c85b10092017c0a982791ed2043c2d785a900863844067815900222fc401e835510a501260588236802308dc28390e31e7e34e4324804901c6054c008404f896a4322025c507046d01262838546808b01dc3984041932201144ce80411342146c4cf801b0ca2258a022c849133e146c4c840419eba26744118051132100e64e0805113cd00ce35d825e803f1a8c00786e106a2007c20e8042804f003c7d9803310a5007e00781110232009c25080ac801f1a7c35283690dd6180400f8039001e1474551400f801e007c02080390d3e1bac300851d0765010601c801f0d3e1bac30086a506d2003c23b851d13f6433404f8034807300e428e801e8073003c796807b003e1a7c37586010d4a0da401c400f803e1a941b4869f02ea14042d6808d001d00e60b9800d1b2e0a1c8238c14803f3cb400f803912ce006c02289c28073010400f86a506d23cb46f38039206a006c41488270cca25944b5859d0a961a4c2fa858f0b5a04a424b876e8083379c352869f0dd617443008f2d0082007c06c850700960da402280488097431c1bb8982809307440b9887706de074412e816900d61cb200fcf2d0d3e1bac30080410ba21a941b486e1137e26bc4b980490a0e007c79e8d3301fa05cc02c8f550251007e21689af084e27a41c181351b5627244f08777218e39d42a1841703d2026400f40498d3e1bac30089bf0a2a274201cc6a5008a270c06c830321820da402481d901421a7c37585d10d4a0da46f386e10a0e37640fe898303d20c4418a8377018a1b7486386bd0b1e00e40814049885a26cc12c85151d2a27543c481150e16027409440458d3e02fa020c2e7001a040c0848124807326cc3f189e4806f19cc337403183260742016c2cf01fd002633880088043178c044401f843e045c02486dc8033119415980890615003e35f88be8017140410e40098cf21274175400781ae070c5ab400381c207b2000c0070012013c0008d6d0032332c0018ca701d204dc44d9091005a1d043e1817c801301f4003804f000235b400c8ccb0006329c074889b0291001e00c80070002226a003c00f0012002c0008d6d0032332c0018ca701d2089400c801f000e20ea00fc019199635bc84881a9036a035c67681cf1ac9003e004800b000235b400c8ccb0006329c09b8031008213dc6ad80011ada00646658003194e04dc0998d67213613cc3de872f067a042a005c0011ada000c207840b082610146b58d671ae235a40ea81711ab600646658bcd065a02cc69b4009800235b40018ca7001212d40008d6d0032332c0018ca701d22f347b68735081e102c20984050256063c6b58d671ae235a42b28461016634dc197832d1aca356c06d81711075002600080191135000600c8ccb0006329c07481371792000468580c30012002c0078d7503ce1d243a587390e5e1fe408384970d2e0bcc19e871b1ab61dc43698307047635c2005c0090002342c06180191996000c6538137006201040058c670042075403186611ad6007c6b781f708a21ca40a380a9059e3c046a240218016319c00480011a16030c00c8ccb0006329c0748137006201040cc81e7052612a43a4801f0e7235ac3fc8d6f09b238546b483cd1acd002e00480011a16030c00c8ccb0006329c07481370016007c6b581d51ade079c70a87491ace1ce43fc84d109b205746b4401f8012000468580c30032332c0018ca7026e100c2088d691ae2003c0f387490e721fe42688044801f000400180d2801700240008d0b018600646658003194e04dc0188041000e0a4a004c0011a160064665819d1add000600c8ccb0006329c09b80310082056c29e8d6b1ade002484881a9036a035c6768d65089e01f47fc820f056a30a41bf8449001a34dc0668443000208c43da8d67080610446b48d710c8a3f146ad8d23097a002a004c003001207947ee837e801300246b7853d1ad605fc0df8c670b823f74614400983a2056c0018df306fd) (ReplayFast.packedGroup 6 0x14028800719a2069c6bb4005800a026c0284005804201f4108875f000e0084013807d01ae07b401a8079005e00a40bc821102863fbc02584f10a7e35840068cb119a2006411e80cb096a024c00281e31a4e360c0318d8e805303746ca400799f2001c028810100423fbc820855109763bd2003c021000e05e40148051197600fc673832d075e0ad4670402980660ada007c021042201f4014800f00920132014c02101ae07b40ad853f0422001c03e805b09d2118c0248028801f0144123851f001d0136019801e807f1c5c67940279bee1b943718051004e2f3c5b7838f04b9009e0108051004e06bc0d681a916a6001c5954027804201445b681b5036e2d140038b208043014401086e50dc60eac0ca40218a860144010816d032500860108eb1004d00860eb8021004f21040284021804239f42a0402180a600fc3678021009a01541b180190b962f0c013854f01d6141c26383cb0169015601f86cf0042013402890af06a602aa026cee90099014e2a1807d21f6007c82985070006036c019801b00d100862ed85e5010e09a40108466809b203c0e9805080671aec00a803280230a540088190802f0b44026800c802b18dc00b40118c6e0052001c0110005013631b9048807309e400140339a2a000a016c6371b2d005e41180170de602543f380d302160224016851f006500b628f8165085e14c407087131ebd005e14a8003107e0b3c006801580ea039c7a140098cfe0022001c0030211002e00a80528007147c001800b005a031428086bf00a9000e005802d01a602b41c486b30a021afc001869f007219d407f858f002e02c402680c5014e03d43188829104a3a8c6db870f040215e483980af07ce085c05480b90949005e01685010d7e1a7c36c833901a602b41c486b32162209c49c80170666046c062802d0a32015a00bc02d01aa1b94062806500b1002e0eb802c800700b400180b10a5e034c056400380e202b429980bb005a1afc28081d70eee07a400580c50006001c07e83ef002d01c6690802c80af1cc404b402d80e200b405d8057012a02b202bc6f3005a02ec02b80c480e301c405680b301520e5406a878b018901c641180b1015202cc3e7801e805b063c038802d015901c60598539018a05940ee86a11eae1d0c2df81bc805b208c35d80b1016602ec29b8eb706f6048424d842f005a0e8405780c5014605940dd402d82421ae401680a880d301cc4ea4063878e15a202fcd7718ee06c4668405b81163ada02cc5190a3e025a019c0330185014e27d854280a3017c0e84031803e41fc0988030808f018c20040339eba34ec0768f5d017620fc2a1882301be034c0748e19017e0fac2948051013e00cc34d85ab1e8217e40238d4e80a314a421786b5063603da027c51f01b5010e1ab8000807301c40348505002d00b602d84dd0139007e00f802d0182208c0088038805b00b400f80c9003e010c00880c4808704a4295842d01420e0c00f86110a2a00fc03b80d10d3e074428385431aee14fc0e280ff03ea1af44088042805b140435f803f0d3e19d404686d8803f007c016804f002227a2027c02d003e014c2248051138500b6000803f0d3e014c22486e30d76034c094802d0c423afc28380fb00b2127c80d852903e900b600880d31d6e0dec35d803f0d3e0284027883f0db20ce401680bc809f04a4050855513a1007e0508011003e1aac020401f820e014c2249035104a1c24258801f206a209438482ab00a61124028804f137622847008ea5137a15fc2c785d7028204a2029c0a1009e0044071805307060bdc1eb86b308321aac80887fb1e26010408180eb0c6a159c28382610de6081c30388a11d4a082c2d581090b1e12b415482c508e60a342a0807d02de0eac13340e381c6208c086c51b1385038e008805281a73adc28080e28143034c28d80a082171aec0dc40db81b6146c4b340c78d3e031a084c0c5020f146c4df410586ce0102050c9a30a3e0282071c08b0a8501d60718f4280ab004c0018055208201a403a40dd8a0e03aa04dccf919a2069463b402381d601243d480dd0136008c77b8765020a107c14b820700d9041602487a901ba1d9404d80230a7e108420e8074820332ec0d98c56810f09a404340ff8db205c436a40fd8d3e06047a286d8801707ac00540d585ee02a2055c0ab01aa33aa01ec01b01b5003e007803c8073003c01c40f5801e0a0a048c00f012103ce007885080af003c02b40ef801e0d7a076c00f13e103ae007876881d3003c50340e1801e29b206fc00f1401036e007897481b3003c4ec40d3801e26c2068c00f13a5033e00789e2819b003c4e540c9801e2702062c00f13cd030e0078a168183003c4f540bf801e283a05dc00f142502ce0078afe8163003c57540af801e29e2056c00f162102a60078ab2814f003c58640a1801e2a9204fc00f1415026600789dc812f003c57b408b8116140470c8d210d86410404b84a300d236747294097a0823e5c251408b8a0207140f5821c8113003c28f8a6680bf003c1b64049809232140c68c0880ab000c2818f3480a726d402889c8809f003c02a403f801e014a00cc01904a5009e0078378803f2744028803e801f1f140078de70d32017c28382c103fa009c2a4801f02aa013c21e4027a1aa009a02fc08b01121a6402f8ec5010221244df408b8a2a))) (q (q (ReplayFast.packedGroup 4 0x6e00f800d002a005e28d8080801b163c017801f002a0364060803d0d62006c81a8e33104e010449c80170f5a00dc037824b1ae60e247368ed91a4a003408e82d5059e086a00bc02f003e0054060803d04ca03641b28161016e0322007c02f003e005400780c1206a209c49c805101b2009c00f8015001e030403d803c801f00bc00f800100660d5c00b836700fe036c00782d1001a00b41588030802f005c01a8050806700bc00f800100a200cc17c90af06b20104135857c8067005c0288033006b0104798827b103500ce017801f002a01441238e3300fe036c007826905a20d94006802d1db601aa00bc02f003e005400b89da805f007c01786e5002a0194034402f802e007c06480450057145406840298e42026200bc0170001009e76f804080430d5c00cc05f04ea31a40d98ccc802f007c00d87b900820d9c027400f802e013a004c1730009001e0048288800b00847f7904100a2001c002800f003200ac2a884ba8033003c002800700423fbc8208051035206b400c883f0a7e1544627400f801e001200cc05102ca091a002c021000a053475890411fde01743af8021004e00140a69047009a003400c802900723bd2014c1db05a23bd472980f901b6414c020826f0cda023a00cc01f004200147589041029a3fbc02e875e800b) (ReplayFast.packedGroup 3 0xdfa007c54300220024002801500c2005c0078f62802f43ec002805100fa120c720883a801f004400486e5000a010c00740118022150c009c50101210046009869f0a7a03fc35f8090801f01442a180c7008d0036001801f001e00341cf810300fe0044000889f0209004600f800f001a0e7c08180c90022141c015400d801e007c00a800d002e0304308903510521f6400d80f3209a18fc3eb8102803700bc00b80d90936007c00a80c1007a38cc0209035104e1ac400680cd085e175c04180cf02c203bc17887850051005e00f8015002e007c71980410f72007c00a810c801b003400f8015003638cc02087b90219)) (q (ReplayFast.packedGroup 2 0x3e6c0058f68800300440078001000e00240488051000a392c012835701e2004c00e4009814a0c540d54007801205d425380068027021400c4011801e1514008803b0045004600785450a7e004400980508023056c0c78009000a3fbc8208ebd00da0052007c011001e14f40728dfd00ce106c07540158042) (ReplayFast.packedGroup 0 0x1a000c00080111d62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22893 : (runProg 6 (evenMask 217) (s22893,get4 s22893 0) p22893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h45 h46 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s22893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z890,Z5010,Z890,Z890⟩,⟨Z1818,Z6764,Z1818,Z1818⟩,(R u117 Z2781 117)⟩,⟨⟨(R u65 Z207 65),Z4116,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1113,(R Z5353 u102 102),Z1113,Z1113⟩,⟨(R Z2055 u48 48),Z7059,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2941 121)⟩,⟨⟨Z436,(R Z4510 u102 102),Z436,Z436⟩,⟨(R u121 Z1280 121),Z5813,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z7411,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,(R Z3259 u128 128)⟩,⟨⟨Z657,(R Z4774 u78 78),Z657,Z657⟩,⟨(R u32 Z1556 32),(R Z6340 u111 111),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2649,(R (R Z7807 u64 64) u128 128),Z2649,Z2649⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,Z5072,Z956,Z956⟩,⟨(R u68 Z1860 68),Z6821,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2822 53)⟩,⟨⟨Z281,Z4174,Z281,Z281⟩,⟨Z1151,(R Z5527 u102 102),Z1151,Z1151⟩,⟨(R u121 Z2119 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z512 27),Z4588,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1337,Z6040,Z1337,Z1337⟩,⟨(R u46 Z2365 46),(R Z7522 u30 30),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3376⟩,⟨⟨Z714,(R Z4798 u78 78),Z714,Z714⟩,⟨Z1594,Z6422,Z1594,Z1594⟩,Z2696,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4002 u78 78) u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z5156,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z6902,Z1937,Z1937⟩,(R Z2883 u64 64)⟩,⟨⟨(R u4 Z335 4),Z4250,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1180,(R Z5666 u102 102),Z1180,Z1180⟩,⟨Z2177,(R Z7199 u111 111),Z2177,Z2177⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z560 4),Z4714,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R (R Z6168 u64 64) u128 128),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),(R (R Z7642 u64 64) u128 128),(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,Z3430⟩,⟨⟨Z734,(R (R Z4847 u78 78) u102 102),Z734,Z734⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z6530 u64 64) u128 128),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u53 Z2729 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4043 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R Z5254 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2009,Z6973,Z2009,Z2009⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z373 68),Z4406,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1221,Z5716,Z1221,Z1221⟩,⟨Z2219,(R (R Z7331 u64 64) u128 128),Z2219,Z2219⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z599,(R Z4751 u78 78),Z599,Z599⟩,⟨Z1497,Z6238,Z1497,Z1497⟩,⟨Z2583,(R (R (R Z7731 u64 64) u111 111) u128 128),Z2583,Z2583⟩,Z3530⟩,⟨⟨(R u32 Z766 32),(R Z4894 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1762,(R (R Z6670 u64 64) u128 128),Z1762,Z1762⟩,(R u117 Z2749 117),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z905,Z5028,Z905,Z905⟩,⟨(R u4 Z1831 4),(R (R Z6778 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z214 65),Z4134,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1123,(R Z5362 u102 102),Z1123,Z1123⟩,⟨(R u112 Z2064 112),Z7069,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 Z2945 121)⟩,⟨⟨Z462,Z4530,Z462,Z462⟩,⟨(R Z1311 u30 30),Z5859,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2284 124),(R (R Z7450 u30 30) u111 111),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3331⟩,⟨⟨(R u46 Z665 46),(R Z4780 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z6358,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2661,(R Z7820 u111 111),Z2661,Z2661⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),Z5105,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1871,(R (R (R Z6847 u30 30) u64 64) u128 128),Z1871,Z1871⟩,(R u117 Z2836 117)⟩,⟨⟨Z306,Z4190,Z306,Z306⟩,⟨Z1157,Z5540,Z1157,Z1157⟩,⟨Z2136,(R (R Z7144 u64 64) u128 128),Z2136,Z2136⟩,(R u121 Z2981 121)⟩,⟨⟨Z532,Z4620,Z532,Z532⟩,⟨(R u27 Z1343 27),Z6066,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u45 Z2412 45),Z7572,(R u45 Z2412 45),(R u45 Z2412 45)⟩,Z3385⟩,⟨⟨Z718,(R Z4817 u78 78),Z718,Z718⟩,⟨(R (R Z1601 u91 91) u96 96),Z6450,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u124 Z2703 124),Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4010 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z5186,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z6908,Z1977,Z1977⟩,Z2904⟩,⟨⟨(R u4 Z345 4),Z4270,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1186,(R Z5671 u102 102),Z1186,Z1186⟩,⟨(R Z2185 u110 110),(R (R Z7254 u30 30) u111 111),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u4 Z566 4),Z4732,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z6182,Z1447,Z1447⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),(R Z7657 u111 111),(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,Z3469⟩,⟨⟨Z742,(R Z4855 u78 78),Z742,Z742⟩,⟨(R u65 Z1692 65),(R (R (R Z6565 u30 30) u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u53 Z2736 53) u61 61),Z3737⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4052,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),Z5276,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2025 u111 111),(R (R Z7008 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u1 Z389 1),(R Z4475 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1231,Z5745,Z1231,Z1231⟩,⟨(R Z2237 u111 111),(R Z7353 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R (R Z3180 u30 30) u61 61) u64 64)⟩,⟨⟨(R u45 Z615 45),(R Z4757 u78 78),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1533,(R Z6254 u30 30),Z1533,Z1533⟩,⟨Z2605,(R (R (R Z7753 u30 30) u64 64) u128 128),Z2605,Z2605⟩,Z3539⟩,⟨⟨(R u112 Z791 112),(R Z4900 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1770,(R (R Z6688 u64 64) u128 128),Z1770,Z1770⟩,Z2753,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z914,Z5050,Z914,Z914⟩,⟨(R u4 Z1837 4),(R Z6783 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2808 53)⟩,⟨⟨Z248,Z4145,Z248,Z248⟩,⟨Z1127,Z5388,Z1127,Z1127⟩,⟨(R u112 Z2076 112),(R (R Z7081 u64 64) u128 128),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z487 u78 78),Z4552,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1320,Z5871,Z1320,Z1320⟩,⟨(R u45 Z2310 45),Z7490,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3351⟩,⟨⟨Z706,(R (R Z4787 u78 78) u102 102),Z706,Z706⟩,⟨(R u27 Z1564 27),(R (R Z6398 u64 64) u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2667,(R (R (R Z7841 u64 64) u111 111) u128 128),Z2667,Z2667⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3974 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z5132 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R Z6871 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2846 117)⟩,⟨⟨Z321,Z4214,Z321,Z321⟩,⟨Z1163,Z5579,Z1163,Z1163⟩,⟨Z2145,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2145,Z2145⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z544 u91 91),Z4690,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u27 Z1363 27),Z6110,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 Z2416 45),Z7586,(R u45 Z2416 45),(R u45 Z2416 45)⟩,Z3415⟩,⟨⟨Z722,(R Z4824 u78 78),Z722,Z722⟩,⟨(R u32 Z1611 32),Z6486,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u124 Z2710 124),Z3690⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4025 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R Z5196 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1986,Z6917,Z1986,Z1986⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z352 4),Z4298,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1197 32),(R Z5678 u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2189,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2189,Z2189⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z581 68),(R (R Z4739 u78 78) u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1473 u61 61),Z6198,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3488⟩,⟨⟨(R Z753 u111 111),(R Z4864 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1703 65),Z6594,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2740 117),Z3756⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4080,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,Z5302,Z1076,Z1076⟩,⟨(R Z2029 u111 111),Z7017,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z418 65),(R Z4489 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5760,Z1235,Z1235⟩,⟨Z2242,Z7365,Z2242,Z2242⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4763 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1548 u96 96),(R (R Z6290 u64 64) u128 128),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2610,(R (R (R Z7768 u30 30) u64 64) u128 128),Z2610,Z2610⟩,Z3563⟩,⟨⟨(R u65 Z840 65),Z4935,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z6716,Z1797,Z1797⟩,(R u53 Z2757 53),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z935 27),(R Z5061 u102 102),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1853 68),(R (R Z6805 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2818 53)⟩,⟨⟨(R Z275 u78 78),Z4165,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1135,Z5413,Z1135,Z1135⟩,⟨(R u57 (R u45 Z2089 45) 57),Z7095,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R Z492 u78 78),Z4574,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1330,Z5986,Z1330,Z1330⟩,⟨(R u46 (R u45 Z2355 45) 46),(R (R Z7511 u64 64) u128 128),(R u46 (R u45 Z2355 45) 46),(R u46 (R u45 Z2355 45) 46)⟩,Z3357⟩,⟨⟨Z710,(R Z4793 u78 78),Z710,Z710⟩,⟨Z1569,(R Z6410 u30 30),Z1569,Z1569⟩,Z2679,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z5138,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1928,(R (R Z6883 u64 64) u128 128),Z1928,Z1928⟩,Z2871⟩,⟨⟨Z330,Z4238,Z330,Z330⟩,⟨Z1176,(R Z5654 u102 102),Z1176,Z1176⟩,⟨(R u46 Z2154 46),Z7179,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u4 Z551 4),Z4704,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z6138,Z1394,Z1394⟩,⟨Z2420,Z7597,Z2420,Z2420⟩,Z3422⟩,⟨⟨Z728,(R (R Z4840 u78 78) u102 102),Z728,Z728⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z6494 u30 30),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,(R u53 Z2724 53),Z3719⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4033 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z5233,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2001,Z6934,Z2001,Z2001⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z366 68),Z4382,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,(R Z5701 u102 102),Z1211,Z1211⟩,⟨Z2207,(R Z7297 u30 30),Z2207,Z2207⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u68 Z589 68),(R Z4746 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,(R Z6224 u111 111),Z1479,Z1479⟩,⟨Z2575,(R (R Z7687 u64 64) u128 128),Z2575,Z2575⟩,Z3495⟩,⟨⟨(R Z757 u111 111),(R Z4874 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1734,(R (R Z6626 u64 64) u128 128),Z1734,Z1734⟩,(R u117 Z2744 117),Z3778⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4102,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1098 u30 30),Z5308,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2040,Z7038,Z2040,Z2040⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z427 65),(R Z4498 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5785,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R (R Z7396 u64 64) u111 111) u128 128),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z651 u109 109),(R Z4768 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6306,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2635,(R (R Z7796 u64 64) u128 128),Z2635,Z2635⟩,Z3574⟩,⟨⟨Z882,(R Z4993 u102 102),Z882,Z882⟩,⟨Z1813,(R Z6745 u111 111),Z1813,Z1813⟩,(R u53 Z2761 53),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z5011,Z895,Z895⟩,⟨(R u4 Z1825 4),Z6767,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z208 65),Z4122,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,(R Z5354 u102 102),Z1114,Z1114⟩,⟨(R Z2056 u48 48),(R Z7065 u111 111),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2942 121)⟩,⟨⟨Z440,(R Z4512 u102 102),Z440,Z440⟩,⟨Z1288,Z5816,Z1288,Z1288⟩,⟨(R u112 Z2275 112),(R (R Z7422 u64 64) u128 128),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u46 Z659 46),(R Z4775 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1557 32),Z6342,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2658,(R (R (R Z7816 u64 64) u111 111) u128 128),Z2658,Z2658⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z5076 u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),(R (R Z6828 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2833 117)⟩,⟨⟨Z301,Z4182,Z301,Z301⟩,⟨Z1153,(R Z5528 u102 102),Z1153,Z1153⟩,⟨(R u121 Z2123 121),(R Z7128 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2978 121)⟩,⟨⟨Z515,Z4606,Z515,Z515⟩,⟨Z1338,Z6042,Z1338,Z1338⟩,⟨(R u46 Z2366 46),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3378⟩,⟨⟨Z715,(R (R Z4814 u78 78) u102 102),Z715,Z715⟩,⟨Z1595,Z6430,Z1595,Z1595⟩,(R u124 Z2697 124),Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4004 u78 78) u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z5161,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1939 46),Z6904,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z2891⟩,⟨⟨(R u4 Z339 4),Z4252,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1181,(R Z5667 u102 102),Z1181,Z1181⟩,⟨Z2182,(R (R Z7201 u64 64) u128 128),Z2182,Z2182⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z561 4),Z4716,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1435 124),Z6170,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R Z7649 u30 30) u111 111),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩,Z3462⟩,⟨⟨Z736,(R (R Z4848 u78 78) u102 102),Z736,Z736⟩,⟨Z1659,(R (R Z6532 u64 64) u128 128),Z1659,Z1659⟩,(R u53 Z2731 53),Z3732⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4044 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z5256 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2010,(R (R Z6981 u64 64) u128 128),Z2010,Z2010⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z377 68),Z4414,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1224,Z5721,Z1224,Z1224⟩,⟨Z2224,Z7334,Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z602,(R Z4752 u78 78),Z602,Z602⟩,⟨Z1498,Z6242,Z1498,Z1498⟩,⟨Z2585,(R (R Z7732 u64 64) u128 128),Z2585,Z2585⟩,Z3531⟩,⟨⟨(R u32 Z770 32),(R Z4896 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1763 u102 102),(R (R Z6672 u64 64) u128 128),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u117 Z2750 117),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,Z5045,Z908,Z908⟩,⟨(R u4 Z1833 4),Z6779,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2805 u102 102)⟩,⟨⟨(R u65 Z218 65),(R Z4141 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1124,Z5376,Z1124,Z1124⟩,⟨(R u112 Z2065 112),Z7070,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2946⟩,⟨⟨Z464,Z4538,Z464,Z464⟩,⟨(R Z1313 u30 30),Z5862,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3337⟩,⟨⟨(R u46 Z667 46),(R Z4782 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u32 Z1561 32),(R Z6362 u30 30),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2663,Z7821,Z2663,Z2663⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z5127 u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z6855 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2843 117)⟩,⟨⟨Z310,Z4198,Z310,Z310⟩,⟨Z1160,Z5547,Z1160,Z1160⟩,⟨Z2138,(R (R Z7151 u64 64) u128 128),Z2138,Z2138⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z540 u91 91),Z4674,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u27 Z1346 27),Z6068,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u45 Z2413 45),Z7576,(R u45 Z2413 45),(R u45 Z2413 45)⟩,Z3386⟩,⟨⟨Z719,(R Z4820 u78 78),Z719,Z719⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6454 u30 30),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u124 Z2706 124),Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4012 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z5188,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1981,Z6910,Z1981,Z1981⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z346 4),Z4274,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1187 32),(R Z5674 u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2186,(R (R (R Z7256 u30 30) u64 64) u128 128),Z2186,Z2186⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z574 68),(R Z4733 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6186,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7659 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3470⟩,⟨⟨Z743,(R Z4857 u78 78),Z743,Z743⟩,⟨(R u65 Z1694 65),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2737 117),Z3738⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4054,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),Z5281,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,Z7009,Z2026,Z2026⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z392 1),(R Z4477 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u96 96),Z5748,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2238 u111 111),(R (R Z7359 u30 30) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z637,(R Z4758 u78 78),Z637,Z637⟩,⟨Z1535,Z6258,Z1535,Z1535⟩,⟨Z2607,(R (R (R Z7758 u30 30) u64 64) u128 128),Z2607,Z2607⟩,Z3540⟩,⟨⟨(R u112 Z793 112),(R Z4903 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1782,(R (R (R Z6708 u64 64) u111 111) u128 128),Z1782,Z1782⟩,(R u53 Z2754 53),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z5052,Z915,Z915⟩,⟨(R u4 Z1838 4),Z6784,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2809 53)⟩,⟨⟨Z249,Z4146,Z249,Z249⟩,⟨Z1128,Z5407,Z1128,Z1128⟩,⟨(R Z2079 u102 102),Z7084,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z488 u78 78),Z4554,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1325,Z5962,Z1325,Z1325⟩,⟨(R (R u45 Z2321 45) u61 61),Z7492,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3352⟩,⟨⟨Z707,(R Z4788 u78 78),Z707,Z707⟩,⟨(R u27 Z1565 27),(R (R Z6400 u64 64) u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2672,(R (R Z7842 u64 64) u128 128),Z2672,Z2672⟩,Z3616⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3975 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z5134 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),(R (R Z6873 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2847 117)⟩,⟨⟨Z327,Z4220,Z327,Z327⟩,⟨Z1169,Z5582,Z1169,Z1169⟩,⟨(R u46 Z2147 46),(R (R Z7172 u64 64) u128 128),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z545 u91 91),Z4692,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u27 Z1364 27),Z6118,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u45 Z2417 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2417 45),(R u45 Z2417 45)⟩,Z3417⟩,⟨⟨Z723,(R Z4825 u78 78),Z723,Z723⟩,⟨(R u32 Z1612 32),(R (R Z6489 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2715,Z3691⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4026 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),Z5199,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1988,Z6920,Z1988,Z1988⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z353 4),Z4306,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1200 32),(R Z5679 u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2194,Z7293,Z2194,Z2194⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z583 68),(R Z4740 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1474,Z6200,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3489⟩,⟨⟨(R Z754 u111 111),(R Z4866 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1712,(R (R Z6598 u64 64) u128 128),Z1712,Z1712⟩,(R u117 Z2741 117),Z3763⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4082,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,Z5303,Z1088,Z1088⟩,⟨Z2030,(R (R Z7021 u64 64) u128 128),Z2030,Z2030⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z421 65),(R Z4490 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5778,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2264 u48 48),(R (R Z7369 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3211⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4764 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6292 u64 64) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2611,(R (R Z7775 u64 64) u128 128),Z2611,Z2611⟩,Z3566⟩,⟨⟨(R u65 Z849 65),Z4951,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z6725,Z1803,Z1803⟩,(R u53 Z2758 53),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z5063,Z940,Z940⟩,⟨(R u68 Z1854 68),Z6806,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2819 53)⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4166,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1136,Z5417,Z1136,Z1136⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z7106 u64 64) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1331,Z5994,Z1331,Z1331⟩,⟨(R u46 (R u45 Z2356 45) 46),Z7514,(R u46 (R u45 Z2356 45) 46),(R u46 (R u45 Z2356 45) 46)⟩,Z3359⟩,⟨⟨Z711,(R Z4794 u78 78),Z711,Z711⟩,⟨(R u27 Z1571 27),Z6414,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2690 u60 60),Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z5144,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1931,Z6886,Z1931,Z1931⟩,Z2878⟩,⟨⟨Z332,Z4246,Z332,Z332⟩,⟨Z1177,(R Z5661 u102 102),Z1177,Z1177⟩,⟨Z2160,(R (R Z7187 u64 64) u128 128),Z2160,Z2160⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u4 Z554 4),Z4706,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z6150,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2421,(R (R Z7604 u64 64) u128 128),Z2421,Z2421⟩,Z3424⟩,⟨⟨Z731,(R (R Z4843 u78 78) u102 102),Z731,Z731⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6498,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u53 Z2725 53),Z3725⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4034 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z5234,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2003,Z6937,Z2003,Z2003⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z367 68),Z4398,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1212,(R Z5703 u102 102),Z1212,Z1212⟩,⟨Z2210,Z7298,Z2210,Z2210⟩,(R u124 Z3102 124)⟩,⟨⟨(R u68 Z590 68),(R Z4747 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,(R (R Z6232 u64 64) u128 128),Z1481,Z1481⟩,⟨Z2576,(R (R (R Z7696 u30 30) u64 64) u128 128),Z2576,Z2576⟩,Z3498⟩,⟨⟨Z758,(R Z4875 u78 78),Z758,Z758⟩,⟨Z1746,(R (R Z6628 u64 64) u128 128),Z1746,Z1746⟩,(R u117 Z2745 117),Z3780⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4104,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1100 u30 30),Z5309,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2046,Z7042,Z2046,Z2046⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z428 65),(R Z4505 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5805,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2269 112),(R (R Z7397 u64 64) u128 128),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z653,(R Z4770 u78 78),Z653,Z653⟩,⟨Z1553,(R Z6310 u30 30),Z1553,Z1553⟩,⟨Z2639,Z7797,Z2639,Z2639⟩,Z3575⟩,⟨⟨Z885,(R Z4998 u102 102),Z885,Z885⟩,⟨Z1814,(R (R Z6747 u64 64) u128 128),Z1814,Z1814⟩,(R u53 Z2762 53),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z899,Z5025,Z899,Z899⟩,⟨(R u4 Z1827 4),Z6770,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u65 Z212 65),Z4124,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1115,(R Z5359 u102 102),Z1115,Z1115⟩,⟨(R u112 Z2061 112),(R (R Z7067 u64 64) u128 128),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u121 Z2943 121)⟩,⟨⟨Z459,Z4514,Z459,Z459⟩,⟨Z1302,Z5856,Z1302,Z1302⟩,⟨(R u124 Z2278 124),(R (R Z7433 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u46 Z661 46),(R Z4778 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R (R Z6346 u64 64) u128 128),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2659,(R (R Z7817 u64 64) u128 128),Z2659,Z2659⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,Z5087,Z966,Z966⟩,⟨(R u68 Z1863 68),(R (R Z6838 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2834 117)⟩,⟨⟨Z302,Z4185,Z302,Z302⟩,⟨Z1154,(R Z5530 u102 102),Z1154,Z1154⟩,⟨(R u121 Z2125 121),(R Z7132 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z523,Z4614,Z523,Z523⟩,⟨Z1339,Z6058,Z1339,Z1339⟩,⟨(R u46 Z2367 46),(R (R Z7538 u64 64) u128 128),(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3382⟩,⟨⟨Z716,(R Z4815 u78 78),Z716,Z716⟩,⟨Z1599,(R (R Z6446 u64 64) u128 128),Z1599,Z1599⟩,(R u124 Z2700 124),Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4006 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z5163,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u46 Z1942 46),Z6905,(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2897⟩,⟨⟨(R u4 Z340 4),Z4258,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,(R Z5668 u102 102),Z1182,Z1182⟩,⟨(R Z2183 u110 110),Z7220,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z563 4),Z4718,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1436 124),Z6172,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R (R Z7651 u30 30) u64 64) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128)⟩,Z3465⟩,⟨⟨Z737,(R Z4849 u78 78),Z737,Z737⟩,⟨(R u1 Z1663 1),(R Z6534 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2732 53),Z3733⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4046 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),(R Z5257 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2013,(R (R Z6998 u30 30) u111 111),Z2013,Z2013⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z378 68),Z4418,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1229 u96 96),Z5723,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2225,(R (R Z7342 u64 64) u128 128),Z2225,Z2225⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u45 Z603 45),(R Z4754 u78 78),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1499,Z6246,Z1499,Z1499⟩,⟨Z2598,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2598,Z2598⟩,Z3536⟩,⟨⟨(R u32 Z772 32),(R Z4897 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1764 u102 102),(R Z6678 u111 111),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u117 Z2751 117),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z911,Z5046,Z911,Z911⟩,⟨(R u4 Z1834 4),Z6780,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2806⟩,⟨⟨(R u65 Z219 65),(R Z4142 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,Z5380,Z1125,Z1125⟩,⟨Z2066,(R Z7072 u30 30),Z2066,Z2066⟩,(R u57 Z2951 57)⟩,⟨⟨Z466,Z4546,Z466,Z466⟩,⟨Z1315,Z5864,Z1315,Z1315⟩,⟨(R u124 (R u112 Z2287 112) 124),(R (R Z7460 u64 64) u128 128),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3339⟩,⟨⟨(R u46 Z670 46),(R Z4783 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u32 Z1562 32),(R Z6364 u30 30),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2665,(R (R Z7822 u64 64) u128 128),Z2665,Z2665⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z970,(R Z5128 u102 102),Z970,Z970⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z6862 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u117 Z2844 117)⟩,⟨⟨Z316,(R Z4206 u102 102),Z316,Z316⟩,⟨Z1161,Z5550,Z1161,Z1161⟩,⟨(R u46 Z2141 46),(R (R Z7162 u64 64) u128 128),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z2999⟩,⟨⟨Z541,Z4678,Z541,Z541⟩,⟨(R u27 Z1349 27),(R (R Z6100 u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u45 Z2414 45),(R (R Z7577 u64 64) u128 128),(R u45 Z2414 45),(R u45 Z2414 45)⟩,Z3388⟩,⟨⟨Z720,(R Z4821 u78 78),Z720,Z720⟩,⟨(R Z1603 u96 96),Z6458,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u124 Z2707 124),Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4013 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z5189,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1982,(R Z6914 u111 111),Z1982,Z1982⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z347 4),Z4290,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1190 32),(R Z5675 u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2187 u110 110),(R (R Z7264 u64 64) u128 128),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u68 Z577 68),(R Z4735 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6190,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3471⟩,⟨⟨Z745,(R Z4858 u78 78),Z745,Z745⟩,⟨(R u65 Z1698 65),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2738 117),Z3739⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4058,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),Z5283,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2027 u111 111),Z7010,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z398 1),(R Z4479 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u96 96),Z5752,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2239,(R (R (R Z7361 u30 30) u64 64) u128 128),Z2239,Z2239⟩,(R Z3206 u128 128)⟩,⟨⟨Z639,(R Z4759 u78 78),Z639,Z639⟩,⟨Z1544,Z6260,Z1544,Z1544⟩,⟨Z2608,(R (R (R Z7762 u30 30) u64 64) u128 128),Z2608,Z2608⟩,Z3543⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4907,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1787,(R (R Z6710 u64 64) u128 128),Z1787,Z1787⟩,(R u53 Z2755 53),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z5053,Z916,Z916⟩,⟨(R u68 Z1848 68),(R (R Z6792 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2810 53)⟩,⟨⟨Z250,Z4149,Z250,Z250⟩,⟨Z1129,Z5410,Z1129,Z1129⟩,⟨Z2083,Z7086,Z2083,Z2083⟩,(R u57 Z2955 57)⟩,⟨⟨Z490,Z4566,Z490,Z490⟩,⟨Z1326,Z5970,Z1326,Z1326⟩,⟨(R u46 (R u45 Z2353 45) 46),(R (R Z7500 u64 64) u128 128),(R u46 (R u45 Z2353 45) 46),(R u46 (R u45 Z2353 45) 46)⟩,Z3353⟩,⟨⟨Z708,(R Z4789 u78 78),Z708,Z708⟩,⟨(R u27 Z1566 27),Z6402,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2673,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2673,Z2673⟩,Z3617⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3978 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z5136 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z6877 u64 64) u128 128),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u117 Z2848 117)⟩,⟨⟨Z328,Z4230,Z328,Z328⟩,⟨Z1172,Z5586,Z1172,Z1172⟩,⟨(R u46 Z2149 46),Z7173,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3013 57)⟩,⟨⟨Z546,Z4694,Z546,Z546⟩,⟨(R u27 Z1366 27),Z6126,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2418,(R (R Z7594 u30 30) u111 111),Z2418,Z2418⟩,Z3418⟩,⟨⟨Z724,(R (R Z4838 u78 78) u102 102),Z724,Z724⟩,⟨(R u32 Z1614 32),(R (R Z6490 u64 64) u128 128),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2721 53),Z3696⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4029 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,Z5206,Z1023,Z1023⟩,⟨Z1995,Z6923,Z1995,Z1995⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z361 68),Z4310,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1202 32),(R Z5696 u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2196,Z7294,Z2196,Z2196⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u68 Z586 68),(R Z4741 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1475,Z6202,Z1475,Z1475⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7681 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3491⟩,⟨⟨(R Z755 u111 111),(R Z4867 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1726,(R (R Z6600 u64 64) u128 128),Z1726,Z1726⟩,(R u117 Z2742 117),Z3775⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4088,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1095,Z5305,Z1095,Z1095⟩,⟨Z2033,(R (R Z7026 u64 64) u128 128),Z2033,Z2033⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z422 65),(R Z4493 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5782,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u60 60),(R (R Z7387 u64 64) u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4766 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6294,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2623,(R Z7779 u111 111),Z2623,Z2623⟩,Z3568⟩,⟨⟨Z859,Z4978,Z859,Z859⟩,⟨Z1805,Z6736,Z1805,Z1805⟩,(R u53 Z2759 53),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z5064,Z947,Z947⟩,⟨(R u68 Z1857 68),(R (R Z6817 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2820 53)⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4170,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1137,(R Z5522 u102 102),Z1137,Z1137⟩,⟨(R u121 Z2112 121),Z7109,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R u27 Z503 27),Z4584,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1335,(R (R Z6026 u64 64) u128 128),Z1335,Z1335⟩,⟨(R u46 (R u45 Z2357 45) 46),Z7515,(R u46 (R u45 Z2357 45) 46),(R u46 (R u45 Z2357 45) 46)⟩,Z3373⟩,⟨⟨Z712,(R Z4795 u78 78),Z712,Z712⟩,⟨(R u27 Z1572 27),Z6416,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2692 u60 60),Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z5146,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u46 Z1933 46),(R (R Z6900 u64 64) u128 128),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R Z2880 u64 64)⟩,⟨⟨Z333,Z4247,Z333,Z333⟩,⟨Z1178,(R Z5662 u102 102),Z1178,Z1178⟩,⟨Z2164,(R Z7192 u30 30),Z2164,Z2164⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z555 4),Z4708,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1396 27),(R Z6158 u111 111),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 Z2498 112),(R (R Z7611 u64 64) u128 128),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3425⟩,⟨⟨Z732,(R (R Z4844 u78 78) u102 102),Z732,Z732⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6522 u111 111),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u53 Z2726 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4041 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1039 53),(R Z5248 u102 102),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2004,(R Z6943 u111 111),Z2004,Z2004⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z371 68),Z4402,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1215,(R Z5704 u102 102),Z1215,Z1215⟩,⟨Z2212,(R Z7304 u111 111),Z2212,Z2212⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z4749 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,Z6234,Z1495,Z1495⟩,⟨Z2581,(R (R Z7704 u64 64) u128 128),Z2581,Z2581⟩,Z3527⟩,⟨⟨(R u32 Z761 32),(R Z4892 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1760 u102 102),(R (R Z6650 u64 64) u128 128),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u117 Z2747 117),Z3782⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4108,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1102 u30 30),Z5312,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2052 u48 48),Z7056,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z430 65),(R Z4506 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5809,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2271 124),Z7402,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R Z3237 u61 61)⟩,⟨⟨Z654,(R (R Z4772 u78 78) u102 102),Z654,Z654⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6314,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2645,(R Z7800 u111 111),Z2645,Z2645⟩,Z3577⟩,⟨⟨Z887,(R Z5000 u102 102),Z887,Z887⟩,⟨Z1815,Z6749,Z1815,Z1815⟩,(R u53 Z2763 53),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z903,Z5027,Z903,Z903⟩,⟨(R u4 Z1828 4),(R Z6776 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z213 65),Z4126,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1116,(R Z5361 u102 102),Z1116,Z1116⟩,⟨Z2062,Z7068,Z2062,Z2062⟩,(R u121 Z2944 121)⟩,⟨⟨Z461,Z4520,Z461,Z461⟩,⟨(R Z1310 u30 30),Z5858,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R (R Z7443 u64 64) u128 128),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,(R Z3263 u111 111)⟩,⟨⟨Z663,(R Z4779 u78 78),Z663,Z663⟩,⟨(R u32 (R u27 Z1559 27) 32),(R (R Z6348 u64 64) u128 128),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨Z2660,Z7818,Z2660,Z2660⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z5103 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),(R Z6839 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2835 117)⟩,⟨⟨Z303,Z4186,Z303,Z303⟩,⟨Z1156,(R Z5531 u102 102),Z1156,Z1156⟩,⟨(R Z2131 u109 109),(R (R (R Z7136 u30 30) u64 64) u128 128),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z2980 121)⟩,⟨⟨Z526,Z4616,Z526,Z526⟩,⟨Z1340,(R Z6062 u30 30),Z1340,Z1340⟩,⟨(R u46 Z2368 46),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3384⟩,⟨⟨Z717,(R Z4816 u78 78),Z717,Z717⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z6448 u64 64) u128 128),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u124 Z2701 124),Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4007 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z5182,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1947,(R Z6907 u30 30),Z1947,Z1947⟩,Z2898⟩,⟨⟨(R u4 Z341 4),(R Z4266 u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1184 32),(R Z5670 u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2184 u110 110),(R (R Z7237 u64 64) u128 128),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u4 Z564 4),Z4730,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6174,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z7652,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3467⟩,⟨⟨Z739,(R Z4850 u78 78),Z739,Z739⟩,⟨(R u65 Z1689 65),(R Z6562 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2735 53),Z3735⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4050,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),Z5266,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2024 u111 111),(R (R (R Z7000 u30 30) u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z379 68),(R Z4474 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1230 u96 96),Z5724,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2236 u111 111),(R (R Z7352 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3158⟩,⟨⟨(R u45 Z609 45),(R (R Z4756 u78 78) u102 102),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1531,Z6250,Z1531,Z1531⟩,⟨Z2602,(R (R (R Z7747 u30 30) u64 64) u128 128),Z2602,Z2602⟩,Z3538⟩,⟨⟨(R Z780 u48 48),(R Z4899 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1765,(R (R Z6686 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2752 117),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z5049,Z913,Z913⟩,⟨(R u4 Z1836 4),Z6781,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2807 53)⟩,⟨⟨Z225,(R Z4143 u102 102),Z225,Z225⟩,⟨Z1126,Z5381,Z1126,Z1126⟩,⟨(R u112 Z2073 112),Z7073,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z2952 57)⟩,⟨⟨Z482,Z4548,Z482,Z482⟩,⟨Z1317,Z5868,Z1317,Z1317⟩,⟨(R u46 (R u45 Z2299 45) 46),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u46 (R u45 Z2299 45) 46),(R u46 (R u45 Z2299 45) 46)⟩,Z3341⟩,⟨⟨Z705,(R Z4785 u78 78),Z705,Z705⟩,⟨(R u32 Z1563 32),Z6366,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2666,(R (R (R Z7831 u64 64) u111 111) u128 128),Z2666,Z2666⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3973 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z5129 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6863,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u117 Z2845 117)⟩,⟨⟨Z317,Z4210,Z317,Z317⟩,⟨Z1162,Z5557,Z1162,Z1162⟩,⟨(R u46 Z2143 46),(R (R Z7166 u64 64) u128 128),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z543 u91 91),Z4686,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1358 27),Z6106,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u45 Z2415 45),Z7580,(R u45 Z2415 45),(R u45 Z2415 45)⟩,Z3413⟩,⟨⟨Z721,(R Z4822 u78 78),Z721,Z721⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6481 u111 111),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u124 Z2709 124),Z3689⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4015 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),Z5192,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R (R Z6916 u64 64) u128 128),Z1984,Z1984⟩,Z2908⟩,⟨⟨(R u4 Z351 4),Z4294,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1191 32),(R Z5676 u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2188 u110 110),Z7272,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u68 Z580 68),(R Z4737 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6194 u30 30),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7670 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3472⟩,⟨⟨Z748,(R Z4862 u78 78),Z748,Z748⟩,⟨(R u65 Z1700 65),(R Z6592 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2739 117),Z3741⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4076 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z5301,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2028 u111 111),(R Z7013 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z415 65),(R Z4480 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),Z5757,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2240 u111 111),Z7363,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z646 u78 78),(R Z4762 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6284 u111 111),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2609,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z2609,Z2609⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R Z4909 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,(R (R Z6712 u64 64) u128 128),Z1796,Z1796⟩,(R u53 Z2756 53),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5056,Z917,Z917⟩,⟨(R u68 Z1851 68),Z6797,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2817 53)⟩,⟨⟨Z251,Z4150,Z251,Z251⟩,⟨Z1130,Z5411,Z1130,Z1130⟩,⟨(R u57 Z2086 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z491 u78 78),Z4570,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1328,Z5981,Z1328,Z1328⟩,⟨(R u46 (R u45 Z2354 45) 46),Z7503,(R u46 (R u45 Z2354 45) 46),(R u46 (R u45 Z2354 45) 46)⟩,Z3355⟩,⟨⟨Z709,(R Z4790 u78 78),Z709,Z709⟩,⟨Z1568,Z6406,Z1568,Z1568⟩,Z2678,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z5137 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z1926 46),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z2859⟩,⟨⟨Z329,Z4234,Z329,Z329⟩,⟨Z1175,(R Z5653 u102 102),Z1175,Z1175⟩,⟨Z2151,(R Z7178 u30 30),Z2151,Z2151⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u4 Z548 4),Z4702,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1367 27),Z6134,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2419,(R (R (R Z7596 u30 30) u64 64) u128 128),Z2419,Z2419⟩,Z3420⟩,⟨⟨Z725,(R (R Z4839 u78 78) u102 102),Z725,Z725⟩,⟨(R u32 Z1623 32),(R (R Z6492 u64 64) u128 128),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2722 53),Z3710⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4030 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),Z5207,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1998,(R (R Z6931 u64 64) u128 128),Z1998,Z1998⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z365 68),(R Z4374 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1205,(R Z5700 u102 102),Z1205,Z1205⟩,⟨Z2198,Z7295,Z2198,Z2198⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u68 Z587 68),(R Z4745 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1476,Z6210,Z1476,Z1476⟩,⟨Z2560,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2560,Z2560⟩,Z3493⟩,⟨⟨(R Z756 u111 111),(R Z4872 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1729,(R Z6618 u111 111),Z1729,Z1729⟩,(R u117 Z2743 117),Z3776⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4098,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1097 u30 30),Z5306,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2036,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2036,Z2036⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z424 65),(R Z4497 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5784,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z7391 u64 64) u128 128),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4767 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1551 u78 78),Z6302,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2634,(R (R (R Z7795 u64 64) u111 111) u128 128),Z2634,Z2634⟩,Z3570⟩,⟨⟨Z864,(R Z4992 u102 102),Z864,Z864⟩,⟨Z1808,Z6739,Z1808,Z1808⟩,(R u53 Z2760 53),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,Z5071,Z950,Z950⟩,⟨(R u68 Z1859 68),Z6820,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2821 53)⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4173,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1150,(R Z5523 u102 102),Z1150,Z1150⟩,⟨(R u121 Z2117 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u27 Z505 27),Z4586,(R u27 Z505 27),(R u27 Z505 27)⟩,⟨Z1336,(R (R Z6028 u64 64) u128 128),Z1336,Z1336⟩,⟨(R u46 (R u45 Z2358 45) 46),(R (R Z7521 u64 64) u128 128),(R u46 (R u45 Z2358 45) 46),(R u46 (R u45 Z2358 45) 46)⟩,Z3375⟩,⟨⟨Z713,(R Z4797 u78 78),Z713,Z713⟩,⟨Z1593,Z6418,Z1593,Z1593⟩,(R u124 Z2694 124),Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4001 u78 78) u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z5148,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u46 Z1935 46),Z6901,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R Z2881 u64 64)⟩,⟨⟨Z334,Z4248,Z334,Z334⟩,⟨Z1179,(R Z5663 u102 102),Z1179,Z1179⟩,⟨Z2171,Z7193,Z2171,Z2171⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z557 4),Z4713,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R (R Z6166 u64 64) u128 128),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R Z7633 u30 30),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128)⟩,Z3427⟩,⟨⟨Z733,(R (R Z4845 u78 78) u102 102),Z733,Z733⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6526,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u53 Z2728 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4042 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R Z5249 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2007,(R (R Z6945 u64 64) u128 128),Z2007,Z2007⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z372 68),Z4404,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1218,(R Z5707 u102 102),Z1218,Z1218⟩,⟨Z2215,(R (R Z7306 u64 64) u128 128),Z2215,Z2215⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z595,(R Z4750 u78 78),Z595,Z595⟩,⟨Z1496,Z6236,Z1496,Z1496⟩,⟨Z2582,(R (R Z7711 u64 64) u128 128),Z2582,Z2582⟩,Z3528⟩,⟨⟨(R u32 Z764 32),(R Z4893 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1761 u102 102),(R (R Z6652 u64 64) u128 128),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u117 Z2748 117),Z3783⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4114,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1103,Z5339,Z1103,Z1103⟩,⟨Z2053,(R Z7058 u30 30),Z2053,Z2053⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z431 65),(R Z4508 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5812,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2273 112),(R (R Z7410 u64 64) u128 128),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u46 Z656 46),(R Z4773 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u32 Z1555 32),Z6316,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2646,(R Z7805 u111 111),Z2646,Z2646⟩,Z3579⟩,⟨⟨Z888,Z5003,Z888,Z888⟩,⟨Z1816,(R (R Z6763 u64 64) u128 128),Z1816,Z1816⟩,(R u117 Z2780 117),Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22893 ok22893)
