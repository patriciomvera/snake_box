import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38541 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 999913476418306068) (lf 90117)) (node (lf 3288670247) (lf 1117004865827602437) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 9150548926545760272430) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 1022421579755667488) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1006739467) (lf 3391851) (lf 14899429402) (lf 1006739467)) (node (lf 105015105904783) (lf 1135039055815114757) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 7896125300132025040954) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 127558584352872) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 6040027141) (lf 14765293604) (lf 14161191059)) (node (lf 1107989974287270038) (lf 1026933971449659420) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311441649815) (lf 8855401038958056620110) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 7674701295563557027852) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477261) (lf 1116988373152940039) (lf 118760007204926) (lf 33537319477261)) (node (lf 12685025441) (lf 1026932871938015276) (lf 12685025441) (lf 12685025441)) (node (lf 123709890961617) (lf 1022431474018287628) (lf 123709890961617) (lf 123709890961617)) (node (lf 25636552766) (lf 14899331086) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1335431) (lf 3440973) (lf 7231844335302459260950) (lf 1335431)) (node (lf 12416589993) (lf 117656670388310) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 9150666020136072118318) (lf 42336231399437) (lf 42336231399437)) (node (lf 909421) (lf 1022413883576811558) (lf 909421) (lf 909421))) (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 999903581618815008) (lf 80999653353768227677749252)) (node (lf 11216124826914795094032) (lf 131948911886364) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 8855401027962940342330) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 6789068428839538032652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 131950455947292) (lf 103365904662576) (lf 1237015)) (node (lf 16711622809) (lf 136347495645212) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 8412724221582542372950) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 990873291411587086) (lf 8121147479) (lf 8121147479))) (node (node (lf 1288063580436119574) (lf 123154228576308) (lf 127556503011396) (lf 1288063580436119574)) (node (lf 8338874188302428700867) (lf 131948912263212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1022401787740766228) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 999883789603913748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3359063) (lf 127553416003606) (lf 1351813)) (node (lf 33538124898317) (lf 125351037190149) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323533) (lf 1035940071326974004) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 1022431476971077688) (lf 1958115) (lf 1958115))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 999890387747520548) (lf 7600842263877932630150)) (node (lf 1466531) (lf 112155286732828) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966672) (lf 9150611983537613340730) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 7969687071156861091852) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959257) (lf 112159112134700) (lf 103366441533496) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 1135043453861691420) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117012018962432152) (lf 1135032458745249882) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 113643491687329514818043960) (lf 6493974567954688507918) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013838499) (lf 918836587491065914) (lf 15571058792) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1135043453861691436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 1022401787874983958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522845) (lf 6936714443421567451156) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187975) (lf 3490145) (lf 999900282681229338) (lf 1187975)) (node (lf 34637770711055) (lf 1080987064931844192) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758551622) (lf 136347495645236) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315693645) (lf 1044959921408114758) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 95666437472284) (lf 7305757420083579682852) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 1035930175722176540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1531272257321074708) (lf 8855401037858544992332) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2007267) (lf 7969732107153134878732) (lf 2007267) (lf 2007267))) (node (node (lf 50031738724379) (lf 138546786959365) (lf 104466221613116) (lf 50031738724379)) (node (lf 4228341807) (lf 125351036878892) (lf 4228341807) (lf 4228341807)) (node (lf 123160269340878) (lf 9298240002412830916708) (lf 123160269340878) (lf 123160269340878)) (node (lf 1711436585663037500) (lf 101164599672846) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1368103) (lf 927853678659469317) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 8855274920576303972398) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 1022420479841370138) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 999900282278576148) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 90119) (lf 3440955) (lf 14765162516) (lf 90119)) (node (lf 3825541157) (lf 963883578881130574) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1035923578652672046) (lf 6107537483) (lf 6107537483)) (node (lf 136904835915945) (lf 1022435873407041568) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3539307) (lf 90170691190816) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1135043454465704056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 8486421110491804434490) (lf 1712209) (lf 1712209)) (node (lf 909391) (lf 15571116136) (lf 909391) (lf 909391))) (node (node (lf 12013756563) (lf 123151744991237) (lf 999900283486535718) (lf 12013756563)) (node (lf 1515577) (lf 1135020364117164060) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1117005965339344974) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024117) (lf 999906878811570188) (lf 1024117) (lf 1024117))) (node (node (lf 10478020865789331144716) (lf 102263507337268) (lf 127556100358206) (lf 10478020865789331144716)) (node (lf 104466222612640) (lf 1135019264605519916) (lf 104466222612640) (lf 104466222612640)) (node (lf 1013431976714764496) (lf 15234859020) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3416479) (lf 7969669061156398088212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3457359) (lf 8560009908611962896406) (lf 1597579)) (node (lf 3154485291) (lf 1035945571099918422) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 963872580610506804) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909411) (lf 1022431475763118118) (lf 909411) (lf 909411))) (node (node (lf 79174300680324) (lf 3408249) (lf 107762877497376) (lf 79174300680324)) (node (lf 11879702673) (lf 837765192095219740) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353743) (lf 1026922976333479994) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 7674512144379207122956) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429659287) (lf 136348502523932) (lf 107763951239216) (lf 14429659287)) (node (lf 11584834534455804051498) (lf 1080987063388209180) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120901657) (lf 9150621006130030886998) (lf 8120901657) (lf 8120901657)) (node (lf 16712130791) (lf 5903633721598635327502) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214830105) (lf 126450682724357) (lf 14899789894) (lf 2214830105)) (node (lf 6778593349) (lf 1080987063388209196) (lf 6778593349) (lf 6778593349)) (node (lf 107598382910851810972958756) (lf 1022420479438716948) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162383) (lf 6789122476433113088020) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3277145) (lf 7674566195271317061658) (lf 319495)) (node (lf 59927477755949) (lf 126452763508826) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306960629901) (lf 1117005965339246644) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 15235219512) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 3441023) (lf 7231916400593078714404) (lf 1140973581)) (node (lf 31339638579237) (lf 123151745187868) (lf 31339638579237) (lf 31339638579237)) (node (lf 712787) (lf 9150666026733141884986) (lf 712787) (lf 712787)) (node (lf 958563) (lf 84671790792716) (lf 958563) (lf 958563))) (node (node (lf 12416393367) (lf 113254932512775) (lf 104465953177656) (lf 12416393367)) (node (lf 33539064504349) (lf 963865983540641836) (lf 33539064504349) (lf 33539064504349)) (node (lf 190221619183642) (lf 1135039055815114842) (lf 190221619183642) (lf 190221619183642)) (node (lf 136905641107641) (lf 990879888481452046) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351717) (lf 102260621656071) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1008901980485484590) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 1022425977131155478) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 990882087907393556) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187973) (lf 3424613) (lf 999902481704517658) (lf 1187973)) (node (lf 91277957943850287122137102) (lf 1080989263820882020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609573945543) (lf 1080987063388209204) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315497005) (lf 124809469624400) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 8925904924) (lf 103365099356196) (lf 14026940557)) (node (lf 12819308695) (lf 927853678659469340) (lf 12819308695) (lf 12819308695)) (node (lf 1761367) (lf 1080976068271882316) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 999895883695128588) (lf 2023651) (lf 2023651))) (node (node (lf 12483518610) (lf 837765197128482862) (lf 108864268189756) (lf 12483518610)) (node (lf 1564859) (lf 918836583665713196) (lf 1564859) (lf 1564859)) (node (lf 14967029966) (lf 9298276032309361573990) (lf 14967029966) (lf 14967029966)) (node (lf 1711436585663037500) (lf 999903580410855438) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10847144904496058220550) (lf 963882479503720524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028805) (lf 918829987535618094) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755017) (lf 1022435873004388378) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211569) (lf 7969840197942238478356) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 7010456384819777716246) (lf 548899)) (node (lf 7046897705) (lf 1035941172919189582) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 8855446057362144362542) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803273) (lf 1022408385884373028) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403045515) (lf 3441009) (lf 7969822190140798730272) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 102258474057756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 8265069188806141919290) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 7010402336126691033100) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946361877) (lf 125353386082332) (lf 104464745218086) (lf 1946361877)) (node (lf 11511308765289616048152) (lf 1035945568885194780) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8191327264458147414166) (lf 9150666037728258162766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958517) (lf 114358605185036) (lf 958517) (lf 958517))) (node (node (lf 4228128795) (lf 113258623778868) (lf 8560226106682844512324) (lf 4228128795)) (node (lf 1597507) (lf 117653784674348) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 1022405085873045518) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 6051225691885624573972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 990896381692985366) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1117010363385823237) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 1035930175722176564) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 1022418282294476848) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 3187075) (lf 114359947362336) (lf 1171471)) (node (lf 16174686353) (lf 95663551791132) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 1135009369000984634) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 8559955859918876213260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 138547525812252) (lf 114361021104176) (lf 1677910037)) (node (lf 11584834533905444192282) (lf 1080989262411497500) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622509721) (lf 1026943867054456922) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023655) (lf 999881590177972238) (lf 2023655) (lf 2023655))) (node (node (lf 10625756950164750401552) (lf 131948911951879) (lf 122060556337232) (lf 10625756950164750401552)) (node (lf 918844288368394372) (lf 1080989262411497516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644037) (lf 1022435872601735188) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277077) (lf 7674566191972782178324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3473755) (lf 8560009910810986151962) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 131948912263175) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 1026938369496236084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 16845865020) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 9060122629) (lf 96768029491236) (lf 2214731789)) (node (lf 29140480991253) (lf 136347495333916) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 927853679464792140) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 7674566187574735667212) (lf 974931) (lf 974931))) (node (node (lf 14563877013) (lf 125353251864620) (lf 118759604551736) (lf 14563877013)) (node (lf 68723570860061) (lf 1116988373152940076) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 8855473106447699329120) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521802424) (lf 7305649321597894688782) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 55528357437477) (lf 1026922978548154426) (lf 55528357437477) (lf 55528357437477)) (node (lf 7896134315035445444742) (lf 1135002771930906670) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 1044959918186889238) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522851) (lf 6789194534027151147028) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1253521) (lf 3359079) (lf 999903581216161818) (lf 1253521)) (node (lf 97318524510351) (lf 1117018060839911524) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 1080989262411497524) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 1044959922616074328) (lf 16980484325) (lf 16980484325))) (node (node (lf 7674638256168252850316) (lf 102258473926663) (lf 8560145024297365651492) (lf 7674638256168252850316)) (node (lf 12819259543) (lf 1026932871938015260) (lf 12819259543) (lf 12819259543)) (node (lf 12618104419557713788950) (lf 8855446073854818779212) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056403) (lf 7305739392490930634764) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 963865986695086126) (lf 990910677894496316) (lf 18143888236565)) (node (lf 12819341497) (lf 1026922976333217836) (lf 12819341497) (lf 12819341497)) (node (lf 193520556769312) (lf 1022399588180606988) (lf 193520556769312) (lf 193520556769312)) (node (lf 139104127525053) (lf 7969885230639977381902) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503532199) (lf 1008918475643289676) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 9298077843139431333934) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227497) (lf 1044959918455324698) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375413) (lf 103364025614356) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 8559982887014198624278) (lf 1335429)) (node (lf 15637749927) (lf 1117005966212005966) (lf 15637749927) (lf 15637749927)) (node (lf 927853687049044106) (lf 9150611976940543574062) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8855486620552901755048) (lf 1022431475628900388) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624369291) (lf 3359091) (lf 999902482107170848) (lf 13624369291)) (node (lf 62125695688745) (lf 6040158236) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901283135817486237712) (lf 9298086856935755857978) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040714415) (lf 5682263784414951669772) (lf 16040714415) (lf 16040714415))) (node (node (lf 83572884127876) (lf 126452897726492) (lf 101166881374256) (lf 83572884127876)) (node (lf 1515673) (lf 123151745499164) (lf 1515673) (lf 1515673)) (node (lf 9076798001593970114710) (lf 1026938369496268886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555110105316) (lf 14765096972) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1812127759) (lf 8926216244) (lf 118760409858116) (lf 1812127759)) (node (lf 13624713411) (lf 1117010363385823276) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 1022435872199081998) (lf 1876195) (lf 1876195)) (node (lf 3227913) (lf 7231817312605183361044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3424597) (lf 114359276273686) (lf 303109)) (node (lf 12550758539) (lf 1135024762768031830) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 963882476215304244) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 15235153968) (lf 1941731) (lf 1941731))) (node (node (lf 113811198713999) (lf 3416479) (lf 14899478560) (lf 113811198713999)) (node (lf 3557187619) (lf 1080959575597105180) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353681) (lf 9150593969139103825978) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 6789095450437302304780) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 9060122668) (lf 14765391920) (lf 2214797333)) (node (lf 105015911211163) (lf 1117019159478976540) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930329) (lf 1135030259721961562) (lf 136904298930329) (lf 136904298930329)) (node (lf 66527500640313) (lf 7231817309306648477710) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 136348502523956) (lf 122060556402776) (lf 2617548835)) (node (lf 1026932878649892996) (lf 1117019159478976556) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229124) (lf 1044959918052671508) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 8560009907512451268628) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335877) (lf 3375457) (lf 90170288537626) (lf 335877)) (node (lf 1433647) (lf 138547391594586) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 123151745499188) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389533805) (lf 15235317828) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 2953019397) (lf 999900283352317988) (lf 5436088337)) (node (lf 33538661720085) (lf 963872580610506780) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973368901) (lf 963882476483821644) (lf 5973368901) (lf 5973368901)) (node (lf 679987) (lf 87970325725196) (lf 679987) (lf 679987))) (node (node (lf 7969822190145161576596) (lf 126450682658823) (lf 7231979464182001549372) (lf 7969822190145161576596)) (node (lf 68723570745373) (lf 113254932578348) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553499295948) (lf 9298276029010826690656) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 7674638246268285353998) (lf 2072827) (lf 2072827))) (node (node (lf 1026913085091496068) (lf 1116994970222804997) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 837765194242801710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 1022407285701640218) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375405) (lf 96766955749396) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646745) (lf 3178857) (lf 999917874867535898) (lf 1646745)) (node (lf 105015240155279) (lf 1080990363332509798) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439662223) (lf 1135033558256894004) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 15235530972) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 112155286536199) (lf 999907979933827108) (lf 5570224147)) (node (lf 16577454231) (lf 1135019264605519900) (lf 16577454231) (lf 16577454231)) (node (lf 119311441748119) (lf 8855473095452583051340) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 7231970430594467725324) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025429) (lf 1080959575597105157) (lf 14899707964) (lf 33537051025429)) (node (lf 12819308705) (lf 1135009369000722476) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212065) (lf 1022408384273760268) (lf 123710025212065) (lf 123710025212065)) (node (lf 1139548160517701820) (lf 114358739402766) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15503581351) (lf 1035940073541779532) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 9150512897748741242926) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205487591464) (lf 1022407286104293408) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522869) (lf 990899680093700116) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 114359142055956) (lf 155653)) (node (lf 3825541159) (lf 1117004866700378188) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 9298122879135705120814) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 1022424878290599968) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812045835) (lf 3441003) (lf 127553684439066) (lf 1812045835)) (node (lf 105015105872015) (lf 1135039056419192944) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 918836584605384762) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909415) (lf 1818723) (lf 909415) (lf 909415))) (node (node (lf 10403111059) (lf 8926216220) (lf 14899511332) (lf 10403111059)) (node (lf 1107986675349635222) (lf 1035941170838618140) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804250415255) (lf 9150548944137946316878) (lf 135804250415255) (lf 135804250415255)) (node (lf 991349) (lf 990896381021896716) (lf 991349) (lf 991349))) (node (node (lf 33537050976269) (lf 1135002771930857477) (lf 122060556189758) (lf 33537050976269)) (node (lf 12416589985) (lf 1035940071326973996) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 1022435872064864268) (lf 123709890961569) (lf 123709890961569)) (node (lf 25636487230) (lf 127552879132686) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1597575) (lf 3457357) (lf 7969714098252183502870) (lf 1597575)) (node (lf 15637815465) (lf 1008923973201428566) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 9298239972726016966702) (lf 44535388872717) (lf 44535388872717)) (node (lf 893027) (lf 1022421580158320678) (lf 893027) (lf 893027))) (node (node (lf 81000833945388945089052676) (lf 3539315) (lf 8560145022098342395936) (lf 81000833945388945089052676)) (node (lf 11216124826914660876304) (lf 136347495268380) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595533) (lf 9150548933142830039098) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695761) (lf 6936642381429482881036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838675991) (lf 136347495137285) (lf 999903582692556848) (lf 5838675991)) (node (lf 1531963) (lf 138546787336220) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 8486511197877514797142) (lf 6510288969) (lf 6510288969)) (node (lf 974951) (lf 999880490666328078) (lf 974951) (lf 974951))) (node (node (lf 1288063580436119566) (lf 125351036878853) (lf 114362497499206) (lf 1288063580436119566)) (node (lf 1613893) (lf 136347495645228) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1022405086275698708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 8559982885914686996500) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3424599) (lf 6936696432321592819738) (lf 1613957)) (node (lf 33538393350181) (lf 125353251864666) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960629957) (lf 1080976068271767604) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056431) (lf 1022435875017654328) (lf 2056431) (lf 2056431))) (node (node (lf 927837190414786694) (lf 3359103) (lf 6789194542823244169252) (lf 927837190414786694)) (node (lf 1466515) (lf 113254932578332) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906933904) (lf 8855473085556978401338) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367650955440) (lf 990876589812301836) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5973155865) (lf 112155286667271) (lf 7674701319752812838968) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 95661001654316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150593986187843141784) (lf 1080990361923141722) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 7010483402019495477262) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11476983971) (lf 927843783054671877) (lf 15571075176) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 837765192095268910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1022405086409916438) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 7010501419716539875348) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1253511) (lf 3514795) (lf 101165404979226) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1135030260326170720) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551566) (lf 138546787336244) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693613) (lf 15235334214) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 95660598853639) (lf 990895283120865316) (lf 14026940559)) (node (lf 93091568025198314593222676) (lf 1080966172666970140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1531287650886631444) (lf 9150548943038434689100) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 2007251) (lf 990882087370522636) (lf 2007251) (lf 2007251))) (node (node (lf 6107389979) (lf 138547391594540) (lf 990899682778054716) (lf 6107389979)) (node (lf 4228341807) (lf 131948911951916) (lf 4228341807) (lf 4228341807)) (node (lf 15034212566) (lf 9298276031209849946212) (lf 15034212566) (lf 15034212566)) (node (lf 208915598835772) (lf 999902480899211278) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 56628003266595) (lf 927853682350473292) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047028807) (lf 9150422825756193669166) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 1022425977399590938) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 101165002326036) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 14899380244) (lf 155659)) (node (lf 7046766629) (lf 113258623877198) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1080959575597465646) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803301) (lf 124809335013408) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403029131) (lf 3285391) (lf 7674638256163890004000) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 1135043453861691399) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 8855355991966666555450) (lf 53331750412365) (lf 53331750412365)) (node (lf 909359) (lf 5903597691702104670220) (lf 909359) (lf 909359))) (node (node (lf 14161240211) (lf 123154228576284) (lf 101166210285606) (lf 14161240211)) (node (lf 66524279119913) (lf 117653784674332) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068439) (lf 1135020364117262414) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566517) (lf 107761535320076) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478020867438799912972) (lf 112155286732805) (lf 108864805060676) (lf 10478020867438799912972)) (node (lf 104466222547104) (lf 113255738097708) (lf 104466222547104) (lf 104466222547104)) (node (lf 8302034753247350751392) (lf 1022398488803180558) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3449251) (lf 999881590580625428) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3490127) (lf 87970996813846) (lf 1335443)) (node (lf 3959791659) (lf 1080981565829988357) (lf 3959791659) (lf 3959791659)) (node (lf 12249124496039062568972) (lf 102260621656116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909387) (lf 1022435873809694758) (lf 909387) (lf 909387))) (node (node (lf 918813498284261508) (lf 3424633) (lf 990900780410650656) (lf 918813498284261508)) (node (lf 16174686383) (lf 918829986595848220) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573265) (lf 1035930175722438714) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 7969660049559096819724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429642899) (lf 138546786828293) (lf 999907980739133488) (lf 14429642899)) (node (lf 11584834534455804051482) (lf 1117015860944044060) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 103972048137830297584074776) (lf 9150666042126304673878) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 7010438366023221690382) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214830097) (lf 126452763508788) (lf 127556637229126) (lf 2214830097)) (node (lf 6778626117) (lf 1117015860944044076) (lf 6778626117) (lf 6778626117)) (node (lf 107598678076771388835266596) (lf 1022421578950361108) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 6936696429023057936404) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3359067) (lf 7969714100451206758426) (lf 581639)) (node (lf 59926672416781) (lf 126452897726554) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 1135020364117164084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 1022435875286089788) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 3473791) (lf 990888686051000356) (lf 2214731791)) (node (lf 31339638579221) (lf 125351036878876) (lf 31339638579221) (lf 31339638579221)) (node (lf 745555) (lf 9298239979323086733370) (lf 745555) (lf 745555)) (node (lf 958547) (lf 6936696424625011425292) (lf 958547) (lf 958547))) (node (node (lf 14563877015) (lf 117656670355500) (lf 107764488110136) (lf 14563877015)) (node (lf 68723570860085) (lf 95663551791148) (lf 68723570860085) (lf 68723570860085)) (node (lf 190221619118106) (lf 1135043453861691482) (lf 190221619118106) (lf 190221619118106)) (node (lf 136904835801273) (lf 999887087736193038) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29140078338083) (lf 102263641817146) (lf 29140078338083) (lf 29140078338083)) (node (lf 118211393151171) (lf 1026916379263402030) (lf 118211393151171) (lf 118211393151171)) (node (lf 108202919607636519910162470) (lf 1022431474689376278) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3211553) (lf 999889287162134548) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253509) (lf 3457381) (lf 8560136011600552755226) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 1080989262411497479) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 1117015860944044084) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177957) (lf 1044959922079203408) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 9060122652) (lf 7674701308757696561188) (lf 11879587985)) (node (lf 12416508055) (lf 963882476215304220) (lf 12416508055) (lf 12416508055)) (node (lf 48934106587207) (lf 1117004865827717196) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 8560081960708442816524) (lf 2023635) (lf 2023635))) (node (node (lf 12483518602) (lf 837765192095219719) (lf 990906279847919676) (lf 12483518602)) (node (lf 12819325103) (lf 963872580610506796) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 9298276037806919712880) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 104463134605326) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10847144907794660253702) (lf 112156226453509) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973352521) (lf 8412634127599762243630) (lf 5973352521) (lf 5973352521)) (node (lf 66527500754985) (lf 124809334964250) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244337) (lf 990895282047123476) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7231817313704694988822) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1080977167783411717) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 9150593962542034059310) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 1022413883442593828) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 3457393) (lf 999900283083882528) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 112155286667292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 8486430117691059191866) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 7674485122781442850828) (lf 16175194287) (lf 16175194287))) (node (node (lf 3556974613) (lf 126450682527749) (lf 6936804530807277813808) (lf 3556974613)) (node (lf 1405189058262794264) (lf 1080981565829988380) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076798002144061571222) (lf 9298239990318203011150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980582645) (lf 990910674673270796) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214780943) (lf 117653515960325) (lf 114362363281476) (lf 2214780943)) (node (lf 4765294659) (lf 1008923970718318636) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 1022408384407977998) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3383707) (lf 6789095454835348815892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3342673) (lf 999903580947726358) (lf 1089541)) (node (lf 12550791339) (lf 1117010364258517078) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 1080966172666970164) (lf 121509793849541) (lf 121509793849541)) (node (lf 614443) (lf 846773493613166640) (lf 614443) (lf 614443))) (node (node (lf 5301985295) (lf 3219847) (lf 118757993938976) (lf 5301985295)) (node (lf 1080961229026295952) (lf 1008901980485435420) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556881) (lf 8412724206189379584058) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 81373255860236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214797335) (lf 95666437472300) (lf 990910677089189936) (lf 2214797335)) (node (lf 105016045559963) (lf 1117018059967332380) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043081) (lf 1035951066443415642) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023639) (lf 82472901722126) (lf 2023639) (lf 2023639))) (node (node (lf 15100813465) (lf 136347495333893) (lf 14765654096) (lf 15100813465)) (node (lf 8412634141899923931268) (lf 1117018059967332396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 124809334915092) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293461) (lf 7969714097152671875092) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3490139) (lf 87971265249306) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 136347495645189) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 1080981565829988404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 1022431477373730878) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 113258757996549) (lf 7010591500505180471332) (lf 3288473613)) (node (lf 33538930286629) (lf 138546787024924) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 8855365009061525962828) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 7969714092754625363980) (lf 974899) (lf 974899))) (node (node (lf 12416458905) (lf 125353386082348) (lf 1044956072177893432) (lf 12416458905)) (node (lf 33538661785629) (lf 1135002771930857516) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553499295948) (lf 9150621011627589025888) (lf 138553499295948) (lf 138553499295948)) (node (lf 9187586568371679461560) (lf 999889286759481358) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 55528894308389) (lf 1080966172666970117) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 7527109347266800336942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 15234940950) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162407) (lf 6936768486617095995412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384593) (lf 3408231) (lf 8560145018799807512602) (lf 1384593)) (node (lf 105015240155303) (lf 1117018059967332359) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439695047) (lf 1117018059967332404) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676941) (lf 14496325720) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 102263641554972) (lf 104464611000356) (lf 1543675923)) (node (lf 12013854871) (lf 1035940071326973980) (lf 12013854871) (lf 12013854871)) (node (lf 12618104419007622332438) (lf 8486529206778466173004) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056371) (lf 999900281741705228) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236557) (lf 95666437832750) (lf 118759872987196) (lf 18143888236557)) (node (lf 12819341489) (lf 1035930175722176556) (lf 12819341489) (lf 12819341489)) (node (lf 193520556703776) (lf 1022401787203895308) (lf 193520556703776) (lf 193520556703776)) (node (lf 1139548161054703836) (lf 990900779202691086) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745419427) (lf 1026932871938015237) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 927837186790375470) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 10335576090) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 990896381558767636) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 84672461881366) (lf 1597573)) (node (lf 11879653541) (lf 1135020364117164037) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 8855473078959908634670) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 1022435873675477028) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 8560136014899087638560) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 123151745122332) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461298454544) (lf 963872580879171642) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1080995317645164718) (lf 5903624713299868942348) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 83572884127876) (lf 131948911755269) (lf 7231970450385677025328) (lf 83572884127876)) (node (lf 2039993) (lf 125351037190172) (lf 2039993) (lf 2039993)) (node (lf 1777753) (lf 1080981565830021206) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 14899314700) (lf 2023543) (lf 2023543))) (node (node (lf 4228079639) (lf 6040223751) (lf 122060556238916) (lf 4228079639)) (node (lf 14161584323) (lf 123151745499180) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 1044959917650018318) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 7674539170375017906196) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3473749) (lf 122060555862038) (lf 565253)) (node (lf 837765199679471754) (lf 123151745499141) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724033677) (lf 112156226453556) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 16845766704) (lf 2056429) (lf 2056429))) (node (node (lf 113811198697611) (lf 3441021) (lf 127554087092256) (lf 113811198697611)) (node (lf 3557187603) (lf 1116988373152940060) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966728) (lf 9298167921729048674362) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 6936669403027247153164) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410069) (lf 102258474057733) (lf 14899609648) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 1135033558256893980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117015867454570696) (lf 1035953265466703962) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164312) (lf 990876589946519566) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87650737709102135901454371) (lf 138546787024901) (lf 14765719640) (lf 87650737709102135901454371)) (node (lf 1630279) (lf 1135033558256893996) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 9932922900) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375389) (lf 87970862596116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598021) (lf 3408225) (lf 999895884634652698) (lf 598021)) (node (lf 34637904994343) (lf 138546787336199) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 125351037190196) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 1022431477910601798) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 8925839388) (lf 101166076067876) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 102260621656092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5570600981) (lf 8265105227498765598796) (lf 5570600981) (lf 5570600981)) (node (lf 13651122103079349665842) (lf 6936714439023520940044) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1269787) (lf 131950321729580) (lf 990896384243122236) (lf 1269787)) (node (lf 16980091067) (lf 117653515960364) (lf 16980091067) (lf 16980091067)) (node (lf 16913244364) (lf 9150621013826612281444) (lf 16913244364) (lf 16913244364)) (node (lf 2056379) (lf 96766553096206) (lf 2056379) (lf 2056379))) (node (node (lf 1026913085091496068) (lf 1116994971095728186) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 8264979110216524578862) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1022408385213284378) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440941) (lf 6936804515414115024916) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646761) (lf 3309929) (lf 118757591285786) (lf 1646761)) (node (lf 131404458762415) (lf 1080990363466727526) (lf 131404458762415) (lf 131404458762415)) (node (lf 131406606491791) (lf 1117024657037197364) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211047) (lf 1802339) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 112159246352412) (lf 999913477492047908) (lf 10134659219)) (node (lf 16577257623) (lf 963883575726948380) (lf 16577257623) (lf 16577257623)) (node (lf 122610110881991) (lf 9150621000632472748108) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 990895281510252556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025421) (lf 1080959577006932014) (lf 127555966140476) (lf 33537051025421)) (node (lf 12819243169) (lf 927853678659469356) (lf 12819243169) (lf 12819243169)) (node (lf 123710025179345) (lf 1022418279878557708) (lf 123710025179345) (lf 123710025179345)) (node (lf 9335178535360133824700) (lf 118756785979406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486285992611741450374) (lf 1080976068271767557) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 9298086850338686091310) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205353373736) (lf 1022408385615937568) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178809) (lf 999906879348441108) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 118757188632596) (lf 286725)) (node (lf 7046766631) (lf 1135019264605519877) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1008901980485795886) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1022425977802244128) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885787659) (lf 3457387) (lf 6936714450018637217824) (lf 2885787659)) (node (lf 131403384938639) (lf 1135039055815114759) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 8265060181606887161914) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 1859806) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 6040027143) (lf 127554355527716) (lf 12013723795)) (node (lf 1107989974287171734) (lf 1080977167783411740) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976631447) (lf 1026933971449757774) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 999903580276637708) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478020867438799962132) (lf 1135002772535476270) (lf 14765506622) (lf 10478020867438799962132)) (node (lf 855787295642878112) (lf 1080976068271767596) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709890896033) (lf 124809469067276) (lf 123709890896033) (lf 123709890896033)) (node (lf 210014640652350) (lf 5903633724897170210836) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1204363) (lf 3490125) (lf 990879889018322966) (lf 1204363)) (node (lf 15637881001) (lf 1026938371710943318) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 9298276001523035996206) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893003) (lf 1022424878693253158) (lf 893003) (lf 893003))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 104464342564896) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 138546786959388) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573321) (lf 9298122885732774887482) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 7010429357724455305228) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777027746147745798) (lf 136348368306204) (lf 104465416306736) (lf 10256777027746147745798)) (node (lf 34638710399003) (lf 1026943867054456860) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120967257) (lf 9150593984532266614870) (lf 8120967257) (lf 8120967257)) (node (lf 974935) (lf 81373390077966) (lf 974935) (lf 974935))) (node (node (lf 1288063580033433614) (lf 125353251864628) (lf 122060556255302) (lf 1288063580033433614)) (node (lf 6778560579) (lf 138546787336236) (lf 6778560579) (lf 6778560579)) (node (lf 107598678076773038304280644) (lf 1022413882368851988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 84672327663636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3473751) (lf 7010483408616565243930) (lf 122887)) (node (lf 26941055082509) (lf 125353386082394) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1117004865827602484) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 124809469427768) (lf 1958091) (lf 1958091))) (node (node (lf 927837190347636870) (lf 3383707) (lf 6936768495413189017636) (lf 927837190347636870)) (node (lf 12550824099) (lf 117653515960348) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609772716176) (lf 9150620990736868098106) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085497268139327664) (lf 999883789067042828) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893333) (lf 112159246352428) (lf 990896383974686776) (lf 10268893333)) (node (lf 1548349) (lf 837765192095219756) (lf 1548349) (lf 1548349)) (node (lf 1117015867454455960) (lf 1117019159478976602) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238745) (lf 7231844330904412749838) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013854883) (lf 963872583764852794) (lf 12013854883) (lf 12013854883)) (node (lf 118210990497987) (lf 918829986595897390) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 1022407285433204758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490079) (lf 7231862348601457147924) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384583) (lf 3375461) (lf 7010609509406131847194) (lf 1384583)) (node (lf 91277957880799342247591950) (lf 1035953267547095140) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12322920480632667160590) (lf 1026943867054456884) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501005) (lf 1022435876628267088) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 95666571690012) (lf 999902482375606308) (lf 10805715085)) (node (lf 12416606359) (lf 1116994970222805020) (lf 12416606359) (lf 12416606359)) (node (lf 1531287650483863572) (lf 9298122895628379537484) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2007219) (lf 999889286625263628) (lf 2007219) (lf 2007219))) (node (node (lf 102264984453258) (lf 95666437521454) (lf 8560172059089269456956) (lf 102264984453258)) (node (lf 516155) (lf 136347495333932) (lf 516155) (lf 516155)) (node (lf 15034212558) (lf 9150666050922397696102) (lf 15034212558) (lf 15034212558)) (node (lf 208915598770236) (lf 103363622961166) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10846892702916925472774) (lf 927853682484691020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416069) (lf 9297996778346138517550) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 936833391532834842) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 7010609506107596963860) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 127553281785876) (lf 548875)) (node (lf 3825606697) (lf 1008919575154917454) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 1116988373153300526) (lf 6107521091) (lf 6107521091)) (node (lf 132506789388489) (lf 124809469231136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3375473) (lf 999895885037305888) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 95660598984732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 9150503897146556252218) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 6051171644292049518604) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 123154362794012) (lf 999902482509824038) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 1008923970718318620) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804116066455) (lf 9150593980134220103758) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 999907978323214348) (lf 958565) (lf 958565))) (node (node (lf 2214813719) (lf 112159112134708) (lf 7969930296323065118788) (lf 2214813719)) (node (lf 104465954111648) (lf 1080977167783411756) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714764448) (lf 1022399588314824718) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3482023) (lf 82473304375316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3211601) (lf 96767089967126) (lf 1597587)) (node (lf 3154468899) (lf 1080981567239487574) (lf 3154468899) (lf 3154468899)) (node (lf 12249124497688531337228) (lf 1008908577555300404) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909355) (lf 1044959919260631078) (lf 909355) (lf 909355))) (node (node (lf 112159649513604) (lf 3449251) (lf 990906277968871456) (lf 112159649513604)) (node (lf 132503030849681) (lf 927837185984806940) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595473) (lf 1080966172667232314) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 990873291277369356) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963853893275631750) (lf 138547391594524) (lf 108863462883376) (lf 963853893275631750)) (node (lf 11584834534455803985946) (lf 1135030259721961500) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709622509769) (lf 9298239994716249522262) (lf 123709622509769) (lf 123709622509769)) (node (lf 2040055) (lf 7231799294908138962958) (lf 2040055) (lf 2040055))) (node (node (lf 6509830173) (lf 131948911951877) (lf 8560262142076933308496) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 1135030259721961516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 1022425976996937748) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195157) (lf 7010483405318030360596) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3391835) (lf 990879889286758426) (lf 1171591)) (node (lf 33538124849165) (lf 131948912263173) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 117653784674356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056395) (lf 12617277500) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 3506559) (lf 999895885305741348) (lf 3288473615)) (node (lf 33538661834789) (lf 126450682724380) (lf 33538661834789) (lf 33538661834789)) (node (lf 680003) (lf 9298276008120105762874) (lf 680003) (lf 680003)) (node (lf 958515) (lf 7010483400919983849484) (lf 958515) (lf 958515))) (node (node (lf 10805780629) (lf 6040158213) (lf 999907981276004408) (lf 10805780629)) (node (lf 33539064438813) (lf 1026916379263352876) (lf 33539064438813) (lf 33539064438813)) (node (lf 1558295504352788506) (lf 8486529217773582450784) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121531563521933528) (lf 87970459942926) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 55528894275619) (lf 1008908577555300357) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 1080959575597154350) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 1022435872735952918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 8560027921910960783380) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384581) (lf 3506533) (lf 103364428267546) (lf 1384581)) (node (lf 97318524510375) (lf 1080989263955099748) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606508239) (lf 1135030259721961524) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980517101) (lf 15235416144) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 102258473926661) (lf 990896382632509476) (lf 14027071633)) (node (lf 16577405079) (lf 112156226453532) (lf 16577405079) (lf 16577405079)) (node (lf 48934106488855) (lf 8412724216084984234060) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 96766418878476) (lf 2023603) (lf 2023603))) (node (node (lf 102264984453258) (lf 918829990421299246) (lf 999913479102660668) (lf 102264984453258)) (node (lf 1564847) (lf 102260621656108) (lf 1564847) (lf 1564847)) (node (lf 53332287299617) (lf 1022395190134030348) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104664527037) (lf 7305793436785970806798) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745435815) (lf 112159112249420) (lf 11745435815) (lf 11745435815)) (node (lf 7047094345) (lf 8855355985369596788782) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 124809469181978) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260721) (lf 999902481301864468) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 990876590483390486) (lf 1138821)) (node (lf 11879653543) (lf 1080977169192976462) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 9298167915131978907694) (lf 13893198019) (lf 13893198019)) (node (lf 9150666052579048063176) (lf 1022418281489170468) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624270987) (lf 3482023) (lf 101165807632416) (lf 13624270987)) (node (lf 1450033) (lf 113254932512796) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 8855364999165921312826) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 990869992742436876) (lf 16040911055) (lf 16040911055))) (node (node (lf 3557007381) (lf 126452763508764) (lf 990893084902883376) (lf 3557007381)) (node (lf 11511308765289616048152) (lf 1117010363385823260) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 9298276019115222040654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 118756651761676) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228128791) (lf 117656670355508) (lf 999917877686108228) (lf 4228128791)) (node (lf 5570617411) (lf 1035945568885194796) (lf 5570617411) (lf 5570617411)) (node (lf 827491) (lf 1022425976594284558) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 6936669407425293664276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3375445) (lf 8560145016600784257046) (lf 106501)) (node (lf 11745452171) (lf 1117010364392734806) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 1116994970222805044) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164704931299370) (lf 1044959919931719728) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 122060555943968) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 1026916379263352860) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 8486511182484352008250) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 990874390789013516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825410071) (lf 3490021381) (lf 118759067680816) (lf 3825410071)) (node (lf 103916399648923) (lf 1135032458745249820) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043033) (lf 1080987063388209242) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 5903651735997144842254) (lf 2039929) (lf 2039929))) (node (node (lf 15100813457) (lf 136348368306228) (lf 14899871824) (lf 15100813457)) (node (lf 1026930679425286276) (lf 1135032458745249836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 122055723606036) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 990879888884105236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 139269) (lf 3539291) (lf 6936714446720102334490) (lf 139269)) (node (lf 90673421238057828838834188) (lf 136348368306266) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 1117010363385823284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 124809469476926) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 131950321729543) (lf 7231952429390097743908) (lf 5435957261)) (node (lf 33538930286613) (lf 918836583665713180) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 9150512914241415659596) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 990879888347234316) (lf 811091) (lf 811091))) (node (node (lf 14563942553) (lf 126450682658821) (lf 14765457464) (lf 14563942553)) (node (lf 68723570810925) (lf 102258474123308) (lf 68723570810925) (lf 68723570810925)) (node (lf 15034196172) (lf 9298194964217533874272) (lf 15034196172) (lf 15034196172)) (node (lf 1121531562716496056) (lf 90169483231246) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 55528894341157) (lf 1080966174076698682) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 7600896323561772761134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 16845553686) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 990888684977258516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3424615) (lf 104463939911706) (lf 1646737)) (node (lf 97318524477583) (lf 1135032458745249797) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 1080990361923141684) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484301) (lf 15235481688) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 112155286536197) (lf 990899681167441956) (lf 1812111379)) (node (lf 12819161239) (lf 1080976068271767580) (lf 12819161239) (lf 12819161239)) (node (lf 122610110882003) (lf 8855464088253328293964) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 101164465455116) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477275) (lf 1026916381478387758) (lf 122060556173372) (lf 33537319477275)) (node (lf 12819341473) (lf 1080966172666970156) (lf 12819341473) (lf 12819341473)) (node (lf 123710025212121) (lf 1022405085738827788) (lf 123710025212121) (lf 123710025212121)) (node (lf 1139548161054703804) (lf 8560181040999756775438) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127005338427555) (lf 1026932874152804428) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 8486430111093989425198) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 15234973722) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 999903580813508628) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 6789122477532624715798) (lf 1138823)) (node (lf 12416524453) (lf 1135020364721520718) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 9150620984139798331438) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579047833768) (lf 1044959919126413348) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 3424627) (lf 103364830920736) (lf 1155085)) (node (lf 62125695672337) (lf 125351036813340) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461164236816) (lf 8265105217603160948794) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 6051198665889813790732) (lf 1974385) (lf 1974385))) (node (node (lf 10000416900) (lf 131950321729564) (lf 999902483180912688) (lf 10000416900)) (node (lf 16711622825) (lf 126450683035676) (lf 16711622825) (lf 16711622825)) (node (lf 6510288983) (lf 1117010363385856086) (lf 6510288983) (lf 6510288983)) (node (lf 991351) (lf 127552744914956) (lf 991351) (lf 991351))) (node (node (lf 4228079631) (lf 9060433972) (lf 14765555780) (lf 4228079631)) (node (lf 13624729795) (lf 125351037190188) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 15234875406) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 7969687075554907602964) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3490133) (lf 14765178902) (lf 1155205)) (node (lf 26941055131661) (lf 123154228576346) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960662733) (lf 1008918473160097844) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 1022421581366280248) (lf 1941707) (lf 1941707))) (node (node (lf 783705509597364358) (lf 3473789) (lf 6936723459416915230756) (lf 783705509597364358)) (node (lf 3959840787) (lf 1135002771930857500) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 8486529196882861523002) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587504) (lf 7010456379322219577356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893717) (lf 102263507337260) (lf 127555160834096) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 1117024657037197340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008925627905540248) (lf 1080989262411497562) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164280) (lf 999883789201260558) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11208532131) (lf 138547391594548) (lf 14899937368) (lf 11208532131)) (node (lf 56630687948871) (lf 1117024657037197356) (lf 56630687948871) (lf 56630687948871)) (node (lf 8707908163813707907236) (lf 15234924564) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440925) (lf 6125057704176870785044) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605869320014184452) (lf 3440993) (lf 96767358402586) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 1035951068523839584) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 126450683035700) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 1022435875957178438) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 9060057116) (lf 7010609514903689986084) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1008908577555300380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973254165) (lf 8412679180088710447180) (lf 5973254165) (lf 5973254165)) (node (lf 2023669) (lf 7010501415318493364236) (lf 2023669) (lf 2023669))) (node (node (lf 3959660571) (lf 136347495268357) (lf 999903583497863228) (lf 3959660571)) (node (lf 16912982202) (lf 6040223788) (lf 16912982202) (lf 16912982202)) (node (lf 138553499295948) (lf 9298194966416557129828) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 7305739393590442262542) (lf 2072701) (lf 2072701))) (node (node (lf 125355399856260) (lf 1135009369000722437) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528773) (lf 8412553062806469427246) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1022413882771505178) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 7010591491709087449108) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7379454317793767374980) (lf 3342697) (lf 122060555894810) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 1117019160351539302) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 1135039055815114804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 925807) (lf 1859804) (lf 925807) (lf 925807))) (node (node (lf 10403094675) (lf 113258757996572) (lf 118758262374436) (lf 10403094675)) (node (lf 855785096216887446) (lf 113255738097692) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804653084887) (lf 9298194953222417596492) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 999902480764993548) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 1080959575597105159) (lf 114361960628286) (lf 18143888187405)) (node (lf 12685090993) (lf 963882476215304236) (lf 12685090993) (lf 12685090993)) (node (lf 123710025179297) (lf 1022421578413490188) (lf 123710025179297) (lf 123710025179297)) (node (lf 25636552814) (lf 122060555796494) (lf 25636552814) (lf 25636552814))) (node (node (lf 1384489) (lf 1080976069681348684) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 963865983809404974) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404901) (lf 1022413883174158368) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211577) (lf 107762072190996) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 122060555845652) (lf 548869)) (node (lf 3288670245) (lf 1135019265209892940) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1026916379263713326) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 1022431475360464928) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033271307) (lf 3506539) (lf 999889287967440928) (lf 5033271307)) (node (lf 131404458745999) (lf 1135043453861691397) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 8412634134196832010298) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 2056414) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 9060433948) (lf 96768163708966) (lf 14161207443)) (node (lf 1107989973884518550) (lf 1117005965339246620) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 118211661586583) (lf 1080977167783510094) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 104463000387596) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478020867438799962124) (lf 102258474123269) (lf 14899724350) (lf 10478020867438799962124)) (node (lf 104466222612656) (lf 1117004865827602476) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709622460577) (lf 1044959917515800588) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162371) (lf 6789077440436839301140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3408207) (lf 999887088273063958) (lf 1335435)) (node (lf 1400875) (lf 1026938371845161046) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 918836583665713204) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 892971) (lf 1022425978204897318) (lf 892971) (lf 892971))) (node (node (lf 112709673787531) (lf 3375481) (lf 999906880153747488) (lf 112709673787531)) (node (lf 132503030849705) (lf 95661001654300) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595529) (lf 1008908577555562554) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 7231790286609372577804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118207768879251) (lf 136347495137287) (lf 990899681972748336) (lf 118207768879251)) (node (lf 34638576115739) (lf 1035951066443415580) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510288921) (lf 8855464093750886432854) (lf 6510288921) (lf 6510288921)) (node (lf 7986798679) (lf 5682272792713718054926) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 125351036878855) (lf 14765572166) (lf 1318945)) (node (lf 5167980613) (lf 1026943867054456876) (lf 5167980613) (lf 5167980613)) (node (lf 107598678076773038304280612) (lf 1022418280415428628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260685) (lf 6051252713483388846100) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3227993) (lf 7231844337501482516506) (lf 188423)) (node (lf 33538393350157) (lf 126450683035653) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 113255738097716) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 1044959920468590648) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 3408255) (lf 7010555471708161441828) (lf 1187857)) (node (lf 12550824083) (lf 6040223772) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 9298194943326812946490) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 8559982881516640485388) (lf 974965) (lf 974965))) (node (node (lf 10805780631) (lf 113258623778860) (lf 999903583229427768) (lf 10805780631)) (node (lf 33539064504365) (lf 918829986595848236) (lf 33539064504365) (lf 33539064504365)) (node (lf 190221619183690) (lf 1117024657037197402) (lf 190221619183690) (lf 190221619183690)) (node (lf 136905641238713) (lf 7674566188674247294990) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8338730055520019054755) (lf 102260621656069) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 95663551840302) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 1022408384944848918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522847) (lf 7305649324896429572116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646727) (lf 3391845) (lf 990895282449776666) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 1035953267681312868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 1035951066443415604) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389500973) (lf 124809335406672) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3489890309) (lf 8560136017098110894116) (lf 11879456909)) (node (lf 12819308711) (lf 1135009369000722460) (lf 12819308711) (lf 12819308711)) (node (lf 1531287650886516756) (lf 1026932871938129996) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2056439) (lf 90169349013516) (lf 2056439) (lf 2056439))) (node (node (lf 10403070090) (lf 837765192095219717) (lf 107764756545596) (lf 10403070090)) (node (lf 516143) (lf 138546787024940) (lf 516143) (lf 516143)) (node (lf 123160269340878) (lf 9298240003512342544486) (lf 123160269340878) (lf 123160269340878)) (node (lf 1711436585663037500) (lf 990896381156114446) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88859811084653856798556166) (lf 963882479369502796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 7896125293534955274286) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 1022431474957811738) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522863) (lf 7231970434992514236436) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 5903651740395191353366) (lf 548883)) (node (lf 7046832169) (lf 1026933973664432206) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 1135002771931217966) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 15235022880) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3408241) (lf 96767761055776) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 3490021404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192783) (lf 927843783860142138) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 6936615359831718608908) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 125353251864604) (lf 103365233573926) (lf 1220629)) (node (lf 1405154423310975000) (lf 1026938369496236060) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076798002144061571270) (lf 9298185947122674466894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564533) (lf 999913475881435148) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813711) (lf 112159246352436) (lf 990906280384790596) (lf 2214813711)) (node (lf 103366442483872) (lf 1135020364117164076) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013431976714698912) (lf 1022401787338113038) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3514795) (lf 5903651739295679725588) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3244369) (lf 103364159832086) (lf 1597603)) (node (lf 3959808043) (lf 1080981567373705302) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301387) (lf 1026922976333217844) (lf 121510062301387) (lf 121510062301387)) (node (lf 811083) (lf 15235072038) (lf 811083) (lf 811083))) (node (node (lf 112159850864772) (lf 3473785) (lf 999913477223612448) (lf 112159850864772)) (node (lf 16174686377) (lf 963865983540641820) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556937) (lf 1116994970223067194) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 999880490532110348) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 138546786828295) (lf 999913478297354288) (lf 1253401)) (node (lf 11584825526706189451290) (lf 1035953265466703900) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930391) (lf 9298276023513268551766) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 990874390923231246) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830169) (lf 131950321729588) (lf 118761215164496) (lf 6509830169)) (node (lf 125907840344261) (lf 1035953265466703916) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132901) (lf 1022431474555158548) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227925) (lf 7231844334202947633172) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3440987) (lf 999887088541499418) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 131950321729626) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 1008923970718318644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 15235252284) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 3539327) (lf 8560081973902582349860) (lf 5435957263)) (node (lf 33538661834773) (lf 131948911951900) (lf 33538661834773) (lf 33538661834773)) (node (lf 679955) (lf 7896134317226884448332) (lf 679955) (lf 679955)) (node (lf 974947) (lf 7231844329804901122060) (lf 974947) (lf 974947))) (node (node (lf 12416393365) (lf 8926216236) (lf 999913478834225208) (lf 12416393365)) (node (lf 68723570860077) (lf 1080959575597105196) (lf 68723570860077) (lf 68723570860077)) (node (lf 1558295504352788506) (lf 8855464099248444571744) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121531563521933496) (lf 6936714440123032567822) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 29140078370853) (lf 1008908580038639674) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 1116988373152989230) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 124809469149206) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277089) (lf 90169885884436) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646725) (lf 3539301) (lf 990896381961420826) (lf 1646725)) (node (lf 105015240155307) (lf 1117018059967332357) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609573945487) (lf 1035953265466703924) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177933) (lf 124809469689944) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 102263507337244) (lf 999903581887250468) (lf 14027202705)) (node (lf 12819259559) (lf 1008918473160097820) (lf 12819259559) (lf 12819259559)) (node (lf 12618104419557713788998) (lf 8486511192379956658252) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056419) (lf 6936804511016068513804) (lf 2056419) (lf 2056419))) (node (node (lf 102264984453258) (lf 927837189676056622) (lf 114361826410556) (lf 102264984453258)) (node (lf 12819325103) (lf 1008908577555300396) (lf 12819325103) (lf 12819325103)) (node (lf 193520556769360) (lf 1022398488668962828) (lf 193520556769360) (lf 193520556769360)) (node (lf 139104664395965) (lf 107761669537806) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 127005338443943) (lf 112159246467148) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 9150503890549486485550) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227529) (lf 138003608715290) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309873) (lf 8560136008302017871892) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 999883789738131478) (lf 1204357)) (node (lf 12416524455) (lf 1080977169327194190) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 8855464071760653877294) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 1022421580024102948) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 3506545) (lf 990895282852429856) (lf 11476885643)) (node (lf 62125695688749) (lf 117653515894812) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 9150512904345811009594) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 78074720927756) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 126450682527751) (lf 999900284157624368) (lf 83417800140907063963435012)) (node (lf 1515689) (lf 1135024762163740700) (lf 1515689) (lf 1515689)) (node (lf 9076798002144061472918) (lf 1008923970718351446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 122060555780108) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228128783) (lf 6040223749) (lf 8560262135479863541828) (lf 4228128783)) (node (lf 13356277955) (lf 1080981565829988396) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 7010456383720266088468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3391829) (lf 104463671476246) (lf 172037)) (node (lf 12550758563) (lf 1135024762163740677) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1135009369000722484) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 11811971120) (lf 1958125) (lf 1958125))) (node (node (lf 96216999387275) (lf 3391869) (lf 14765260832) (lf 96216999387275)) (node (lf 3959857203) (lf 1035923578652311580) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 8855446063959214129210) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 5903651734897633214476) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893719) (lf 8925904940) (lf 122060556075056) (lf 5972893719)) (node (lf 103916399583387) (lf 1080990361923141660) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930377) (lf 1117015860944044122) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440164409) (lf 7010456380421731205134) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 123156108083344) (lf 136347495333895) (lf 127557308317776) (lf 123156108083344)) (node (lf 1026932878448541828) (lf 1080990361923141676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705543946405) (lf 124809469132820) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277079) (lf 999887088138846228) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204805) (lf 3318163) (lf 999889287564787738) (lf 204805)) (node (lf 90673421238059478307602444) (lf 138546787336197) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 1135024762163740724) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 1044959920871243838) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 138547525812229) (lf 990893084097576996) (lf 3288604689)) (node (lf 31339638464533) (lf 927843783054671900) (lf 31339638464533) (lf 31339638464533)) (node (lf 117661905731730) (lf 9298086866831360507980) (lf 117661905731730) (lf 117661905731730)) (node (lf 811059) (lf 999887087601975308) (lf 811059) (lf 811059))) (node (node (lf 14564139161) (lf 126452763508780) (lf 14899675192) (lf 14564139161)) (node (lf 68723570810909) (lf 112155286732844) (lf 68723570810909) (lf 68723570810909)) (node (lf 16913268957) (lf 9298240000213807661152) (lf 16913268957) (lf 16913268957)) (node (lf 1121530463204868280) (lf 91268994875406) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 92370051022980) (lf 1080966172666970119) (lf 92370051022980) (lf 92370051022980)) (node (lf 8486466157489772093574) (lf 7896044228741662457902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 1022405086678351898) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326247) (lf 999895884231999508) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384601) (lf 3457383) (lf 114359544709146) (lf 1384601)) (node (lf 131403519221927) (lf 1135032459349426276) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 1117019159478976564) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135039063399366860) (lf 16846094424) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5570207763) (lf 112159112134684) (lf 107763145932836) (lf 5570207763)) (node (lf 16577454247) (lf 1117004865827602460) (lf 16577454247) (lf 16577454247)) (node (lf 119311441748167) (lf 9150611993433217990732) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 7010609501709550452748) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 1035923580733145134) (lf 14765490236) (lf 15944730714125)) (node (lf 12819308721) (lf 1116994970222805036) (lf 12819308721) (lf 12819308721)) (node (lf 123710025212113) (lf 1022407284762116108) (lf 123710025212113) (lf 123710025212113)) (node (lf 1139548161054572732) (lf 108861181181966) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15503515811) (lf 1035940073407561804) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 8855364992568851546158) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 16845586458) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506485) (lf 104463537258516) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 7010483406417541988374) (lf 1204359)) (node (lf 15637749925) (lf 117653784674309) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 9298194936729743179822) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052578913616040) (lf 15235055652) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 42334217805837) (lf 3473779) (lf 990896382364074016) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 126450682658844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858317001) (lf 8486466146488078221370) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 6493920523659648335884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10201768068) (lf 131948911755271) (lf 8560136023695180660784) (lf 10201768068)) (node (lf 16711622825) (lf 131948912263196) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 1135024762163773526) (lf 8120901719) (lf 8120901719)) (node (lf 8121147495) (lf 6051198666989325418510) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228046863) (lf 123151745187845) (lf 14899773508) (lf 4228046863)) (node (lf 14161600707) (lf 126450683035692) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 16845488142) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 990876590349172756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3539285) (lf 14899396630) (lf 1220741)) (node (lf 24741897609229) (lf 123154362794074) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1026932871938015284) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 1022425979412856888) (lf 1941675) (lf 1941675))) (node (node (lf 927820697673220230) (lf 3506557) (lf 7231871364596804927524) (lf 927820697673220230)) (node (lf 1532083) (lf 102258474123292) (lf 1532083) (lf 1532083)) (node (lf 8855378520966094717072) (lf 8855464078357723643962) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 7674539165976971395084) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825475609) (lf 112155286667269) (lf 7010609525898806263864) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 1135039055815114780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454570648) (lf 1117018059967332442) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466033208) (lf 84671925010446) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476967587) (lf 918836583665713157) (lf 1818844) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1135039055815114796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 16845537300) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490077) (lf 6493992585651732906004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1106053) (lf 3473761) (lf 6936804518712649908250) (lf 1106053)) (node (lf 34637904994319) (lf 1080987064797626464) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028197523471) (lf 131948912263220) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389501029) (lf 124809469542470) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 95660598853637) (lf 7231970443788607258660) (lf 10805715087)) (node (lf 93091568007182266614972436) (lf 1026922976333217820) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1531287650886631492) (lf 8486466156383682871372) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 2056437) (lf 7231862344203410636812) (lf 2056437) (lf 2056437))) (node (node (lf 6107144219) (lf 136348368306220) (lf 8560145037491505184828) (lf 6107144219)) (node (lf 1564735) (lf 123151745187884) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 9150666049822886068324) (lf 123710025162959) (lf 123710025162959)) (node (lf 208915598835820) (lf 999900281875922958) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 125355601207428) (lf 1135009369605242938) (lf 125355601207428) (lf 125355601207428)) (node (lf 5436416071) (lf 8486340039101441851438) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1022418280818081818) (lf 1908841) (lf 1908841)) (node (lf 3506477) (lf 7969822183543728963604) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1138699) (lf 3359083) (lf 14765211674) (lf 1138699)) (node (lf 96218744414351) (lf 1135033558861054054) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 1135043453861691444) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 2056412) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 117656804573212) (lf 1044956070835716132) (lf 12013707411)) (node (lf 1107989974287270054) (lf 1008919572671741980) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110881943) (lf 9298239989218691383372) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 103363488743436) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477269) (lf 1116988374025961518) (lf 999917877283455038) (lf 33537319477269)) (node (lf 12685090977) (lf 112156226453548) (lf 12685090977) (lf 12685090977)) (node (lf 123710025113761) (lf 1022425976460066828) (lf 123710025113761) (lf 123710025113761)) (node (lf 210014640652350) (lf 14765113358) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2751782949) (lf 1080976069815566412) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 8855401021365870575662) (lf 14564335817) (lf 14564335817)) (node (lf 136904835916005) (lf 1022420480244023328) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227961) (lf 990906277163565076) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p38541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f3a34dc1ed0d351f9e9338c7f0fce199c5b25275a4da230a3f3c6370c821a6c10c821324ce31fc3f392750cf21dfc4618793116a1d845b2835915a11f9e37e87070b7631ca3c8c7910fcd499e5b2869b24ce49d639181f118ed499e34d8213043249e463986630b2a19e40f081ed03e22f3c63b822924e630d41b192670f0a499446388c9052e1e243c58c7b110221d434886350b9a11746245273857e0d6c9455269915a21d2931c229052e098a34dd26318c21a6c5e781f50d3231242058c7724fe49d290ec35b0675211643b889510891a6e9319271038a19e40f0869b18921a4463d9273243a18cc943926924c94a1e931927103c2071434d8c490d221a54939921d0c4a0d1463b92750f1222dc1b18c3506b64a22939cc7b24d219e4939928b186a0d8c93252718e464a1a90ec34518c219e4938921d186949c6931928718c22d9493181c50b2e08a4949469b98c2102c93181c50cf2078434d8c7b0d1e31dc2cb872316ca08a4938928d252630d2932c78524ca098a949c6790c8e190c1b4835b068631fc0ad86670a964a4631a8851251f2254442528d868a487690e8ad0a4e319e4938928b8c8e190c67c521d845e0d8c0b0921d0f09487e0b0921e8d37115c12c92630d3a07dc34d52898eca31fa943c1f718ed4a1632c875ea4f3190431b9278a507230c3c99281916a1d7a93fc78924fb21348e7526398c2132c931869718ee1c8c33c922124c61a64624927b8816151a93ac7230cf249d293cc7170b7549de2a38429103f212c462881ea44348844265275918e1df2931c9b903f61a54624868f18f62f3c33c81e101660d9c931867924d209a2939c22916c949c661a80b324cd49be425926d918a22d2935c8950fc949a614b8b64a4cf08bc1b1826b0f0a49963f288951195498e3f2878d11961e0a930c31300ba497e400879b91161e6a92ec2c30df6041c180525b872e0f4a92cc0510ba209dc0fd41d98082084c0ec4101820203fc37d52578e6604b208fc03f023d185e3988616a4ab13d427e86fa88e706f40eb41d9837a07621cec473073a0f42929c1c304750f661ec925307ae0f5423483970895494e1f883f308950f6623983d8a4a31a54927c40f0ca5046607e8118a49b0834187524b81fa053c08c524980a60fdc03e5247a1761a94858524586ee423a054c03d015100261bc8383224900060068009000201741df8795102f22c440b44af895e01f23b3c793116a1d9a921c805101a1e4c3c788b510a615242a586cb0c4a1d9a920c3610166068a91fc6d90a9948b60ea8353245948f63ac86710e2e1dd291dc31f064201f291cc31b06da0e2291bc40100f9188e38487250992188c3b388b50f26201444c83290c621b6a311c6230c4e1b6c1949235913a22b4404523381f60472918c365241248be9008784a45b0eac386809f0b2a16ac434878b24571f6c41091fb0c6610aa914c0710a79489e4628804a44b47842b75223918a2162910c77d09831e2446344bb897601d42604807900e20343c4878f118e214c3be862b0a9547ee33491faa43f0d8c345822f0f064876900832ca3eb1654387866323e9486e08a84e2a43318fc19d52179096132c1d58793106a137a90ac51d0add484e2cc85b8a4230cf419f86e50c7e1dea907c7330df548360e4829504a1482e344840b0efa1b442a3520986ca05748fec34d04560cb28f8c35303aa04547e051e787f61d328f1c1630661475615f86fa98372cdc8ea8c1aa3c3472442c51d5976e0d4c63a4cf986d20cea60dcb37035a47546b291e31836359c38987590eea2cdc53c867519f22edc84e809f1dfe039405751c78eb21dda60dcc1b19860d948f092089837479c60d91c7116a1e4c46187830d1647c28e3d1c7176d47e6385866723f1306e8f7823318362edc345878311861e4c45a91c6a3f30d543b051ef8eb647ae15f833aa3cf1d6c8fc51e3868a47ac1af836706ca306c66182bf04660d6c3ad83431ace2cdc63a815b035a478c45f878f0f7e479a8f5c34523d61d643ad8d671a86330c0b191fca3d747bc66191eb0f2622d41ad8d6723c70d148f18764a3d7230c42591ef19861e043c182bf0da218ac3458c1b04660dbc1a1815b23d548269028b36a40f1e043c186c70c421d82902c15d23fb47f43c988b50ec61b1c366878124070cac900c8c723ff22e440351fd900a230c19591f38da61e028f7d1ef100e20343c4878f118e214c8f951fb813e09528f9c7810f061b443158b3702ba47ae2a78d42a3cb0adc19451d5a3ca359c3ac91eb198647cc8ea91f986be0d9c60d91f7857e08cc19d51d58e3a47528fac1d50b5547ce8f2835b1acd47c61b78c1aa3df47bc1a2832d04562eda8f7c15d166d47b6245856ea3d71c741b291d58f02230c3c9885923a9479638e91e5116a22fc3c9878f11861efc3be87810d160d7c1b28c1b198608cc15f875b06760d0c1a2815b18ea2cdc8f4c1ad23cf04540c251e58dfe1d7c8f1c667176d47861a88b36a3bf0ff430e51dd909621343c98789116a231c8edc75f23b318843be51d782c608bc2a486d90661475659b8525035a15c28e9c68b04521dfc8e8c635118e22e444051cf8996151a8e6c39707e21c541da51cb82c60cb28e4c8c51185471e333876506b22cda8e2c78f1199185e2cd869703f217721ecc39d07b1185630a807b0c2d) (ReplayFast.packedGroup 6 0x211a3d4c8b10f514c9e391868309020eec3c2929d0b8d4c9618d8750908b1c9c27788450b8d20b641687a391661e8a991c155264303ac03e531f86be0bfa98ec04f00a20c0a98dc34f069624da98cc0ed00f93a1e1af838c8dcf1b7c373831b0e9e18443a8931b1d0e14bc98c4e878a7a39fc2ba8e86a6371b7c373831b0ea214e498cc5571cfd4c5e41a84e2a6274c4c3cc5315893a211c989c8a5105d4c46071807ca5c7055c03e416b8c5a1e120b4c16b004a05a2963c2b1055e01f2956c55f079e14c428881470b21488e115834f065947ce8e787090c4a1d7a2a7c32d1096153a62ac30705fe040c0a4812c989306b42b9487f858e0b14956484b901e204c42a4843a446212a34dc8ad1085130626081c51869130663091f318fe2d941158675188a19b463d8655081221fc624867d258e130434d487fa62231548f98c7f0cea31142048b65045619c463985950cda31ec32a86390c6e19fc24692e30c6a0eec43f88c5111a1a9c2ef85e118ee1cbc2ec52e38cfe123431a92e308c14c468f98c7f0cea31142048b65045619c463985950cda31ec32a867d0e4a49c2987c0ef00f94bee409880ea3e747cc5b24877912a21da8f9d1f3118a22d497d528f8c6a4a3c40551f384560d3c40288c306ca47cc19452c7838a30d43be878326020d8c963530d879e1762985c8c3100a4c263bf93078da60ca2982d22711694bfe354829505154bee32a8765069e2d9297ac1630a954b163ad87750dca0cea5e7c15f0a9526e61ad877690eb22e442d47898e0e1d7a0e2d2c518921a240e292f5109a1e244638875179e08cc4dc93010f064bec63b835f0d2e0a4c14580e1012202fa962d2f5109a1e244638875179e08cc34c836b260231dc96292e118f60aac97f52c58e4a4b12981c35916c94c0639186830ef94bfe0fc828aa5fb038405f52f5a5ea4bee43a8bcf25f308cc94b52f7877a171a97ac15b25ea31fc630929b8a7e4a6a97ac875179e47ae119875b06d60d6c8f552f38cda1dd2978c09f075610aa977c509060d4a2e15f928aa5db128c24052eb87fa01f234dc84d11021a6a90cc18f04cd21d61b3868b0f06231c3c4884d18c2132c43a47778eb61ddc3bc86e524311e6e3cd805ca5d31f343ffc8a50ffd4b9e3ad835b0ef14b9631a846325c7220445c88269007215c401487590ea15223c9c7930fb14b8633e877ca5bf1a4c36052dd910a18d296dc789116d4b6624686aaa5af10248e752d58eb608cc1b5833ea5a708cc32952d1a55a194a967c53f117e214c94d52818a7e4a6c425877d0f261b1c94052cd918a212a94dc54b0a9218ac94d52cb89961522964c07500f206da963c72518ee2f3c962cc5525870f3c30b52c18d121e0a908c75b242121860598f688a7f230c46387930f1222d4426853e8f1f1e3c43051f78eb647da92fc05d24be0c5229fc54b0a921894365875e8a771c243af45178a7601e429f45118a2e1bac28852bf882e105401852bd8ebe4ae693a92b78e461a0c3bf45cd8b2e1732959c59b0d2a0f3c39785dca5571c243b147698e121da2952c219042616ea951c59b0b3e07ea938d1d10ef948760d9831907111a6e2a386d50c6909963c9887f0c69071663081c516ca4874205868904ca31ec3ad869b24e24adc63f866d0ca6166c37b8c7706821c8c0ad92aaa4e348742058689044e4adc63f923d18e6165433186350996221c2a388538f1e214a90ecb65256e4a920e2cc610d12194490e81c524e21df446188c70f261e2445a884d254631fc205875b2566152c3b1815b068a0d0290ed21d188a102c32892b9239d4aee33292b4a5731a243ad884b109a1e4c3c488b5118e1e0c1af82bf06760d141ad8b6518fe19a43b2521d8ca21a243ad89b9136a4ab41638b65256e31fc95c884d0f12231c3c1835f24394ae616386512547102c3ad92a306b60d0295bc667256b4acc905c75f116a1e4c42588c324154ace20586890d8e1b2c3be92b1a552151a957c8b9109933e63ad82bf19f14ab6209841100614aae910854aa5531304426478b805a059a132c67d0f16231c3c4884d04ca3184953c40b239d4a961ad8c7ea547056c950c4cb0a9d4a7e2f085c8a53b49a4464529b8da21df23c5c77d0f061c8c1b3878aa53316742cf8030a52f0da4943c75b057e0d0a3c5c78b18ed499e392877c9047225441147e58aa219d43bc47e38cba1234203809f085109961b48c4904ca31dc2cd869b0fc608cc5b287e524ce1c6c39285d9079e3152933c1e1250d1f965e782970cfa07842ef836724c51f8e8f7869b0eb6166c94b834506b631fc5b28765116a1e4c3f187e503f2499a3f2c67d03c21f9294bc6550cb6194c2078c44a52b1aa445b88b9111d49f68e4888ca4c7197493186a90fc62314446487582be2b423f2d2630f1707e45e742658e464a541af878d11921e2c43a82648f1b19f43bf4265a52a0d7c39185970cfa07842e683bb0efe099446384050f1249f4630426596ca19741af867d0efe230c46587930f1a22343f2826506d62f3a94ac2bf0e461d6c0f0928706760d14391867d06b631fc32c8765252722d4946c79311861df2944c6730ca54a1e33e822704662d945e7829706ce499293fc5990e2e19c42dd5279a14a1f9e7fb817d1e0d099634d81e116ca08a414b86ab04ca122405884808d371f9c34d926786ce)) (q (ReplayFast.packedGroup 6 0xf4e02983d287a3014c1e843d780a60f5a1a1c75b068502b601e80ac838f167c0e343a18b3a0e8208ec03f0239030602680c0818b013406245dd8b361772919c03f246504b6027812c8187013406140bd809a02f205fc04d017d02ae01e80aa815f00f4057411b807e046a2ddc5990b7516fe2cc85be8bb7166c2ed45d98b3617620ebc04103ad077e02081de83b701040ed41dd808207721d9c04307650ec602183b0876f010c1db43b580860ed21dcc04307710cee3ad833a867b1d6c19e433f8eb60cfa1a0c75b068116f62cc85bc8b8316642e0477b8eb21dea3bcc7590ef11dd63ac87748ee71d643b953a7809a4e9a810c041204116e633585b8a547014495151cd808647329dbc24704863b9a3c3c3672731004e3c38012a76b036c9d9c3df267d4ec605e8093012b025432953af87aa16741cf86faa38b1bec08691c4a75b192c11c82370df64eae26984d500614ea684e916f0ada45ca8e2c64b0c92026c94c482b8d0617223c2c68908c61e148e2882aa74f038c23393a5812a02fa9d1c23306de0a3a9b3c59b03f24d9a9d0c7150c161d329cfc663273b0754128530d8e561a442cd860126194e6e0298510a7331a1c3918784a72f01f4924804d09094e56203848b08c544467b5825d22214e1e0949386a7273f8c0b890628eaf1cac28986e30ea11d563aa86dd0ead4e462c993398a6e4ce29c7c17102fa3b0a9c6c14b02921d429c5c69109094e26348840f09054e1e29a8510a70b4cac015810303f60c1a9c1d00702fa3c5a9c0c72d0c260c743a75047a10e3edc16b9092a043019401081da9e8b3d148108199208d4dfe826902503323d229bec01d003e059a9b6c69109461b029b1c691095a1b02413c6910c22129c35d480f901e204c9b1405fa392219200dc05f002a01a4035801b05561a4c3608827063622de1b6936c904f0aac349823306d60a3c18d838d036e12a405f401b904e006c02185b9263622dc4b289a51312197c383822f06c64df245bc82700364c6c45b536d86ba0e1a45bc31b06ba4db243ac875116d4c6e98d898906aa24f29bec68b20854dee09d9260900b0a5436247938f2620129bcc76706594dc637184f90ea1230e46288c3256d006e02f806d003201bc00d806b26e14dde2ca88650fe2169c16d85df06121d3a9bac7070cbe1d829b9c59b26cd4dc6396831b057e0da49a58301254607ec300868f0d761d542ec85010a7a12a41e847dd912a1f729b7c6e50e9d4db601f804126d743a47f882d722814da60bb8dd6a3cb08bc8f253678c021ca49a35365a4da4d6e0f0829504c54d267dd8ed902ee414a985c69109521b02936c60122bf1a3c35e515983aa434285ec4d10a91410e3b08ecba4da4c2a75dcebb22bd20a644a88289d77168c8ac488190d63b2c0bb904290d705c40be8eba8ecf1d9c4024827904e180453f85df008616e453b88810d26258c155935b137a1a0c39186630b2a1c3c2d3886510d221ac46288ad112a201443887db0fea0db42e481e10516089c11989df056e0d1c9b24881a69226f418d872d130a01b402f88270c0200640fd88810bbe010c2dc8a770b2a1c3c85e82ff056a0afc4ef822f12c6198c1a385a710ca21a443588c5115a225440287db0fea4d96197825505c205dc49650bd930a01a400a805f00820dec1b4837513be02f44b18347217a431412e8f4ea6c7233c95b5349a6924d86155836d06360e329afc2db26bb21ac44a87f4a6b707544de5349930a22044de80430b7229dc38788270bbe165418d935b071e0e344b1834506be0da4331822913be169c15b934910dd4d6e3878595052a258c33182290b4e21a445687db04a20d141a3838906d2277a9acc25126af21a445687daa6ab191c3605235a46a1b6a9a9c55f0b21209e41380411102387a9a8c1ff1c594cd699a805ca69b1a4425486baa6970c6c8cac36905fd22064de80430b724d2c53b4827a32a209c53f89bd008616e453b803f00be006c020806f125a04549a68fc511020eac1e98a070d224d3e25186baa69b26f49a5c1d512c54656413805f003201b47de81fa904f221436e80430b7229dc035806f0d1e176435d882708d2128c25483cf140e298c51c853d075614748ca4827910a1b749a381f90d1e1aec2ec86e5002a017c00c801b00de1b9c1e8831b104e1d54329850104760da41805349a5f60ca29a3c68f0bb53f1e395852f0e993ef634982ab0d79221618d872d0e9d220601f80411f9a3f1c2e28fbc8b7316642dc4827943a1224034801500be010c20286510c8a19242dc8a770b2a221430086b912c6198c41380bf06da0a3a413c689130a08a431a88811172209c463934708c1221602186490b7229dc2ca8645080a1a2435e82ab12c6261433182290c6a2214443889510c6232c415846107764d1c39485d8a68f2614344805f003201b453f81fb0e460ef43c28a3906be0d8c39589df06364d1615f82fe8b731c5430585b8928f4ad44a35343912a21aa9a0c6830b8d1e66452879900b94cfe24d9313a626017299ec869115a22ea99dc14900f909ce13981faa6434c8c99087508f6b22c43da53398a7201f2990c1532641226e45c889b0db51eb645987aca66f0d2c5b753358f461e5a999c7cd03614cc609f9260a65f14e4996c4b900f94cae0278051060d4ca6387889d915a227436d4847914a) (q (ReplayFast.packedGroup 6 0x189c3b041a586c208bc0b1840b0d1a02cca47924108ca524c0d2826b01b20f7c10082a302661fbaa6ac163065d529e33294a6a9a7197c3338bb0a9a3057c96554cf875616aaa66c3350df5532e954854a8f234afc32946358f2218d2a64c75f24ea1e02a63c837118d53160598464a9872cf4a60c4cb289952fe250840f28bf1a54a2f54bd8c5e151aa5dc089006152e6333875ea96f528c2a454b3a96642f2a14c70b285152d62a594b382be2cfaa58c35124862132a57c68b17ed52b628f84f0a9572d3ca498b8ca9531994a0054a78cce2e12a52c72f0bb5528e0b1815f15c5528629f8780a4c71a34931549f84720cfaa4ec5df0bb5526e205840919a552662218652a92f057c550549586ae1c2c3b1549381661a34133549190c622d2a0dc6312835523e20580b30d1a118aa46d2430655522ea448c7d0692332aa44c35706a230caa43c07300ee06daa42d48506ae0d4c5df548598fa0d645b154838c661532a40c071098951fe0ae832aa8df0ccc0b453958d124b04245946f272951f63d68796a8f719cc1da54798e124f8c93792d6a8ef08aca3ac2b7065d51ce34c8652a8e30d9444c546f832e15ca43ac8750ae151b641c887b113a138c165873ea8d70fb41089313a6261262a34c853119a1e02a26c71d0dfe51323c4c65f0f11519e04980c4a8cb023405454638996514aa30c7bf030d517e1e7847ca8bb1c24392851d28b7216c2b8545987360ec2a2bc36b28195156388889ca8a71c24a26d1f323ba151c463944ca8a348043c052f791760eec97b485b90b6216496d91c923b5513e8e48547289b18ac3be544b90a24d0c2d254498bbe1d32418c3ab0cc21c3426484df107620d49a188310b4a13bca23c5df07761762a22c8530a91510e93a8760a88307040eb543f872e0f429e8d3e309164f4445f543d831a13c2a1dc761260a0caa9bcc15d26f150e638084d10a3e50629fcc55127f150de10c861ea86b063481b5433840e0a8205bc235016e0a3aa18c8bf0ebd50be0819256a85b1374805542b90a62334980542986ae1d82a13c70927c550960d690b8a84719c438b8772a8431c042d2541f915a12021d7c673075e484aa0ec365056e1dfc44d88c6a837214c44453fb8ce24feaa0cc3ab2781505e04880bca82b1c4c9e284030ea1504e96d88a8a82321ec42747ef8fde1e72a07c14f02355036119833aa8170d94917884ca8130754462540781220312150c79d0fde0a82a02c5e3269719849a553c1a7824b5aa01c8c7255e4b5a922d245238550069378760a7ff199c3b053fd8422080c4154843835a057c42151f3a55e4b6c8f947b5824a1ed43ca53fb8e2e484a9fcc6750ee54fde04892fca7eb024405f53f38b061d529f8c76124de42f29f6c72711964fb446453ef85520a9403e53ed90ee1a6c44584ef0bbe146c3aa48438a92210c2b853eb8b4a4fa626f93e7907a21b29f2c5550ee54f8e332875ea6f308bc9bc53e186b648f29efc665279e49bc3af537986a24de29eec0e301854f6e4148850a7b319d43ba53d78a4246f29eac5250add4f4e07681b6a7a31e3c2b753cf89a24f362048546a7973d340ca8f32a793083493053c78436077a9e2c7130e9d4f0e1118618a783137c9dac839109d4ece33185a6a7631c0c9c2c5250e754dde3ce87ef05454dc62ef85a4a6970eac2d25341845e0cc2997c19321714bde34d84eea5bb038406152638452224a23fc64508fd49168ab8739237948161cb83d4a3af178c39d4c558a3e1cea462c70f26ed22e602593b49167012c9d948b186c2475a456c04d276122ae1619384908b165c42248a5896e4cba451d32b18a9228614b926288e70104239489f8e4e4bda1ecc05307b122661a892049057165c41548958dd64dc2435c17f10d5222e2cb934084e701441394883857e4d2a438c3792489172e2cb85ca8b4b16542d24117806e045a2e3c5970b8d0eb601d83ac814b00d405240a1806a0282051c035014504960238124816b011405a41e78092079a0f4c04903d1079602481e483d701240f543c180960f021e1c04b07850efe02583be8b93165c2e44837917220da433c8b910cd218e4628882908323144384831918a21023d3c88b0f4d1fb644587ec9037222c41848199116206a3d7c8a50f5d204e45288188377204c0dd47f990261fe23f0c8130fc11f1e40987c68f83204c3e0483d90c620f2412c86310491f1643187c48f7f218c3df4893912a4b7243ec895112521ee45688aa8fe722b43f94839915a20e2434c8ad10d12046408887c90672044419481d9022207242bc85710f51fbe42b87ee8fab215c3ea481591662052009c8b100251f4e45887d28db7228c36d488991421b6a443c89f0db5220e44c86da8c6b222431a47d1910e18d23cfc8830c6906ee3e881ba80bb1e7c02e479d8f3a01723cbc79700b91e563ca805ca77f233c3bf529f8cf6165c94f484d86ca058c19586d9065a18cc369862d0efe231c45c884d0a99169e2ca85a68b5316542d445ab8b2a16aa916c66924594e9602693a4a5fb013497e53478b364d1a9c4c4a327114db6337936c8dcf1d6437352f38eb24bca92bc04f24ad496610a9258a77b039c05452a58b324a9292dc05324b51f963ac87e4a7771a24933439d80a60e72925c03f2495046601f8118a773022c05441fb80a207ea1eac05307a9) (ReplayFast.packedGroup 6 0x202c4659308aaa71b3c36b95518efe553e9008328a51f19f4a0586cf0cfa4a3c426554d8436076aaa5d2950ebd544695f9510aa931cb417f52eb80864baa007c79b00ba1edc40e8125001e0efaaa3c5b50771551643d873caa8718843bf5541a46a4792a9fc73f2a7b218c453508b819a032c8454f4181b2033c7a0553b8e621772a9cc3eb1cd538ae72e8e2b0b8a39c2a9bd3ab0a2554d639192b7253a222aa99c6f90a2548161f89204aa6321ec464552f8e0e4af2a96c3bb09e554ae3ad82bf241d54a60a8811eaa4f055429e8075036d549604f818aaa470ae40e582e0aa430b1c1a0551f8a3a0454a8ec4c909c5546e07280aeaa33037c06155178d2a07dc2ee55118d2a194aa85c08b02cd49ce0488166950b037405741a5834a2a14939855119d22c7c1ad923d2a1634f2939d273150b069415f83690aae15d42bc8a85116a4724a888d1b0e4a35846058233252e4c046a195158e6207e445155138d161dfaa88c55f0e66341c344951318164c043be8d430e3a07e4a8855138d120d9c3c155119106351a7a1c1991e85543e31f8340aa1b4b6c8fc550b98be48b45d054e786b6541a542cd4929ce2a146a395098dfe1d8aa83c2bf06d20cf2a82c3592a071c249ff54cf8cc2533aa80c409085553fe08a84e4a9fb4b343dd54fb98d2353c0ea8ba8a9f31c743c054f783f20c1aa7ac103025953ce45581fb004e059aa77c6d10c56151aa70c2292925528e46688bf0f061e0431086c70ebd51261a281c905c5503628d9448a73b058c6934d5f83920e8c2e048478e3a53220d2c8470349349e42a885325f62334a774847908e349c2bc8551273a528c42a87c125f6357c1a2884d16ea30cc5718c8b013e04540c44d5f90a6233442a92fb109e20e4428882302d2528c91e94ef1abd47a6038811a9abf2b8c6458cbf09961024386866107561394215809d03062202693c847273a211c69342698e2209a2693c85525f61f04a518d27068a213465b8ae323d230ca693c5550cea528c42a92fb0eea1bf43898d271abe534c65b81ad09965032a69c3491099503642a87c1109e20e408a84e3030a0d2465b85251991357e42988cd10aa4beca778ae29a4f214c466885525f653bc6194847a4e615d42bc8551108e132ca69484786b648f4428884f0fba20e442394c50eea1b7437286fd0e26132c1b48cf9067a50341c5822711460a540f094f329ea538408a84e509c60eac693851f1abd53d65898ab90e4a0d9c932c68b24c953cea798b84a9c3314c6218c71287231eaa62c35b293718fc67c484786b648f4428882924d61f74411855f2936538436e86e30dca0da419e833b281a0e2c1138239052a059c42381030a2a0eeca798669298a027c215825306a60eac63854c5960a2ae434494c4a9e72bd467a8c4306a64e7aa70c35b0eb20afc1b4873326560cf419d8239275a005c0b354d38a92151c0af840915e9530e34a872f079e1762a5bc71d1ac149ce2b2856306b648f415f836924e60cf419d940d0c7e08e43ba86e30e261ccca708167062e040c45583cf0bb21454a59c4030c3d201e0ea870f0b4d09a63868c70834b069413494b70da21b64a598ccb02c60d9497a8807296b18cc19854b3a9464a6a9cec4cb296d09a61348557296634b42af8d13081652d2134c5570aea15e413488bd0fba4e74a6894c2a92f057c2a4539d86d21cb418d875107120e3438a8345052a534c26585490a8e057ca4b863316624e745674d6186ce1e020d2cd61034953c60b194ef86ca1e0ca75c7810c5a1b4c198548986ce4eca6b0cd610aae15d442a92fb10a622fca4494ef10aa4beca7554898e5a0c6c3a886fd0e2a5224a77cccb167e522c42654e9869647929d9c68b0f05358642988bf109e20e442893430aae15d42bc855f04d22efc6968c7d09a235846b58c7d0e0a147c2718115167d3586396831b0ea21d5437e87150bbe35840ea93b2a9cf521455091f9159d2a161b4872d06361d441c487090e2a0d14a734249879e185c61141a590a6233442a92fb0aca15a42ba8579049253a46658a851502344c4268365034a1a241a28c230efe48e438e8d6aa9db4b0464a54e990aa4beca7494eba98653ac1a8884ca9d7530466454e98e66214c45f885525f60c6c3a887090e2a5226a4487612957197c4268cbea9135224a6b8ae284931ccc42988bf0eb60afc1b4932b0492525c0ad815f252e0cf459f891d275a0d1433386fd0ec109262b58248908f52ac1b38b4e84931ccc2748853117e21543e0884f0fe620e442888290ab6106c1248269150a2a046898b3f177e1a2420584cb18fa52143888115030a138c27281ab0352065c1f38463093a20bc42387990a560c2c0e782e284d309a495554e7a9a61d82134c369068a0e2418d948529850926124836910a62334428926b1a261a243bf87230e3a359c6b58883063607840fc838d18460a54059826884930da412484cb29ce51341a28d11240f0c6c1c4424990a6233445f885124d6092490354e790a622fc95551cb8e2a1702124c369057e0d1419d940d0716089c14a9493290a2ae20d2c85525f6536c36b8361045e472c3e38851105249ac20581a52926092493154e586361c4c3a854e38e3e2272a70c30107120e1c09494df81d606daa6ec2c103f5536e1b0822f23c55366313832ea9af0d441a58acea483)))) (q (q (ReplayFast.packedGroup 6 0x23249b8946cac1f231c96d960da3f22a32a54c8a70e7d4f3ea5493cea58b2acc27485f1157219b41ad92f3258a48f43898237154e2ad455d851703ba2a340ea852121f9582eb0587550a6e14e4362d2c70d871b1431b86c2ac1712e42bd84b724761d52b00c66f09621aea44fc597113d57aeaf5876d157a2ac4a29c4d10e4a514aaf5c4e90ac5504e0a3812ca70b1d7ca09873aa5270eec244847c91bf4a4c3b045f18be22acc3b68abd0cb2573c3af88b5239257ac33e85f115661db455e88b52392499c55788df0dd6239447084d52c0222f42af887d0cb20f3ca6185df0d4e1224a2f9517257d237e33e88b52392499c55788df2bf64e1455b55fbabf622d2b04c3cf0e5e143ab00c5f115661db455e86592c014cce3cc9332ac0f1cb4aff559f8bbe1a9a9c2c59b2a554a0e2f6873a91bf17c4559876d157a237c33e877d2b9e238e32c928291bf17c455987230e3a1c9455b8abb2b3e2aba2f8c67d2b9e238c46f93850da21b4c38d871d0e4a2aec5579607157a1964adb88bd117622d445f93430fe64b348e4878f0f060d7c54696090e2a2ad455381d506aa169c2d582e105b617bc2f8811309ba498424a856eac130afc47088e50eb64eb41a18ab102b61522b03c2bf11c223943ad8713275a580a9c2c67d0efa232c46388cd10fa4b6c3c795b7157a4e1455d871306b61dd491e86550cea2ad455584910ade1a9c28d85df0bc21d343948ab6a70b19f43be88c725b656dc55e835b0e3a19f43be88c910f64e142f6923d15694e1638e876d1566573c9c2560581160cfab01c35b19f149462cd9250ab3f1c4c55e8715156a197c37187290a5e580c289850f0256567c8e6942da33e50b48de56038abe580655892b5155957fe3ad91d4abfb232443d873aabf7472498055f583f60bfaaf7c76d1579579e069829f01421e8c3f44805ab7a1cea3b6c8050e2e2ad43b687e515560eac3308aa72b9e2ac4a4d95e50b55526e0ea8a8ca897526c3bc476d900a1c5c55a85950e262aec55395cf068a1db438e835b2bce2a34554866304560754a2588650fb2169c12885df0bda178c14a8ab922be2adaa25d5cf10c64dc62658ab0a51f1dfc316832891231cf443d8890900b4dc455d95cf27f22aac38e928f157219b43ba83451562132c204944b0bbe0d6caf38aa7151a2aa4afd822b2bea2ad490983a32bde19a441187dd084a09442448804abf7177cae785950cc20eac2f18887156e208c347842509121aeaafac1c903aa16ec55a544ba7f22aac9478ab90cda1dcc558840909961dd49b88abb0e3a573ca258ab52bea15dc2a3884f2bf22adc2cb95e7113957e62fe95f78d1e1aeaafad3f915564a3c55c8ab128962ad420484cb0a8e214c46691c3260217f455b55f38a621642a25c4090996573c33083ab28954a3e9b88abb27f22aacae7865b251e48f455a85ed15620eac2658409289557c60ea88872686169aaf7c7f510760b6c39c84deabdb224c44355e786b62a9c15b8aa8a51f4fe45558ab1251e2a32aeed5310efd4a3e1a2835b155208ac204865b251d4dc69fc8aab1562132c20495e70eea4dc41d183ab156a16e49098547157217fc428865b156e165c33d889306b6572455453c18a5e1d429b8d3f915564dc43348a8ca6e32ac49fc8aab2bba2ae420484cb2b9e151c9e088510a364d0c39695cf27421d349b88ab4abbb4fe45558ab10812132cae795e52bba2ad42a393c110a6146c466872d0e9a17fcaf5d301156d577626595cf0b4a177c2f08ab70e5257743a655e58812132caf2544ba896151aaf4d34310a1579e9fc8aab0ce22ad41d58a8d0caa2ac420484cb2b9e2a9c0ea85ab2bcb21949668546abc70e0c3a855e18b4a1094aefc82510d9577628d93c0a3cf0ee41fe91e6abb70b2c43155d9843e077aaebc3fd07715756a078750aba70ef49dd88cb10521182ae8c3090a361d42422c3bd1089573e3888aa6ab9b124435355cb84560ca2ae4c22b1519571e2ef95c5852a1aa2ad7c67d0e3a17b4ad7877eab7356e446555c390ce223aaa2d54511915706ade873cab7f17b42d255bd90ce22a2addd1c90efd56e643e86a8ab6f196429d55b58e160d2c3b055b3a3c21df2ad8d27d0ef956be93e86a6ab5b306c6a855abab4e052c09684f905e25692ad4c613003601f2ad3c105020e56963a287430df5049e0158025024e54daad1c107020a1beaad0c08901ba02a2acfc1450235567634b828aab37052c280812c88ab18dc322844e889b115431e844c886f112421b8652ab330b1411b8340ab2f045c18788030f6556560a6811a83cf17140f3524f876a0ec4339924eab2718fc3288450ab2300ac0138164ab1f1004262958d8d661ab432945ad87fa19bc2d6558b8e9655e4ac4c66b0c3512162c086c088ff11fc2425587837e194aac2c0ef0989560e21f84c4ab0318dc3228450aaff05542a1557d8d4a470aabdc5e1075955e63a5861caa971964aa5557787c61e62abac7310d2e07e42ed5573886211043294305841200e402381350f350bf618286ed05f955c643b88868b5b16b41d9556f82121beaab6c6950e62176aab5c5b303b555a617682e50df5559e17986faaacb16d41da556388d214241e85561811602aaaafc09702cd55761618030aab7020405a55598112037405f5309a392489c98455578dee1ba418155559126) (q (ReplayFast.packedGroup 6 0x5ac606a842301455abe04180a2ad5b0f7c1df56ab844a01f2b54c63d090d5a9e305866b0d795a96ad1812cad470bc417c86faad4303ec0965577809655dab4fc017003e01f2b4ec015003a01f2b4dc07100ea1512b4cc2250c355a5e34a85daad2b02340478652ad2713fcb47569187fe052c27f853caacb0ff4ab24473842611cab47c14b29e95a3601e80e500f9119e23384710ca50e6e1cd83b6ad1719ac9a6427d84e209f4329568981ea0b5c08b4257848a0292127c24f0c4e095ab43c579036d5a162d981d8ad07052c27f812cad031e74b3fc803061d59f603c811aacf700bc0ed56798a0a041c096567788ea4e92b3ac47907a148a603a9228903311e49fa400790321e6c00383bea46f0fc423c943e9d3303bc91b486b90d63a640ba8ea2ace713b46e8529981224a62b38cde90ada379ab37c56d1c8559b60658d969c13368c09e8e08acd70b5409d8116acbb178467d4c6f8b32166c6378c730bca31c29a8d65d26a23872b34c141027236c2b33c0dd011202f2b32c0250235597e3cd87392cbd598e2cc859f2a9959860a88544ac830fec1da4c77ac8231dab2fc8010621597610582051c2137866f0817f02ea36826f0cda902e23782b2dc0d101b23602b2cc445076d58ae0bf962aacaf39ac2b68e7081830224060562b830235ba710ce211c6a08047164e21841e08147104e6f87ea58aa734ce690ada39bab2acdb10ada36bab29c15707ea1512b28ce0702e2379ab27ce5f1d1156be32b95ae9cbf16642cd8e5eac9b16143b9564b829a047ab24c32b2c8f0614b22c7bf101958de07e811c9cbf397cb1b96438bca17b459756418bc231ea0f1c5990b3e078a6a7c5e30bca353ab1fd2270fe137666ef8dd905ae36829bbc0d726ed372602580471b9158f637486f50b36167428a851308d20f4ab1dce891cea1ce472456398806186ab1bc5990b3658d659b85e31661520ea41832ea7d719841d593eaac67396426e8e749c07380c26e8e08ac6311bcaac562f8b3216741da562d90ae1e72b15c59b0b3a13ec1ea562991d223ac03e56279cea39b42b68e0eac4b10e4b11c3f907654c7637486f72639560e01f96229cbf16642cd8dcf96662cf42f08b388fdf053c08f42b981d2560a14fc7ef053d08b637486f70b36167c03b815703f60c0a0f1c21d03b5073672f8e6f09da373a0ddc22d03c6073415c81ba9173116c45c562381fa022c94c56218b32166cb0fc07900ee1862ab3c85525f60caa926c40b0a95473607784c28ef71c5c3bd4d9f8cfa1c743bf42f3808e0bcc7994a738f3a200c92649a78c6e18fc147450785ae046c792439f829614041fa854085e701247ab82eb1ec20bcc0258f7724663c942838f7b029614041fa8541239a1c543a28f6f03b20e7c7c14507a4663c940258f7709ba3dbc1f892331e4a0bcc0258f77239a0e5c28685b10a0e3e0a2dbc7390b4629ca286c3970769141e17980491eae0bac7b08739136e137416b8f6f1eaa16dc1da439f9eaa0b5c2d189a685e701247ab804b1eee367c1cf814b0a020fd42a0804f05f60bcc175874f0baa4eba1cfc0491eae012c7bb8d9f1b3a0e7c283850d2acd175e3e587ad022d0e7e7bd80491eae012c7bb839f0baa175c7c182f505d607e47b58f610e720d9c4c0439f80923d5c0258f771b3e36741cf82f505f60bac92e812c873f01e41ea839f05f6559a2ebc5d50bae1d32b0ed2572acd586e15f87310601585e1628237067558562e0821f2425583682a8edb02ee3f02ae7c151023156fe38095beab6703b4077838aa9373bf4872824522394dc607380ef089d4b16292871d2b6615c255cc0df282d2a3635b86b10ca517c65468aaf0e4a585c5468aaf0be22ae43b6835b25e648f438992c50e4a2ad455d8aa706be4dc43c0539789a215329c5c36907194ab62c881b3036a2aac3088ab78d860e0c3aa4aaba47601f43098754951b583455985f11572585455684a90d22526c55e8a8d11c21d6cb0d8aab2c321994ae78ab7255a530c1e786030c0a4e2c06f9396ac371a44337938926da038474288acab9f526c55e95cf2bf558662ad858eac2b585455b87232936585e55e9463156157eeafd875eac2b5834559949b157a17c455c8ab125764ad455586550cbe12c4afc8ab4ac27103c251945ea51b4a34453560d954e526c55e960d2b9e22ec45a887b23924c0455b961315761c74292877d0e761a242ef94c31559584e45a91c926022adc96685f115724c3455692a71561526e2f88ab90cda526cb0a8abaac1f075488155eb843a077aa4dc35b0e3a1cd43b685f115722a34a4d93010efa2adc3448aad2986180c97983cf0e5e1b8cb04851902961512a4dcaa729361c5c9b88ab4a93717c49798ab8951b2a9caf58aaf0be22ae4a4d8abb2c1e2ad45469613157a19b4b0ac71306b61dd2b09c66303aa1cacae791f906aa22f445d88b526861fcc8e485a72602177c55b868f261a176455684fb0d121d5446f83090da60b6ab08c68f0c021aeab07c72b0b321c549d084f52a55526eb088abd2c1e584455e871d2bd62abc2f88ab92b9e4c043be8ab70c421a2455694c30bbe17f455a875f117a4d0ca4d85a6ac231c742f88ab92b9e1db4559835b25e648f43728ab50b2a14949b887810efa0d7c315833d1562056c265854b28da213a9b8c76d156614942ca871d2b9e) (ReplayFast.packedGroup 6 0xbfabf2c1612f695de6aba97790c2d520e966922729055f8e3e081849fff108c7ff4c558e423152bf0c0792fbf01dc30f57dd9fa65ea475154fdaf6a53f40c457db891a1a9abecc67f0bda195c1d5848d2b7e570eae186a6afaf5cf4bda57d58e4e2272a4ed26b10fa098c35481e12939477e2cb871f23bd5f4e28f84e2afa3213c42a889d25f618c419857bf88125efabe7c15d02c62c8aa56c72129595f3620e84e4af97103c228416f805a05babe4c10b02dd5ebe1d597aeaf8f1b5c44957c58e5e4d1abe1c09f0cd2094abe0c40708555efe94897b4af7b3fac77d817d212d5eee3348892af73060c84b52d98cfe4b62223c5e50d5110d621a84470ca55ede2cb8862af6b132cbd9c4090a995ec6b4a80aaaf5f195c2f695bf2f5b570c35457ab90c62192bd4c0e7015d5e9e31b864508950e661cc83b6af4b1a0435451f786de47dabd1d127254a0ec23c5c0290f155e86016811caf3f5a549de579d80ba20cc24b579b8b7616fc1f883970ce60ec2bccc7210a3e1cfabcbc053079a00c210bc21703f55e56948854caf2703a49dc579185160a2434c93f4a83f191c3258651283d5e3e0a5812cab3b07e4ace54f78e6253da0e3c69703ea071caec85daaf1b5ad490983f72c295e2e23985c0af130a2c97e8292af0f0b14bae8342af0b18742dd578387625856b0a861d24254a96893807b07fa4a92bc0c1fb05f94a960eb85baa3bf132c44d5133a54a16ec8ef85c0a24f1704b0a81d69fab44cc7ea84dd224d5dfe3378691081e4e2423e95a10a1a113a958d26709a24ac2bbec08b01595dee132888caef308941fb861ea6b71a3c35f935b268d5dde879824d1e0d5dd69a1887d0b4e090c354577383f21cc4aba82ff0bbe0c2439e55c78d2e0a2cae385daaee3501c062809306815dbe19686d302d55db614a86c2aed7197c38385a6895f12cc257576982be4a6a31ac40b0c6a524abb3d75d2b315d962f69763aa8a367aadcc67d0cae367c2f695b8aec308a49cf52ff8d2e55d40fc85df25fd5d1645a862d2e894d969b293728a9f058c3c187810c5a18ac368854eaebf47e493a948883471a2c05981a30efd5d76013802b02cd48fe345822f06c6224c4058851247e0cc2448c8910d515d461a39750ac0b02b40469604aeb754c46cf575986aa08a414b91f9273e5d5e3f088c0aeab1d542c386c2a887510c3bf532d896e4cb2ba9d5b5260a53a2a3fc2b7069251faae5c2b7068e572aba8c2b704560ca440588090fba1fcc38781d5273e0b6c14a974f86120e1ab96c2232e5956a630895a8aa23166ca8853278b2e4c9a001c3e10005001e0258006ab2f04ecacb53ad8eb64eb29d7c053275d49de2049276ae7f19ccb9f56e38e3a5b8a093c06b024d574e34495d2aaa718a4aa954198e1a5062450c68111414c660279318ad1304ecb44425781a6095a0ddc5950375079e10281e6ab17100cac55579844a55e2b95c46f27b955ae10f956aad430514b5056918af65a42adfc6572b7d08b60a5822c913f1a1444f55f98cd657e2ab1c3f32ac5545e3989516aab70324aad508b819e422a7a0c0db1e814ff639193fca94f1964a53482b8e4620aa445c723111509ce10a827291071cb44414aa98be22aa206ec0dd2e555d360a6811885e70114179450d87e21432060c0dd01815d2e1fd962ea87f0fc4a1f525b87e2496aba4c59723a24adaba3d2fb11821d8aba2d22706510ebe30683aeae8705842a55741ad6a1762b9fc5fd2bf210e4909573d90960cbab9dd2a90efd5ce631086272aa15cde30584658e2a2212135c0b30d1a0d9c3bf88cb24d620a4135863308c95cd62018544a5df185c0fc92eea5c7088497157338436075ab98c2230c3d5cbe07480aeae5b4b1c30e572b8112556434c80bc8f6f4fd4007c699282d000e02584ed001e001c00187b6ae53011c09b879890271c542dd47a188b6033c3d287a110261ea41df800d01690a1611a828501295c9e071846f27e95c9631e8482ae471a64240554787fa551ab90c1430f315c7eb61811aae3b039c9dc571b81c2505ab8cc6470ca2121ab8bc7a32db55586074843f2ac15c561cc83b09d33088c74c57138132025c329571181de088c35c82b2ae1f03b4262570d8d22103cb85c66f0ca54c660a39318ae1319bc20793892e0f09f4b82c0e111595c0e2038424ae031c4c9fc56ff8dc61bac3a856fd8a221cac44a850e85230fcc1e942898522191c14456fb8bfe55d2b7cd1c70ef21c4c260477b8ce21deab7bc8cf0f055bd63008754ade71ccc28a547ba8f61142b73c8bd268616aa3e2c2bf06d25b9a0d1c7c503455bc606f93f48f8b1f1446656ef8dca0c02b76c34906555bae07293b8add31bac3719324adcf0c6c18056e58cb256d2b71c6ff11bd5b8692b96790df55b7e284812cadbb1e6c424852aad2f1e8cb60556f8cd616ea1e8c3d12d2e0f52085c10b2add5b6e04080c901451ede3db8124837306e40f256d980760f943cd56d787ea01f26a7cd4f2b595b560259332ada70fcc23583d0ada3207402e56cf87ea055427d857d0a795b363d280a308360ec2b65c1770106035499a96b0ad931acc30f56c78b065b160aa85448baf175c0d856c3804a02a2b60c1772d5d5afe1fe83b4ad7b0fdc1ea56bb888a02aab5cc1570e96100c2a056b781ca02a2b5ac39707e20ec2b59c3fb0a79))) (q (ReplayFast.packedGroup 6 0x305456e94e7057e0d6ca2b815b15661c74345890b161a488485e490b95920afc1ad945715662a6ca73815b2c06089c486890b0e664eb438b8b251a7221442a44d398cc616549a18d39100e62442ef988e8fa3198c3e858c388361552c60c2ab26d9619e3be88c930ce231ac5fc14d036d5dfe251977eb163616c21755c7869a08ac32e95c6972716845868c9d189e580ca73835b022a08dcb1b98b1172554f615b8703099254f2c5ec3671551608e2cd86151d114d7632b8297100e4d5e9ab939ea4071324c1151f1856e0b8251fc67d240510be60a8b19147e34c42178ca72c06539c1ad82372c6e2e6c62c81dd23e13fa60ea880726ba0b8251fcb19147a28fc60a87350e2e10bc653960329ce0afc1ad98212c6e2e6c62c8d170a2e04541a9851f1fd162ee2aa9422885f2c645cd834d085e19f438e8c59056e480ac5ccb6f245a3212c5bc36721b956eeadd8864b16b1a24901563f856e08ac0ea832f2c7e0b82699c09f0756198c69958b390ca489cbb6c3652b9534ce9a188230fba4d2c21697c30bbe1224bb6442f885e168460a8b1918b204546998ca72c06539c1ad82372c6e2e6cc58c1dd314707541a98fc09a672c6460a8d350cda316408a842f0e060d245cd82b70456198c0ea82e10fea4d0c3ee85a731224e7c2ef8d33052a457aa28c71d28a14b7e15592deac8b05749049587ac8a0622602c683246110be60a98a306b60d143ac8ca71a6a34c462c866d0b321c5ca118555315e301415586930d8210e421785c12b0e449ac57c2b70e3a5542c56c171200955461b1868b045e5542a28c36528a24822c51d8a3182962aeb898164a40705741b292030efd4c5e4319316b01717b432b871d0e06232c464980b268621ec2d382c90e7962a69548548b14f23346b058a58d1661cac51cd351a621c5c97958a1913a627e4278546b01717b42ca871d0e06232c464934310f6602c44e589d8ca20a3aaf6c5970d0657b2c4dc66d0ef160369138864b013231c8ff95caa46b17f435e4d558d1a101c1324d398816603239bc4cb022a1c0c15b816106921cdc2a686330c5e48d41974c15b1366024636836506ce32ec60a92f92c6e2cb408a85571a72401c42985630aca23349618d54b137602438e8781118e4abc69ccb2d29a234e26aad3011aa9626633398978d165b8aaa1d5430ebd14a63818529061a1cfac4ac11520155436a8688c6b1270574196584f8d121df2bf7c5972fdd6026c048369309d62462f18806a2ff0d9c8bf584fb012155ca60984eb11f2bfca618b268b9b1a0c2e65887aa0a22d496694d0b09f1c0c58c8b9b2a0a22ec45a887b2392461438e82bf06ce3014bb993011a656026c04835f06da613cc2d9886b013155cc27816930b62c641b29808b10f301438e868b0efe231c96d9887173562368fb961703f5594e28996530a31622e2f68d4c94e708345394737856e1c0c427885510a620e43f992fb09c60b7419787370c622222c44c3510ec513be390851f09921a6c43d84ef288e3152c43c34f2a055d1e1a59746b10b0adca4895b4a4df49bc96557858cae224aa6ad22729a94a960eb92a52f09620e06f80beb10303acc3fc21505655576160955cb0fb45cc8bd8739228161eeb9797a90d814c163368772a4474c14911587987f211f2c3bc6d9065161d6a018780a4271a3c9095873a4424b5ac38c5550ef5017e6cf805f2fd55d062fe94c2a42717f4ba09212b0df058c6938548b0db575c1dc83f90d7561ae42992d6a33b40248dd84dd233961a683f81712011619e44e94bda55e52f2c32d1c91b3d618e3989346b03f128cc0f9842b0c319f432c9442b0bf0b3444e585da55249ea947c809251d1b6eaa986db113a4bec947c8c9251d554e3189552b0b7058cc2ccd272595615e0af9855a5524b2ac29c11520115d1eba391e4a5a71a4c9695851a2e6459c26e8ff0b09f329ca608cbab09b020406480a4b097165c20597eeae135c249b658498e2e1702c23d0b7201205f478c5845866e194ac21c66f09465f2ac20c84b259560fe0ad92cab07b3d9c8188193213d60ee2519839881e113ac1bc3f9077160d60b197b4af935c4cbe44eb783063adabefd73508065f7aa9ec7212a7a3152c19c3fb077160c643e885eb05f19c42e0582b8a4a1c0cbf585ed30564d0c36888af0e7560b602180410b8160ae38183ab27d25faac14c0df115950662659418afa71324be954ad899252b2c13c83909bd609609584d50219538e2fe9574a41b165ca7145bba41a16eac11c51f18aa604ec0984deb0431ccc9d6581fab421202c0ec51b09bd5f1eb4a80acab8f5f1c19741f583ea571ac0dc715224d60661f68798a4331a041149218b02f0eacb8158158d32120ac09c5df0746484ac08c3e72db9603e39485d8b01b1a34449580b8e761364adf580982ba41bac03c05100a61772223c67b088d60160c785470c66099ac01c82d092d60060de81faafff19ec2f2871f0b915ff601b803b09c922860f088a0afab165cbea410182020472bfdc83d0fed5eb6386865b2f5a4d2abfcc3ab0e1a1654204865b2686208c449934b0d3e10929adc73126b55fde33185a4afeb577ca8057f3907a2222bf8c1612fca212c19657ef8d0a099262ac70318a95e663819798a3bf1c0c8ef57db8cfe5f6abf6c633065d5fae1d595beafd3022c0b657e783f2) (q (ReplayFast.packedGroup 6 0x2b8264fd80b24cd324e661867d10be32d4c9c8cc719263224655840930e64ac438e8c9f198a573629794e4992719f442f8cb53272331cb808cc50e3a5f4c655485f90be5734661485fb272331c649871310be19d42b58775195605a4570815f035a4204829856507024db2ae6d939198e324c57095cd25c21b44a72851b108632aaae6cae1118e4abca688caa992733146498cc30cfa65549624c9390be2b840d692c531da1a2c64998c117bd217ecaa8c893272331cca29939198e15c442f885d10b24d0c43e887b239252245ef95cd198a1c0c38e92670e76642466155cdb272331c38988850bbe2dcc9a58669197a5cdcae68cc2b2b34b5caf494ceb28b146c29294e5198964e6c9c9281196a5174a2d8c9f198a0c6cca2872b117a22fc9a1878f0ae2146c3a8875518621c542ef8cbd100e2dcaa2dc7090a4a1c74a2d5939a502655465a5281b2b2322465591f3118e52245ef98cb1986196433e993925016566a1388b5259a4b5c655595787ea0f52caac1ad15c152860f98231051550c60488164a53714fc94d94a10f06214c363862128614fc60af93f0ad571004b5559538cfa4ac293bc669013e49daca8c72525c1653e96f8bdeb29b1c54ca5c31b0e5a1d42ca4c71d0ef9651e2ef8806b28b1c24a5c8b72814f029c07852ad89524ab2ca1c78323e6231aca0d275284d64fe45a92cd2ed164f61d591a0b2770f1c23f593982be2b82c9bc7130ee564d63a484f90df564ce89a8fd909ba44a2c98d0a9216613747dd592f8052009cbd1424f852a093ac96d34b07565fd2915c09f0cd248aac95c0d9262564a6056977d04720d028f4c02523d151ce1199472aed75dac99e8788a49b058492659278392177c93f45bb8cd634e42fe85bab22f19bcc8b59258812224ac91d27f08e6176a2a7c3650a9d62463319890b0471664c1152d38eb64b4ac44c70931115ee60be97b8af0f08dcbc347a187be1e82093c063024d648639298cea99f1c34a6745cd8e461732c1dc66f30754d2e386934a900f198c4035579880655e2a72c72d29c951b6382946cb23f01cc30f535f8cc6201c0ea935eb23b0eac96f8fbd0912646e2ef97032bbe4d2a9c1d38321696466397868f29861af435d85d905620f2425e55c9845e5722b00c4b108a21134ac084112d7e5802c8bc4b10d8164564278855113a4bec318832e897f01e425f591382ba41eac88c2952f85643e338982cb21b17f42de590b917a208cc8547938f2647eaadec5e3096a56f49d8590b89165c0a25fc071097d604ec09884eb213177cc6859078cfe123c353590590120cbac09c6710e2e1494381883910f6604ac81c3a30bbe4feac09d81327614b6632d92d8b1ab1cbcc6a43b3872e0ecaa5ad1ff255e52d2c80c691090163fe2ef93b0b1fb19f435358fb8d122e4aae6c67d2b99216e42d856eaa8722a445392db2392550a3c8c6910f2163e640e83c0addb0584b7654b5a96a1532c7bc5950cc263d6345822f112563ce115865d11254a0e3809282b1e31a0cad657758e025dd2c77c34d159563b634492c4a807500c3bf585db0ba633ac75c4a90b220e3c98586c30c7a517cac5c2252b1563a625192deb1cf157c2c458e5b1ca2d8c1a48aa0b1cb0d1c1a68aceb1c74b7c3b658e189524b7ac6fc5210add153e42692010a9d637697d88cf101a214c268877f0c561532c65c4b13195636e336930ab1b31244ad758d782c25ecac6ac3cf0a314d3e348866f269d634e247856eb1a319b47de58cf8d121dfac63c68b318d5186a30880cb19b0d245e858cb8cde4b7ac64c17b1db1631e3448bfab18b12c436154bf8abe52faa70c29729c1480e3819202b1730d4cc58c229052e5f0ac54d7392885623e91391e4b0bf2b74c5c8cb2b01349d43c442dd822a0d2416e57ab8d225c22bcbc01f2f551d9e3b383289a731a3c69c48058e060eac40257758bda5dd22eed7970bb95f4e0af98550ef95eee38197d2af57018c08d52918b2e1a1c94856d180e20acab29c6692f7d52462ca94910f1157c608a900687430f2c1d055bf848a3c62a23c153036d50aec048d9ea80b04547f45235ada25ab2910c5e32427198caf84461880e1a9ca238460a2ff19b438b92129b6b49d49dd41f5846207d26aad1ff25b649041944d398cd648d2648c4010979319e1178d54900b17b440295be982b58dc08e82c706792f261158b93880e5eea485c5952f564d2a25ac703280910be21784cb3162242c25a835f06da0da469c8bda896b10bc4858c15192212d4a73815b17921cc463381151725319e6278c67285642f25c9cc15096a539c0ad835b192210bcc5884cb0e061524427883909c6147c5c9923d1a412f2625a8c1529ce58dc0ad82bf06b6515c648871d085e242c26587031146158c2398bc9022a15246da8fcb1fda617c4274bc98ac61cd428b8c4f1792147c8bf4c91982a1cd425a960329ce0d6c15f87332abe04ac26a8301060e0c5c18c9653311a1594a6183cf2e6a1452642c5e50b8d12d64858c15316230b408a871d085e132c38194d1109e215442988390f82233427283a324ce32dc3369221096a0d140c48b6f013a027c642983b309e324225ac66d0ef215546b08bdb05561a4c1c3838b0d820c6425a81b6a4cf1c7497052219216057c2174d398d16057c38e98a90efd243685e92a924cd242ec58842f0996) (ReplayFast.packedGroup 6 0x86495159d58b32166cce9c07500e61862ce8c6a51c71673e3a8840327854a660819298b39b1ba42cc859b0dc2185410c87513397100c30c43ad90f620e427184e70da213341d6873f102a0c2c3cb59c986da0e32ce3d69b338b0ffc261535d84524d72ce1c401327d670631f86470d7966fe34993a2b37b3fdc7ec825f1e494c461ff9310b377440c89d82451e3566e632c92b4885f10bc59559b7822a2f42cdac72330b966ce85b91bb0ada46cacd8c11503aa3f3ab92c6372e4966be01f803d00823f3ccd6cee702fa4222cd5c03d008256fe88095bf227152a638e870332fa513ca5459a9b2fa1cfa907d55d241d669e268944cad531844309807ca34b1c4c23f85810ee618dcb544f7da3623df422d91a4b213128423f58f99efe40f40c990b6996b1bfc65a58dda36a46a422d8f80b02b123c8da56eda602217a976c69100a6013420792ecaba7101cae956d79e2241dc0bb9002a3af1c7c8eb562d8d126522856c06300ce1502855c1932156116c85655bd87ea0ffc23e55878c02603aa3bc71f2b79518604f92cf822a3aca8adc04f00a6146250bca17142a00c2445c88b10bd3c0e13e88ac83470d9c0d14d4780a65b5a198c3311a8d332611c928698f7456c78181831fe52ef61a6809f28c247f259ec51723750cc65de8b3d066233240b092ca977b2cf41988cc902c2215497d8bbd18f66394a3b4d6b856e5bb2198cd6b0662231c95792cb1ad60cc446392db2b0e056ca834d6bb21258b48fb835b2b0e4b3c6b55749820649ca977c2bf03f24be4a7b92ef05fe4dee0a494f4a2e3458c7f584dd22e10b6e46487f311961f749a1866304560adc1a3870f03aa201c12882db33020b842d583e9041e4deaac3c34506b635ac63d8bbd0cce1c2c3b054d9881e128424054b5b1f20172a4fc34f04560d8c6acc68b1ab1512e341822b0cd25d22a14d4d92851359611082b29a57199c1ac87609a230d6ca254cb986720e2a635c0bd282e527a610c18f1ed10cc63c18781256e4b0434587251aca344461092c31a5505ae26898dd296a0cc4463816a9827103cc0a4bab856e0454ac3832e96572eac65c836518d62cac5d58cb928fe48046094767856e1c2c3b346db89921c9436d56f9868a0d1cb7c578583ee54eaa2ac4cb28a951d61a4816128e94b6614b92d8a91f1654bc2442d845e523a213c42d0c4a109ac9fc59b0b32186a609cbab19720d94609554fa84e4cf4a675043a686201a6acd0431ab21b34aa74d598efe1b1c8214d538cb21d823e8c59504561f42686c7250efd2eae6868bab2a0d34de162823706852eae635835b1ab22eac8fc88b5239264fc6094d0d9a1a34da692d02f03263d92686d93f1826231c957983e98274b043c187812602343434587251aa6304c9618d24b34b4b348e4854b0a9218ac368877eb3435d740ee593f98d62caccd08d59175634dcc9f91f8b34719f446f59a1a3d60d9c609599f8e2204541705521823a58dca90599d811600c2a34d4690a9554be32f952ea45f1b643688363245e4d02ba2c3650efd5ce6b9c98a92e8a1d82cbdc59532f5666e114815d069a523aaf2d5e5269566669a59343115e14949d886d127d5665e0ae832eb32b197c905599389964faacc3d98726954de61b09378b32344a42d190d0b31f5a540544ecf9d9e05fc753598d868a0cf2cc5d57510bd66261b3836517c95d6e1b2805ea5071c74941544386ca0d3ca215283aeb64a0ac96c661013e64b2cc3d33d284d6616348847cb3070d8cadc598184aa034c128567f81b6035412947b9acfe1ee2a27d2cd289d65fe95392a9309d65f6292842eb2f7198c9315809b0124c02be2c68f2f8a09ae2ec81e104d565e6344868b17a94ba609f81b125d20c3ac7bc40731ed65de2af8b08b2eb1c749339531250565ce8c181971ef909ae1dd826ab2e355d4601596fa6ea65b645a996ba44e47241b29306b2d31c9458a5967a4ea1e0aa8ec51d2a39658ea829963117965962ad8588847f18cc11f596386b234cacb0c3cf31aa517ca8b812b257d657e8e7885329454c1e3c187810c5a4c1acaed401254d656e3698d60b2ab186c361594f91965222ca2c4cb0756139275dcebb21b9555634484072aa92b8620484cb0cc20eac2ca995925ae5064428884f2686208c4498839269610ac212868309ca082c1f680d5027a2b82bfac3ab2fea533aa1dc35102ba510c369943ab2130d9c61058898776178444557e78a3a34bab9dc50d234158b60af8b3c9163231c8ff92af116155163919462a4df19f43c14cab99564b5a920d26f0a750cb68ff92db24820cb2911d50502ba488aa47c36106594f6e45a91c9296d4e161b68d629d97113c2ae4d638dca1b74bf34cc7a9ee0e7c30b46b58d6a194a662c68b045e0d8c1a88ecb3111173602580490b99330e01b803b09cd32f632c875f116a47249704cb58e3e19642f2938499574f6ca474c93ae7642f2644c71d2a8a499a618c5e50bc2358a5efc8b516e747246b0423f847e10aa570d62d0bf1217ec9c8cc710be32d4649866d16e61c5ca1193f919122b84655816925ae057c84088530aee2334a44994e96e732f4c9c8cc710be32d45708c3117be1544644922d16e52f7ec9c8cc7192630c442f8cb50cda2b8465e8779068a2dcc91681d50cc63224c65960117be0274a44822911961f7412a4c939926))))) (q (q (q (ReplayFast.packedGroup 6 0x28c40a083090b321674b2a9659029e0edc6f58c311b02106c63bc7970f4631da000ce590b321674d188e591cfa5894d0c89271cfa3964b12953900161d4cb388001146268640a083091af636646188d890f2e01743d1883318ee366c6d6924b1bc5366eb128d9b029e04646fa4d9b88ae36bc6d0849d08b61a946c593f71b493666d138e589af739f472c96252a72002cb388a31343205042cc859d006e1e643e684972cb2362224bda1902fa06c2000ca31343205041848e592c4a010c2cc859d2c5e0edc0338079088a596c618879700ba1e8c41984971cb6360463b8deb1bce05f405196db0002365c27692991b9531de0b996ae986300e401a9a349463389c1758dc8924f031cb36965b01125aea3a9ce590b321434d0c8e591cfa589473580d92cae0504a9c85990b3a398402587531b0e00d46cc879700ba1e8c419962f076e01d420d80a32db6125c03f8d9b08ae02fa3a9ce59344e39f2005ce591cfa16642ce8c7700161d4cb2c8d868ea7396473e8c7700161ba43708753343259ccb1295390b3216741db850d083611146bf8d831b0235ec02587390ada03645958551146248cc6b78037124e58ac6184a319afe012c6c186e90dea14546b884ed14625b7263bc5990b3e07f463b82110416076c70a4c779c8e08341048e352cc63872005cc77343259cc72c8e7d2c4a54e40058d993432034401a8e590b321434b6a8e609b33686472c817d02e636e4b3e8df08017686472c800b1b3205f40b98da72cfa377a6ccce591cfa58940058c773432034401a96732a72688cb6a8e3e801731dcd0c80d1006a1ba437087532ce6396473e96252a7216642ce800b1c3636c4b1783b70a1a01e420d8e5d023255dc6f487a502e6366270dda1901a200d472c85990e72249c0b981810a1a2cacb1285990b3a58bc1db8079083615446f58c31009637249198dac986316642cd805d1066204424e84970d4630c42fb8d451ad21c349054c3198621784384995d1a7d37ae6d781191bcd249e39c89273431002e63b9a1901a200d437486e10ea659cc72c8e7d2c4a54e40be9a2300161ce4493c9272665002e0058e5c98ef6864b398e591cfa5894a9c85992cae37acb2a8c771c86002c2868e5c80170844d0c817d01a200d472c804b2aee1e9401a87970f5a16642cf859d2c5e0edc03d841b0146002c08b81db1c3531ded0c8e591cfa5894b2b8deb2caa05f406880350dd21b843a9967300861bd42cd856d1c821ce4108966f2ce2396cabb87a50a3a399cb178d9700ce01ec94c8c770a2a680c6945671b4463962b37da1902fa396473e962501a259c4b379a231cb559be04180350b321674abb87a53462028a6f5da1901a200d4b398e591cfa58942cc859d2c5e0edc286807908360464b38808302e6028c3d28deb2aee39742b68e5a9bd737ac108966e9b33028cb6d80831b3268146f45a359aee078c6bd4deb8422082c72081e31c3136ce6f581711b6568ce3878fe89c4f012c0248e26ace7050409f8e42acdb0364b364c778dd21bdc2cd859f03f60a0c1804c759ce259cc7304c6f8b3631bc63b8dc30bda31d2d18c41b076d31de2cd8c7718dd68be35d964eb45b0804123825d2bcd68ae7178a289ccf16642ce83b71cce106c22296db1b014f0e2cc859b27855c861f09720a7871ae49e15a2989921392d13c5990b3a5962d12d63b0662674674499d11cd9688e2cc850cb4431d44cf8c6410b3218e42cd861533e21b02d0cda191d09687e0a394f4b33b013c081999cb43b03b4d0dc155036d686672c8e0f2c5e01d403c96871cf9685e07281b6acfb03f4b3e962eb42b1ba437a9a13809e014c28a54bb809a52ea188c203062168461ff9660b41f03ecb415a0d887e5cbad05c0e5015268260129594b40b0134d0259e781be06dacebd97d0a5566762cf859d007a6672951c21504ea4a8a050c08301a60282ce1c8a90e750efe22b83be83cf09e4a0b401183ce171400883c2ab53190431c99e72b52675c35e55a9ab5218e47de92df0432670aad4c2ab0dd2190432586f70c721b8418d92df06da0c04147838d271a038cad4964d036d673637486e1339a1d3a6e1c5e30bc20cc26c6cdc3031a063c6c65a078dd21b843a7875102a25aa2ce7c6e90b32166c37099cf0e9d370e6e181991b21681601f859f0b3a024407e8030b407680c72d5539aa720fbc1f68e64aa7354e473856258b321674b125a039cd617147144e2f9c5e3a22b73c65f0e0e5b9c3c44e2f9c5e17147314e039c06368ad00ce891cb2168c70f59ff82824ccacfec7e104a96036403980d2b9567ee07399f9ad3a02a2cfbc40333e166663869998a6d34da4cfac17d02e63682cf9c225338567c6111993ea6570d7c99559ef8c8218e43605633ac6636f26e0cdc11b1e064c6eb59ed843207ea9b4d3691b4567ae10a92a2ab534c7437486f706020bfc0a386410b3218e42cd86c10d7a100407682192b52186acf4c6e90dee0dcccf382fe9c2708241068e12b3cf166c2cf99e6b37f0aaccdf59e7855e0aac0fd4dab9c2e38f416b8daab3cb0db4155838c9c4b197cba94e119c22168c71242738dd21bdc2cd859f060209ccaab59e385ae565acf0c03904124cca70dc2d71c35677e3708884a5d3035c97459dd8dd21bdc180955706da675acedce1f1c7209146c459d99c3e392416b8dbcb3af) (ReplayFast.packedGroup 6 0x2b9c38b8adf32fa2b6ca0c8d6d15a909ae55f826b118e4b6c36f426b875a2b9438e830d15b209ac56b877d26021a2c277c85f25862aa21d6c71315ce1c5456f8789116a47241868ad904d62b5c6bf885f25865224554430d87ae2b7428e872504d62b5c37e830d15c6654446488c710f64b6c2778ae532ea1cec56f85e510be1a541d644ef8e261c54573878915bd0c36392826b15ae1a441868ae50e261c546bf8ae715be217c264878925ee561a186c69d0e4a0f5c56e826b157e23b447886fd09de217c98088c9118e233443d92db0f1e1cec39f85e30bd617a41868adf0e2e2b9c9f192153256516a277c3d70e6a09ac56b869109d20eb456f84ef0f122b9c6188b3c89df1c9437e86e5117622d443d91c90efa1e04345835f1af50eb639286dd0e2e2b9c27788bb1192476429d426b87ae2b746bc8ad91afa2b942908d81075a2b8c135885e9b030f5c56e8d7d15ca58b4466878f1af22b64247921484d71bf46be8ae51af22b6439283d715ba1484b1688c910f61cec2ef957515521b74347826b268d35f66bc8ad90e261c545738adf1b6a1e226bcc6fd1afa2b94389871515ce35e456f4d7d9afa0eb442f83d715ba1bf436e871d2c5a2324466887b0f1e1cec2ef957515525f14c698ae2875b0f5c56e8abf11da23c437e87231afe2b94b1688c9118e233443d92db0f1e1cfc39d830d0bc617a456f871715ce516c9e892ab0ade036416a83ac9afb0f5c6be885f1afe65f45724d7f8e261c54573980915bd35f66be8ae50e261c545738adf0f1222d48e492c106be5224554831b1ac535f61eb997c8dbf47e454843d78dfa1b7c57287130e2a2b9c56f83d715ae35e6cca8ada87af1b7c572871315ce0f5c571871515be2afc37e86e30dba35e456d94530f122b6445e852f297e157c43b92813112143a6bccad50756553ccc393e30bbe178445d885f1072530c56c8725099268a4168949087af2a4436f8ae51afe2b5c37e8abf0e262b9c38a8adf1afa2b640ea835506ba35e46c086010c22576442f83d7077a43826c0cd810d8535e66bc857b0b0245d26c0c8f311de0abc15882ab03be4ce4554875506ee62da6bfc6fd157e1c4c573871515be35f456c8a9115b60d549e78ad523f24d3c45e85df208535f647988ef0a5e35f456b855f255935f632f8adb32ba0d545484d798cbe23cc4778489096212dc25c8ad524761d541d5991a8dbf1c746be8735157e168438c8d7915c62a4436f86630d221a4c3478ad70eda217c56d82293122612c4324d7d95be1c5c573946315b535eebb98aa89af317b454888071aef21946b8d1c924cd1b7e38b8adf1522198c55f81d50cda165436f86c10d7a4c2cc8b84b90bbe576456b8ad530da02bc9a58689080e0eac4328edf219208f413246df8e2e2b7c6188a910cc62afc0ea866d0ef20d1437086df052a5e7c15596010eda2b541149359299d30c6618871315ca1c5c56f8adb32fa2b742aa8d6d89961c74cba997f289e2b8c56b88a731fe4d3a618c71315ca1c5c56f855115b62b54618943925ae2b64429855f119a58b456b4c318e2e2b7c2a88ad507561dac3898ae50dc61b746b68c311aee35c4b9d850e9aef2b7c56a83ab0bc617b442f8ae30d1e61b48cf4c319ada1dac3898ae50e2e2b7c37e851b1aee160461885e30bda217cafb8ae29aef35b43898ae50e2e2b7c28b871d2386178c42f94c315ae65fc56d4d6d8e262b9438b8adf0dfa1b8c36e85df1ae21c746b6851b080630c4b9a807702961cec30d8519114e0f3c8e4984f15ad35b638b85df1ae21b8c36e850f0a2614346b64d718e262b9438b8adf0dfa2b64264851f27d62b542a88517237935b6919942c9863154456d999315a90a462348290946300f42cf859d2975249e37486f50a2a0fccb1e4497829a5a1a1dfc0d10196125cb2d8d6d077e35c4493818d1ae5249eb938d84877f034424b83bf2cb615846c380cb1ada4a8c6bc89271afe1714618804d253228c2618c0010b32166c0208a650b4635da518c0d1092e0efc0658d6d2cb635cc0c88d7d04f25cac6c24497877e036406384972cda0224b8e8de70ea6064472944978196125c6ce492788d60a4224bc4972ac25c9c73c449781120efc24b92fc8523166c2ce8290892f022423784968ea709e405e4497877e031c24b8dec8ac310049e14497832202f413c8e54877f035c71c41e787be1e6a000ce592e9639642cc859d2d7e0002006c6e90dc26882005c5990b3e3884aa69350800300040068205001668640f38001001a082c00581fd05d60b9cd0c83bf1c2e06546e243bf8b32167c0ed41e783ce38846e3818d1bb6064c0ca8d93029e388a0f3c1fd0b32167c17581db26a1003600081fd001616642cf81db0019053e07081e6801b68649a882e705d6395c0ca8dd08003002cd0c8001001a053c08c8de9031a48cc6e6400d800259c472e800d3432396473e96251cca036473885990b3a59a46d880372aee1f341db8445092e360a006ce591cfa5894d0c81a72c4d000672c8e7d2c4a68644939a190002002c72c8e7d2c4a54e4b388a310ea605042cc859d186200dc3cb805d0f4620741db8e591cfa5894b389a190ada396c734856b0282010c37486f5083611146c0817d2cde028cb6d800d1b2e013494c851d0a2a0efc2b04c31b43200042b6800b1cb239f4b1295392ce2)) (q (ReplayFast.packedGroup 6 0x2896134875d096a010c2dc801b0cde27d2503c66f003509a61348963137a281c53b803f008266c44964a0784d212d438a8d7d140e258c4de803f007a5184496426984d20d6c96a8017002a059a134c2691b32277c25a94e5131224f4035806f11de29fc9168e3513825c0429e4269896a09a451289bd125a04544b1892d137a00fc01e804106ba628c7518a77013e1c546be8a0684d309a434e8a7f896a1c4c6bc801700da01bca72836d110a186430b959b1b0109a625a87131af2388c1a28a7f1c8626bc5348269123a0adc3318885022a177c7f44e43896a01ac0378693055619b4c9b94e51c6a121429e4e35855612d4035806906da0c6cae68e349c831c44331940494ff12d4035806912b653941b6831b0d260aac53f866d090a38d60db838c9c4712d43898e2325e6256c25a804100861c4c3ba92f30cea26bc4fe834703aa0eac86f4e23896a13646bc871325e629a270dc4cb30b936d64b18d7912a135f602080430ce61702618c67d0d5129fe25a896314c719b4c9b4a5984660dbcace4a43921e00fc01e9460947347e499e91f4946719a49784a25937a0d148fb89df068e258a507c4b50cfa1a0c52793671491240e0f0937289b3010c53b85b9150512d65078a33096a240c01e804314b2602445e88b526864724933962d09b2177caba8a79142260ec4fb83ab23ea26aa26cc4b512061c7452c88b523921e041af88bb10f622f49a18a0f0dfe60242ca8a330eba5fdc39d84d9113a0ad4bb98e1a941f296445a91c92602240c25a8a59116a4724b169267117621ec37f871d148628e42ef873b141e19aca718a1131c265f2507c90314b222d48e492671472177cb1688bb10f629945078c552586289252cc4b51466199c48186ff0ec20d148fb8e349487240c38e92670efa1e04b168a3914f218a41af8a150bbe37b496189d5145a54f44d74a398082010caba8a7914ca19ac2de4a33896a240c38e8a1da8c6253a481c95f096a199c384803d00860db44818761117a22d49a1887d23924c0453e95750bbe26d44038a7129c60cc433e995125c24bfc3538a330d9e089c31f865109124b0c132844f1432101c501490386aa26d225ac4b512be240c25a89370e3a47ac4a7893d0e6e236a481c963096b240c54484b5140e28e44648a1c9473240c54484b5140e290c4ef836b137a1c743818041008601b4037886910f6296415a977314fe624453b8d7d0ce616f4c658a3894b3240c54484b5140e290c4ef887b06d61c7438182bf143a5dcc4638a7f23be2962521c9bd143a231c8ff976c9473177c9d88a62943b00f402192672c5a2a0cc1d8a1c920735e425a890314e21c744d28a3906b6243c4e88737148528e625a89031af226944fa91f713a20d1c3f28d7914e201ac037854532fa45ca481c903147236d461887e5131930c6035804100de1514cbe8c3121f936d651c806b00d200fc01e804103aa36d4c5183531db605f484290e32d0e43926dac1d51472240c331836d193e2474380871d0cda6344155989b25be177c1c583870b4e1614184934332fa22bc39f4a39920601ac034804100da01bc6da8a3911ee58a464f891d31961514cbe90fc9b6b240c6bc806d00de07544c68c310aa2632c30f8e23238130c60ea806b007a01bc2a2997d32ea26bc1558f15048a44d251cc35b002e00540208db5147205dc0b69058947300fc0208fce92071c344da81d512060d6c49289db022a371452a4903936a240c1a98924920700fc0208e411f8112d651c8d791c861c7438189031c8635e425a8999148648b44a744b58e3a35e400b8015096a269439b8c3113a112d696b884f107221449a187030756198425a85a5328a177c08a95751355240e035806900da01bc48789032c5216541d584cb25ae65644278839113a0b442724e439af229c44da8a550e1a0eac26592d7109e20e42728e41822a249271fc3ab03aa43d271cc03f007a010c7568fff1ff128e651c8e3912c528e6035806f1512106c01e8a390a8a65f42ae8f1294732a2401f803d008638fc28f8a391c823abc26e8f089c832a2438e855f143a296434498729c7f38fc0358069007a00540378f171e2615042be857b0abe13ec27f8a1d017e3ad48558e949c7f00f478a803d0aea3c6a6dac06b007e00f4020804300de3a7476f8ee509ba3b846da8ee29c73027c4964e35a3f21d841a789889c4726942f689ae9c3b011c3da4e1b94fe255c4d581d52ed529769618a5c9be347b48f0962c9bdb4be415f92c32a2937ae1e7861a9bd30d54b714de78cd617026efc5952651376e12390cc9ba33ecc769817720951d9632c87649b9b06648134dcba08a3d0c80f4dc982c6371eab385489b8b0d4c0b0963e9b6b15d42a24db19d463eac0b98f949b4f04fc7ef4da1949229fc53c8d9d8cb249026cdc24d126d36664e88d7913bd365e38f85e52761364e32f866712a1361e4d392de9b0b165413287d9273d360e38693ea9afb010402186731af93606aba81f90e960bf26bfc807068e4d5a6bed82d0b7a1c5430e4d7b875647d26bcc717321d35b640795ca9863059c97c4b3d86ca0adc1a598a891e3014402786f90dd60c1a3c4d6db08b6600a36fc0e130fd17ae10c83f70baa18621d9c3f1076517a635283ed05410f5e06796d8875b08541bd82fc861b0834974426b87ae2b741d68ae504d6) (q (ReplayFast.packedGroup 6 0x10487444218b7e01ac01f8041008601bc6bc842111c24bcc72690e91fe2459c37e84db03aa0eac26e898d22e61f942a244db934a29c416b82d10e3a137426d953e8843044c34585bf045235e400d835b084226946cc83632b960adc405955124d61c74391826314e2240c532442182261a2c2df822906b600f402080430cc6245447b87d903aa3614773842121ed1f6608982290d1623a44c487d92f8524561348019002a16fc089868b045219b41ad823b0eb224544748989243e266248ac663007a010402181d51b0a434470f8405151a113a47bc11304521a2c4c689c1273e1f661b193090fb116fe00d85bf127a258c00b801502ce539a2dfc1130b7e24dc4af82b70e3a55441a488da8b7f16fc00d896311c319b446ac7130ee916fe00d85bf12c521e608983630d161e0c46392af23fe47944c892a7133116fe336834502261a2c49b835b127a0d8c11782b723ca5544405871d0e4649ac4af936512ad044e134896504d224cc134801b130a35e44ba803f008266c4470401b84d20064021801b0cfa196408985bf126625941aa887912ea19ccc0d96e312fd21e601f804103aa3f3c134811511c116fe00d823f8e12238ca44411382260d9c11f43a5a39249ba11fc01b047e0e94463926e874b4b6c1d2423fb28208fa25ad2db284d08fe937801a822709a44b6811312ca08fc2df8933147225d211fc01b04d225b4a1388b52392499c4bf411384d2044c4b6896912ca0d941349427116a489cae589328227006c32c811306c600ccba9835111d1044e11f8113139e0d9c25a45f9822a5eea25ac01b284e22d48e487090cb24af46cf878d3272276c39289c50a5e0c6c3aa85df0bfe661c4e8403386c600ca11fc01b0cb227041b197531319044e00d811303a3231c96d95b68227006c32c867d04d26544a44896d12e21244a1388bd117e20a443e878f0d4e177c1349395260225bca61897681ef1a3cac34033845e356200dc75d007e01040218033022616e400d866f01ee27d425a898d336223da07bc113008616e401f831b01ee24dc4a8954f07563ff416b914a81ef044c02185b9063603dc52189a481ef509c45d8839117a208c3ae801b0caa1c2401f80432a9e0eaccc38a3903a208fc7fe914b0bbe658cacb875501ee607215dc70932b9044e15d81130e3a1c8c4da8a7d0bf2280c4af8a3914e215ce33585728bf31c2401e80430cde60ec2b98a1914e2665452a42bb918e4b6ca1382bb074b26348fc8940857723343c788c725b61c2401e80430cde4aac1a2931b19f219442278489096252e421793d512bd044e0898d6104d200f4021897f12da60ecb16896e82273584a1388b5259a09a4470976912e500ce48a88b5244e472445d87f3117a1f749a1826912f61a2c46a87090066006403689af128e27544ad866704520d544a7859503aa201c8fa939f11260954cc0820f07520e94043894b0e6a220c0fd85c30bf221e4408805d02260b84a9182bb0025252e134894b12f5253e4d7894f04d225ec48a88b5239229fc4a5494f922a22d491391c904d225ec4a389d512b628e453485bf129752dc19845bf84d20064020804300da220c0fd87150bfe16fa4a3c36329d124564ad91f9135d15ce0208043321912d6337894084d309a42b98a1d0ae61c8c4ab8269129e1c9425a96fb03f2364c4a592b3128d15ce2b98269096a199c4ca89a10e361c943918915147a28844f68a48922b1c8c392871b0da209a433391f9117a22d443e92cd254e26ac95385730a8e4b2c202862b122a283452e8a22922b12d418d836d122a28247118a10922b0db44f1803d00861284227815f0c7e4bfc48a49ab8e461c944f18a070ae6297c5168a79297e28524d0c2690cce26544f18a07083626845278a25099647e445d88b51bbe4b3415b89d5307e4be24d0c2690cce26541aa8709334526564f1857304d226644d09453256a26544c894bf2a8a26aa4f1c9e30ae609a425a946328a61c6c391947913e2279c4fb89ed86da0c6c71149e393da283c25a831b06da1cb42b98a3d04d2509c45a91c926021df452487251ac64f0451045738ae609a401e804313c627f4c1d8a4f28a6518c51687232586306a4fec9e30ae609a42b5875d096a154c505945328c651e471a872313fa4c344fb4a0b8ae6293c15599ab129d278e134856b0eba01a40378e390aa6278c25e8e432365278e71c8269141651e44f14e438ae609a4384848b13da66545124e398ae609a4384841b144a197c5038a4f24162852503c2690eba281c25a457384d215ac3ae8069007a010c037869d0ae6130c6d0806900de1a742b58573098609a4adb88bf0f1e19643ae80430aa6390c71c8491231e13742b74e4384d21c244f6920b13c515ce13495b7116a4724ca888bd10fa196433e85731c86177c353849113ce4c0496189f69c8715cc13495b7116a4724ca893011c6a530c524947913ed38d61348a2128f2279a2b9c2690ad61d7401e80430ae636862ab844c8ae71a6413495b7116a4724ca888bd10fa196433e84890d5663f414a85df0ae61e0c235835f06ca0a3c1198e348ae709a432c95b7117a21f4c7e85df117e1e3c45a91c90cfa1a743ae92e126021e0c2b9871b032217646d04e35938a530cb764e238a5e358c3a84d7d86361d5251cc3ab1471289625a8a2514ff29a44fe87151af9) (ReplayFast.packedGroup 6 0x37b20dcc1ff03710e8626983a085870b0cc124a07808e40fa501c36d054a07b414449fd8e1a64724fbc70d1a6527d60c8980493e319bcb0049ed869a59124f3c7252879278e207981e93bf1c8caf641c78462071a4edc63f283d2756b17924e93a31c3c9af486186ce218216ec2b705b9273e387963e938b1c2cba349c18e3a5d8a4dec71d2ec9000e09b8002936b005420182232645045e0798116935f59e4b0e41e781b2079a4d5cc2f06a62b7a4d2d0b9230e065c7c049a1a5b647fc15b95b50c4e0ca24ccc67524a118c6319863109965154c4f49958e22547a4c8c15d0859263681e81991efd26260c78f2e930b063481e497f82c6349c97a497b8c6e18f424049778dba1b8c28a4975828204fc39f49738e3a57f4c274971832e0654798496f9f024cbc81f496da4ea65424b4d34f0946103c348859d0b360004b5e83a309025684c1d4513802a4d3c9b6822309461a44207938908fa5c2407083f724921b8437a86e9327e14d49c6851292cb1d6c20784a30cde1a442cd9613079e4b4c4a8848085e30bc437d496388f611d4329495f82f259aa4adc1712d11255e0a496792ad1254696e847b2e09253e00a925d25a1130e302915e897b4e9c06180bf098612f404986932e15252e00a96aa928f4b242a14941806a31da49ec3e50076036409f8796926f00d40648794926711ac05f431d863a5522496c04b0a4e147491a49258cd2058411597be923b1ccc2b2850e922b01d4039861c921f00540d992c691ef0bf4a6e830091d31c743918d4491b700dc01a8e9a88c319fc43e8829091a118243cc65d04520a5c12847d9a1be57648b247938e2622122ebcff102fa3bfa0b7c02902dd16f606680d31d2902ee09e80d90ada05fc2eb409b846a02ec04d44e78e26177c2f0874d0e52217a270c4e70d9613822b9c36f0d26136e119828a89b3005403e92e304461d3a210c01501de3a64971874e84d319ac305881282270054027933a80df05dcb44406d8e125004950406b8c061aea034c651089d010e14b97608083572c0ea9227118900fe8908eed049a434201ec66d0d81006e3318d8480330d340ea87932b95005e1a28902802b006c03580170226136c00a8019007a256c4af803f00820d6c49e836311ed010638980430eea459c33a83ab128100fe01f801b007a257c0898017002a00641698572807f00f40898017002a00642de88da807b044c00b8015003201ac26d82290cc6075421084d8803326bc14b8936802b044c00b806b09b601a4134806d056635e43ac803d002a0064020804300de00fc49b90d11dda6644126913d224218641ad87d9131208ec4c6867524a221e201fc069002e09a403682b3003600fc02088e912be43447ec82d706364462474c113002e01ac26d806904d201b4159804122b1136e034826900da0acc6bc803f007a01045348951134a0a5c8688fd91dda249416b912122320dfc487817d211d006e00d806b11d20d6c036801700de35e439a861f0e3a044c345826900d201041598915123a25444d284db218a0d4c48744db91d201ac089868b0e3a01b400b806f1af21cd430f835b003601a413482b3122a24744d2870512a200fc02189251fa638cc26d911a924b00fc01e824d05b23a7a48ec03d00821c0432b85ed219e2244775911f05a6366a48ac069002e09a403682b300d635e4089804114d226bc4ad836903aa0d9c863401b80d623a41ad806d002e01bc6bc87350c3e044c01e80410086006c53489af12b60da40ea83671d76091c76e401b80d623a41ad806d002e01bc6bc87350c3e044c00d82971b6a24dc1b483670bda1c0438e804100865d9475d82d321e123a6036801700de01ac6bc87350c3e1c74089801b007e010448a88e9052e36d449e89370e0217b41b189032ec60b4c16a8fcc922b1c7400b811313aa26bc4818349123923a600b8113003609a4034806d056623a46da9983127923a6036801700de01ac6bc87350c3e044c00d88e91b3226941b1942a91d301042f695b9219e0d8c0ea898880d723a4035801704d201a4020806d0566434247bd1e511df4bec467926e8ae70c6c2b948e98036005c54188e9022501ae00d80171506044c03588e9852e258a2dfc17720b901ae00d803f007a01ac7ec8eed12c6093489089bd05ae245488c406b802e09a4034806d0565005e00d803f007a16fc0358017137a24b44748245259d23a600b801b137a16f4496401780d616fc089801b007e00f421088ef048a3bfc759835b002e075416b8d991dea0d8c1b88f06802f00f400b801511d226240b2815d1d9123be2df806b0842044c114803d00823b9c874824b06b613644748989335e0d8c1ba90f289b30104874835b1af2044c34585bd121e23bc26c8363056e4c2448187130e3623122dec041007e04547e744d9822623bcc578924884300f402093b680d716fc210806b068e0d4c47785bf09b210822b9c03f0082436c16c8fe280d710842df806b13121366089803d00820da41b3977680d710842df806b00d201b4037834d2c511086089869d003609a400c8041008601b421089bd11ee136453b8a890cd615cc2de871d0e0a17040fd85df0dba1b9448189df06d20bfc184873d16e6229a48ac03f125a04541be8fd892070adcaa848f7803610844de81130b7e01040ea88f721a20dcc1b390f291ef)))) (q (q (ReplayFast.packedGroup 6 0x17242cb82e3049e24044e38465143e0adc388871b132a1324bf9424f806a00e401d803709961c44272849b107e1f6c42787f9254e0b8415b89c31276093c9b645c9939a24241938a3a85c71cac1718465807200ec01b894d138e0adc38882e10fea1fdc9a1883d23ea13842328a4085c71cac01d8001007200dc265871109361394427883f254e1fe417082e3056a0adc18486fb13861d4427a97372efd16ae395852f2741126e01c80371ca9119628d93a0864f00d401b81610d96396202cc6692a0101561638a7e800f227c94e93ba800b001c48988d9000a015453a88d700b228dc24d85390a6e11942ef860f0e962dcc0da832706be0e346a9836713050c9e28d84c90b520c9c50d45a98d062112193c8d70a6e14e428d803b006e16a441581e1064e260c27094c70f0d16a601d803710e620dc270449b9226236402a8007000a653453a43278d3201f46a984ab01720a34328932680b716d4844405592260014003805500b60c9c39188d3093627841d78a1303a24b821d7c7150c1663141d78a830a72390a24dc49b2e6e284a24dd94125c10c9e0038913000a016c38482df12261a0c3918597093629342658e57106a20e496691c910c622ec8e792cb0efe0ad4312815b064e0d7c3b0998d13a5126e489872325c22324463883925b6196438489a885bf182cb45405b8e46518c5204055800a016c38480551481016e48986830e46001c38a805b077a4eec465887703ca171a02dc0592e6e016c51541e58bbe221202dc05913261c2c471930080b314bc39587152649015e335855f09524d34985860d121e57cc54140559cae4ed49534007922623645438a530e12395c41c88bb29722572002c91311b207943308005150e1c1c2d5886d107a0b7c33088d9150e16ac436883d104a219442087070ad600d401d842b084e391c3158006800b07940028912800f015402b805b00b200ec01b8cc309ca14ac36888491036001c24d85e10b8d0b7e01d80373451001600287070cc216ac4368825107a2194420803b006e68a4391831b0ad6015402b805b00b200d401d842b1c8e330c315851b0a561d5442485df000e171a002c7230072533c432886f239221043fc88d90d0600143c38982800b0c6c46c825906da001494f85c91502177c155975526c1079648988d9124624fc502896104b2632c54087230cae16a4432886f10821fe494f836d000b0784002805700b200e401b831b03ca55244dd87d3056a1c3c3fd831305bd25864c1872312c22a0432b85a910ca47244209399253e0d8c0f0888313b92586373866f0962260c391803b000235841b388cb12c2286c207936d269e1a44b8285df264d258652b840b32f625824d4ce570ec224041ab899693471d2c1c7495586be0c6c1c3493f807200ecb73492392262364543865f0b5621a445d895d11b22a1c8fc89b291b300d401c803b127e2364537892314021f944d9834506b625748fa89d90cc621bc11599fc924724fc46c8a6f13662574916892291b31c5c9fc89b314022364529493f807200ec01b893f12aa268c480894d148248f41a2835b132e48ac4e387110fe647c24d1c93f12aa1c4c46c8035006e268c473923d068a0d6ca7e8161130d2366204803500761c4472b883b106a208c966842b0caa19a43ba88d906b65f9449d4955ae0200e401b89eb13e648f41a2835b131626fc15b89a8927f5c044aa86610cc624fa4aac035007225544fd8a09129927ee4aa8035007227ec504890093f727ec916899693f700d401c8a0892ab5c0447a89eb127e255447089fb0b521c349f38e5692ab00dc1ad898b149e26fa2d4c039007617842d44913948e255448949a989961c44bfe97fb05c1255672e895506a626a272ece5d0e2226a2365c6cd0d9600d401b81610312520c3dd4e5d806a00dc0af8e5983121ef441c8e5789965ff272ac8390fe65ff436c82e09c8f00d401d97c09c870c843aa45ab807200ec38385aa8143034c10093350141005600a9a069c7300549884e35802a5aa26a3c0151a8d38ce00a920e9c470054cb046c5802a1b123c8c0150f21177600a85dc9bdb0054aae4dc5802a6082257c015095d36d600a932c9b37005498c4d99802a5cb26c9c0151d312aae00a8aaa9b0b0054b054d7f802a54426bcc0152a6d356600a93aa9aa700549f74d33802a4eb2649c015238931de00a939096e7005499c4a8d802a4c82544c0152645229600a88a490ff005443f4a83802a4b1a53fc015257d29f600a924880630054018407d802a01f253cc015247529de3ad816894e31a2c51e4247848e090c7464a699dfe0914874482f813210623d5d9671aa5126600a83ff261d02d69e5819f032e40aa052c08101921e943d5882f014a02d414b849894cb15aca544a5f8e5664d252ec55f31d52956331977483cf012c0f3494782aa251a527c70f1b89006611580189493012cb90476786961d9a0b5c72502d5290e3309816947b1c946494a2d8e124de2512c6633465278e34889e293b7193c4ed4a2389ba0002510c75b28e50f5e02283d6943b08ac6bf4a1986fa67a250ac147036d28460a39686941f1a2c9174a0d8d125d12505c70d3289282633097f485bb1c4416e49cf868e273a4dec7011379045e098811692bf03d44af493381c624ca04dc41701351d4e07087528dbf09d436f44d386de) (q (ReplayFast.packedGroup 6 0x21ec90685c709d61cea4f0c35b13bb1554c4d49d98e0666a24e6d16d20020b6487d492392460e1a4e3c3ab27d2533a4e1c15b29cd26fe8e387790dca543a4ddc35b0e2626a6a62877489a719d477f972f22dd0a4e34b823306de07e497c84d32f12024414948e380f25202168c97b0d810b3e4719950859b0b3c16682d11fd90b3e7e582cf21c92686386871118e503d607a99e2933f03ccb35481981be20624c9c0d52d81262e1a589a0930f1024ca9498381b21cfc39d897528d518a63158629314126065a380b316f525862cc87150df5253615f87131a66580a484d445046d21fec3582368fef08dc3c0878310a653ba3afd5e5281a50622f4c20f0bd11b1e1b19512846f23343c088cd046e1e0a195c7290bfe1c543a742498bbe24ea11bc2370d1218b436988cd24de528c195856b04922034363856523c6460c1b78c948d8f18ac11b856b119a4adc93794a3065656b4344868b0e4a134c4bf8934846f15ac46692b724de528c19595ad29f20cc43948679300e1a24345862d0e4a1b4c363859b101a308c5ff897d12f22fdc3ac8713079e530cbc285ff182e478c49a82372bfe13545708d7f0cea2fb2195c7f70ebe0cac466887e8fef1fdc484875f0656092446692b7183e217c119869306d60aac14596a718f207646ae8bbb03aa43b243fc7810f061c9443f4909919a2034a7847f7919a4eca3afc32b119a53e445f875e865719b412487730dfa1de41a2942314c62334a7c87f7101a21b41ad896506562ddc61a8cc1121204540ea922d0bbe0b8464698d10da64d3ccbc877e86570584195493f8e4a544a49dcc3316ea201c65f49238e264f143a889b50711243e782824d21dd0cae466880d0655234e46692b7101a23841a2835b11da217c49d832b86561b6446948ed91c219b44a648d7921e2ce23afc7810e4a4adc96087810f061b1c310868b0ebe235a124c56b0492155a43fc68b0c0265c49869367318d092626588cd0f021b1c3c1862b0a8e213c41c97fd0d161c9438d92c10492071c43f926f29f2238449194f902c623b2491c923127e0584487cb07162a4b0c55d48d7921e35a2124c8cd0f0223340e3887f117e235c12487250d8e53e493783310ad64adcad6872909964b043c1862b0d16151c42788392ffa248c0b1893e849315ac95b926f2b5a4b043c087831a261c9434582491a59235eca186210a751f7e1ad8c32838f235c45f83452556233493794f9256e203498387810f061c6c39281c70fbe217c4ae936712c1071e345867908ae49bca7c92b70ad656b42cd9807126a1d6c2aa81c70aae103c3b882370ca524d649a8be091af22fc1a292ab119a49bc406898111ae4c1ca7648d78ad64adc93795ad038e235a4c0c8bf068a4aac43f815b119a53e495b880d260e4b043c1868b1302260c4c392f917e9261e3b894f9038e25345fc498390be325c9b39978930315ac2ab496595462b44ae58ae49277217c0b08acd2b962a7a484ccc1186a201c5bb487f8ad621fc2ab48d7a58252bc3c1487f9212235c1ad893a8fbf15ac1ad8556838f1f7c9b387df24de15ac34b8729300e166c119875b25821e0439285570ede1dc432996fb0aaa104c43f841124a21bec0e38a1709aa34023efd26f29f20cc4a7c856b0d2e166c11982590eb64b043c0871b0e4a601c487876f0fbe1554209887f08225c34b9f86fb038e00c426a8d0292772334a7c92b710be49bc96087810f061c944ae893526ce24ea4b0d2c319452576345997917ae2f8c9868be0929b1ca4300926d06fa4f12484c8d7119a53e448499a5106a132ca7c926f25821e043c186c70e361c94310868b2ffa4904491893f194a2f949618c98927f24fc5f188e117c124fe49a88e11277328c9618c96926b32549618ca0924719e4345862d0ad6155c8fb892317ee23845fc49238eb6601c2cd89230cea494411b88e1094630044b286c0846f08dc11c875b06622ffc3898d5923a9248e2cd856b12462ffc0d28416924723848bf898117de2b8460c490f9a5e30949618d149213233495b88d70ad624243c1867d2b5a23842ab4909919a4ecc476d2b711cf217c8fb8c1c91af233440694eb11ad23663378c2531d2345246bc8cd0f05234ebb78dc6908b20d43f88711022a0b74ae884e287370ecc1cd98330a1d20fe1ad87e4906f050cb4047f98d2219b435d47f5842660023efc7590d1e19b4329478783e21814c3146cb8802131220bc7310d2a601c95983cf298607dc10c85c90de2356420b945f090e1004071809300fa22b4ac793870ce65b222e4d4c3256608640fb83cf0e621a54c038e230a1e6354095814b14fe38e424344e58ade60c4353449bb0820cba232c2972f49093e05691e9015d062e01a8039007600dc7e48e9d088a3f12002c913000a062c127803b006a00e401b831b0e5a0afc441836908e60c049198fc91d3a3f14222855c849f244c1ae818b868a0d6c12780390076062c4df88ed130e24ec388849b2455062e01c803b006e062c38882b705c21fdc41e84e1064f146ca72418b806a00e401d80371316239c49a899f245608ac41c91fb09c21f7c3df8825031615b4213424f8e261d64127899711ce0c9c4c3424f849e0b8c01c803b006e132c38884e5093620fc42787f905c20adca6888ec85c700d401c894d138e293432e822b0e22095424d87da849f) (ReplayFast.packedGroup 6 0x4cc06800d0142202c1168a93014220343df88090fe620e447688e11482004c267800d025e1e4c2ef82a3056e146c39a8005068a0454270999f05ba0ea40e9933102ba0612050c7930bbe133c5208013301a0adc097800d11c20d14336832928fe189cae480a113fa2a52151d80d009601244a4895912861a142e5887310ce4d2a097c31b0e26221433688270a36133c0098a4111c20d142ef86130e8604bc24484ad04ae1984386934b0756360c43295e10db2489c319832884af003426785950026290447687130142095c15b980d0e1e25145c1807d0a6a2df4264872710c6211212bc00d002623b45ab8c41131e01f429a8c390e4e301211dc80b045b4d0c9a5412f899e184c33688e1001a1a44c3d88272a52004c52088ed25be1b04158838106e642943a185a12bb2177c0978ff7045a43ac8a18f0105ae05f4b14814b11ed08b62d095d921e6452478382d702fa107c547944b159904be3f380a195826034549400d899e1684520873511c223b4002835b0cda1a743ac841b0142115c41392ed26da128c9a7977f31820df41c0837315065764097822d000238f470b8e0133d6003472983bf1cde389c10483e5262508b6348970d2f3e60ecb5f8029005e08ea050c31b01425c042b2416dad3a5a7c0b640a1899e16843c995d90c22298c20d8a410e6a2384476800506b619b434e8759045a5afc2868439088a10ccb178029005a00bc0b792df04760474cf6865309ae1abc050825721de43e487d8ee520ae43041ba804b07be03541018941210d095e1048257224644ac774905b225e0dd402583df01aa250484642578412095c7578f0f1e1a0b5c06d804b07be497a12bc209048a034c15187eb0fd21ffc3d1831504ae0b5c0418fa0814343647f0914d229e3bcc8309109222e012c1ef824502ee0282116d15711c22904389822d0e561d44a9484d70a6a133c2d087932bb21844309869d0e6a21041eb8375070243bc891820905ae0c5440087ed12720914782968d003a5ada1ebc7930e2608b4395875111c22904531952909ae210429a84cf0b42576430886130d3a1cd44ad90a7208e421c850820906e60c5484688010fda24e41228ed7087e568485783d71e9524e649c82a3018e01f24adc4cf0b421e4caec91030e6a23841ad820905ae0c543fe87ad12b605a48404841aa52402a26bc4d7027604fc7fa83751f6d135e8a38fe106ea04e4849422da9ca1e4c30888ed099e1684aec86130bbe5c040098a4111c20d143ac87432a5214f40a58155146e08b447b84d706060ad44208a3b158e31746238c4d0e4e62d251dd80d208e2e6c0d68a9891a7413c80b81931e7921060098a4111a6214c42044d783f60bbc017802b09ae5692420c16325951fee03d80770a79133eb9b87210026290447684cf165e35b456544cf80261c841158a4111c20d144768713099e1fec69d88ed11c20d1452080130e4208ac38984cf0ff635b462d47fb899605844848d4d18ca165c39182b71315133e11593f9099e34ecbf88cf2899f165c3918683099e316c4928c3e899f08ac15b95cb099e262c40598db19ce1f74c8844cf84560adcae5898b1016339c5c98d04899b4fe46438ca9013e06ee0af94fc80271e4c30588e106b6004c56f88ed10be290495b88c7255e5344654401391c20d6c476885f1482004c0dd8abe838f4fe4613992d185506ee95b88c7255e534461540138f26182caec88e106b623b442f8735000a0d143ac94e5146e071c5b686830e461c342ef85970e6a201c33181d510ca21b44378841107a1f842e6882b03c229bc36c84cd099e27445128a3b27fa04ec11481bb0626099412a87fb010e004a537c51b06361cb443184e3056a0b2c17f83031c2a56aa0e3c79329ca146c470835b11da217c34187230e1a177c5208a630996360c0e395bb100d071e2658a9116d20454b8084e316de20f40e348c3a696230c4324a538a8e10242a4815f15a928de309866d146e5392527c281274e194a51bc36d146d2906470835b068a19b447687130eb20d7ca72872d063622149c097370806177c51b88f7009e4e3471a8a83071a03b401e864124ba0d9409688952b4a0ad45238a4106ce2d12523c367178529061b38a3b955239045ee4a3788060c6c96f936101da366c0aa82fd00a238d250dc115149d262e0b09455320925a61af838a8a27144c4b497aa8e43262c5b883690e41262e390835f16c2286c5da898b118e52241b68b4c94372d843908a1b0e262ecc38e836d169a2a74515c3491205286e50d866d0eea0d142a78b9c94372a745d88a1b118e47fc390835f28fe2d8250dc72106be49ba50bc2fd1b02086430c49eba1ba44fc16b8fe492a70454804952923751c863908b71153a2d8408a815d06ca3fdcb1b90748e4327ac5d989530e421cb418d8a168e43286c45a91c90e41286e54e8a1b1769285e1ad892293d72a7450b8ba713d62ed4b018233169a1a2c50fc1ad2589286ea4a8b60942f2a7450b835b176a2d8439088c725b6525250bc71d23ee2d344f58bb5107e2e04c528b9c94270d940b1929a940b06d40d98a051c6a14dc2c386c4940b06d40d98aab1c6a12dc55b4a01897212dc53c87550d720e324fdc20d266527ce0af985893d71c8446392db0dfe1d8c54e835716c11c86a449301169a0a4c5d745c78bc2201a275c72124d2))) (q (ReplayFast.packedGroup 6 0x1c4c91e8775000a00340e3824104ae133400c8d311a7a124458d8353013e134a00cc257038e0904006868504761c4c3ba863f247a4f6400280a10032107c2ed8cac883f56641a081dd0dda0b1c20f95292ba9028612b81c7048208ec38987750caa001458f80a113762b6a050c0a100821ca458e44cdab9a1c4c12b8241038e0034342823b0eea18fc91e93d9000a133458d8d191a7a0d4c04f84c90e2204542738ca9056e572c40492272faa21143948d3a89cf4b54a908c07052e5f72266c2570482071c006870f03aa48b458584c9064e271a12bc241038e003434287130eea18e491e93d9238e1d6439084cd17362a641d581150e5a479c08082570af23fea266d23d0e4200141208ba1001a08ec38987750caa124493787e91196146c43e98fd0bbe17843a68729173d099626497f33451095e8f381011fce3e640ba8fae848326ec12b800d0812071c38987750caa48f49ec80050e8613342ca870f03aa48b4571867d09960eaca6789c71412219428d826505b6139c12090e72bae1f62266c2570e86071c006823b0e2648f443f8cb315be26ac08a84cc8bb70d4c0ea923d0bb645ecaec90e88bb71c4c3ba8637247a4f642ef84e70bc254a442f841f0e5207642ed47438476071cae5880d10a64b5c0064257801a48f439087130e5a1d7a0e3c00d038e2d740028b63047619f412b871b2805095e91e87210e261d7a0e3c1c7133a095c00281c718be19f491e8c5b001a1c4c442836d0bbe2f1c14b97ac838f26ec006823b000a071c619822b159e6394bf841c7801a08ec91e87e1038e08ac3a18acb062a5fc23a1c22b09961c341d597f910760c9c26f41c788121c4c91e8c2d185e132c38683ab157e071c51984e71042146cc13400d801a539220fc35303aa628c82a960d02e2546c84242db83be576418f8754801b1a1438993d9001a30eca948aed022a107c7f8400d8a3608ec91e871327b2471c00287350fd6003429785752a5226ec3a18ac115d62b5447a8a9311f22bd4578872505b61e323a1c16116d2309c1a981151fd9003611d871327b200140068c3d0e86310c11b926f0f1e15c4465926b02c6309c96a8bc5052e48623fec115139d1fae11d871327b21fac0068c3d0fdb132c48447eb84761c4c8e393d9000a160c29785750a72047c3fe904f20d205fc7d0468584761c4c8e3923d27b200140ad977d29ca146cc1995cf0d0a1e4c2c1852f0fda30ec62187eb18711fb63f68b5d18b62b1c1d5809f1d9e3be23f6c7ed18a21fac63847ed8e1a485cbda47e9a44a49ba342c713238e5394ae7851b27b25df40ad823b0eea18f431b923d000a1fa43c985830b0214bc2ba89cd06521a143f68aed0ffb2bd43f58aea8fdb1fb4390941915311fb6121814f09061fb457e848d163d1fb6b078b31161e19f439294028fd719f451e47e9a47a66823f3c1c103b9010615b834700811f8638993d90ad615548e347938e26471c3c2d3d90aa91d0e11d871327b200345ab46cd81c20e2a342c4cf09563b9416c8eae8957060c0c08fb686533fd48ae8f0503060ca2126c4ab094a01f2121d49b0d0a090c1268ee88d0b376c77243299fea4574877890f0651172e0598784891712442458b048b472ca4577848d15fd135e38685a680270adc00944cf9dfa3fb40be9098883f2dfc1a98c3a87af0eac428884f104620e4a80818314150ea602380f30f690ca616c8a8e84771c4c11d8884862b1c841a398ee853b09342d187208477255438987750c6e0d7c91e800504460a7430c8729300e08ea14ec95506be001414e831380ea01ec15942a3a0ba41dc3529082848f091c7a782451d1d0a7691e80050e265394396831b110a5054491804f142d004e006836300260d7c002871329ca0c6c44298bb0e2615543b98655053a33a467a8a1b15e90a762ef872d04560d1c39a82a303aa28744628807144a274414d829d244e21bc09d832f0fc20c4c12a96970ff90a8ea9485550806339c5f58af102c2285caf8969320fd095e396823b8636248a009c3650475003600688c723fe004cae5947f1525004e00688c91072004c36c86cd1376539428d921b15a9004e009823b93762da2009c00d11921fcc41c88cb26861c4ca7288851376146c2ef8807190e19c491e834500262b52097c31b065502862f0980c80270454ccf8d5f09c10036009800d000a08ec15b83472b96489c12b8cf10cba028438987290d2a50240978cec84af572c9138347056e0014389926f256e306c3948695025e33d43319408825f1ca4097423b800a26ec9378c8a845b0d6c4d440a1a56e33ba009c013001a001405095cb101a214c9378ce9000a493457a41d3861207243a885c10a360e8c270412f8bfe648a050c013000a6484344926f0efe27fc6458ce10e362532009c00524de334a006c00524de2e12002d4e50f26177c30986110e86001406382570f26177c267800d04760282006c12f0f26177c4768a41099e003400940058f26133c2ef88ed148204bc0098005001b074c11681d3002608ac0068a4111da3104407800d11c22b040098a41068a624a116c22b0a3623841a2822d158627dc6c1880b30ed08b6203822d159a4d2caef8a32845b101c331822b2fde21949a541d38f26177c33684cf001a04bc2ca801316ae2d64330934b13fa21946338b42800b1e4c2ef84cf1482) (q (ReplayFast.packedGroup 6 0x1c4c00284df056e004c00683450e5a107c68d84c9108a489cccb483b822a1c4415b84c90e4a219c42244df904e1c443ef82b70636004c002871315422c4c59894e5110a132439286710656146c2ef8b370b2e5f544438889101221dc41e95cb1056137c1af81e107465524160981a904f1c443ef82b7002600341a280050e26165441d8aa116261cb433194090992209a41dc7df056e004c0068345000a1c4c44285df022a16543888a25172e1324392888711124d0c41e934b132a2e14b808ba88fbf0c6c009800d06b600143898ae30fbe32845ba88850bbe20ec1958cbf127648b44368c8b107a5c044ca8cb690771c4c44294e50806146c002800d06b6004c650872509921f7c3888ae3022a2dd442f8597118a0ad441d8cbf2c3e48b429e93f9191520ee38988850bbe539428d872d06361d642cc84e3107621dc41581e1060656acaa448c58e224c5a43cc70d0e222b2a420c595108121ce0b0832f109642f2437cf97208a05f475e48679b76218a421c11503aa3f22420c8632811209e39288629043427c7f9817120dd203e090937f031a064c79d47ffb24a232a3f5c1612e7a635a3f0caa915c62a449ae8ade8f6b05dc0b98fac89cb038403e44cd899a2b740af8ca6899b05740b18b18884f16d4aec44219d5e3bcc16b8ee487673c5c83e8177200d0b2606f80e10719074e2078695090104be027805105f9004e164800d03a6004c0978ac106b6309c1a294e50a3606b4cb581e590b215c2097c013076600143898669099a04bc38683ab08422b3c04f81e52a02317a210c3b305921c4c266812f07561c342488421013e109c0f2c82110d20794bfb44218592124400283b303a6004c3958713099a479c18f812f075615ac47590f72326238cb9794e51e1614cc2108245225104be00983b3001a0d6c1a2800518e230bc56582db18b503e60b197d680270b240e98713076604bc26684e50e560c7c07c80130e56479c115865d0ad6155471f8b1b099619f49e68e7b324a2142009c12f059215ac0e98012863f077caec831f278903e600680f9059113960068345025e0b240e98005076613342728af516621a860ea9959163d139615b822b022a134a097c2c903a60ecc006835b000a1c4c3508ad515c619a424887b515be04bc42f867b29ca221428d85df09c91ed60ea995915b51a8608a82c9099a074c1d9800d06b6001438994e5110a54a4aec86a1245a027c65f84911d665cbc80146a1b362321a266c2c90ad6074cc5d42c983a600341ad82c92b9a30b4c5d985e8593573416442db813e197411584092fca0584428885510461f7497d84292f861a84ae342c9876608ac0e982c905b630f4564855518b2508cbf28c652ff2214216dc3b303a61cac2668aef0e221c4c2aa8b192846132c59291e703aa0eac4e390f50a360b6a317c1e51449133608a82b7076608ac0e9800d068a0574ccb880d0f7e062404f80128593074c1d9800518d22ca40508cf083a71cac006835b068a00143899701059218bc0e98d3518d2107c65b41d3801a0d6c38997010592074c653862f185a045439584cd02d2057c7d241d38766197431782c90cea1c4cb80872b001a0d143da8c5906ca0adc08a87112b9601044048d3110721fcc16e81d305c11ed6317800d068a132c0b0867d06ca502c3698dc68c5f0ecc16480052e020034594865d06b62b743898b1915921cac18d8365056e572c0208809164a0cac59384ef8b2e1c8ca2a42c9876600341ad8345000a0b243da84ef163e2b8c15b822b0fc113be006835b05921fac56d84cb076619743da8675326e5c041a287ff09de232c46488c726861f7443e92af0a8e18bc4078aa9008621e4232992715bd203e1d9872b001a0d6c3898759101e217c39185c728aa2b7c15a85990df6539418d836d09f20c02407d4c32df6177c4038ade89df522498084ee8fff19f456d865d0aca2b5c741848f254e102c8da8851087e21f44498f1b047a1aaa3f5c3b30f6a0d9447795ca8fc3058c24d47d980a2086403e47b5859200341ad8345158e153c55f42c986360b223afd00b02e242e2164c2c90e26003439584cd2e020ecc1ad80050ea2146c29a875f02d21ed461584cb10851ed60d6815d1f4a418c829803702220e040db80df01da417406382f320ee124c539475f98be30cc3a1d4d109cf215497d9208899b54a43f7875085c7357cccf42c9801a03e61a281150e8603e415b84e7076503e6006834506b61c4c00282e30e220ecc3958759195a0c6c9e294150ea254a46de8fe301f20ad416486fb1f9e11cc26640f99b7614d428d85df0cfa19744e589c909d2289465485ff0c1e217c03e8723018e402c97084e509fe232c46484931f1a21dc44e80f9026a4ff43da4743801a0d14342c1150bb706b4a68815f2fc62152273c22b09a706b40ae9647332d0ece1d9800d06b60d14a72851b09a6139c2a78a9889cf0ecc006835b29ca146c269834509ce65ac41a44e7876604543898005001a0d6ca72851b09a60adc388872b068a107c27186d1147e2e82269c7111522045426984e309962db2269c835259a53445b644cd8e56539418d84f90605107e15b84cb02c2520c42243b3801a0d6c5aa985b16b90e96c7e83a51119095e8b3983722dd0906392923084770eccc3c83b8838f1ca49e240a1822a006604f89ec801b) (ReplayFast.packedGroup 6 0x64c7c1494183263e2a49ec13d0262408a49dc13302823e2249cc3ef2cbd1eb63d6893c92473ef415589a6921f052c2a1490b89da28a247cc1552d6523d63ac855691df0f94b6548ed8c72192422748e381f65652470c8e1222a081c86b48e18412083486548c5a216080488c489d85aa0b648694889827e6782440c211303121ce15f8dc490db132c532486b8fe2060443548638e5e1452422d4cb329101561b594571442585c02a483d8bda603241dc17902f63a6a3f8c8811b611fae808904503263cda3f4c7e9033a06440cd8f288fd3372c0c7818d1e550bc627c82f08fc305cc0b88eb280331f8400c818d1e610a0614094668fc3413c00c8f4a8fa7082410690d0807f00fc3ded3b714d116fe2df8eec8e8718a4c33463187f21312317c0e71ac9137e204897e89a7280425b84b9114a29e4157838c884b14bc9a9441f8cb621f4411842532061a9a195c71129fd0c9e0a980ed12950c7e333949e863b03f4a8542e3809a38e20dfc1bf03ad0b6e09e814102863ea2165c6430c9a1202164c6490c821202136c0250179025e0488097051d00463e98817002107662da81d884cb568ca0941c782aa14f20ddc3ab0e4100660c78dcc802701dcb68400da4d65382002c4df0cfa06ec00980190e86001408a800d06b60d141328b6d1906027c0e387bd119254940c481911a19099600981bb09920064006835b14a6213c0e3c01309921d0c00281150e2220e419384e283775c0400980190e86001408a871109be00341ad867d0e4a09b4be98ca6802700643a18005022a004c006835b068a06ecb808c9d0bb6326a0ddc00d06b600640098b6b0e86001408a83451902027c0dd8c9a8083123493b40198e261d0c002831b00321cb40e3875080331d0c0028265022a0064389800d068a004c26f8743000a01049fc826519b208ac15b841f05b621cc38d872919be165c4c542658e2601049fc8743056e00143888013001a0d141328b7d1722132c20f97e50fd61c6ca0d42658e860adc00281150e220c6c00683450e26132439282c90e4219c419582cb173e165c43182650fe20b8a165c725056e18c443942c98e861c4400282b70e4a13242ca88630e261cb4422426db2a2531ca8e4041800a01043a1871329ca1cb40e3d529107501063a182b7000a0c6c009800d068a010419581c7045609b469185970e46262c68b426d838e08ac3a182b7000a0454006834509a5071e006804106360cac3a18013068a2e54391890304da2d22020c743000a004c00683450e260104396841f172101063a182b7000a045400683450e2618bc1158743056e001408a8013001a0d142698d20800b1d0c26f831b002600341ad8713000a071c16482cb152e2c3c32e872d06ca0102165c2c90e8600341ad80130636137c00281c7056e132418e872d05950c76392872132a2377c46442cb8e4a1324164800d06b6004c18d84df0e8600140e38711068a1c4c32e87e9120609b455a42c986360cac006835b0026137c3a18005038e0d141648b110e46240c1368aae85930c6c19587130e5a2214307831b0e261d44a0a8005002614f40a58743001a0d6c26f81c7056e1c441a2826d11ee0d7c36d41c78e222a4456c8add0992654446588c9268620e40e38adf0656217ca8e97d50596158c8ab40058e86137c009800d06b60d1400287130eb220f456c867d09920c7c42f859710da0ad4a72872d110a146c29b85df275e16a456b82c90c321f840f6836d06390b26009800d06b62b6439288f30e264fe456a831b2846183c2ba8b7315b64694164835f280521b639284c90e264fe456a8711113a213c96b8ada863f00341ad883d00262b6439284c90e264fe456a8a910e861c4426f831b0eb2166c394832b0ea2040418f8adf306616540ea81c707563f1486a95db10c920f638993f90e861c4418d8013056e20f454b8a9309921c944368a9f0e520cac9e287210bbe242a436c4c92faa213c96b8a98907b1c4c9fc84df002600341a2867d107a2bac5768725281520f6009831b09be1d0c3888713056e1974115883d1616132c20489df16221ca41958751278a219c587483d8e861c4415b84c9107a21b458e97d510125db2436c00d09be1c9433e8345281520f6006831b09be1d0c38887130cba1c94264867d068a1ca41958751278a1fa4304891116362dcc41e940290cf146c2ef8d8290830754c5994ce907b06d418d835f06c60e34154876c8fd30adc42047438fd2137c009800d06b61c4c33e8743107a219c9fc8c2716ae0904560483d989e4fe461c474389be004c006835b068a1d0c41e8ac48e87003426f867d06b60d143928743157e502c56347438e86261c61547438e4a19f43a1940b16b9219e006835b15922d7c1208c2c907b2d6c61482db18991fa6a72831b0e5a5054009856b0a7a055403b8005245209b4159838d06be052ca94851b09be1cd42b18a070fd244ec80590b922ae1254249820d006e4cc2136d4e506361cb4a0a80130a7a052c0aa8713110a0014b1080630eb20db450b838d05fa19c4a11826d03e609dc4a78554904f51fc9008d0c8fbf43b48a282d71fe5071e40385c70bbe071c42f47438cfa090226fc7df000a137c5b18acf0e86317a26fc7df0636004c0028713056e1c4441384df107a2e5c390872d0e4a132419588452f6e2eda41ec7df0456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40f40cf8f7e9aeb24f45b4c4ff1a3111ae2358b7085e30dd4002846b0e562da43a28e7f05e251bc4c24d739bda0c02633c96318ce0bf23d5c67d0f551e261ef8788932b04e44ca401982b60062232c65d08c935be0a399e6926f011449b43ad862e0eb21b7c36f25dd319e0498c66824b04c4092493b829a685a20ac13912750e8620a83a09adb1a04a4e4d5f8e5e5f12346c365287518d634686348f1303543c445e981b617a259ec70b1679177639785dc88d739f42358d3389fe46fa5a4cfcb048a3aba07ad155201241fc07a910088d734cc395853527a6357c237846b0a3213545a44d5f8a6a4f4c395880f1abe05a43a48d6586660e326afc80f02d2349419984f51a992d269398b489ab700141ae4d4db2e642d252fc2e514bd34ce2b291be9a4b34940b44643809601147b944878c861934243460f8e2a183c3a74d23a016348c8ab494392b2250a698c0e3338934963ad94cc95df5f2cac0863b15dd348e16b91029a4340f48c2819b20fd34668da957d22751046a1183fb082260ca68bc699313a5c8a681c3ed0bed169eae185a69a0346c478b84232335319e13f9252931f263c6334cf58f1a49f46184cf38c6e18fc1454cf196fe0a5c5f44a9d99e22a747da81751f3d2a76678817f153933c67f5909702e2419a677d07d200e05c485a4ceda8ca0d0a673d71d1439334ead886aa9967195c32e8720994f3c8474a81771e750cfea32833e96932d2485a4c9d992642e264cc0e3282d324e840818d207d321e85b8f1902e641fa633d65d19ed319620196150c292d6e5ad908e98b71b941814c59819e036c7ad4c5186ba0e3a4a2c9450e41293e52788ac9853034c06a91308baf175c84e4ba798522d323f0d3490fc22e9c7d24c4f8996371a626c18102fe3aca620c581097530fe1f483e3231530f609c813f1fc52abe83f900902ee3c624a7c94f1f362abc824494f929e2abc0b98ea8929f253c7d84a819a4a4272503ca81140d250e4a190ba98532e6c0be8b92983f40b40ca9124983b0a0ca0349cd856e52321eec001266627341ee8e5a980b123c24994b497ff05f477642c5858a00c25fbc013071d29d685b8f19236629d48044411889a19d4a11845108220ed25fac6a51f052fb60b8817f20d92ede207972292ab255489e4b698aae2dc25b0cb4d05462d840b88b6895032a047e882d31f7d2ed637086f70dea324a5d9cd8d1b812ec60bb81791dfd2ebe7d181831d8d2e9e0be8ec89483410481686a52071255688385c52259252e4aa894a931b263483f427984f24b7251fca41147e425a49ecb4d0546063449e89a90d4a41025cec17502e23fba5cbcb9720a640ac0cd90a4946f28dc85190290336414a5cdceed1e3a1a947884b97972e41d40ca901a972f0644a1a454380ce018c2a14b9397263f625cac4751e052e4e80686a520052e160c78f6a96e346cc89c86a5238127f67a289fd031e06347964b6f92b62dbc5b84b83b0d242da5c0c3ff09892dee002855c96e33cfc0c9901a96df063c0c68f3296d7038426c4985930a42da5b4cfd90d4a40324d4c9a920b926164c2907e931359446d7486ba162400c0b89076901f21ac407898926fd20ee41d90b696c30a8c5a6817120051826304807c96b73f640b8905c969b491c8474b49a0fa063481d4affa04a067c7a44a37946e41cc0c6903495df1134ac9840f07f627541cb847c80d318fc0344ae1ae96526255bc44d0052104ca3d4ab5851e269c0344a4194823bec0b99066948305d45204aaf82e205f475f4aab88e6510417f4a9d82f24132540ca0705b20b548614a7582fa122a539c3fb2e2929a603d8a6894df01d4038854094d301dc2a0486b901e405241dd38f1f3e05cc75647f190d61fc441d8eb71f1d29969b48d7533ea35bc0b88d72948306047614a3f9daa05ec8264a3ba04a427c0cd904c946f06440ca9018944b04fc92f4a1d944a28747da489b8e0a226cce14a25af7a06040bf8eac943b5ee476a498f8bda179467949598d3a28722d1c959131d122e34e85a30916123c5744a1dac86373a50bc1ad1299253e0bb8ed085830b044a74a0994fe1202503d0c522260b5c7e9470f8e1e1694c478864940337640c88daa93ef4fec20189f693ff00dc01d80351d4d263e4c78f85026a3ea24e5ca7f08f900e601b8039006a3a722f7c1951fe9179e2f785f30bce356a3f5c9cb0412084487f47e98fd61fa24fecf390326404a4fbc61d0c2a087cc1749ed81b20fb499949cd807603644e6495581ae25523f4cdcb0fd23cd40cf900e9297252c4aa49d1831a06548384959827225624a5c0db1295273eb898030939b0f9499947a9926e1ea4aad49cba1ae082c8a949c980a2085403e49bb9eb641740cc902c9357423c7ad8193205926a6847818d205902d605a8f6b214a064c81b413d827604f48a8499d81aa03247bc4939842224e24cac2db1b4d25364a68b2a931f04ec09c81312039139602684e48fd71fa43f58197032a3c9a4c5c98b236e0f8c8d1498b87da0f7c8d5497f92fe262c06a80cf1d15262e76880c91e8d25fe06880d901963a4a008c3e30021256e8298f4d033240aa4acc13f02663e1a4aad08b1e823d624a6c5e5311524f683b90b1031a40e2146c1391279025611a80950519252e0668f469293014c1f8807c928b17b42f08bb8824b03cc0924943a082) (ReplayFast.packedGroup 6 0x21623d0c2b728a9179e27f87c489c313846ad85350f42179c6ad47bb8cbe28b22f3c7450bcd1e8636193d30f75193632f87208bcf1cac3e284f92a55138602d851b09c2179c3268d5a8db3546c78c464da94e0d143848761117620e43268b2918d2045427184cb1a6919361a287bb034e19322f3c4e100b6001459f855d0a36254c63e44e180b60d1428d8d5b2a521e843dd81a70c9a2ca46348ba90e1647e408a88bb10721fcc27084e307461b64ccf81c90bce53ea3ddc31b27151e86002872b00b631f45df8b3f022a1e841ba837f290e36c43e28aab09fe2d247eb47af9fe606947fa47a1800a2cfc08a8d57035a3ed40d28fb68c9b21d495544d989b24dd22f3c6732395061615b81850f761f0491388c12851136645a922728fd11ae1b38be0872732b45f083670fed09ee34486690456572caaa92fb0d9e4efa12dcccb06c6308a105ce2f14cd016e02d825b2cc616642cd869d06fa0e04ce798230bce09ec000803b0b32166c34e84e91c3e392470798231cda082c09f83bf129a12441c989851d0909ee34e99cf07fe15140a5827284b709ec26c825b00b61a741c08373000a0d6c326969b2a521a643d0942308d6530c8df84ff02d21ebcbd4883b12b228da3d7c7590cea663c6c047a18d320014b4d87590ee21e8427d8b95176e15523d0c555081e09f460947498e923f8a13dc56504f51e5632b889084f746fc26c80052d361a7402d864d0eb21dc413d93a504f9140e0268b6a87970f2c01844d980b60dcc1c084d90aba42dc8c2850309fe065481e45038aba46fa26cc05b09b20e0412d87950aae42dc73f95a115de140cac9844d09fe0fec4ea903d0f16063483f479580b60dcc1c085570ecb3dfc85b81972309193618980130a89136602d84d92f520e0412d855d2a5229d226cc25b09b219341fd95591b41193602d825b09b24bf4aac8557156d18ee9198b828b7f06448c345038c8a18dc2ab845089b309ec27f805b06e60e0405a443d8aae611a1e1c659252a1d9213dc05b06e60e044d2426f84de09ec32942b98e26151212dc25b05720bc61ad816885730ae402d869d06e60e042ab91bf1b4e02d215cc05b02960ffc077854502962724027850306e60df426c82998dca0bfa12dc25b00b60dcc1c0869d193a369c3f4425b9a661a7402d83ff239a0dcc1c09585081e10f42ab8759000a1514009814b04fa1fa202dc05b05321a7412d99d107fe0bc415c85990b36167c00281dd1d12676c4a242a394622eca12dc69d05e2016cba586e10c72166c1518c64814b444412d825f1ead016e052805b02aa0f0cb9a44719fee3c1c0bb907485df16fc7ec42998aae0bc2143c2870532066c0ce8f3285333cfc0cf901a850f3dac81b819920e90a0631d864d089d016e02d80a5078636ea0e9c3cf03a5016e052805b07865cd40a5847080b70bc42aa80a508060bc41e196610d3a1e84bef85b10f2a5cd40ab838d00ee18740a5969b0836016c5b78433193a0a6492a82ef0502030c1438ae08f431e5405283c32e6a1a740a597df2d360bc42aa8673089e119c5b74795814a0f0cb9a869d080601dc30e97df2d360bc4ce38b81256619cc21c85570ede5e2a3a4c17d1de9168e5ff8fd889eb087ca20448782c61fb200cc01911a511c6ad08b6e88cf103c9d242ef85de4aca22dc163189d0f0e17882a3800a155a02dc5a311b642c48478fbb212a3b64829902b1326083402387a511de1ebc854806f00b50a666fb818d1ba9029617882990d3a0ffc052969b0a8a052c0ab99c72d8e0a8c1e1946f01690f0e34e829907fe0bc405296c72d36671c2a2815702960a8c26284392986155c9fd869d1286256c50b8daa85470ffc2628471087a155c3ac8a4f07190a6e0bb82a28533346417884fd09ea0294b4d9a1b1aea155c3b78d24814b14d41e193d305e22dec5b483c3014a36c45cd40a587861d243ca82f108ce02946c689ba814b30a41e187490f2a262ca948b93148204c40238467083600dc2748487102a46dc8d5845b014a1e6414c829b0f42613240acc2905e254a45c98131006e1a9410791a32aee1e94b608d8d05451e5639585190dc60dfc3a7474989f63462243cbf51ef1119e29a99e68787119c27f83c321710e4e025879700ba205440e839287871a741788c9308ce140427f872b07862e0425d80e3090e297c9e2855c87871a7429982f119260ae4233850109fe54a4274841b087246a43a491c3227630fc10780d7009627fc3ca8797102e20548cf8393872655ec1e1474989f204e461e8dbf0e9255a2649cb6908cf324c39582f10d3a37042aa8d8d12de29dc21e8d3108e202442338933066e146437197c89b83324c1788d8d1a31324e34e8c93169a256e64e8da712b5324e17885330d3a35d4649818d03263cfc69880e31b4e11c426289d11bde10f45274c938d3a406c0c78c931b4e3cca6c6c72b09ea155c3898d2485e339f4178498589f6398a178c2f11b1a261420196c49b775cd40ab946f071926168df8d8d05e25cd40ab838d28de13fc4c24db181ca686a6d7d233308d36ae8208f830332420a6d3c46f1a6136365b882f107fe15140aa8157071a052c34e99c728de3274237880e9b07040ca854d8188221132235d4b30c2a086495942f185e213e42358745000a581c1ae42f185e211ac3a5838d0a6a06dc06f8d7fa30a)) (q (ReplayFast.packedGroup 6 0x2de4577498b88aa2ad244ed091027604fc7d947e787ca0fb48cb43ef87ce0fbc8c844178b36105a304c5350a6601f2303c6070c110b4e44e8fc305a63f720e0c7e70382262a6efc21f03ad2e766ef8b9c9d47012c0228f5c824f047c08e9529024d14ae1f5852a9a63039c6984e9f82ee3faa74ed06d17623fc20f2d44f03c93a6e5c8809f19b13a660bb907a9d2b145c8d74e93903e28ca748d30318fd3a3e43d898295df0d445774e8da8da2322745d117219a0b5c7eb4a7594ea0d5c1a88bc2986f093c61e439996f20e6461b4b7986a60d241ab8b789cf7592c5574e6f95060e1a2d3c6570b4d39ae69f922d19d539a638e98729ccf02b4057972f2f5261ec014802700ea01cc361868f2f46186a50ed63714391a1e2cb86873249398643e84649cbb15042c849cb849a272a687c8071a1d396e114840b1cb61b4436a91d1319d396e205927b30ba214436792629cb336d4035436f8e620dba228c4b10cde114272bcc4b06a62e3a492c35906ae2d72364c409124a0d343644e55b08e573c6434e53a54e214c466962c9bcf1c5c91e94491bcd38e638e87368d931b2471c4e47a13a3bfc0b9906c9c873c648bb818320110e661a4834d16cd08ee1cc823a9c831bfc39d4e3d8e3a1c946514dff8c2e37fca7b4e398daa1b3c36b99150a99388e15b87112a81385e70b962c898701f454184c291370adc44d4447852a111a70bc8c725b65422705c35706a230aa700c6ed0ea109a630582691b821d526ffc1212a5937de46488c7297a515210bc217060d1ca62f6880688c31ca434b865b08c105ae15b816a9be31a4c15596a6886f1324ab844358e166212074c0af015203a421b84350cde37be047844a930b26143604ddf9bbe05d40bc8fb89bbf3e8c0bf9050973b41ac5ce909a9bb70bac1444db39b66382a6eccde11bfd2f267f8909d02e241b2437cbc90e411ed60a896648ebf21bc3da8ecd02e23a92267c75f210112ae25584ce987b30f48bb44ab89563b5c0bf8eae8c8b01143d4463d8c7a191435d4dbba0ca3f940bb8ef69a9f3bbc7ed817720bd2536595894d1a9d34c6224998e85372e4c14d8b9a93a334c44e890a08103020412e8dba9bab0204d164dcf882a0a347d94dcd806e51f44af4dcb8406083488348ed80020e8c4764dc58a4a5f9a6e0c21d03ad36fe28e852519c5250e4a18f6720620664837494392863cec0cd8f2e9b6336c46d5819b1e6136ee10695e68b7f16fc85c4db1833a36aa698c9d11a6136ae7b49071033240ca6d3c60133d9003e23e800f08fd316e3968c5b0ea136861fe87d89b1b034c0668e909b0324cc01496d2984344747b1825d22192eb65d6819118412eb683881971e7927465d689d09aeb0aacb8d49d193a2405a365c0ef0d721b2a6a6d0531e9a06748524bad832206348194affa30e065481f494192823c8a1aacbad15fe0d520c9cf692066064c8504d3586ca50aa1c2c7010bda19f49338c8911960c2443e95c507092d7e002842e95ff2eb41ab835916bd236e46d8aff307932ee3aa87510e2a575a636c5df0e790d56564835515352eb65d68b2d06a631b23e2c72d0f8930b66168cbb06aa4cda616cc6d185a0d3c5af4cbb975a0d1c65d4d3387720edc03d967a81d303a4b9794652ae534c6827819b204d3496aaf8cf899270d8c9a04c6995ee2b0464f8af098cb2b9c56983471549313e8bb8c3fa16e060478c485b8e12216a61ed0b702fe4022609d8e515c52ffe36e96ee97eb63945ba835318652e5632c865d15492e06a458b7b959e2cfc1a58ae2912701d4c8f408783f20bf2042c087010a224a49cc14312712dae1b391f70be12da61b298bc90b71c74292885a8c9b199c3264b4986320c5c03e4aef86b22d52570c34f06aa2afa423c6ff108d1cf638e928d0e792ade380873c94eb2af4c668be494c319f44864a5f8a4a37c2527cff5228e0b5c8774a3b92a62b8a51bcf4b033e409a518c63d0c8a1b024ffd0711fea05dc78245e78d22128c2f3936c93ab402c78d817d21710a0614084552f91273e8408f1b02ee402a4c9c9931f6e3b5c0bb904e88d70d9423549c58d2200f24c9c9931f4205cc757499382fa05c476249858d1e26124c5c673224d2616270995492b7190431c99f10d75254e1b295cb240253e24a2c4cb0e8512f607184bc928706740cf901482df56440b78103139d1afe20183ff0d7d1ebe3d78a3a91b7236c0ca81931ecd236e81881971e5d1ebe3d78195031a41ba3d7d015032240c22f7c5ef1f15138620183ff0d850d861b089c4855b07b417e40e1800a03840b6c5571cf9038600285330a6a138415687af01c2016c6348a6109c214d429983731aa654a45948c11022a05b23d7c0e100b6355c27085350a6632dc5308d5318222ea41b392231651179eb8384808a074becb7b40e1800a03821c9d71b134905b61b387ae81c313840b685350e5614cc1c083730726179c0708503282e02f437282390685179e0b6872b0bce13841c083730aae3532243c04f009a02d20b6c16d09c214d429982ad86fa0dcc0978a82854f0a9c156807c82db00140b64393854a354c272804f016905b61a2805b0a6614d4270838106e60e4c15482a51aa605b4272804f0fd10e4e24392ab116a4724cb58392890f332c6a4825b090d234e32f82ba91830adc22d48758d061c8ca014815a89e) (q (ReplayFast.packedGroup 6 0x1b846e787910d3218ba046c1691d7902260468089038203acd0d8a1507024b24a43809b01d205a42b285631d4a48f476d861f2e1e3b54752923d1d3a5b5c5fa8baf131e12444a6408d811207040758a150702521c07481690aca02a4a3280af0566023c34c894b0eb24f6433a86e10ca5022604d81690fc2074c1c4809b01d207040b485650ac62e0cbd4835d0eb219d49de808d24a2115c01397330836022400e80e70ede6834222818b224e185413784ff0a122edc2db82b303fa18541f482db10d664c406c86f12f3909be39982fd04e60c04160821504ee07ea04dc5630aca074c6bc816904de026c919811d2f2e00b46b9426f8ac648cc0e981c101d2004c08d802d003e3b32118cf1d217605cc84141d381d207040b4837b06e608c42388a9d01ce02a405795a1341a023c222844902d215942b181d31d7a1d6491e93d90c2a1b845e48b9d04de2fd41898013142e0ae4c98423183820dcc1bd823081d3070415882c901d215641c08a15343613142b298430ac63b6c2ab455982d20b2407487e088e30dec1b987f081d30b241e581c1056205a405480af0cde03a423883810ab21d6449d92f28ab30e041cc8e5107020ac405480af0cde393cb4a4471856202bc33780a907960e241ae875914325a52074c2b128ca0f2c1bd8373153a11c447a80e888e31b849798db28593070415582af24660b241b985630aca1bac4ca952910c50e86c1d840f240a179a164c1c1056262fc118cd7908e107060b481c10742170475f85590b820e840e081690fe2511c1bc856300c205a43f880df01da1594164923d11260a6c1188dba8ab317041d081c102d21f842ac94468b831fbc1d0447182d205d60ba8e4687971a442b243a183820e8449385c113ba0d7455a80ed01be0dd42b1856500c205a42388231122a224c0e998ba84630a6c637846b01360a3c68b823105860f2a55ac1c1124e3ab24eec169071e03b44ee8893247a3a924eec29b17ea3a722e0c3a10b820d7433693630ac9249e5b083a08b830e841c7855981da1b0c51880df00e601d42b2856326c664043358dea898b27740b4855888d30d4c1a48b7687432ad40e085650ac63ad4a4392c9142a686c0db80631db20e84262846906ea15942b18aef1db911a676781691daa187414d833117ea61f21d0c1c10aca3b3c3ac92c9290e158c0b48675081e3b6c1ba8c6708da11a44938ddd12ee1dcc33a876f08720e842e0861f1da5319e76786750eb223b42b28c671dbb05a41434edb8cea1dd491e86dd0dc61454234850d30713b660e08ab50aca3ad4d0d8ecf142a158c33689c526da11a4b7986e327c93b462aa87789d9f05a41ae8ea49d6b2ad40e08eac956b62fc0e08169190e0704c5f838f1d6a15542b192330dd615941ae952910c61d6433a840f023a047cbcb802d0056009403c80770c3a075c93f83b508a6113c3b78ab49d6b158c91986eb0aca62fc1c7835d2a523b444e24ead82d21f82637c69908da0a6c2354b6180e2047a49dc6e12d2911de0729446838305a42b285630382521c49d80e5288e686c50a951b2d6e51949b6840f004e075c4a587590cea494423b837518de194c34c899488ef19d43ac840f27b21b8437184770ca5252ead0835d07323d948368199205d0b260b48eac83833b640e083710ac615940b4835d0eb235e4ad08b830ede683476787e88383159476c835d1db635e40b481c10aaa2e0a0e0cd790ac615940b48b8306ba35e4ad0876f341a11141ae81c109fe2dba0e0cb5b1d6a083443582f303a6252c33a841b0eb2115c16d81c10316612430a8b60838307045b785050a16142416486fa9db727149b6972e96c32d841f493129db3158c2b28169071e0e2c76c923d1af22a74d0689c51db60b9c9594edb8c2a2d845fa8bc89db30e3c0b483990fde2f226eec1bf2512077a6d2cda51bfa05c46ee4db38aae36ca76bc12d00560414afa4d4fad36686a0bdc17b1a9d2bbe23c8aee9dab530cc38861e9da7530c3998ed311ed2bbe3998aef060136ee5fa8dba8ab315641cc828c90c70f3c4314ed3813635ca768c4692de53b3e28482c912ad11de23b96f29d9b00946b94ec78e3a577439f4ec59fea05f4850452b87d64c542954ebf86fe1f8275ec399179139ae1a994fc890b31847358ba2854f1a4c15384849d7758dc626417582ea6324829417582ea06047644eb9a12a418c0b98ef49ae71ccc6b947499d6a5c743a44eb7ae9a390a3a4c74921293ad69c990949d675bf453e875498df608ccec8c6e97db2fb40bc9052989b175c6268ed903063eea758c1751f493ab62ab8eaba01241fc0bc91769ba304d470e489d913a3742754cba3052e3032378c56d315a41ea375c6e30de21bac37a81009d4f1cacb7f85148eaf14bc3ab4ea587323a72751c63f26a93a8634897250d813a7e83d81731e29373e0738dce82f73a7c0bd81831f253a7e75081791d712ebe5d7817902f63ac26e7cd312f6117562ea99ec9af3047c08e80712d852de680381831e2d2bbe37c8514956b249c71949958e6623da20ac75b308904de20a81368fcf097c15043ef8a22014c6bc428d9df63a7c8334137851a373c09b8f8487d31f9c1f791ad07d246322dbc04b008a3a8c7b88f511eda16dc7ba489d913a3aac0b98f9c913b05f40b88ec08fcf0fac3f342db932a0b6c44e43998732) (ReplayFast.packedGroup 6 0x18e42cf837725be026a151c0150c82166431c859b0d8218543d499d116f5002e00581e391da156a005c00b02ab1fbc9198273021b005432085990c72166c36086153449002e2c880150c82166431c859b0ab6002cb8e86c10c2a67440d281688017192c37b88c508361afc375856b002a00041d186410b3218e42cd86c10c2a6744198963b03c60434175800b02aa01245358e111c59055600a859b0b32190431c86c10c2a6744431800100760174419849d1cd9043637a86f7021a0a8a00ac155263a0554031801f002a16b41bf81e311d6046c3fd415582aa00542e08587343917060aa80150dd21b843a683270ea105562e080150dd21b8430486b50b8219242e9860902aa0052324c5c1002a1ba437086090c921ad64da874e8c93170400a85830c1205560aa86e90c8218e4370874f0d8267540db4609802a0e0c35a45d3802a15f473c43dd8002166456583ab1581005618d931d1cfa174c37486e106361d3c1118561339e18e42e085ad00020e8c324859b0b3a598c1ee9371089e005430499570de25c743d643dd90921b841ee86390eea1572424c5d30dd21b8418d874f0b82100cce785391505082e00083a30b32166cd00820a853b00042cc8e4f1d12362414e8e1e8ff7393c6de82d91c3d1ad62d6874b33de67440f1800107461664d008b308ba7677c1ee89a30b810f7673e85c101c21ba437083dd02a21fbc45585d281c314bc07045d38a7a100c3a743dd8b820f7400285810aad0f7618d86e90dc21d3c2e0831b0806235435a83dd00020e8c32486392e3a113c2e9800500020e8c32486392e3a3b2a2e9d9cf0b8216b400085990a72212454143dd8b8219042cc86390b361b04ce583dd01c21fea1eec5c10636190431c86c1339a218c46a85d307b9235632085990c72166cb31821f0d82672a35ac5ad0636170435a859b0b3a22ac07099570de21eb2462c35d06e60d0a3d6c0011c1e39b470f8dbd1bea392410487ad2d1122ae2e0886b8aea3a1235ac31b0b82100c32086390d82174c43196210d6a0c6cce685c107bb16b42cd859d0ad614bc2ba99571c4e000401d8e0d1c8a36dc09d83dc8de31bc49518e2690c70efc70380db1bf9212648883ab11f51f9e6fc81ff1bf51ea67258a231b51174e2e98e13040e3852378c04b008a3652375c00107ca0f9c73246bfacd23822357c0010746380a2d6c5ad0b821abc0aa93d30b821abc0aa85ad29be190431c86c10d5e17042d685990b361b84a4399cb11091ad6070853c8d5f1abc74285c10b5a18e435a80e111aa155c61e46b58b5a158a357d5290b8118be91999dc8c3f363c6c881711b15174e7098e308b5b16b474245c18dd21b8499245b79c5207fc70c45b19bb237846eb81791b4516b637486e11cfa15d4992455986b249d4a8142178c8218e410b44fd8c8218e427e86bc8aa7019c032993e8a47383c6de817102fa37d4b8e8d8889fb67cc36044c59e2a3a64802447b9e0e43cc122912488eb5af43028a7c889311d4348846f2e0e1b0221ed17d0ada46021f8c6af0d690b6e335866f0b5a588c36142c79d3e42ca10bc4ff042d05b66e588c4811345cc802817920f5000e044800302da0b1c0729465252d0b1e0018d79058e000cad0816d05b60f2e6a6819703223cfa19bcd79170505b600196eb01120da4001808b2b4202d40818166800705b437b80030112192c1a0834306ea362470781731be905b60b692330006022419b98bf01be0da4143433782da48cc00182c7172d05b6001808902da541a132c0eb056505b60018089066e0dd469b837f07020d6ca4392c902da1d6c97c9297066618fc32386510472366c50a81472cf22abc0d2829b1126187439882650b623b2a19bc0030fc105b6044800302da541a10bc6bf121d05b60018089058e05b4964948707020dfc69b92f9252e0ccc6cd8ea282db000c1648089058e000c69b838d055e0aac3f092330665026e10b8300811b02640b340038112000c37b864b058e0cec1ad816c80070224001808d01364b24a4382c7066e0f2c9f0861f0aca158ca6191f719f21ccc455955e8673395c1ab835916b10cde964878b066e1594c1d83390aad026e0448003011a026c1f891f70026046608c8c4c87e30b1c001838a8797155c04642c786d2022204dd75d0f164df43ad83cb066e19bcb898031058e026c19d8651071635d42b284a3307664042ab83f106734f841da409b8eb60ce404d433793c2154a199c2fd2c3607ea046c0031d6e2874001c08906b6155c21e838101120ccc04696f108f62ae419b828b08e6115c06f9a1b1ade2064b93837f22aa46ec3e98f19207a46cc8d380d50005023621e837f0702521c964974d01120ccc19a918522aa13148dd844902860bcc8048f1922723dfc8d98037133a083412f83eb0f361ea43f3884908ae123c04699d6898b4b24b49957f09fa0c02224cd9b1afd10f6044963706b610f21f4cbc917da3ac47dd42dba14a3fdc0b8907483a7074c53a42c98fde1f82160c43f0975031606291e9018509be36195890d8109960a395a304ca58742ee41d386c666241ab8a4683831b04361868f0c35062e2e9861481d3148c9e4408d89d2159a044c169038202241c1837d011a05d204dd70d0ac902360e080e701120df41c181690aca02a4a3280af004e0074012940f153a1124046875927b2)))) (q (q (ReplayFast.packedGroup 6 0x32fa3d6c5910636220c1b4875507120e34bc385df068a0a541e181a53196369a1e1c67d07851ea633796108e1b0da42cc8fbb1fee06440ca81971f4a3e34ba48f248def57e4347871910e6194a1acc08d2a16113a022c55b008a0d62378c8a71305188630f86f506610d662c883590c42347c6a587250de23524c658c0f1ac2232441c85f918c51bc628f87250992499c4648e7328da318a310c59106b215a4310815f0de234bc69692cb0e3a632c42998a718051bc60af84570e4a42f44278853107223346b0859d319623642fc8bd08b3b215497d81a50b3a332a310c67d02be298469784498e3a5f4a1acc5690c421c2437784491a3a346cc658b9117fa0d64c4c444980021c2439286f10cde4d3cc6585df0dee147c62a8e772166550c22481971ef51bde5d18c0d17be5412378c331034a05a4656851f32251bbe94288b52392499cca88d1c8c431bd40af861f0662632cc438b9916a2116e1b38a70808b00042ad85910ad2011433786e726da1a44b088d31074101162ad86210dde116c68f8d4918c632c433e804488b71cb418d87510de2116c345867d0d06308c9c28d6688b7057c51e8ca518ae0adc1a4845a8de30d7c1ae92068d5319f43418d668c431bc437b86a918be346c656804506ca18b431087668d53382c32c872d06361d543a885df0dfa1d8445e887d0cfa1eac2e986a88def1bd4a45872d06361d4437e87150dee3284629836511811bde0af93f1248652aa37ac15f1b391bc62ad86ef8b2215a41ebc3d70e2a0c6c44183690eaa0e342f597870dbe4964a6c43d7add20f5a375c77d26021c9458846e9a5f217c2370c0010d2218fc32886e08d9305843644059813e01621d8c11d023e00b41d846e18892120235fcba318c230345ef91f88d7b0d5c74843b180f20ec235ac15f2f9e32c2357c68906ce396a325c35d07151926ca386c28c832b84548834b151d18e656c834b158918be9ed94268c3f1c7437f91dd2ed1182645e88b524c647243678d608bdf48cc3f7811d0fd20e3401292fc8ba70a5474345c186da37fa2dbd34310ee20ac63c8d5d100e2eea2d8d5e9100d16b61b5838a8b3f220c18d836925f21d5469b8da68b3b48245df459b852635122ccd2330b31031691980c516dd166605a8b970ac303f4939455386ca28f22a2c9411f6d150e33d8c848a47165c2f2889a84f32dbc13c8b9689fb2b941b18aba89a7325c2468c8c893b1c74cb444238bde3eda1fbc3f7175a413c0ce8f4a87ef2eb485043dd80025a8a1ebc0012c0d0f2e7628f04877f19f43448b0486c30d8456743418dca3802188c0012f8d002e1f2800a85c70d7c1e542a3825e35ca14ec15b1b610a4650284d284e704d4188424f821e1fc210bc4951809082e1ef892c839b00dc47741718cfa25720aacce71539043638b89f6816f19841eb404586ca209a00ac70d138d002e21180d52d6220b424e40019cfa0004031800b00c205542c181b6801700040318067002a01142a28001008a043400580b682ab0004d0a80150aa6014c028804f0b3639d46e98e2f1216398a086c0150aa6014c02786e90dea16642cd915b0a86073451a8a271452178c740400b808a002a05bda15002a154c029804f0b32166c47f8929122224642f18c74808b0054000855300a6014402786e90dea166c022915b016e16040e69a2a816f000402286f50dd2456c0318067002a3972022c577002a00042a9857500ce256c02299d100a60144b31820a808b685400a855300a6013c2cc859b145e29b453d8dc318e9000674280b700020554d06810d2cc60a72005c0150005000605b8381016e002c00a8003021a01141be81553422598c00a800107461664b1d9a01166501160b882f1021a055414880b7341a002c00a80030dd21bbc022837d055e0aacad482170932052cb958bb4842f0054000859b2c762ce46de84dd1c55078e0ab82e282e3002c2ab41558016005400183bf021b02dc00a86e90dee16642cd8615021a0dec1c195a905fd043605b80150ac267dc0059627002a10ba05bc00b021a02dc00a859b0b32185427e862e816f02dc005810d802a000c00a86410c721af4b2740b7802a09cc201993f0432002c2cd85990c2a085cb4c95568017002c2bb8e84808b0054291964e801721ac00580450c721b841a08774808b055400586390dc21dd4022855105e218e4370877514ca0a8cb31837d06e60f7450086ae808b1544127977d2f520054057807300ea64fc43186bf2b421bac2b580010076166c2ce810d054667444c48da50c3e011405b82eb1c424cfc45c845707a638146d681711bc502de31c86e10eea02b405797a90dd2190437b859b0b3e0dc405b809a8017078c0059a0b04e50d061bf8381021909ce00083a32c65002e0f1800b2466002cac195a11765002e005856b04e666742d886bf0dd600542cc859f054655342d699f107ee1bc43d6801533e201e411182eb068116b600a83bf8c8218e4d17434181ce16642cf954d002a190431c859b0c2a29f434e86f12b4261ec20d8341077e381c0678d9086830d043f381b10f9e206c24e85b68683000401d805d266620cc24e8e068547005400086410b3218e42cd86c10c2a397c73884dd1b7109ce00582730c9633e40b442738016192c37b85b1068200543208639054609ccd1780150b36166430a86e90dee) (q (ReplayFast.packedGroup 6 0x231c8ff97d31906666c5bf442d97a627cc5f442418e3a0904345842d08d61dfc46392af25ae32b49188ba0885b499c46392af0f96499c46391ff119220e446587dd2686196c38197eb09a60574507842d1be641dc1a28bed2f9a63d2269cca9247a0d14c588b6c84831c74120846b30ea302a120d267118e4abc8ff87cb17b20d94a3f8bc6845f0014198822f17de323467587a310aa214c97d88cd32b6536a117c67d000a1f3c32d867d000a134c657815d045e090468e855f1a12123405984071bca4b92120c2411745134e32d840902be152c42988cd1ac21b3c91f8e3d0abe134c6558c968f9f2f8c60686c916a11f2e2048bce82330d6c2a894e706d24874bbe81188f47534467546b3b0ca2232356d41712dd000635686b30d7229dc3c58169105e000420a8cb889670ddc1be833a887f35941c7417382e601142bb856b0ab6106c25084b3087e42e48de8f1b028203440d887cb0f46028cb6d807f017e3e023ddd45315f51eb60b1908080030004ac643f180020fc21d0c00107411eae0009828882b000420a4791800234c2140c00105011d8e00098aa82df00040b7474980025a9202ac00100a9025600080948e1b00044d746fb8002255a37bc00112a11bbe00089628da7000451044bd800212f235fc0012ad11af600096e08d6b0004bcf4653800238ca310c0010f21040600081008c3f0004969460980025c4a2f8c0012e090a1600082848bcf0004b86427d800209f2085c0010215174e00095a28b6f0004b0e45b1800257fa2cec0012b4d166e00088ac8b33000492e45538002194a212c0010df50f5e32c98fc82e701142ad857702e50cb69198c9c82e710fc85c89d51e3605ccb1b908085bb0afc1b48b490e660e3417f830102522722022c55b008a0cb459182dd15b60d941eb8b21108e199c54c43d795b60d943848ac706960adc6aa87ab118e2c7c95b866f2c222c721d7c96d2b6d0b762c8870905ba2bf42b483af164258b446392db29722a621d7c75b0e562b1c15f831b15321d54b7f91f90bbe258445e904316350b762c8875b0e12157c16e8b1f07ae1bba16ec55f05b90cb6022855b065a0ebc573859b084a16445a0871d0b32632c55e88b10d8d109657384250aa62c5a2cdc68b0cfa2af4c658b3e884b132c2128ad316120adc95397cf06ca371c42a834525f648e46498abc8aa72b9cbe78552875f0cb402283af09965134c378ae4875f0cb4022855b0b22132c2cd866f075e632cb08859d0abe2da42d8985d0da61c8c566885f069637222d8cad7155a2c047128ac28b3b1b9c16e459b89960dbc2af859b15c62b3c5c0836502c627322cdc659256a61bc56b436f8996514cc378ad8865b1d6c022855b0b220cb41b78b410e3a1664c6585f109960d9c16e985d32ed16665a084cb167e499c46488c70d364abc95392cb1612157c58b851f13ce42ca1b7c4cb0b221d6c1b7866f3196584416e85f11676157c1b3872330ba2c221b7c72d06360f5c5698aa50eaa1d4458485df0e2a4a9c2d88b34865b156c02284cb0b221d6c196859905ba157c1b792a710a622fca268ad123f22a8a16ec0010cde15a416e840f2e1a1a449b685e72bf234c428680688b331c240d291f3250a231c45a92cd2596056c97c94890be10dbea268b06865b1eb42ad42dd800219bc2b483a10d2234c49b6404585ba0cb41b78d4b0e3a01149a98d0b0d1216646589231174916661b7832d0e1a0454631453f8e6646521b7c2dd065a01142ad836f0b22057c2af92cb10aa214c97d88cd0a7e632c2ce92671a4e333229fd8c733121dfc369871d199a536c612436f82be0b7419680450ab616442af92cb10a62334a44930106de499cb1681a531962fea1b7cc2506de35a216ec0450e561cd419684e90ad6109429f8a5714b6318c68581150e22166435a8cb106ca0d2415b947f2c9262d440481a903561b4441c87f30656138c16e999f041260422cccc63022a1d6c631831b0f8a220c1b482bf2dfe48cc239838d174a25846a081d51f4e3f0c0c881971f224fdc78f453f8b220114212872b065a156c0af92cb10a6349c46694890a7e2f941ae92388a7f00040af92cb10a62334a4488510eb614fc960835f0b325e1c18d8883057e1c343aa96ff071a078423985df12c249643a48d310b6e66b41b782d717a114fe3ad8c4b25960c6c15f88510eaa5bfc5c793430bbe2584687434182560fba196c32d008a156c1a085908787078439993448683157c1e187090a7e632c1a0859b116a4724a448c0d2c5a2fca2cdcd2b0ec60d445b64341b19619bc2af83c306821c3449281151c2e311a29fc7090a7e166c32c867d2b6e1a3445a8d71195d166e1988d07195a0d4470b453f834a4a1445a91c924ce5224980859b18190f0e0af862109b2187c29f866f319652245f1834180021d6c1a08d09181a2e8c35f95050cce182447484050ded0d060af92cb10a6233445f87090d7a34ac9ba8b510e420d9cafc92b717710cb6022855b0e5610943d6831b0eaa0d043a885df0dfa1c541e1866f319658442e98e0b0f9e0d940ae832d118e4adc60487bb1a751f3e6548bd910be4dd41b392b88ba7057c26c885f259621444298877119a20ac95b81e1263d13660af94b087871f3c70583c318be32b469e836509b10f0e3d585d307851f3e0af8d9d1702490c4268c9511a6) (ReplayFast.packedGroup 6 0xda416e9787252e026c3c594070206029c01844cf8eba05a43258c9d05d23142233c75d0ab511269b6855a863367941558317063236d496f83a70d86562c020442d82960e7c2a09985080618f2215c575008110a62df9080874f0aac96f836d03f233ca136c169099d003e020827b14de16042ba875d0ab609b41d3968f0f1625bc233941727ea0a4c00743a786d24a5c97c83f7047202f2136c75d0ab629bc2c0857502d232740a5839f2d4204b42a0826d3212133cc6e87bb15f909b6012846704da02fc34c95bc86df5ae421f43518d5a327213dc0410a6e14e429785810eba09ec18d872d0eb60da43e28883071a1d24a7a812d13921c5494b802d01ce5904034855a84f709ec02085370a720c6c1d3852f0e124a1445a91c932a20d441b78b0a86a31c2494288b52392654433e865906a21bd464d43518e1233143468bd684f709ec02085370a720c6c396852f0b021d741a8855b08521d6c1b487c511060e343a494f5025a272438a9297005a039cb2080688853514c1d8cb1309b232821a8c31b04f6010429c852f0aea0d441b487c511060e34a7a86df07ed0d4613d80410a6e14e418d83a70a5e32b468d8b1f18160d443928991240235821d3cd5333910b26ad09278801f655c00742c7899216a213dc0410b0214dc29c8a830d8a1d2c1c6838f06d21d741ae42538cd65a2c2fe930b0c1a3662127cbe9180e2d2c51c8bc6845f1c74be841ab96fa47e461c41a98d2a517cb0483cf2f0a135453f406d82c61c2415b834b0ec201b445a863329a9062633e9942830355d458e417583aa0052050c65b0cd22a8202cc10f0fc101060b9804102ea01640508adb06ca1544576866d000a2b1c5908a99068e09ec38e8afd120612a4c7140a182e601040ba80590aa2616c002866d15aa2b9438e98a50eda4b7ccf284b9096e2d2202cc05902d219b42a88005014206045bf8c3b19d60d3415b871d316a240c66898e117d106061b2815d030204541a482b728fe202440688390f7e062404e809f17461c742fc87e1316a3a6c5c587330abe049a0c0c36502ba1a744cd8b5d132e3184904809f0cd20d341158bbd0e3a202c0d581a92462208c3ee862b0d1610ac12991fb074e50ca050c0050cda15446418b6d185632bc04f866906a60454916871d19521c5c73380a10aee4b7cafc8bd910be35841148597119663ec3ee82c7191d01660af92cb10a6233442a92fb02d219b42a8800500b2060438e8d61045e534c5e992df06da12a4b9785ef0fc108be61382c916ad01660af92cb10aa4bec42787f31072132c02c81150656534c50583a3045e1c440028b770e421c746f398a5061267945a2405990a2208c0af842d081200145aa809f146601641278c2e85930d948fe417582e601042a8817505922bb454c800516421c7456393e106b62c6c9798d7b0dca2194a2b91c91ac21db2164c2c91526001457b871d15824f841ad8af125e6198c37294570eda358435788cb15d24d0c25499470ff10b2696b885110a64d0c466800527c20d6c97986e528ae1db46b0871d15a22a8c6bd8b3282eb05cc0ba8040858f094c14a98da82eb15441ad92f30dca64a475d81748003132c0af949710a623341638005000204549f0835b25e65d9c37281dd28ae0b2467b94b717d50b261a981d5314658dc82a40018cda311438e8d61178a0d6c96f92d51f7a015400042c7800a0d6c5c392f30e3a1b946b09457168d093e336923d0e2e08c41a28e671d821374a7e42318f165d74bd1422f813e39aa08ec2b7022a5922050c0a10056047475740a1a24e0ec4757404182e615440208577045e05a4050844915aa1eb457640a182d2001405082310303139c64640a18302093c6568c5f01422e82127c48902be093c1a284cb2f6a215497d884d24ee2dd2127c169049d06060b480050cb608c40c08caf18c202845d14231800a093c3b8876f341a1f8416382c9023e047475c802d00561ce4bd197e10461093eb97817483031024244800502be5cbc0c083452f6a214442a882325f610a404f884d16ed060691e815f02d2093c20497b510a2213c42a882310724bec2148a0b198221340c0904e845f01042bb855127c260dc117942c89a731a457a422f86b658dc3f7811f25aa2fda020c5510b220104117844915aa616c5764449800a11245908b1f15b6499c1b288c723fe2b1cae58a988893112496b939d15c5112633e8e690cfa10240028ae506ca60d4a0188510d9e0906c798aa2845f00142a893e1034a31a41178b21158e327c58d422f881208bc4e1854a845f00144288853119a499c59997f90233089cb0140418aa204640b4822f008209042698c8284830014120833119161c7439b8c428483001433e82410892139e3d184e7170d090633e8449191901061178591008209042698cac84830904269c36502ba0db483a4241800a32bc93388cb11924d0c411883910f65fac65486710e2e480c5b68c9b0fc6157c647404180824b5c42788530d362334120842d82c2349a120c00506621c7438184cb04821a243418629192a217c15a855f0b823282120c00532920cc2020c409000a19f4120804102c21b242a5885506ca4bec6b58b648483499c95487ca808300142658b770082325c2af8987194508be2c8822f0e3a0904216868b09a611ac67498570efd134e345871d24ce))) (q (ReplayFast.packedGroup 6 0x3ec0168e3b0ba610bcc9987152d7e1d52083c10320ba063c7ad81a701f6041c0828025005a04e489a804f1c7602fc03a80e3226215b429b850b227264cc02083b512c210ba29bc04f0c82159a09cc133034e052c09c85372276449488c96932d0613fcb3c905d0056041407d82f905ea063c7ec8b5b02da3d6c2d585670aea44e22d5c0371c7611bc23c9131225a079c3d8968921a2075c0ee896114d1164606380d9017e11bc898453782720ba4892413983224174b49913a826704fc0998139223240b47ec80fb281d14ae29595a11eb514ae0d380b1031e26ac6c1905c88ab44ec2bc913888a30b5c41b443784520a5c6b643a1800646e2190c1b5036601f2153c52f0e560a9c7e386e334261d541d084370a5e0a9c3aa82210e563f1c3719a13064201046da876c886f14bc1538755070614bc15387550d8612dc25c857f0d1a29e21d0c6c3096e12e453c42c799fa335c5f8872303450a9e00281010ab614bc1ac82a70c22184c3008a05008a12e46da8a7902520b1a1acc4a931cd0b1e75381592f420f4a153c1010a5e1a34027872b00a6145437c84c70abe180415389e513f227bc391932b30b90a9e29785ab0bbe013c39580530a2a131c30082a706be0b1c9e6885110a64d0c46692b72696299a163ca451186292a153c4870a5e1a3402780531d4e15e4026804f06f24df44a142818cde1a4435a936c84d3013c5b74101820214dc39682690c22184c30585df09621ea433797010dce115435d804500e2146c29787450e9654a41d089f10e9209ec2ba82a711ee04dc58b8b09058e2cea09bc99328de12aa080c31b020214dc134860b08a2160c4f8410180c60144011804f0a6e1cb4134860b096219bc0808451060627c4b5f852f0e8a0afc08f85750502264c21b4101809a14dc258897f25da014c00f8023009e1cb4134860b0cde5c0420d86e70d3a15ac39a874b0e8e164408096bf06b204dc2278569080a13a428a88f106be1dbc44e852b129d1dbe498995f120d10de9768051009e1cb4134860b0bbe12c43d4970106060ad421b45378ede14dc3b78051003e008c026804f08aa1cb4134860b0dce14bcb5c964106060afcbf487910aea00623c8c4b10cde5e9c35a9916886f24c447f8919122223f438384368edf09a4b8084b108aa184c35d80450a5e5ae403886e70e5a1d1407387490f8a3142022c0450b251aeeb808c7716e6011222aca0508aa645c134860b0962008c29b85832d7e5e9a29bc31b08a1115639682690c22184c22a8a8d0a6e14bcb5c837b025d14de39695e308ab09a43a28747140a1146027805118b509a625898c50c7a09a42288537140a115229cc0292d6d14de031806500ce67ea22ad8c5096218f413484510b2614e429b845500ca67ea22ad8c5096209a42c985370c7a1144337844b01ce2dcc10d8813076a00a49de426988aa1d54258832104d11156258866f0d76631429c85370d8a0abc01199fb08aa5cdc1da4269b18a19bc35d876f2e021d54022822100ce008c01099fb08aa09a41da476f87064fca3b6c7550706164a3b0c6990d2e496a16ec39905b91c9e020858c8d5f1e44bd446ada71a1d220b9c5790aea05ca128c66727fe5d5c128468d809e4e6a325c35b3135118e2318829329d18ae1a389028357207c521414d89a21d0a000cc39000218ac6714001800205346404001835633943158ce3000247ac5f340018e3a00046678cd909960d9cc2e40018002192c11981ab2c063392325caeb1902192c42a92fb24122df2325d4d119b118ae0d5800519c900065f3800119c230e40d58ce5000a338c38e862b19024f8466e980b1ac118ae38e8a2b15d500065f38c390c5606ac672800119022df41b1866d269a177cc068cdd05be338c0a6caeb1c723362000cb7d0356339461c862b31b627a40ba835b27c2045466e93c73146336408f814d000119060208592835706ac57546338dfe1c74c30461fb37e4b7c9d3861e8b1701042c5462b95d618ac67281ab98720d5c5be81ab116a47249138633190252249808be70526337a319c2b70456665a315c00519b62bac00181ad2172251c6df91bc83cb132c0f24629a7f2154425899170e2e27c4bd386c30d1e5afc1fe80290c3601cc054460daa624ec22f7c2ab25be0db430b959d03f208d449982888b830d1cc5745bf8cda1d649fc8551322e1c5c35a89f088b736d454186c0845f00142df822f0d1e116c398980688b719b422d422f95e6217c5668b39306a132c1b281630e0a0adc11745bf8b7e19b4002826b15ca2b54b26871f25be62942a545bf800a165c26585a915ee2b0434187230e0650722d4c36510e9116e0da81b30d1e1e1c72c84c282eb539c1ad91f727c2056c2a5868b02ea2c3c4868b1a82eb20fca73815b2c06089c1ad91f70a961a2c2ca817515d62a5cb298b0a82eb0d6cb0191f70a961a2c11394e702b620fc002817508b62bb20bac4c90b2a1984bdf8b21158e2a6428f8174886f165c3938437113d148e38f85228a972aa426c8ab31562058c5b487ec8a832aa45098ab089cf14cc07085351cdd13665548ab10a9e2aa4af7834b154d133e052912488cf0e0c05a4449963e153c57143198cfa37a216ec64118c9026e007809b0082029e29685311505026e020875d001e0c6422485811d4614b42ba873308ce645c34784cf057e) (q (ReplayFast.packedGroup 6 0x31840b48b2b0006176ca688111035a215482787c107020dfc6a7818720b6418483c80d301d108765b281c5186a2b440ae81ff18fe1304630809f08361d6436481690cf20c4476441ff838a30d4a388ad083eb15e421541eb9016232c98341e7827e035c4fd41c781be03ac256869100e601d413783cf05a106e634c93a2836341c41ba904e8337153c58d417d963e2b8c26f8af482db10f48524149a14a2e1483a4135a566530c44987d8826710543b141258eb219b431040a5a586105a01dc73325fe07e430b869703ea08d41e685dd1bda04aca7b402180c6019c032806133f202947a68e9700c6007c010806502363c940be88eb00763d9416c8132807700ec7b0804f1e660dc40ca8f6a814b3a5c01d8f61003e0294a078f24814b00ec7b0805106fe0e0c1bc8f6500120a240c180a511c900ee0288f57009e3ccc09a820300760524bcb8f250f7204920a4c02100ca0524099c1d71ea900ee0278f3300a63ddc2768f7b09d242b4099816d009e0c2402880230e6a1cb418197970dca3c943a782d700763d54ab28f6e82db04cc0278f3300a63ddc2768f7b09d23de485680531eee0f7c027805106120bf47998f57040604d4179873504e62004468819b0f3500ee7bc804f00a20c2417e8f3300a63ddc7ab8203026a0bcc01d816d04e62004b6c819b83ce31641bd8f4c82db013c18480510606052427a8f548293018c00f85068267014c7bb804f1e6613b47bd806700c613a47c0857b0a790216576816315a90126b4d80e1245100260a48049211e00248168085026626ec82e819b224a0de488c81352276037c0238e3b25920dd4c5f9a1b2b42045c8908fd9226a3bb48988c2905aa267c01b893901060fac3d8913d1b9a1e9c3e996b1084e44a20a4c049211e002409989bb01be0214c5f95a105dd04ce89d9139026601248478009010a05a42ab855506b600149ec85631a9e25da099c049211e002481688191eb6067c09991248273351c2ec411788de12f2004c085028e00249e99130821703840e34009828e02140db810b06ea4494004905d01be06747ad410b801241744718fd9034e448408b88712232257c3d988030215045e004905d22424494192838711c63f640bc950705ca0bb40a38e3b04d6174c35e913a8013238c7ec8147010a685c7768a1501be3d6c08b911905d20bac1bf8009220e0a2489082610306152a08bc147010a685c7768a1501be521c06a942f11c63f6408b813386d205a208bc30905e600dc89d9693155644d486887d3021f0fac228410b82760d1418482d5070e06e418740bb88021f62042c455211e01260d38049135226ac04295a10ac2168a042d139034e01244d58139009240b40d389a9135644ec2b08fd9183e51bc890810b02925c9c898810f012216440ca8047026638dc05d913d0d8605b499987990f361e943d8811705b2434410e80852b22075a042c1a509221a7c35180a3010a232c93740bb809240b40d389a9135644ec2b08fd901e6307ca37912102165c9c89881b1226a64cc05d82d9084e43420d8c1570aea1d2cb9a416d840a0b9c883410b8092069c4d58149021644640d38049135226ac0a4902d22765c9c898810f012216440238c1f026615b489a95cf28de3f64890899f0f620c143cd90d108e605b20a4c03502735684776410b809240b489d81a7135626a40488591026606c43e4881722325c9c898810f008e222486887cd009a307c71d9333110207f40b6913d037a0a0c60e968503f6175422b82f70b8644b408583c1072200c2087c3eb07be0f9489a912d2252041e23c84fb287d012689d81a7020e01249198b5b2a16168a024c1ff027244d40248509225a0f84025810f20ba48cc7ec81490ada44c4b938f5b032e4494174946f2232448416a81b9006e14945124149827244d402484e90a1244b49198fd9006e07fc1f0804b009e04cc0d381492dba07accbe41ff81b2034406591311dda58c47ad4149809214140838e3b029244640b682110fa644f4b4281290b6d07ae0209138829338ec37d82eb220e07fc10290d1227a16ccaf5410f82720124284912d0322449417481b9021e48cc7ec410f831e3d6c89a8e3b021e44e40a4856d03d5052689a9139021e04cc71d814903d764cc05f913083730bd40b6414981b200dc1f096d4817f11bc2bb83f9097901260838e3b025a01e40249131017e11bc25e8577227102fe09c9135009244c405f96a1020e04b40a491191fb200dc09982f31eb6032c0c7819720ba449417a816d2d020b54a379120817f0f9c1f09129225a0e5cab14049ad42041c0968149027244d4099856d07d60124014802f017e0bcc7ad818f032e417489282f502da542c29b40bfa26a0fac2b680d902924464b508fd9006e01c403b8079026638ec05e80bf08ae11e48968617009606e413f82fb0dde07ac10887d3227a5a142d786ad0c3507ae06c8fd9006e5e74999841b150a168a0dcd12d0096185c12c913507d601dc03c910702da1e7445987d50d3a07ac0dc895521a2587c30e85b50b5e606a024c107025a01c40278049224a06440cb905d1eb602443db9417294200c2024c139226a0fac2b68107025a0524b50813305ea441c0b680490a5614de06c8fd9006e168c9994107827244d402781a7020641740c781911eb64494083846f226215b417482f90c82) (ReplayFast.packedGroup 6 0x2c7a073caf5166e0ee430a8b310bc664f2010c52d0a5e146c073802101ea2cec3ac87330e3a03dc5798805165e19c438b810d247a508cbc18acd2f1a51641a285830aea00bc28c8903254a0f7435f854b054a0e3207bc71d0a5e146c2a88b1d28462b342658b2f12b2165444d40f58a5e039c01085e50e06146c1b281fe80431c0c28d826b15ce217c38f85e527f22a4456a873b0cba20144578adf10ee21f408694232fb61194539857515ae152c34c802081cf146c0738cb510bd039e073867d0e3a2cf456640e78a3632d2038c04f31b5018e1e781a88087191c31f80e30b3500c63e2888306361cb41b482bf0eb600c40218063071a085421587552dfe5c4416a86b912c207e4b0f406381da051c05d8d7d07fe161c08540438062220c18d836923ee0e1cb88821500c500c618d8369006201c40da80eb070e012418d87551106010c038875b0e5a0afcb7f896133a617440fb8031052617ac00281b50f8a48cc07580e501be155c07396fd1efa11fcd0f83b3226e152c58282971529039e2b2856302560e12038c0430f8a00c40a3888306361cb439a82bf0eb648cc239807128ae4be40f683812dd62854d0f804d007201f444a83db0eaa3acc4b085eb1b4207d42af93f511c2190c7ea85bd22aa402409e926080e3220c18d872d08e61f1491980430062051c1b482bf31020e1c038807b0432183c6be80e1343e14f41a18ced0b0615f4ac998331a320ecc02240718f8a00c40a3888306361cb41b482bf00e20d0c69b864703f60dc409c8d7c80e3051c3968a1500fa1d541b894f280870c6c1b487c500620afc0219a1f07825bd444183050e5a2854a4382b101be361ca79404386860cf41c08ea280631f14441831b0e5a0da41c4838d042a01c40188d7d01c2010ccf282b11a8e03dc76b40438062221438a836906360e246be80e10a3601c43e2923311060e3410a834508e6048400281f300fa039c15480f504f6010ca7a87e08087152c5528b35167e2b4c58b804309921c943ed869b09e103d691994f510761fac07a41f386d20c6c1c480311afa0384441838d042a1f1491482b32d1e4be2018c07106360da41c487c50eb600c4070859d025901165988acf154238fc57a403186360da41c6888300e20bec3e282150e5a001415f875b2dfe01144b0843d1b420acc97c827703e6040c9dc8557089a19dc304878b006110f63ad872d057e0c6cb7f896111060da41c6807105f617ac36f85df0f8a0e249198345000a674c07382a903ee174421e8103070a114221ec045087a0b8c0b6443d8fc210f2228c0452dfe2474a7a443d8a962c945648a9b26ba2ca217dc2b105f501c6441831b06d20e3410a87c50e5a01e4038814b271a1d5438a843d0b3e6794b7a94f2887b085415981f90c3110ae0a5830280c735f418d83ff00c60e22084c5e709460a040c38068803b007408441f5803a07d201dc01d0075109e00e8726808b00740224321803a0c82092c01d0249105e00e858a82e700740b9409b803a026a1e0c01d09cd094e00e8252814f0074053427b803a09ea1dac01d08b5003e00e800e808300740204327803a0c9a1c2c01d14110dc600e8606864b0074261430f803a2d220b7c01d02dd015600e8054849b00741264291803a0a42182c01d1409015e00e80568607007424c42fb803a38d217bc01d0ca50bbe00e86c485db007425742e5803a36d216ac01d1b250b4600e8d8485070074975427f803a3562134c01d1aa501f600e8b7280c700745444061803a2292027c01d150500c600e8030809b007403e4023803a29e2010c67b0bca150c94986a6803f197421b401da6fa018c030801d036e09a200ec27f0042007c00e85792f2e059c011804d009e0a1c1ba8eaa8043007400f81670041091e0cf901682cb15f42c191be825f19f466940ab902a15ba033d2250ef9003600688ca80cb08a43434053a4ce1c74306405188ba5dea011c12f06be014c498806300c20194033800512521c74011835b2c52237447995cb06da4bec2a588cf1ac1008e028805312620594011804d009e019c91e87e512220ed447d83ab26fa27f2028c05312620594097806300c2014400e8023009a0194033837506f60de491e87e52f2e24441da80ab11f60eacb14902111ba281c12381d51dbe437c6ea90be82cb018c03081b7025e0da400f801d009a013c0b28b6e825f121c030806700c601941418053126204bcb1488f300a201341c1837f051248f42a5891106c65d4446e42c58cae0e12141c04d009e02d4029893100c601840db89b902ea15e42c1868c804301340278021207e0664840405380a6248433e828306be07443c14283809a013c9be828680a7014caa2890684ff0134027937d16dd014e029891884d30134134405380a60144347953a84e7199c0198540843b1994c85853a82130424162816483ff1c74afe8d9e8353530c95982190e5e1a54c0395170b92029426a8531139504a6a6192b304321a34094824d035102ce34480b308c5061e28686e081d3071461a8ad102ba3184c208c61098207fc63f80e90ef20d140e2884d186903a60e28c3515a205740748c7303fe31fc63081871656154462297b5016e215497d884c830f07140b48c3515a205742b5811180064202074c1ff18fe071461a89b3136e1c5c91e834515a2057410e8c4527f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c0b880e70719071e0028be50cb2071c5ea92b517b1071e0028be52b6e22f445a8877239265445eb872d0636157c29787552dfe143c2e485df0776222a0b8c2a7060a0a44094402397c600145f2802317c219645ed853b117e1e3c0b88bd5091e31242a5417197c62f6c0028be50e12008c5f08cbd0e46217c18d867d0cb214ec45a91c90f060b3c5eb88bf0f1e4b3445e887d268625ac4b383cf29861a545ec85df0bfe36748e7954b31fa2f740c88405081a1224249849509ae15c424082070a4e599c10b9261053e0914778402397c600145f28bdb00465cdc5ee87070cbe14ec45a94c92a5e4724392885f02e21e0a011c00517ca0d7c18d973717ba197c01181ad0a95008e0028be528ba14ec5eb88b500464724b7a96ec80470f0407085330a6a1d2c01195b305dd06a608a84cb02be24247d0835f2466592c4e8418986ca49ba09ec6e30dba0f1428741398ad665f4a0c412ba58a232474780668253003c2c9410d861e6792085c06b0d1e0c9403983b480d71a3c25b806a81ef145c00193d681eb0c14361859301cf0ac4157807c80c30c143008787063635f416880610b1d02862048491083d021675183273381018e191836502ba05a483a4057879e157c03881290a21002e00585810af646fa005c0a10016015c298852d009e1c74381851b05de177c39d88a9114e4abc96d91c9284e039c042855f00c5039e38e98cb01cd021657692a715d1018e031936d26022bca005c0f500ae14c4296804f01421c7438180850016146c59184cb01ee2be4c6584b1322e1364177868f1ac2177c59d88cb11921d0443b920d061220ac15a81e10a7d03dec5294190a962cd4335861e81eb015c050871d010a22a445392af23922c8c96b8d6115f2632c2a5405781ea0214050871d0e06146c5918b1f01ee2bf4085873b0bca2c74563805715325d7c26c410b82162c7a07bcb230a36157c0318cb5163903d604280a10e3a1c0c28d80f5167e03dc2af80631676179439d810b9ae2229a07bc4cb01421c7438180850016146c584840b309e2324463887b255e1cfc39d854d061217940ad8b3b0e5e0afc1b48057252e0c0426c946709fe218207ad4c1014314bc04285310a5a13a40508b21099603d402798cb322e4db426c868f160e0d9ccda8b3881eb2d04198946333720624391836711ad0286297808516822bdc0059427116a472415f83690141039e6b084d881435224980854b198e2ce2042c0851a22002a042c00b27c20d6c41f85310a5a14bc28d85810b06028407380850a9609a42d640e7809e19b41778985044a0e3a050c1c515462ccc57b8b2103aa132c00a408586ce15d443c852d0a5e146c042806301ce25640ff40858e3a0d9c6b088c7255e02140858b04810b31a49418021a5ae2c6a005c52d0a6203d4297800b01ee1364a94807100420214a1188790a5e146c1b3816929120b0c46488c710f647fc4b2871d0e76177c8df857b0afa5a0c13c893d18261122042c52f0042002c07a852d0a6203dc26c87590b02160c2ba855116d205a40429187193a60cca2c871707b902161b381692912461c8da8e83233e420464e88cb010a13e41ee80a1083a63d4135410b9c362c7a07ac00b00e20084298852d0a5e03dc26c80f5167e2d045738aa516120d8c0068d9e81eb14bc2968531001603dc26c802101ea0d8457140f58a5e002c01080710e1203d4296853101ee13645ca82dd00660aec56d40f784d2185c1b68cc72b3a13dc1e686e50de608d417b40f5877e2c145838a9515ae2e5438e944280e3157c0314057aaea177c4b9402180161e1c01084d90a6214b4027800b0d1e645c172803d00ae2b54549831f15f1015e298852d009e002c69c868f05ca00f436185df0042136402b8ae7166a2a941b1980d15a5015e02b831f330e2b7a02bd9870e410086298800b00420b941d340218d1e18140f794a4801714c4296852f0042013c005869300ae0b94137405786da1a4c0f6831719e60e342c386c0801703d401085310a5a013c26c800b05de12242548587096212e402b8adb163a2bf457683630e3e101c2e5405789b20c3c1c7834501ed002e26c80f5004214c4296804f00160d1402b8071071a0c8410f80f7004214c4296804f071a14bcb6383672a521f7c563407180160d142ef84d901ea1c0c01085310a5a013c28d837501ee01c44b98afc80e314c4296804f0abe12a49b680712c3103de38e868b314a502c6b08ad5118e4db495792a715ad015e2ef80f709b1002e01085310a5a013c34e852f0ad6042c2af84a914ba4db402b80711d42071cb6383b9015e02f416e8efb00fe45ac0059162821714bc29680210a62013c26c810b071e5b1c0da857d2a32626c3ec82dd1841042e2ef80f781ea1c0c28d83090e3a3584a98874081eb00842978b390a5e1c8c07a8af715ca16a459040f58a5e14c4296804f31964db427e8b211c362c1a010c52f00420cc459c8ae501ea2c8426580f70a5e2d0419886590b2e2b94391843501d103de59c85970aa24fe4a118ad10dfa1c8c599895915460adc90940f58a5e0084572833115ee14bc5688711056e2ce4391867b0b2e2c8426584090482221a010c021166e1c7c07a8b3f28c62c7a07ac02115c62cdc38f85970e0603d42a88b1f28462b3c2658b3115420adc91040f580422b8c59b8af50b52) (q (ReplayFast.packedGroup 6 0x21c96197e11ac61664096412b806203a208cd2cd244e5fb4ba140f789960caa07ad8d7109651d2055c1d532b101c620482290cd24a42033c2fd00ab50bc17f4053881e1b4a022c04506b60014029842f0fca4f8402a80e900ce34fc67b872125ae21443ee91f7183262e4599406780aa0d6c0028053085e1f94022806727c2121459040678b2a4f84659867d00ce4b5c42881193249019e1ad87e5000a2e1c8f58bef052e00141ad87e5170e16549f08cb317de0d9c114863519aa01c4055807500f201ec25280f500ce3464392855f19c503d653e89db2c0502ae9f0835b0fca1a7400280ab1ac2019c46585df2686201c0e240ab8e461c9467d8ce306d2487409a407186b61f940028bef170e4f8434e801306265cc403387230e4a33ec09a8ce280cf08a41b3835b0fca00146b09265119607849a1956d19f6171c0e2405586b601140028053085e1f94033805523d617b438e867d24ce327cc3988cb042e39845e2406780aa011438e835b000a014c21787e527c219f43908067052e47acc398bea80cf015426587030e3a0d6c0339457056a1d0a033c00906b60da4a7382bf19f208b4b8d86dd2abe040c233830080ab01148f580f680a701141ad93e100aa014c8fb80f70089014e2b5997d0e061c7433e84cb3292251405581e500a665d446588c9118e1b5c15a86a524d64abca369457259627d45e54055808a19f402a877d118e4abc0d1835b23ee011433e80550efa232c43e926b01e90156002804506b61c6c02a88e923d601c49458c0d11962e8c1b3801e80ab4f841ad91f70e4a1b3c368867d0d3a0d6c00294e719f232cc0ad82270fda5e54bdf840b00aa019c09580c506ce3002095c72306460d9c47340c5a566530c1e794371126127c4ed406786ce2fe202ac00503ba2fba022c005008a20fc2178067008a19d420d835b000a0314198817108ae015429287030e3a05e45288a4d18161a2c095877c82f31494381871d09960794055944f106a229c66184e3130604544d84171835a1c7429298ed03ca341a062c83f06b600143ac92f30dca000ca2b8513000605c4b259637018905c68bc900b02f205fc0c1908121725bac78d406786b60014022841b107e10bc0b892f30dca515c2a5868b0dfa48f40f78ac716422c6c48289010e3a4b1429285950efa019c464887b28da4ec48eb89830992177c58e8d5f161507be1ad92f30dca515c2a58005085e0776a73815b06ce1fb20d1d83f29cd05c61988b1f123e246c38e852532fe1c0c265817103c901161ad9767000a068c02293e103ba07bc0e381f503e6002c020951b042a0cc458f8acf0e3a1c0c26582cd0e8508569f0835b2ece0774336861f09b20d9c1b4832883e701140f781f5038e4f841ad976703ba068c0fb92f30dca64a41ad866d0c3e4bcc37293e10dc6087cbb886dd0736085408a81f30e423fec79183ab1301087e33680050eb2636c34884a9269a172415785f13276186a10ac35b25e61b74371866d0c3e00140e2871d042a085e5ae8b43314a2d5a10ac4ab0486160c0d981b507060abc2878a7d248907dec4a8c5f18862d8c63884cb0812057c74997b283e70d4c7f641ef808a0d6c002989b137226fc198836b2c6e5df438e8e4309b22c7cc528af4808b155400289e1085e01141af81ef000646fa022c9e106b615543bd976703ba00149089605182a1e2c1db804500062de48ba41ef963e21fc57a41a386b6068c32592f313c2071c0fa86e502ea64a48bc900b03063c6a0e3d5292c9601020d1c00506621c741ad976706d24a2ca7382bf23ee33e460a960502b618fc32893e103ba08b476887770dba07d40ba84ab1146069c2c28ab93102120c1218b8d03462d3a094c721000a2d7c5498aa331b22a8207bc71d06b619f41b4928b29ce33e409493e1196603dc38085ed11220c24116955f02062ffa094c35b25164f8407b85ed06d21c7414a8129115e5d3c55b412986b64a2c9f080f70bda1c046598cf9044e539c1b4867d268621f4a4785a531fa10741d1848919e201a4b7582c481ef32cc38e8c070e420d9c6b08297119633d49a185e501ee1cc421b40f7973e31743948d3a81eb001433e8c0d2c060d9c1138ea917464f84a49826308ca34fc68481e10bbe1784ab68d4480e3499ca4491eb000a3032030d76d06ca140a011c07117b601845eb80230e6a03dc2a540e7af32504496b4071978601845eb802317b2039c5ea8071109e23249338be10d22669c96b8be50b7e2f4a038c83900c22f5c038802281cf2f640308bd70046102c2a5815f272e213c41c80718bf2152a030c0e717ca018407a80230e6a04a45ea807132fa008c39a80e717ca03d40948bd500c201c45ed8bd90cda1a74011871d12d6259ca11877317ba1bf426581e5283205c6a2786f1015501c633698db269a088ca11835900e258e2030c0e717ca05c45ed855117a603d40948bd50cda4d342ef8bd925ae57944298bdd119a01820b8c1710d06217c2a5812917aa008c2b58735000602920b8c54b035a4b14011412997b2394c01140f597c2008c5ec867d0e3a5f4c2a540e780461c74a318bd880c35d04b76402397c600145f28023038e2f841538101060a2f5c0078bd30992018425482df025203d44338bdc80c3071c5f082a717ae13240028be5060a003c5ea831b00c2217c1de93ed3242) (ReplayFast.packedGroup 6 0x32406a8f6522de11bc2bf8564805f00bc77f8035802200fc8bb402f805a45cc03c807700a245a4284802f2d4200d48a09173028661440f9923701de5ad47b2879708365c5a028c07920da020c01a802d228245cc0a180770022012c1f0805114921e6c3ce87a50f62215c051841b24663fc4c28806f22ee43a42bc95471a6611cccbe917b0b42443c2e285f680a300b48a0805101de614203cc1031a4a05a2016ce510df61b94174802d00ee040c0b4955f067501de00892331fe241b47558bb1007f0394508402d805a3d9400882e922c20bac88782610a960e0c144402d8022037c5089176802300b42b580110ac500b684e8011027e01e48b48011005a00fc91b96a130a100fe03c9169005a45cc017909d002201dc01f82f32d4202fa016c07922d25a4c83683f5002242740c79683005a3d9203cc03f213a3944025814102965a4c83681451fe200dc03c9141031e0644b4196791eca45840158025020a0be421287530012079c18683e326d655ac8bd407982825a4c03c414580225a820a0c0112d4245cc1f0909d0096004403b803f017e04fe9bd906d0322065a05fd851017e03be8a0820901dd02fe8b98ff1006e67fc84e4011a13a01dc01f84ff0a12142c8b9916900960f849198ff1006e04fc8a081eb1dfe00440f3912122ee02fc0a2985081df076487440bf9ca2106cc288439088610cc8b787891eca09f437b4011a2e60f84025909d028215ac9d49177002203bc21c9850802345dc9d48e51002202fcc2840efa2823fc401b86cb01de45ecc3e82110f3a215cc2898370c62168434e85fa83d704fc91984ff213a142c0f593a92c6245dc7b29561031e41b20f5d17730a211140a2ccbb008210ba09fc4ff027e4ea40a2807980f2065e1749160828b4274174972722c2065c7b2413f807e13fc07dd177010301040594079a13a0644836407781b20344065916f1dfe58c47b24051828a03ec728820304220824887917b21d25a14386403fa4660fa46c18c4c805f0fac0f7956322dd00467b282f3213a45040048e511c9a02740cb9161031e2a048bc906d02065a0c8b98241221e020401f82f9002245a4b6f850900ee077c0178079073a0f541e881bf0b9e16bc2a9402f805e075a008c081049608f412e8035041a04fc06b83e103d624dc150864524c21484008990708be0142120d09d032e0bd48b04217a47a157210ac0cb2b423d920ecd1410406084488781d922f507ce02582f3246e45a20f7c3e107ce45a41cb916683d7012c1f081e683cb20443eb41dd8b06686a0d5c2752e3500b6016967482ff31ec653828d033a3b0c0c18f9e81672a6c0c08add04562b240bf80b3165219641b28766830300c421741358bbe2282059c42f016600c456e40b3885e0c8c0598b0d15ba0d94266816916322d7c2ab92cb20fa214c2b288cd261a4adc59340b38e4a2b741b2817f0e121324b9b8b250b2a02cc5938683283a2b22059cadd16be4d9c2a58ac9185a388a000c1dd026a05c400080b325762c840d5854b03ca0f5c2ef85e5030106ae09a8171000202cc0d581e5896a223a0d5d2bb25b22a62059c67f168239a459140018002106c0b8855d0d3a12ec0ee85652361000609a80010e560774297841b0d3a07940d54001826a05c40ee80b332826544018800081672c5c20393bb2ba602cc4658b3b08c2152a0d5c67f0cb6106c34e91b3097e047c8ce83a3306e5c0c38a88250e9a225cacf417182e2001409a81dd03d62c8491e92a703562cca0f5c171026a077420d869d03de07ac0f2c1e503ea46d20f5c77b238e011413597d9062a07aa0f7c75d02fe297c09a417182e21c5c1a2813503ba07bc1ad81eb04d505c60b881ef800a04d433f835b15ca0186551806101d105c600281dd08361a740b884bb03de016ccbe91ae82e305c43b8841b0d3a07d40f981dd236907ce620964d008107be3ae817f0a4a3a520b8c345000a04d4203867f03ba0d6ca1181ef03d62a4455f817115bd07ae33f83652b5e554c43781ea83df2b9455180e9166608aca47880b2ed9079625d8c41025904d609a8b0903ca07ca09ac135239249bc980948906ca2c0c2a5829315ad077624681dd03de2c1a0eec48d042a077457d841b09161cac2978d7d0636177c3a899870e2a2c0210ac48d161207bc0f9c005160d07be24681e595fa19f473441dd92da509a0e2c5cd2aea245a029c67300a5068e3bd8aca82ff2d7c59641798d5e11b4160405f95b22a5c02f8b1512a62b1203ec68b0a95017e0028a9715b22c5c1a780011626017c58a86ff32da4ffa02fc34f04e637c4cb78b0e8003007c5868ac515b201f42a5836302f22c5c0bf8345000a1f9458a923d0002017c587417f9206001424e417980fa152c56c86590c7200ca03ec01f161a2b140bc8b1515b2001458b86592dca22f443e831b116e0a5415482a5186201f42ef8d7c82f305e456c8ac506ca50ac54b4179952e2b140bc8b170cb20c620bcc01f02ea2c320b8c7050bda07542d3401f834605c4465817f02f2152c1b3926b0e622a5c00f94e10d2a2bea0d1cb170cb219f438495b7197a22f445a872310fa4724588926f29120d7c1b2854b25fe08cc56c417f8cfa1bac464887b162200146cb8b1482f319f41498ad9152e01845624171a4ce001458a4135916a509a096c5850081021eaba87312ef2))) (q (ReplayFast.packedGroup 6 0x2b3454786910d3a19b4531806901d20c44ca4868b0a96634415585fd2bb256fa0c2c8c7255e2b1c0bd92d7158105ee140984282ef0a9c0028ad302ee2b0c9868acd0e4605e6a318ac682ef02cc5698177158208741d183ab0b722b2a0bbcad30e1219bc03f926d159a4c0446392db29722a3a034cacf01aa1d6425182812bf201a40c3977e829f09fc28a41458cea4b9a0a0c15f20fd04fe6bc8c86825b106c08281a7025a04140d39847020a069c09ed637190d04ee61b8c4e825b5df419b4117aa52164a082c105216e045c04e8e7a823315fc0014117a16e5d34082809d021705a41ad8e42820f5bc46bf410588361b6485b40eb80ea01cc07680eb038103ee018800501470d7405140f381861a442cd40ef82c2046206cc37708cd035e16f82528087193c02140d58eb22662068c703134103362c0812c81970e1c01683888193132c6fb40c18692061203fc07f06e600c4044c005014501fe18d802d071200c46ad403f8cde112a016c381005a0e0c1bd803f075a2ffc17e808901820a1c13a807f05b903061c18381007e0dec1d681690113585c8fb8332807f051c01f94de80470d941b3802280ff0e04979826480d745248c0873923110156b75833e807f022401f81b307020e0c1bd811f00fe01ac2a5836700aa1f9406080e915821c74c528ac681830b4c4f5405580aa0e04051c2dd002101ae02a8089014601aa05fc6dd0531028e02a83812f521f940604089807e0e0c1bd83050e5a0994c40822326de552202ac03f03660e041c1837b057e0cf40448265310201541d64089870233e431f837b057e0cf4b0b803f03660e0c157810b017e623417f406b8366047c1c080a3009e03240b4806b00220b7497986dd07020dec01f81f50b060e0c00882dd25e61b94371923d055e06cc02788f71dae04f410f82ff03f6009c0e18381070605ec2c182dd00de1d643f2841907e20222035c06b0cda0302064c0a30702626c060c399002102fea1787312f01028e01f838107060dec05180bf238e1b74372988105fd02fe0d9811f03ea05a44e74089975e1ce404440a38366047c051407f87060dec10d807f1555028e00881d31e0e060c7fb407f807e0e0c1bd87330e621fd417e941300565cca028c15f02ba32ba025c365230900fe15582a503660e04075838306f60a54025923d0fca00140ef951b023e00fc028807f03ea011404180a30cfa02fc5728adf2f5e2b5205fc3650651028e0b4811f02f601bc2628739175e29f430b861480ff00fc0d983810096047c3f2951b000a0aac1bd82950eee01fc041cbf5182501fe8e3923d1c8609ac18a83652b725be4551406f88d203a2028c1b30702012c08f87e52a36001491e82ab054a09a4075837b03ba0c0c2be83fb0eee05a468083b309a5012e1c0803f23ee0b7201fc381002100bead08c87005e2abc06f836d341202f201ac15f02ba32b2017caaf24663482008c011005a00d484e402d802239440168f65019e0324066916f1dfe44848bc857f22ee1abc3588178805b56840088eff01aa45bc728917908de15fc96484bc8023012c016803f275200448a0802f00de3d92008c051005a614402591730a3a00fc8b783eb002240bc7f880f3006e0c240778dd0807f012c2b58489005a45cc0288ff130a213748bb8439042e095a017d179009615ac01691731ca200bc1ed83eb022e45ba017c04b005a00fc8b480a322de4ea4017807781222ae40b4878b003a515a017c0df005a45cc008902f09da01447f88131006e41b403f84572b423bfc03b808307fa45ec1d4802f01dd020e03b804b005a45cc0288ff1002240bc065803702ee020c0608391041501fe06f802d22e6004481784ed00a23fc4c4195192ab200a403f8eff1762614405f80c1019707f407781530099030601b97292d9902fe12c8011205e01447f880f3026200dc02383fd22f617a4890838301de3872051c02d0ad60144728811707f2614201fc04b005a004481780a3213a4ea4b93803e814711e406f98832cee54640498e5122ee01dc3b0855308865ad203bc02d00a26142037c011205e067c03b404b80960044051806f1501028e8bb91790af2028a03bc37922c1012e8bb804b016615e48bc404b805a03ea017c20f07064482016c04b005a4274017856b002240bc0288ff1026200dc0238a81031a0654037906d22c2053c00480bf266600b484e8011205e0634836807722de45e454083df07ca45a40839166805b00b402540bf8402083488782e7228101be02895a10bad012e008902f017e42740c6906d1502012cad091770aae01bc91e85550f261e2c3b5969b2c8260e49fa40bf9a9e00142ab9176814701bc2ab87130005012e0259a1d2139012e051804b20d9028ed0e807780222a04b93917880a30144008902f00ee41b405180df03323d92051d17700a2125c8bc40798b0a4f4a03bd74d00a358dc028406f8f0a155a028d06d213a012e008818d205d00fe0c6906c805f0364017916e806b034410a8efe805f0344065802f1dfe3d942508a84805f394406b80d10196448477f8f65150a0304218844104f900460089178805b160c8bb4011802200b48a0807920da00bc2be84ff341e3fc409d96cf22d2012cb48916f007e00d477f80e5142900fe8a082030412443c23990e8806b073447c9166805f004401780351dfe) (q (ReplayFast.packedGroup 6 0x11413580e50a364672075c05507160d7c91e830902ee03ac0058175023d03ae02a81770a360c244b480e580fa1c140088ec70cfa6392049d23d2bd5015639a8093021602cc016837f247a01f402a866d2c9603acaf58011061e149427090fd05b2401202ac093021600b403e870506fe48f41bc800906120c5c09e867d029201543de87210bda1cf202ac0b300221c74072951b00aa4f64135834701db03b454c414986fe48f40ef413d862e024c1bf923d03be042c016837f08ee00243de8aa08127024c0168009062e0d141bc807d05ba049467c9507004e47dc0df8ab90a9666f412f82d91ea904cebbc8b36823f2b7c4de8ae28217042c03e831706f20dfc0a981250022028c91e811f03be046a092c011062e33e401381bf02373fdc16c90f282170dfc016815316d6004418b83670a96042c16e801100fa0c5c18d923d023e5de430a8029201a0b640ef910482170b94349803d014504165b782e901ff0b8c0a440ed8996513c45388350e0665f443693b1128a138c10882b7057a565a06ed5c12841029e38e84cb30264f3201fc153007d025645d88c923b5022641a8839239222ec8ed4085889e16142294079846a0254142828e80ef0fac08a968080eb1ccca998300807f0094b75803f005a02141bc802506fe47bc0b4403f86360094ba6837f007e000c0fa8e42807f00940b4803f00ee0094ba6837f008a33e4b8c80110672390c03c98dc807f029c07680252e9a0dfc016807501ba0224008803f05b9037603a837f0106004203ac0dd014e06d4012974d06fe03fc03a8011290a48f411682b90a1a50b207fc37f01ba029c07681b500ee0094ba6802d06364a2c67c86510906004407f803fa47a224c01f40ff86aa605419c40dd814e06d418d8002814f0c5c012974d06fe00b40db804d1a8e252453e83f301ba5a1c5b880a7008a020c8b840ddae9a0dfc049803f290a48f43f281f6814f0dfc5b8948522e101de012837f00ed009601295a106f2029c1758286814f009407280a706fe0de419f802d00220a240e984cf14e902a614480dd0515029e012847706fe00943f2951a804b0dfc008802506fe541c18d8379014e02a416e923d313619b4b2580eb036e15e401189fe81531fbc1bf802506f202a403c817e81530dfca838083063601bc1bc8025014e0c24016829b0bbe1c0c01189c0814f00b44d3828905ba1de40fc923d00f2592c6c380a7010500961bf950706360c5c1bc802d01be06dc049802505ba48f43f2811f0152620c11a959d01fe0b94349803c81ff0b7401681a70106185414d8baf00f204144c740a985ba1d6412689c50106021c053c6150535009606f81b701260dfca83802d017a5464012811b014e636c16e40a7862e0934a83831b061201bc04187030536177c644409386fe0042027d2451a320cc201fcb9b03062e4a014c9592c6a0cc2013d24b281e03fc19e4019814e54a40138019005a611a013c2b10032029c027971d005a33bc15897a90152104c337803f06e6006415780a7004a009c014837d055601fc001857b2d06112cb2095f92f01013e0a8971e807f029c00c82af005a05540a8804f06060fec201863d012600fcbd44093814e00b400c809302a9029e00c82af00fe00b405380030b261adc258972f0d620b94085802d02aa20ec1be8a7702b2040c0468132821700b403f80a7000600642c984b12e5e04f2053c019237d024eae78a3e803300b403f810b05560ac400c923306a1006600c802d055601fc085971d2e36024c1b98c4c812700b44d24019805a01fc0858093003248cc016807f0216024c1fb837307d1024e05382ab056202f496e8027004a024c0928556814f00b403f810b05560ac402080a7031a0dcc0c781910032599c05e87b50fe1064615892332f1e5b0c238418f831a0dcc016804100fe042cb8e95cf095506360168041014e003c2c0807f02160aac0c6971d2d1e5c6cae784ab05e20f2c2a28367336d06361fb89d1085a4b72085c1f50005012eb2598530216592c03e812d011e01140c38587031a063c721844d06ea012c613418faa365adc33a8dee831b508c20885392c81061e0228589233a508cc1b843b02d22aba085c00501d2353ccbe91ba811f001403e800303ea592c04796eb0215023e03e8005000607d4b2594230afa15fc01680091d5646cc1ad837f01b62abcad0951b2d6e0bcc33a86290052023c22596bf16e200d44d6907b210624e48314179a37e01140e3855102d2546c4e7414580fa05140fa81c7008a09b20a2c07d02f205140c2c169027f04fc5c14179825a0014074813b16ae0d6ca288c2682ef01042c9402b804a00ac399834081a7036c0698f108257003c2c74101a6022c7203ec10100d32b1c0348ac3008a2b4ccdc8acf08161a249588ac502ee394c074406980fa2b1c0348557099661bc0228abe80fb01f4080cac7099661bc55f407d82f2040403e8ace8203011456981d1025501a60808abf00d205e60228ad280d31c240808abf00d22b3c94288b5239204ae970871d025504060bc810115a505e65098ac6820300140748069159e2b1c93388cb0cfa2a3c2a7834514aa068a034ce7f00d101f6080807d01d104065638101054e2b0438493df158901f638e817880d32b1c0c2806915a603ec0749949334e2b1403e930125862b32034c1852602) (ReplayFast.packedGroup 6 0x143b987790dca0d14947887b00360db4aba80292311006e03e87050c2a0db4bb94015800219b4c6598d125be177c8f580cd15aa508c5788a9306ca6032000c0150042006c3368051000201f438b871d008a09ac02f989b019a4b7c2a586c70c56232c46392af152a63dc9538b1a80bf0144000804504d60054010801b0cda01f438e8759068a240c2a598d105564b7c349840109720db408680790366620c07940178016163200ac021003619b4028800100fa1c749858045055609ac2a580170002006c01086910cda4d3438b804504d64c2c028802d055e15ac34e86dd0e3a0014c4d8081002a146c0059639062a20c402f402180020114135805100fa254c010808700a202cc00d869d00021c5c06285df3331008602880010142008413540a180021c5c028807d12a61c82043c01b0cda0144000807d0e2e106c002805504d6021c2a598d125be100464880730bde186a043c0b30b82297c54a405580a200861ad805506d2032a00dc0010e2e006c59880ab00f9006e00080510e3a0114135801b06ca1e3200dc051000201f438b88c7255e602c010400180364f8400040718daa1b5c3a140018002106c03885552609000603880b30036106c02880870142000458f865b09220d9493783a5119a177c2f2878f163a530cc6f805e8143006c03880b3014e0142043c05115c62b6c33e92670142232a038c01b0ce2014438e923d28460d1403e8071010e02dc58f8d35153102de028801b00fa0adc3829423247a15ac38e80b70102002c0a6805e816f07d40d382f106ca058c0d8408795c62b6c33e987280e30334afc92df0a96240c56d8a9110be01c496b401b80a21c74043804501a20354336807d260a4bcc066834525be152c00d890315bd006e345871d0cc2006c57e8a9515ae102405b401b8cc21a2c203801b12062a4200dc59504521e7c00d8869052a192206ac17108360efc5828b3115c60004550840730d61f42068c045010e05c420d817d31864c12064cd770e5102de11585950e3a49c2043c41b00a20014043842f016e15549828b3102722c7a062c05132fa0014217841b15421c84336869130da0eaca3b9199153e646428b40b78cfa1c74c39982b1635021e028807d010e1dd43b9834506b6005464f819b15bd00562b5807d083602dc56f8a9115c62b6c0ea84cb045e005428d8080816f0334043805100fa1c7405b8b3125be240c2a540b78cc20eac055934d25be177c2a583630e1d021e03e866d010e2cc4055c6a11541021e3368637000a0344028807d0836021c2af8045047602ac56f8a910bda0eac0ea91a12bb243da055c655056e5d6c3908b1b04561024265805713be2cba043c00501a201443ac817500be01f438e84c90a3e201456f8315056e148c36d8903165e0d7c043854a80c3317c3fe8ba080a300140558045016e1f945958061000605a402880e920d20d240d48cae80c302ac05b93d90dc600143f28b2b247a0114074875915ca2c8403080c90e46127459c80d50b924b0c08480c481930adc06486c701e902de022800501d20d1405b8ae51642058c07740f5a5c2152cc60833081df2a8c572822b056e126c59040b781560114002805102d202dc2a88110816f01140b4800500a203a408a8f9f005e48ccb25880e815700140558129008a03bc0558005191a0014096805102d207d407481c7016d03be0558005008a1554572812d191902ae05580ef000a2e8a077c00501ea03bc07480f710822cca07bc00501d20d1c07a80ef0cd208ac38b83652eda202c97d87dd119e062495b83310b762ce207ac0ef000a027c074834d04560c8c0288baa81df02ac0028cea8157001405586710e2e508c2aa80e903ea071c07a80f701de2bda07bc22b000a03a415b923d068a03e207ac0ab284615540e381f5000a03a438b8671154603be0b08231016f04547d040ab816e02ac07a800501d20adc077883501ee06ec5c340f5800a2a8a055c00501ea2bdc59980ab01d103d611584cb000a03a450d80f519ed02de00280b716660d3439040b7800a02dc1a380e8816f00145518b87016e5f92030c005024a0cc4583867f023e00140304129808a2b92092c00501d2047c15b80450cda2c1c59092a7109e214c11b84fd0bde13bc59c411f808a0014572400195da000458f40f3851203cc4914105820a097c74541059ebe3c8c16b8f5281e702ec6c340eb837a084c3fa8d3903b5039e016800881cb0d3400840dd8cd2474a049c563095215a202ac75900aa01f404980dd0cda0ddc15582b10a9603cc1b38105024a05a206ec093052a01f4382923d0e6a0c2407580dd0d161a0c33e81330a95037607387e5247a1c7439a80e515ea19841d580dd0bbe00a458f84091ca64ac458294c31625039e3f2923d0e3a1cd45988af10cfa196c00088910bbe00a4a618b0f01ce2c6a075c093052a01f491e8309016603ac4368b1a81d71c1438e80eb0cfa0392075c0b310da2c7a072c5ed0f29024e02a830901d6024c1c5835f023e4f64022826b32fa039208fc05501260e2c1af80eb002201f491e830902520d1c1b4811e812703ac0598009012601f438283090cda626c09e9a0d0f7a21b454c413d86121b04361867918d903ae91e80550e6a03ac336989b008203343618225130903ae3f787e5247a0154184838b06be03ac0669837238e)))) (q (q (ReplayFast.packedGroup 6 0x1c7433e813706ca33d43c695351382029c0ff820d1196232446383e101b6050c8ff883700ba5db415b881d053e483427598f5072a1164b564033801a2d4411f8116801b054c062865d001a01bc06480330a9e0342064c153001a01bc062810906ce0324074400d82a603141b48367004603140a9836706d200340868015230d03261148681052e19748fc870b2eb222f4128986124d621f40e581cf0e46098c23286ab1a0607940f4400d86ce03a41a982290d020a5c32e800d0e4a3434baf812f004633d493288cb119204b4094811107da15ac2ef81e1040a1f7434d956d317259fc064979d0b8a048c26484f282a7031408e975f01d103162a580c50dea3032086cb15021a05540a985591731055665194710219054e98094891a520a4c6004151995a0adc62f414d8282501c1a14149a4662aba0a2c03f021505061199466814b015c05240a38806055c02640018002028a09ec001058d04ee00086a8827300046e2413780022e5209ac00104b504ce000996482630004a42412d80022a1a094c00115150496000892a823f0004607411d80022d0208bc001178104460008d14821b0004697410980023332083c0011aad03e60008b2281ef000455240f580022c5a079c00115cd03be0008b3a81db000458440e580022be206ac001167d034e000892e81a300046a540cf800231f2064c0011ad103160008c24817f000469640b78002344a057c001184502b60008cca815700046a440a18002359a04ec00106b9023e0008b668117000467f408780022e2203bc00116a501ce0008ba480d700045c7406580022efa031c00116690186000871880bf000416e40598002156a028cf6b019e45f2025d3dd2a32164a022c00106ce303a01bc40b03421f0c3e392af119e153436898ce802b00042af8173002a00dc2bf857d008a012c6c18eb6809700dcb78816906d235fa022c0370f1651bc022808b1b060dfc1514045a8de05a419a80372de20bcc53b80450a0a142cba68425007e00b405f9155001211cc8dd80d3041a00e40a191b300ee4022022d46f020d00de01b801128de01146d798470ac202d2022d5591b0602d201bc345187e0c7461e402f806205a200ac001002a05cc017898c802b00040b9863b0afe00b400484ff246600fc8d980db237645540179009041a050c179803700ed00060008014807b19a40324025aeba059c08183ee8047000c8c34005a56604d4a614001804600940008005008a0144050803d028a023c0bc403d89961c7439b8a53109e214c41c88cd24ce32fc08a87371416322a011c00100a21c74002804500be19b496f8019007a19e40af802330aa1dfa012c005008a00040b48551028100160008025000a014402f80a1008a012c654805902ee32b428d997480b301145b680190c5201aa025c0510e3a0004050804b0e4248241b292fb119e367c5068d3d1a0a19b400c930a80970d94000802500be012c02c804502d220ec3af81f5026d012e02f800500a20094043804502d2000404e8d7900e60184025812d10422dfc0318ba0813b1f94030813a810f021c9414073808a05a4002805f00b2018454e812d1042317c61d806386e618a2030c045000a017c0508551008202bcbd4807300c219b44c24059838e045a025c663069a08ac38081d5056e572c40588090fba1fcc12a82e1013a0162012c0250b06012c0004025804a02840318001008a0dd46548b6d0fca01ae641922d1855018e000802502ba0d7c1ba81a701ca2d741a4811c804b0114000802500c62db2012c00100a2017c050802500d602840318ca9019230aa035c02306ca32b433692de804b00040d98169004a014403595d9005a11eca8d85512309017e02f857f019a01140c2800080c334f4656803500c1029e33e86b30d4d017e066804502d2000402f8b830b0e061a050d423038e07d42a887170ce20004118992f015a273a043c51b02ed02061b2816302d500361b3800d127d01e657f90b880e30a746d582471e79017ea9481c72c96163202dc03702620a7a02ad1bf0ad600862ab8015808a005200dc003284900560288b5f000265f438e81ad143e15c4341885d10b221ec8e493b129f2177c1b2998b0045000603e8045002a152c028871d00aa0d144818001002a152c345805100362b6ccbe802080ab000433a80150a9601443f2877504d61704028871d01da02ca014c05b0a2d0086382871d099665240388e8c800300542a5800100a21c7403e8a9300aa18ac56a4015800200545498001002a47ac56a805112a601f200ac0450042014403e8029002a634451d401580520084028807d002a02cc38e85df2762229c8e48a3b00a258b433a98c10bde4c0458140298042014400a80b30e3a00a49d888a7239258b455098c1152900a601085df31a22a82010c051002a02cc38e80291192008443d93b11b2e177caba8a9e8053499c02840218cba1a74028807d002a02cc000871d000a232c46488c70fba21dc43d91ff276214a46cb85df0bea17ccaba81c50052244c42f927f056e08ac1a381c9065e660412a87990f4a5aba00ac00100a21c7403e8705002a15440228aed15aa132c15b8742802b000400a801b15aa0d6c1b587768037011413593f8802b508c028807d002a00041b2801b0cea2bd4578883d1525006e028942300fa00541b282b70e3a) (q (ReplayFast.packedGroup 6 0x1869d380fe8093027402f843e8087599c0a5941729ea501c0818c9915725c6c28080432862052ca7a84f9285e47bc919804923de03842d880a500c2035c00580c381862e9a021c6470ca2010ca3341418c8e19440a082330087010c23e4151817a064a0a1d24b2e9a10fa09cc67d0cb204e205ec971146d02560489407012a02f209dd187033a3e0209ac565002a15a2098c2fd04ea02d2090c54b052e03da085c031000502ee43d869b2f3252b418481212c35021e00c8087017500ae085802a82534d6c01540eb81d600aa08fc17b00550196032802a8137026c01540d781ae00aa00cc0190055046ecc2802a822f0b6c01541138d3a062a083cea100550416cdf802a81ff28c401540dd8d3a44ca009c69d0025036634e831281ab1e1c01540cf8ae600aa061c69d1229030634e86de817f55bc01540bbb22e00aa05bd741005502bec65802a815b278c01540abb08600aa051c2e5005502862f3802a813f1a74abc4095a6c600aa049c5fd0055022e302802a8113180c01540878d2200aa041c69d0c290206254802a80ff1b0c015407380fe01cc5a5862f16fd01fe6ce8077010e1a04734406d86ce24fa032c0193189015e11280a2806b10243458783118e4abc2a386d50da20372017c24f023d00ae0178323005622d4041996a805700aca6b92aa805f0194015802f0e1201b41b3803518364c0446392db255652e41a291f7169d00d6036836705262d3c4bc897d179a00d444187c508e648cc02b8c170a96075408a8843034a3f2a036c02f0ad601b445a91c929124c043fb95ad0526302a036c02b0e124aaca5c8131154101964eb89d3006a01942358b75005e15ac0158709297222f445a934323924c04ad696fb049255d2032c02f0ad600ac3848b750cce52e4a6492bd116a1c94ad691c929124b0449a4035805600bc2b58709066265f438e885b28b602540d381af10f639044ec83ed0612084404e835f00be211c004866726ed00be017802b00ca317c58f8357006a00c4656815106ca188a01ac065163e317c015802f0e4a1c2401a833080cb00aca29802f805e00ac68d84cb289a0cc401883b0806b02242fc402f805600d4265944d066200bc0188ae300da01f2017c02b006a132ca2683310e66019400a815f292e215497d807f022a049c0178fa080ff00ac01a84cb289a0cc40188083109a30ca01ac07f00ca00c462f8b1f195a045401a407f866201fc58f871d005604c4a8488b52392358460582932602350a03fc083195a0cc438e802b0e120d94b9c82b711322b3a036c16300da0d2c15b86270c4a0cbc42592a08097012c1c74035805614bc00a8427034e00d40604065816600ac3848ba90cce541445a922700fe30449048cb7052601946a8407f80562ea433380b3145a060465b4065abf600aa02bc7150bfe204cbcd8637301d00de09189a4805703540158107015604c434280ce805700dc19880cf0e0a02ac015851b0996035408a84e3276a01fa015c081019e00dc19887330156035400a842702be00ac093803f005a06d40d99245210205a4bae80252a160afc1b48ddf01220bfc0328a4f0842041405d8da1013e02bc4c5808a806f02ac06780370142165c3918057256e232401887a10159015e0188365015900de040852f006e0d7c18d80313296358c09a40378102015c05b80d5010214bc0558015084e057c0d3803f006e04843ab408d83ea611a040c081015e1a2c05f872506ce1dfc46392af099201fa040c0bf019e02ac04080ad05264be409d815b121a02aa03fc0ab292e0352025c05f0195006603f82ab0562017c016811b00021d6c00c81770246030cb8d84790dc24a5a00cc019005a017c155807f0236024c0fa800b011a012c3b2407f80be0aac15782b1005a00a403f8389022e5cac07f80d926f6044c2b2407f804204a403f842f005a66ca094c2ab00fe017c0168517022e13fc01088db2e361eba08bc05f0235044e08983c70d22129c4bd82cb13b633e40b7411382260e2206fc3690001017e1b9801106d2017a058d4f501fd0276065802907190236254855f0b1d013e3618755009d01a606f8cc90179017605a93f7172d00a604e837d06e600b414a83450052006403f82ab00fa152c34583672912232c46387dd24d64b6c955811d01ee1c741149265273e099ca4981e100c602c407682fd0cd603fc3488103011a1052014c11706e600b414a83450062000c0c0806900520d9c2a581290cfa04dc09c829300b904e638596e311be1c8c096c293167104a619880d515421c7438282930cce63c446f402980520cc406a8aa12a1a53e2014d26f0cfa04dc465887d0d561224014816c824702d4b4980fe823700b42148d751349045e016837308520dcc01681172e92269208bc373005a01e2088c11102ca03846a7411182ca549a086d1871f02067c81f410b803206cc23a86c2804f009c02f4109827210ba079c429172e07d431d40d1819605141c540c98236004205cc2a9017206e2062c021237d029e4ba89ec80df032c085838a80bb0354003c11d01de179438e870300ba03cc053854b06d601bc076984f000e232c07a8c8910ee0c241e197fe814f3584465887d014d01be02e80f30bca1c7433e877d119621dc43e97ff03c201bc2a580a788ca03da037c36b0d32136c09b844680bb17942cb80d3024a) (ReplayFast.packedGroup 6 0x1cb338e548013001400a857f0af20d7cbc38005036a00b4001835f0eb60afc0a2800919da01a4005c149050d0026d0f833305fa086404e400386be4be40028003001604d40fa804b002a02e4004802d036605940a2974d343e0ab404e82832339002e0018005052647dc97c801106be003c39981270026002c006801d013603340208071087d004e0078733000608cc09392f906be00b40b281b52f2207b41908013019a0fe48ce401380064be40078733046605940128091020a00b41af81b52f225bac04c81b302660d7c4d380851b423462007c00300624be43c5829300220d7c009800f005a05940da8145343e0ab4086832127ea1294027808300a604ca007c00300224be4007801d2e3a006a00ed2f9001a006e00d80048027001497c8019020a033c0f680610026109c21f81e30255004e0d981b52de20934015811a80074be48fb835f00620014bc3801d000604d40098562803b0154217401bac6e4e0a009c6990e5600a407081b9012e5d2423c814e80230d7c97c8005001200b401f974d2dd60044ba48147285e280c0dc8aab026a66ec691808e802347dc0188111000a00fc15f83010e660044002802102120e82008c233000a0afc97c803f06025e1c15681d717fe0bf48fb803102225d34016878b05261d6c0d981b50022046409a81f503721bbc0098b711b424672009c02d022e4672008d1bf019a016402780af022619cc06e4009a5f258dc97c80110092001400487350022000c1af92f923ee002c00d4011a5f20d7c8fb800b001a0044009801b80f25d246ed4013811a0012006c0052b42360c006401186be4be48fb843f00170014014837d2e3a04c4c23974903ea2692004c35f2f0e0024009800b2e660042009c00525f20d7cae7831d01fa01040b38091011500460028009006203a48fb92f900160df4b8e984703ea348a005c0310466001414992f906be002c067828901525e4407180c2801700141af8009006203a497c800b001a004408a842280230014ad0808c801b06e409a80bc80170bac21f4009801247dc97c8b2b001a002a004d1f725f215ac004800d8052050a004c56b000a0024005d1f70052001497c87c51b065d240dc813513a9002600d8b2a800b002400280fb0239001600480f90e3a0014cbf80ec800b002407c80010eb6001400583670a9608cc05080e50812006452c80ef0d064be40ad88448017001400480f900021d6c07b800b02b6005c0068563004253e446580110142039401a854b25f20002008c00500021d6c00480f7044e08cc2a5868b0022018c2ca8663324a047c0724011800208cc2a58239000a005c00480f7016e03bc01e80e5015602b4ad096b70a12203a006c0050016056c00b800901f2000407b80810abe07d407a8011002618fc119854b0d1601b4465926b003a018c00f80ef007a0034072401f8a961a2c002809302510076002800901ee16543319925010e0392009c71d0f020024000875b000a028407280f90016056c00b855f01ea134446392af27990046004800101ee08a4374400b800a002438e80f900021d6c00582270c5a0284a0180e48017002407c8013003a004400280190016157c0408177002e2ae4083401d800a00043ad82330142002407c80e508121c74a344013801203e4000875b01ee001400c80130a9608cc52c80a101de03942cb8683256e19a43ff4013801203d453880f880231fb4059400d87b202b2004c0010012518c006854b0d160d9cca1400d8e461c7407f4009800201f454c91f92ebe22d42a591c905260402003c12302ed0016002800d0166007c1d78005000203ec00680b3003e65444648007023a02ec000836b00be0484004400d80020da400e80110076009c00980d9001a032c110824d09ca00dc0bb400d800a03ec00e800d00fa1c14013837d068a0a5401d8137093a152c340856b0efa0d9c0978633119242948a48cf501a6049443d830b014d009e07d801d004d00ee07d801d005a009e004806f068a009a00ec001006200048fb8345026e0014000849d0cfa1df446392db0ed20a4c0034011800a000407d849d026e00441a2801d0012009c119836b0cfa1df446392db0ed256740034027826e152c006989702410076002800100be00b415f805d003a053400980b0803b00b402f800125f24fdc00e89a4802301f4000801101be032cb0b80271b822dac0644005800200c4002803b0a96003438e80d72ebe01f201dc001000a47dc1a2813900f9001607d8001023a499c465887d000e1c7433e813701ee00142a5836b007500360068aa281ff00c409640d7a8c62a62002cd6106ce232c002926b29c203b200ec1f50096164c00080d700120074376969300be048cb8d8271096604c200ec78b03ea012c2c980d700125a4c02f8123012206ac00e830681af07d40258295013a164c000829500160dba04ecb7100fd012eb93857f03ea1d94c7c946f05d2012a045d847246602d2044c019071901c604f8ba6809b022c044804c80d30d0c31f864704661eaa00bc0df002e4204000813b25f201a200bc01701be0fda00bc32d2b42031404e80cd107601c406280cd002d027603895a1018a105c3f0800a80e302740388000813b027400080c5082e0da49438031073e050204ec0011b02050494b40718eb64a5c1b492f90c7e191c4e887ab00e1))) (q (ReplayFast.packedGroup 4 0x4c081925700620bfccf692450065004e006835f000e000c00b8ab90219004601680d0801b001c213835f000e005c00780090006004404f800c80230d7c4d2835f1932010cb8d8b4d032a2902007c009000e000c1af8019002e050c008838d084e004c03f80652f26003a009c157002e089402b958b014602540a88d8301e100461af8007002e000c0d98ab9002253d4086401186be00440a281650366069c00c8007002e0cd43c5815b2f0e001400480030026040c92b82ff03f667b403d807f00ca122404083d30a1e131c00a8045027a0d9c93b8076802b000c1af8011003206cc00380170026040c92b8145066a0bfc07580092f0e67b40b2878b03f601ec03f808107a6143c37180bf098e01941a2815b0c9a1da445a92cd06ce1524017401386be0514003816500e9004600c80d080130044004800700060d7c0098c6b036a1b32009c14513490046004800706be0dfc00b89a506fe5d2403c400f800a01649c1400986be002400c838d036606d4026807f01aa028a004c007002e000c1af800d157204340048007000a005c1af8003001a5bac55c81b3005a0cd40ad9a1f285e00c417f80a503e211cc1908033079266ec007807305da6372007c06b0dea2e2a006c393071900261af80ca800f0024001835f03ea001409f804b0b26) (q (ReplayFast.packedGroup 3 0x8c003836900120514925800500060b2405a4009800e0da417e8009011202d4060838c80130da400180090b0a4612004d74d2dd600b4003836905fa11cc0018009157209640f680e7064240dc879847b1fee45f406d83db008e081c02d40098072032c028800c800f0da415f8003000e5bacba68147000a00fc033847300720024007974901ce46146c680cd0019003e2398005007e051c1b480031ade06dc9e980c7001b044407390f323020bcc7fb914922fa081c087400982063492003cd83246600141b492790007001c001810b0009001e062800380060d7c0038009001e00340d98165002e5e1c008833506fe) (ReplayFast.packedGroup 1 0x2000c00b80050216000c94b8239000a0da415f80f3002e07d4002875b00d25adc0054003800e1f141b48003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38541 : (runProg 6 (evenMask 217) (s38541,get4 s38541 0) p38541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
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
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h63 h64 h78 h79 h86 h90 h91 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s38541 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R Z7160 u47 47),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z4501,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5282,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2697,Z6314,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z176 1),Z3803,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1169,Z4713,Z1169,Z1169⟩,⟨Z2026,Z5523,Z2026,Z2026⟩,⟨(R u53 Z2810 53),(R Z6702 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4017 u78 78) u109 109),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u91 Z1390 91),(R Z4853 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2224,Z5721,Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z6850,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z666,Z4243,(R (R Z7790 u64 64) u128 128),Z666⟩,⟨(R u96 Z1646 96),(R Z5132 u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2491,Z6006,Z2491,Z2491⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3674,Z7194,(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z4590 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z5307,Z1931,Z1931⟩,⟨(R u53 Z2721 53),Z6402,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z249,Z3840,(R Z7458 u47 47),Z249⟩,⟨(R Z1207 u32 32),(R (R Z4764 u78 78) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,Z5555,Z2058,Z2058⟩,⟨Z2869,Z6737,Z2869,Z2869⟩⟩,⟨⟨Z493,(R Z4036 u78 78),(R (R Z7651 u64 64) u128 128),Z493⟩,⟨(R u96 Z1439 96),(R (R Z4880 u78 78) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2248,Z5796,Z2248,Z2248⟩,⟨(R u57 Z3002 57),(R Z6897 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4286 u90 90),(R (R Z7817 u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨Z1706,(R (R Z5168 u86 86) u109 109),Z1706,Z1706⟩,⟨Z2560,Z6106,Z2560,Z2560⟩,⟨Z3372,(R Z7065 u47 47),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3716,(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1084,(R Z4625 u109 109),Z1084,Z1084⟩,⟨Z1966,(R Z5358 u90 90),Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z6510,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z330,Z3879,(R Z7498 u47 47),Z330⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4787 u78 78) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2080,Z5574,Z2080,Z2080⟩,⟨(R Z2909 u128 128),Z6774,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4142 u86 86),(R (R Z7696 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1498,(R Z4901 u78 78),Z1498,Z1498⟩,⟨(R Z2292 u106 106),(R Z5826 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3076,Z6934,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z845 65),Z4374,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1788,(R Z5190 u86 86),Z1788,Z1788⟩,⟨Z2611,Z6170,Z2611,Z2611⟩,⟨Z3458,Z7085,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3762,(R Z7350 u47 47),(R u68 Z160 68)⟩,⟨Z1146,Z4660,Z1146,Z1146⟩,⟨(R Z1998 u47 47),(R (R Z5394 u90 90) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2759 53),Z6646,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3982 u78 78),Z7524,(R u68 Z366 68)⟩,⟨Z1313,(R Z4821 u78 78),Z1313,Z1313⟩,⟨(R (R u42 Z2158 42) u46 46),Z5676,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u121 Z2932 121),Z6801,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z609,(R Z4181 u86 86),(R (R Z7740 u64 64) u128 128),Z609⟩,⟨(R u15 Z1567 15),(R (R Z5082 u86 86) u90 90),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5858,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6991 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z917,Z4469,Z917,Z917⟩,⟨(R u4 Z1827 4),Z5231,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z6254,Z2667,Z2667⟩,⟨Z3534,(R Z7125 u47 47),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z4518,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R Z5287 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2701,Z6330,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z202 65),Z3809,(R (R Z7410 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1176,Z4722,Z1176,Z1176⟩,⟨Z2030,Z5527,Z2030,Z2030⟩,⟨(R u63 (R u53 Z2820 53) 63),(R (R Z6710 u64 64) u128 128),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4021 u78 78),(R Z7585 u47 47),(R u65 Z430 65)⟩,⟨Z1394,(R Z4857 u78 78),Z1394,Z1394⟩,⟨Z2233,(R Z5729 u109 109),Z2233,Z2233⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z6860 u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4258 u90 90),(R (R Z7796 u64 64) u128 128),(R Z677 u46 46)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5136 u86 86),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2501 u128 128),(R (R Z6026 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3331,Z7048,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7200,(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z4604,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1948 u46 46),(R Z5331 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2726 53),Z6426,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3859,(R (R Z7467 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R Z4770 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2064,(R Z5560 u109 109),Z2064,Z2064⟩,⟨(R Z2881 u64 64),Z6742,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4040 u78 78),(R (R Z7666 u64 64) u128 128),(R u91 Z529 91)⟩,⟨(R Z1469 u61 61),(R Z4885 u78 78),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u42 Z2258 42),Z5808,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z3027 121),Z6902,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4293 u90 90),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u15 Z759 15)⟩,⟨(R u42 Z1726 42),(R Z5174 u86 86),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2583,Z6130,Z2583,Z2583⟩,⟨Z3382,Z7071,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,Z7301,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1091,(R Z4630 u109 109),Z1091,Z1091⟩,⟨Z1970,(R Z5370 u90 90),Z1970,Z1970⟩,⟨(R u117 Z2747 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,Z7504,(R u4 Z335 4)⟩,⟨Z1290,(R (R Z4792 u78 78) u90 90),Z1290,Z1290⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5581,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2916 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4147 u86 86),(R (R Z7704 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1506,(R Z5064 u86 86),Z1506,Z1506⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5833 u109 109),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3094,(R Z6942 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z864,(R Z4391 u109 109),Z864,Z864⟩,⟨Z1799,(R Z5201 u90 90),Z1799,Z1799⟩,⟨Z2635,Z6206,Z2635,Z2635⟩,⟨Z3469,(R Z7091 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,(R Z7359 u47 47),(R u68 Z164 68)⟩,⟨Z1154,Z4678,Z1154,Z1154⟩,⟨Z2008,(R Z5399 u90 90),Z2008,Z2008⟩,⟨(R u53 Z2763 53),(R Z6662 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3986 u78 78) u90 90),(R (R Z7530 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u91 Z1373 91),(R Z4838 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2189,(R Z5683 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z6826 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4198,(R (R Z7753 u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5103 u86 86),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5866,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7006 u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R Z941 u27 27),Z4480,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1834 4),(R Z5250 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2674,Z6274,Z2674,Z2674⟩,⟨Z3546,Z7132,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7179,(R u1 Z17 1)⟩,⟨(R u4 Z990 4),Z4534,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z5294,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2709,Z6350,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z212 65),Z3828,Z7439,(R u65 Z212 65)⟩,⟨Z1180,(R (R Z4754 u78 78) u86 86),Z1180,Z1180⟩,⟨Z2044,Z5535,Z2044,Z2044⟩,⟨(R u117 Z2835 117),Z6722,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u42 Z453 42),(R Z4028 u78 78),(R (R Z7604 u64 64) u128 128),(R u42 Z453 42)⟩,⟨(R Z1418 u27 27),(R Z4871 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2237,Z5747,Z2237,Z2237⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z6873 u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4270 u90 90),Z7806,(R u15 Z708 15)⟩,⟨Z1659,(R (R Z5157 u86 86) u109 109),Z1659,Z1659⟩,⟨(R Z2505 u128 128),Z6042,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3339,Z7054,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R Z7261 u46 46),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z4609,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,(R Z5335 u90 90),Z1954,Z1954⟩,⟨(R u53 Z2732 53),Z6450,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z3866,(R (R Z7478 u64 64) u128 128),Z281⟩,⟨(R u96 Z1228 96),(R (R Z4776 u78 78) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2070,(R Z5564 u109 109),Z2070,Z2070⟩,⟨Z2895,Z6746,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),(R Z4044 u78 78),(R (R Z7677 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1473 u61 61),(R Z4890 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2275,(R Z5817 u109 109),Z2275,Z2275⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6914 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4299 u90 90),(R (R Z7837 u46 46) u47 47),(R Z784 u32 32)⟩,⟨(R Z1760 u106 106),(R Z5179 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2600,Z6150,Z2600,Z2600⟩,⟨Z3417,Z7076,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,Z7305,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R Z4635 u109 109),Z1098,Z1098⟩,⟨Z1974,(R Z5384 u90 90),Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3910 u90 90),(R (R Z7511 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1296,(R (R Z4796 u78 78) u90 90),Z1296,Z1296⟩,⟨(R u57 Z2095 57),(R Z5655 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z6787,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4166 u86 86),(R (R Z7726 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1510,(R Z5070 u86 86),Z1510,Z1510⟩,⟨Z2388,Z5843,Z2388,Z2388⟩,⟨(R Z3101 u128 128),Z6952,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z877,Z4398,Z877,Z877⟩,⟨Z1813,(R Z5206 u90 90),Z1813,Z1813⟩,⟨Z2646,Z6226,Z2646,Z2646⟩,⟨Z3486,Z7107,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3784,(R Z7367 u47 47),(R u68 Z168 68)⟩,⟨Z1158,Z4682,Z1158,Z1158⟩,⟨Z2013,(R Z5404 u90 90),Z2013,Z2013⟩,⟨(R u117 Z2784 117),Z6682,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z384,(R Z3995 u78 78),Z7537,Z384⟩,⟨(R u91 Z1379 91),(R Z4843 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2212 u47 47),Z5689,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2940 121),Z6832,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z653,Z4218,(R Z7759 u46 46),Z653⟩,⟨(R u96 Z1633 96),(R Z5109 u86 86),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5962,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3204,Z7017,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z952 91),Z4486,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1848 68),Z5256,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2679,Z6286,Z2679,Z2679⟩,⟨Z3563,(R (R Z7136 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z7186,(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z4542,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1919 u109 109),Z5300,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2715,Z6378,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R Z7450 u47 47),(R u65 Z219 65)⟩,⟨Z1189,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1189,Z1189⟩,⟨Z2053,Z5540,Z2053,Z2053⟩,⟨(R u117 Z2848 117),Z6732,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4032 u78 78),(R (R Z7642 u64 64) u128 128),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z4876 u78 78) u109 109),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2241,(R Z5790 u109 109),Z2241,Z2241⟩,⟨(R (R Z2998 u90 90) u106 106),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4282 u90 90) u109 109),(R (R Z7811 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R u65 Z1692 65),(R Z5162 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6082,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3353,Z7060,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3710,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4614,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,(R Z5354 u90 90),Z1961,Z1961⟩,⟨(R u117 Z2738 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z317,Z3875,(R (R (R Z7487 u47 47) u64 64) u128 128),Z317⟩,⟨(R u57 Z1244 57),(R Z4780 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2076,Z5569,Z2076,Z2076⟩,⟨Z2904,Z6768,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4128 u86 86) u90 90),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1487,(R Z4895 u78 78),Z1487,Z1487⟩,⟨Z2287,(R Z5821 u109 109),Z2287,Z2287⟩,⟨Z3072,Z6924,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),(R Z4304 u90 90),(R (R Z7843 u46 46) u47 47),(R u1 Z814 1)⟩,⟨(R Z1764 u106 106),(R Z5184 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2607,Z6162,Z2607,Z2607⟩,⟨Z3428,Z7080,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3758,(R (R Z7319 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1129,(R Z4642 u109 109),Z1129,Z1129⟩,⟨Z1978,(R (R Z5390 u90 90) u109 109),Z1978,Z1978⟩,⟨(R u53 Z2755 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3977 u78 78) u86 86),(R Z7519 u47 47),(R u4 Z352 4)⟩,⟨Z1305,(R Z4817 u78 78),Z1305,Z1305⟩,⟨(R u42 Z2138 42),(R Z5672 u109 109),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2928 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z595,(R Z4171 u86 86),Z7733,Z595⟩,⟨Z1520,(R (R Z5077 u86 86) u90 90),Z1520,Z1520⟩,⟨(R (R Z2398 u78 78) u109 109),Z5850,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6976,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z913 u86 86),Z4409,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1817,(R Z5227 u109 109),Z1817,Z1817⟩,⟨Z2660,Z6238,Z2660,Z2660⟩,⟨Z3527,(R (R Z7117 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3793,(R Z7389 u47 47),(R u68 Z172 68)⟩,⟨Z1163,Z4694,Z1163,Z1163⟩,⟨Z2021,(R Z5410 u90 90),Z2021,Z2021⟩,⟨Z2806,(R (R Z6690 u46 46) u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z402 1),(R Z4003 u78 78),(R Z7549 u47 47),(R u1 Z402 1)⟩,⟨(R u91 Z1386 91),(R Z4847 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2219,Z5698,Z2219,Z2219⟩,⟨(R u121 Z2944 121),Z6840,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z658,Z4237,(R (R (R Z7767 u47 47) u64 64) u128 128),Z658⟩,⟨(R u96 Z1638 96),(R Z5113 u86 86),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2484,Z5978,Z2484,Z2484⟩,⟨(R Z3208 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u91 Z961 91),Z4496,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1857 68),Z5265,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2691,Z6294,Z2691,Z2691⟩,⟨Z3570,(R Z7148 u46 46),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R (R Z7162 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),Z4502,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z5283,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,Z6318,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z180 1),Z3805,(R (R Z7397 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1172,Z4714,Z1172,Z1172⟩,⟨Z2027,(R Z5524 u109 109),Z2027,Z2027⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4018 u78 78) u109 109),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u91 Z1391 91),(R Z4854 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2225,Z5722,Z2225,Z2225⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z6852 u46 46),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z669,Z4245,(R (R Z7791 u46 46) u47 47),Z669⟩,⟨(R u96 Z1649 96),(R Z5133 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,Z6010,Z2493,Z2493⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7036 u64 64) u128 128),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,Z7197,(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z4594,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z5308,Z1937,Z1937⟩,⟨(R u53 Z2722 53),Z6414,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z250,Z3841,Z7459,Z250⟩,⟨(R Z1208 u32 32),(R (R Z4765 u78 78) u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2059,Z5556,Z2059,Z2059⟩,⟨Z2871,Z6738,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z500 15),(R Z4037 u78 78),(R Z7657 u47 47),(R u15 Z500 15)⟩,⟨Z1447,(R (R Z4881 u78 78) u109 109),Z1447,Z1447⟩,⟨(R u42 Z2253 42),Z5797,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z6898 u47 47),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4289 u90 90),(R (R Z7822 u64 64) u128 128),(R (R u15 Z729 15) u47 47)⟩,⟨Z1712,(R (R Z5169 u86 86) u109 109),Z1712,Z1712⟩,⟨Z2576,Z6110,Z2576,Z2576⟩,⟨Z3373,Z7066,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,Z7297,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z4626 u109 109),Z1087,Z1087⟩,⟨Z1967,(R Z5359 u90 90),Z1967,Z1967⟩,⟨(R u117 Z2743 117),Z6514,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3880,Z7501,(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4788 u78 78) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2081,Z5577,Z2081,Z2081⟩,⟨(R Z2910 u128 128),(R Z6775 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4143 u86 86),Z7699,(R u4 Z566 4)⟩,⟨Z1499,(R (R Z5057 u86 86) u90 90),Z1499,Z1499⟩,⟨Z2293,(R Z5828 u109 109),Z2293,Z2293⟩,⟨Z3086,Z6937,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z849 65),Z4377,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1789,(R Z5194 u90 90),Z1789,Z1789⟩,⟨Z2613,Z6174,Z2613,Z2613⟩,⟨Z3462,Z7086,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3763,(R (R Z7352 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1151,Z4666,Z1151,Z1151⟩,⟨(R Z2001 u47 47),(R (R Z5395 u90 90) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2760 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3983 u78 78),(R Z7527 u46 46),(R u68 Z367 68)⟩,⟨Z1314,(R Z4822 u78 78),Z1314,Z1314⟩,⟨(R (R u42 Z2159 42) u46 46),Z5677,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 Z2933 121),(R Z6802 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4182 u86 86),(R Z7744 u46 46),(R u15 Z615 15)⟩,⟨(R u63 Z1568 63),(R (R Z5084 u86 86) u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5860,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6998 u47 47),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z930,Z4470,Z930,Z930⟩,⟨(R u4 Z1828 4),Z5232,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,Z6266,Z2668,Z2668⟩,⟨Z3536,(R (R Z7127 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4522 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R Z5288 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2703,(R Z6334 u46 46),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z206 65),Z3823,Z7428,(R u65 Z206 65)⟩,⟨Z1177,Z4723,Z1177,Z1177⟩,⟨Z2032,Z5528,Z2032,Z2032⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6716,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4022 u78 78),(R (R Z7587 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1409,(R (R Z4868 u78 78) u109 109),Z1409,Z1409⟩,⟨Z2234,(R Z5730 u109 109),Z2234,Z2234⟩,⟨(R u57 Z2953 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4265 u90 90),(R (R Z7802 u64 64) u128 128),(R Z678 u46 46)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5140 u86 86) u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2502,Z6030,Z2502,Z2502⟩,⟨Z3333,(R Z7050 u47 47),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R (R Z7201 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z4605,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1949 u46 46),(R (R Z5332 u90 90) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2728 53),Z6430,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3860,(R Z7470 u46 46),(R Z277 u86 86)⟩,⟨(R u96 Z1217 96),(R Z4772 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2065,(R Z5561 u109 109),Z2065,Z2065⟩,⟨(R Z2883 u64 64),Z6743,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4041 u78 78),(R Z7670 u47 47),(R u91 Z535 91)⟩,⟨(R Z1470 u61 61),(R Z4886 u78 78),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2267,Z5811,Z2267,Z2267⟩,⟨(R u121 Z3028 121),Z6908,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4294 u90 90),(R (R Z7832 u64 64) u128 128),(R u15 Z760 15)⟩,⟨(R u42 Z1729 42),(R Z5175 u86 86),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2585,Z6134,Z2585,Z2585⟩,⟨Z3385,Z7072,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,Z7302,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1092,(R Z4632 u109 109),Z1092,Z1092⟩,⟨Z1971,(R Z5371 u90 90),Z1971,Z1971⟩,⟨(R u117 Z2748 117),Z6550,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,(R Z7508 u46 46),(R u4 Z339 4)⟩,⟨Z1291,(R (R Z4793 u78 78) u90 90),Z1291,Z1291⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5582,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2917 57),Z6783,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4154 u86 86),(R (R Z7711 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1507,(R (R Z5065 u86 86) u109 109),Z1507,Z1507⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5835 u109 109),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3098,(R Z6943 u47 47),Z3098,Z3098⟩⟩,⟨⟨Z869,(R Z4392 u109 109),Z869,Z869⟩,⟨Z1802,(R Z5202 u90 90),Z1802,Z1802⟩,⟨Z2636,Z6210,Z2636,Z2636⟩,⟨Z3470,(R Z7092 u47 47),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,Z7360,(R u68 Z165 68)⟩,⟨Z1155,Z4679,Z1155,Z1155⟩,⟨Z2010,(R Z5400 u90 90),Z2010,Z2010⟩,⟨(R u117 Z2780 117),Z6666,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3988 u78 78) u90 90),Z7533,(R u68 Z377 68)⟩,⟨(R u91 Z1375 91),(R Z4840 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2191,(R Z5684 u109 109),Z2191,Z2191⟩,⟨(R u121 Z2937 121),Z6827,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4199,(R Z7755 u46 46),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1581 96),(R Z5106 u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2454,Z5869,Z2454,Z2454⟩,⟨Z3201,(R (R Z7008 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R Z942 u27 27),(R Z4481 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1836 4),Z5252,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2675,(R Z6278 u46 46),Z2675,Z2675⟩,⟨Z3547,(R Z7133 u46 46),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7180,(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z4537,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z5295,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2710,Z6354,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R Z7441 u47 47),(R u65 Z213 65)⟩,⟨Z1181,(R (R Z4756 u78 78) u86 86),Z1181,Z1181⟩,⟨Z2047,Z5537,Z2047,Z2047⟩,⟨(R u117 Z2836 117),Z6725,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4029 u78 78),Z7633,(R u42 Z456 42)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4872 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2238,Z5748,Z2238,Z2238⟩,⟨(R u121 Z2973 121),(R Z6874 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4277 u90 90),(R (R Z7807 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),(R Z5158 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),Z6050,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3341,Z7057,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7262 u47 47),Z35⟩,⟨(R u117 Z1064 117),Z4610,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,(R Z5336 u90 90),Z1955,Z1955⟩,⟨(R u53 Z2735 53),Z6453,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3868,(R (R Z7482 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R Z1231 u86 86),(R Z4777 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2071,Z5566,Z2071,Z2071⟩,⟨Z2897,(R (R Z6747 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z551 4),(R Z4122 u86 86),(R Z7678 u46 46),(R u4 Z551 4)⟩,⟨Z1476,(R Z4891 u78 78),Z1476,Z1476⟩,⟨Z2276,(R Z5818 u109 109),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4301 u90 90),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u96 Z803 96)⟩,⟨Z1761,(R Z5180 u86 86),Z1761,Z1761⟩,⟨Z2601,(R Z6154 u46 46),Z2601,Z2601⟩,⟨Z3418,Z7077,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R (R Z7306 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R Z4637 u109 109),Z1100,Z1100⟩,⟨Z1975,(R Z5386 u90 90),Z1975,Z1975⟩,⟨(R u117 Z2752 117),Z6578,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3930,Z7513,(R u4 Z346 4)⟩,⟨Z1299,(R (R Z4797 u78 78) u90 90),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z5659,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z6788,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4168 u86 86),(R Z7728 u46 46),(R u68 Z589 68)⟩,⟨Z1517,(R Z5071 u86 86),Z1517,Z1517⟩,⟨(R (R Z2395 u106 106) u109 109),Z5844,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3102,(R Z6956 u47 47),Z3102,Z3102⟩⟩,⟨⟨Z879,Z4405,Z879,Z879⟩,⟨Z1814,Z5223,Z1814,Z1814⟩,⟨Z2648,(R (R Z6230 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3498,Z7108,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3786,Z7368,(R u68 Z169 68)⟩,⟨Z1160,Z4683,Z1160,Z1160⟩,⟨Z2014,(R Z5405 u90 90),Z2014,Z2014⟩,⟨(R u117 Z2785 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3996 u78 78),(R (R Z7538 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u91 Z1381 91),(R Z4844 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2215 u47 47),Z5693,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2941 121),(R Z6836 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z654,(R Z4222 u109 109),(R (R Z7762 u64 64) u128 128),Z654⟩,⟨(R u96 Z1634 96),(R Z5110 u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5966,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3205 u128 128),(R Z7018 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u91 Z954 91),Z4489,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1851 68),(R Z5260 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2683,(R (R Z6289 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3566,(R Z7141 u46 46),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R (R Z7187 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z4545,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z5303,Z1924,Z1924⟩,⟨Z2716,Z6382,Z2716,Z2716⟩⟩,⟨⟨Z225,Z3835,Z7451,Z225⟩,⟨Z1195,(R (R Z4761 u78 78) u86 86),Z1195,Z1195⟩,⟨Z2055,(R Z5551 u109 109),Z2055,Z2055⟩,⟨(R Z2857 u127 127),Z6733,(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4033 u78 78),Z7644,(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z4877 u78 78) u109 109),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2242,(R Z5792 u109 109),Z2242,Z2242⟩,⟨Z2999,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4283 u90 90) u109 109),(R (R Z7812 u46 46) u47 47),(R u15 Z717 15)⟩,⟨(R u65 Z1694 65),(R (R Z5165 u86 86) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6094,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,Z7062,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3712,(R (R Z7287 u46 46) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4621 u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1963,(R (R Z5355 u90 90) u109 109),Z1963,Z1963⟩,⟨(R u117 Z2739 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z323,Z3876,(R (R Z7488 u64 64) u128 128),Z323⟩,⟨(R u57 Z1245 57),(R Z4781 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2077,Z5570,Z2077,Z2077⟩,⟨(R Z2906 u128 128),Z6769,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4133 u86 86),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1495,(R Z4896 u78 78),Z1495,Z1495⟩,⟨(R Z2289 u106 106),(R Z5823 u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3073 u64 64),(R Z6928 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z833,(R Z4305 u90 90),(R (R (R Z7845 u46 46) u64 64) u128 128),Z833⟩,⟨Z1765,(R Z5185 u86 86),Z1765,Z1765⟩,⟨Z2608,(R (R Z6165 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3451,(R (R Z7081 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3759,(R Z7340 u47 47),(R u4 Z151 4)⟩,⟨Z1134,(R Z4643 u109 109),Z1134,Z1134⟩,⟨Z1984,(R (R Z5391 u90 90) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z6630,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3978 u78 78) u86 86),(R (R Z7521 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1310,(R (R Z4818 u78 78) u109 109),Z1310,Z1310⟩,⟨(R u42 Z2145 42),Z5673,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6796,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z599,(R Z4174 u86 86),(R Z7737 u46 46),Z599⟩,⟨(R u96 Z1530 96),(R (R Z5079 u86 86) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5854,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z914 u90 90),Z4410,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1818,Z5228,Z1818,Z1818⟩,⟨Z2661,Z6242,Z2661,Z2661⟩,⟨Z3530,Z7118,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3799,(R (R Z7391 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1164,Z4696,Z1164,Z1164⟩,⟨Z2023,(R Z5412 u90 90),Z2023,Z2023⟩,⟨(R u53 Z2807 53),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4004 u78 78),(R Z7554 u47 47),(R u65 Z415 65)⟩,⟨(R u91 Z1387 91),(R Z4850 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2220,Z5699,Z2220,Z2220⟩,⟨(R u121 Z2945 121),(R Z6844 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z660,Z4238,(R (R Z7768 u64 64) u128 128),Z660⟩,⟨(R u96 Z1640 96),(R Z5127 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2485,Z5986,Z2485,Z2485⟩,⟨Z3209,(R (R Z7030 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z966,Z4497,Z966,Z966⟩,⟨(R u68 Z1859 68),Z5266,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2692,Z6298,Z2692,Z2692⟩,⟨Z3581,(R Z7149 u47 47),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R (R Z7166 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u4 Z980 4),Z4505,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z5285 u109 109),Z1871,Z1871⟩,⟨Z2699,Z6322,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z181 1),Z3806,Z7401,(R u1 Z181 1)⟩,⟨Z1174,Z4715,Z1174,Z1174⟩,⟨Z2028,Z5525,Z2028,Z2028⟩,⟨(R u53 Z2818 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4019 u78 78) u109 109),(R (R Z7566 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u91 Z1392 91),(R Z4855 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2228,(R Z5726 u109 109),Z2228,Z2228⟩,⟨(R u57 Z2950 57),(R Z6853 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4246,(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z675 u46 46)⟩,⟨(R u96 Z1653 96),(R Z5134 u86 86),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2495,(R Z6018 u47 47),Z2495,Z2495⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7038,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R Z7198 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z4598,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),Z5310,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2724 53),Z6418,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z251,Z3854,(R (R Z7460 u64 64) u128 128),Z251⟩,⟨(R u96 Z1213 96),(R (R Z4766 u78 78) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2061,Z5557,Z2061,Z2061⟩,⟨Z2878,Z6739,Z2878,Z2878⟩⟩,⟨⟨(R Z517 u27 27),(R Z4038 u78 78),(R (R Z7659 u64 64) u128 128),(R Z517 u27 27)⟩,⟨Z1450,(R Z4883 u78 78),Z1450,Z1450⟩,⟨(R u42 Z2254 42),Z5799,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R (R Z6900 u64 64) u128 128),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4290 u90 90),(R (R Z7827 u46 46) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u42 Z1720 42),(R (R Z5170 u86 86) u109 109),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2581,Z6122,Z2581,Z2581⟩,⟨Z3375,(R (R Z7067 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,Z7298,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z4628 u109 109),Z1088,Z1088⟩,⟨Z1968,(R Z5360 u90 90),Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R Z6522 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3881,Z7502,(R Z333 u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z4790 u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2082,Z5578,Z2082,Z2082⟩,⟨(R Z2911 u128 128),(R Z6776 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4144 u86 86),(R Z7701 u46 46),(R u68 Z574 68)⟩,⟨Z1500,(R Z5059 u86 86),Z1500,Z1500⟩,⟨(R Z2294 u106 106),(R Z5829 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3092,Z6938,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z851 65),Z4386,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1793,(R Z5196 u90 90),Z1793,Z1793⟩,⟨Z2623,Z6178,Z2623,Z2623⟩,⟨Z3465,Z7087,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3775,Z7353,(R u68 Z162 68)⟩,⟨Z1152,Z4674,Z1152,Z1152⟩,⟨(R Z2003 u47 47),(R Z5397 u90 90),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2761 53),Z6654,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3984 u78 78),(R Z7528 u47 47),(R u68 Z371 68)⟩,⟨(R u91 Z1370 91),(R Z4823 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R u42 Z2161 42) u46 46),Z5678,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 Z2934 121),(R Z6803 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4190 u90 90),Z7746,(R (R Z646 u78 78) u79 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5085 u86 86) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5863,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7000 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z938 u27 27),Z4472,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1831 4),Z5233,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,Z6269,Z2671,Z2671⟩,⟨Z3540,Z7128,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R (R Z7172 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),Z4526,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),(R Z5289 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2704,(R Z6338 u47 47),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R Z7431 u47 47),(R u65 Z207 65)⟩,⟨Z1178,(R (R Z4751 u78 78) u86 86),Z1178,Z1178⟩,⟨Z2033,Z5529,Z2033,Z2033⟩,⟨(R u53 Z2822 53),Z6717,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,(R Z4024 u78 78),(R Z7594 u47 47),Z436⟩,⟨Z1410,(R Z4869 u78 78),Z1410,Z1410⟩,⟨Z2235,Z5735,Z2235,Z2235⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6866 u47 47),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4266 u90 90),Z7803,(R u15 Z706 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5144 u86 86),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2503 u128 128),Z6034,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3335,(R (R Z7052 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R (R Z7237 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),Z4606,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1950 u46 46),(R Z5333 u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2729 53),Z6442,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3861,(R Z7475 u46 46),(R (R Z279 u78 78) u86 86)⟩,⟨Z1218,(R Z4773 u78 78),Z1218,Z1218⟩,⟨Z2066,(R Z5562 u109 109),Z2066,Z2066⟩,⟨Z2891,(R Z6744 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R Z541 u79 79),(R Z4042 u78 78),(R (R Z7672 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R Z1471 u61 61),(R Z4887 u78 78),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2273,Z5812,Z2273,Z2273⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6909,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4297 u90 90),Z7835,(R u15 Z762 15)⟩,⟨Z1735,(R Z5176 u86 86),Z1735,Z1735⟩,⟨Z2598,Z6142,Z2598,Z2598⟩,⟨Z3413,Z7073,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R Z7303 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z4633 u109 109),Z1093,Z1093⟩,⟨Z1972,(R (R Z5382 u90 90) u109 109),Z1972,Z1972⟩,⟨(R u117 Z2749 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3885,(R Z7509 u47 47),(R u4 Z340 4)⟩,⟨Z1293,(R (R Z4794 u78 78) u90 90),Z1293,Z1293⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5584,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2918 57),Z6784,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4157 u86 86) u109 109),(R Z7715 u47 47),(R u68 Z583 68)⟩,⟨Z1508,(R Z5067 u86 86),Z1508,Z1508⟩,⟨(R (R Z2320 u46 46) u61 61),Z5838,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3099 u128 128),(R (R Z6945 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z873,Z4393,Z873,Z873⟩,⟨Z1805,(R Z5204 u90 90),Z1805,Z1805⟩,⟨Z2639,Z6214,Z2639,Z2639⟩,⟨Z3471,Z7093,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3782,(R (R Z7361 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1156,Z4680,Z1156,Z1156⟩,⟨Z2011,(R Z5401 u90 90),Z2011,Z2011⟩,⟨(R u117 Z2781 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3993 u78 78),(R Z7535 u46 46),(R u68 Z378 68)⟩,⟨(R u91 Z1377 91),(R (R Z4841 u78 78) u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2198,Z5687,Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4206,(R Z7756 u47 47),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5107 u86 86) u109 109),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2472,Z5954,Z2472,Z2472⟩,⟨Z3202,Z7009,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z948 91),(R Z4482 u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1837 4),Z5254,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,(R Z6282 u47 47),Z2677,Z2677⟩,⟨Z3548,(R Z7134 u47 47),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7184 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z4538,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z5296,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2713,Z6358,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R (R Z7443 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1182,(R (R Z4757 u78 78) u86 86),Z1182,Z1182⟩,⟨Z2050,Z5538,Z2050,Z2050⟩,⟨(R u117 Z2844 117),(R Z6727 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u42 Z459 42),(R Z4030 u78 78),(R Z7639 u46 46),(R u42 Z459 42)⟩,⟨(R Z1420 u32 32),(R Z4873 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2239,Z5750,Z2239,Z2239⟩,⟨(R u121 Z2974 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4278 u90 90),(R Z7809 u47 47),(R u15 Z711 15)⟩,⟨(R u1 Z1674 1),(R Z5160 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6074,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,Z7058,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3707,Z7263,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z4612,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,(R Z5337 u90 90),Z1957,Z1957⟩,⟨(R (R u53 Z2736 53) u61 61),Z6486,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z304,Z3873,(R (R Z7483 u46 46) u47 47),Z304⟩,⟨Z1235,(R Z4778 u78 78),Z1235,Z1235⟩,⟨Z2072,Z5567,Z2072,Z2072⟩,⟨Z2898,(R Z6760 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4125 u86 86) u90 90),(R (R Z7681 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1479,(R Z4892 u78 78),Z1479,Z1479⟩,⟨Z2278,(R Z5819 u109 109),Z2278,Z2278⟩,⟨Z3052,Z6917,Z3052,Z3052⟩⟩,⟨⟨(R u96 Z804 96),(R Z4302 u90 90),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R Z1762 u106 106),(R Z5181 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,(R Z6157 u47 47),Z2602,Z2602⟩,⟨Z3422,(R Z7078 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3741,Z7310,(R u4 Z148 4)⟩,⟨Z1101,(R Z4638 u109 109),Z1101,Z1101⟩,⟨Z1976,(R Z5387 u90 90),Z1976,Z1976⟩,⟨Z2753,(R Z6590 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3959,Z7514,(R u4 Z347 4)⟩,⟨Z1300,(R Z4814 u78 78),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z5660,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),(R Z6789 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4169 u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1518,(R (R Z5074 u86 86) u90 90),Z1518,Z1518⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5845,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3103 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z882,Z4406,Z882,Z882⟩,⟨Z1815,Z5224,Z1815,Z1815⟩,⟨Z2649,(R (R Z6232 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3505,(R Z7114 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3787,(R (R Z7369 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1161,Z4685,Z1161,Z1161⟩,⟨Z2018,(R Z5408 u90 90),Z2018,Z2018⟩,⟨(R u117 Z2787 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4001 u78 78),(R Z7542 u46 46),(R u1 Z392 1)⟩,⟨(R u91 Z1384 91),(R Z4845 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2216,Z5694,Z2216,Z2216⟩,⟨(R u121 Z2942 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z655,Z4230,(R (R Z7763 u46 46) u47 47),Z655⟩,⟨(R u96 Z1635 96),(R Z5111 u86 86),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2481,Z5970,Z2481,Z2481⟩,⟨(R Z3206 u128 128),Z7020,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z956,Z4490,Z956,Z956⟩,⟨(R u68 Z1853 68),Z5263,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,(R (R Z6290 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3568,(R Z7142 u47 47),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7191,(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z4546,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1925,Z5304,Z1925,Z1925⟩,⟨Z2717,Z6394,Z2717,Z2717⟩⟩,⟨⟨Z228,Z3837,(R (R Z7452 u64 64) u128 128),Z228⟩,⟨Z1198,(R (R Z4762 u78 78) u86 86),Z1198,Z1198⟩,⟨Z2056,Z5552,Z2056,Z2056⟩,⟨Z2859,Z6734,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4034 u78 78),(R Z7649 u47 47),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1429 91),(R (R Z4878 u78 78) u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u42 Z2243 42),(R Z5793 u109 109),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 (R u57 Z3000 57) 63),(R (R Z6883 u64 64) u128 128),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4284 u90 90) u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u15 Z719 15)⟩,⟨(R u65 Z1698 65),(R (R Z5166 u86 86) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,Z7063,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3713,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1079,(R Z4622 u109 109),Z1079,Z1079⟩,⟨Z1964,(R Z5356 u90 90),Z1964,Z1964⟩,⟨(R u117 Z2740 117),Z6498,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3877,Z7491,(R Z328 u79 79)⟩,⟨(R u57 Z1254 57),(R Z4782 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2078,Z5572,Z2078,Z2078⟩,⟨(R Z2907 u128 128),Z6770,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4134 u86 86),(R (R Z7687 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1496,(R Z4898 u78 78),Z1496,Z1496⟩,⟨(R Z2290 u106 106),(R Z5824 u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3074 u64 64),(R Z6929 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4306 u90 90),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1782,(R Z5187 u86 86),Z1782,Z1782⟩,⟨Z2609,(R (R Z6166 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3454,Z7082,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3760,(R (R Z7342 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1135,Z4654,Z1135,Z1135⟩,⟨Z1990,(R (R Z5392 u90 90) u109 109),Z1990,Z1990⟩,⟨(R u53 Z2757 53),Z6634,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3980 u78 78) u86 86),Z7522,(R u68 Z361 68)⟩,⟨Z1311,(R Z4819 u78 78),Z1311,Z1311⟩,⟨(R u42 Z2151 42),Z5674,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2930 121),Z6797,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4177 u86 86),(R Z7738 u47 47),(R u15 Z602 15)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z5080 u86 86) u90 90) u109 109),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5855,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3158,Z6985,Z3158,Z3158⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4413,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u4 Z1822 4),Z5229,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6246,Z2665,Z2665⟩,⟨Z3531,Z7119,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3800,(R (R Z7392 u46 46) u47 47),(R u68 Z174 68)⟩,⟨Z1165,Z4698,Z1165,Z1165⟩,⟨Z2024,(R Z5413 u90 90),Z2024,Z2024⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4008 u78 78),(R (R Z7560 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u91 Z1388 91),(R (R Z4851 u78 78) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2221,Z5700,Z2221,Z2221⟩,⟨Z2946,(R Z6845 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z663,Z4239,(R (R Z7786 u64 64) u128 128),Z663⟩,⟨(R u96 Z1643 96),(R Z5129 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2487,Z5994,Z2487,Z2487⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7031 u46 46) u47 47),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z970,Z4498,Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z5277 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2693,Z6302,Z2693,Z2693⟩,⟨Z3582,(R (R Z7151 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R (R Z7167 u46 46) u47 47),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z4506,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z5286 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,Z6326,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z182 1),Z3808,(R Z7408 u47 47),(R u1 Z182 1)⟩,⟨Z1175,Z4721,Z1175,Z1175⟩,⟨Z2029,Z5526,Z2029,Z2029⟩,⟨(R u53 Z2819 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4020 u78 78) u109 109),(R (R Z7577 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),(R Z4856 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2230,(R Z5728 u109 109),Z2230,Z2230⟩,⟨(R u57 Z2951 57),(R (R Z6855 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4257 u90 90),(R (R (R Z7795 u47 47) u64 64) u128 128),(R Z676 u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5135 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2498,Z6022,Z2498,Z2498⟩,⟨Z3317,Z7042,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R Z7199 u47 47),(R u65 Z29 65)⟩,⟨Z1023,Z4600,Z1023,Z1023⟩,⟨(R Z1946 u46 46),(R Z5328 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2725 53),Z6422,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z258,Z3858,(R Z7465 u47 47),Z258⟩,⟨Z1215,(R (R Z4768 u78 78) u90 90),Z1215,Z1215⟩,⟨Z2062,(R Z5559 u109 109),Z2062,Z2062⟩,⟨(R Z2880 u64 64),Z6740,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z523,(R Z4039 u78 78),(R Z7663 u46 46),Z523⟩,⟨Z1459,(R Z4884 u78 78),Z1459,Z1459⟩,⟨(R u42 Z2255 42),Z5803,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3013 57),Z6901,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,(R Z4291 u90 90),(R (R (R Z7829 u46 46) u64 64) u128 128),Z758⟩,⟨(R u42 Z1723 42),(R Z5172 u86 86),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2582,Z6126,Z2582,Z2582⟩,⟨Z3376,Z7068,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,Z7299,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R Z4629 u109 109),Z1090,Z1090⟩,⟨Z1969,(R (R Z5365 u90 90) u109 109),Z1969,Z1969⟩,⟨(R u117 Z2745 117),Z6526,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,Z3882,Z7503,Z334⟩,⟨(R u121 Z1280 121),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5579,Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z6777,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4146 u86 86),(R Z7702 u47 47),(R u68 Z577 68)⟩,⟨Z1505,(R Z5061 u86 86),Z1505,Z1505⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z5832 u109 109),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3093,Z6940,Z3093,Z3093⟩⟩,⟨⟨Z859,(R Z4389 u109 109),Z859,Z859⟩,⟨Z1796,(R (R Z5200 u90 90) u109 109),Z1796,Z1796⟩,⟨Z2634,Z6182,Z2634,Z2634⟩,⟨Z3467,Z7088,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3776,(R Z7358 u46 46),(R u68 Z163 68)⟩,⟨Z1153,Z4676,Z1153,Z1153⟩,⟨Z2007,(R Z5398 u90 90),Z2007,Z2007⟩,⟨(R u53 Z2762 53),(R Z6658 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3985 u78 78) u90 90),Z7529,(R u68 Z372 68)⟩,⟨(R u91 Z1372 91),(R Z4824 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z5681 u109 109),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 Z2935 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4197,(R (R Z7747 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5086 u86 86) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5864,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7005 u46 46),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z940,Z4478,Z940,Z940⟩,⟨(R u4 Z1833 4),Z5249,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,Z6270,Z2672,Z2672⟩,⟨Z3543,Z7129,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,Z7173,(R u1 Z16 1)⟩,⟨(R u4 Z989 4),Z4530,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),(R Z5290 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2707,(R (R Z6346 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R (R Z7433 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1179,(R (R (R Z4752 u78 78) u86 86) u90 90),Z1179,Z1179⟩,⟨Z2038,(R Z5534 u109 109),Z2038,Z2038⟩,⟨(R u117 Z2833 117),Z6721,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,(R Z4026 u78 78),(R (R Z7596 u64 64) u128 128),Z440⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4870 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2236,Z5741,Z2236,Z2236⟩,⟨(R u57 Z2955 57),(R Z6871 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4268 u90 90),(R Z7804 u46 46),(R u15 Z707 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5146 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2504 u128 128),Z6038,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3337,Z7053,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R (R Z7256 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z4608,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1952,(R Z5334 u90 90),Z1952,Z1952⟩,⟨(R u53 Z2731 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3862,(R Z7476 u47 47),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1226 96),(R Z4775 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2067,(R Z5563 u109 109),Z2067,Z2067⟩,⟨Z2892,(R Z6745 u47 47),Z2892,Z2892⟩⟩,⟨⟨Z546,(R Z4043 u78 78),(R Z7675 u47 47),Z546⟩,⟨(R Z1472 u61 61),(R Z4889 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2274,Z5814,Z2274,Z2274⟩,⟨(R u121 Z3039 121),(R Z6913 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4298 u90 90),(R (R Z7836 u64 64) u128 128),(R u15 Z765 15)⟩,⟨Z1750,(R Z5178 u86 86),Z1750,Z1750⟩,⟨Z2599,Z6146,Z2599,Z2599⟩,⟨Z3415,Z7074,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R Z7304 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,(R Z4634 u109 109),Z1097,Z1097⟩,⟨Z1973,(R Z5383 u90 90),Z1973,Z1973⟩,⟨(R u117 Z2750 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3886,Z7510,(R u4 Z341 4)⟩,⟨Z1294,(R (R Z4795 u78 78) u90 90),Z1294,Z1294⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5654,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2920 57),Z6785,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4158 u86 86) u109 109),(R Z7720 u47 47),(R u68 Z586 68)⟩,⟨Z1509,(R Z5069 u86 86),Z1509,Z1509⟩,⟨(R (R Z2321 u47 47) u61 61),Z5839,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R Z3100 u128 128),Z6949,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z875,Z4394,Z875,Z875⟩,⟨Z1808,(R Z5205 u90 90),Z1808,Z1808⟩,⟨Z2645,(R Z6222 u47 47),Z2645,Z2645⟩,⟨Z3472,(R (R Z7094 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3783,(R Z7366 u46 46),(R u68 Z167 68)⟩,⟨Z1157,Z4681,Z1157,Z1157⟩,⟨Z2012,(R Z5403 u90 90),Z2012,Z2012⟩,⟨(R u117 Z2782 117),(R Z6678 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3994 u78 78),(R Z7536 u47 47),(R u68 Z379 68)⟩,⟨(R u91 Z1378 91),(R Z4842 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2210 u47 47),Z5688,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2939 121),Z6829,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4210,(R (R Z7758 u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨(R u91 Z1590 91),(R Z5108 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5958,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3203,(R (R Z7015 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z950,(R Z4484 u109 109),Z950,Z950⟩,⟨(R u4 Z1838 4),Z5255,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2678,(R Z6284 u47 47),Z2678,Z2678⟩,⟨Z3550,Z7135,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7185 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z4540,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),Z5299,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2714,Z6366,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z218 65),Z3831,(R Z7449 u46 46),(R u65 Z218 65)⟩,⟨Z1186,(R (R Z4759 u78 78) u86 86),Z1186,Z1186⟩,⟨Z2052,Z5539,Z2052,Z2052⟩,⟨(R u117 Z2845 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z461,(R Z4031 u78 78),(R Z7640 u47 47),Z461⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4874 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2240,(R Z5789 u109 109),Z2240,Z2240⟩,⟨(R u121 Z2977 121),(R (R Z6878 u46 46) u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4281 u90 90) u109 109),Z7810,(R u15 Z713 15)⟩,⟨(R u65 Z1689 65),(R Z5161 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z7059,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3708,(R (R Z7264 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4613,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,(R Z5338 u90 90),Z1959,Z1959⟩,⟨(R u117 Z2737 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z310,Z3874,(R (R (R Z7485 u46 46) u64 64) u128 128),Z310⟩,⟨(R u57 Z1242 57),(R Z4779 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z5568,Z2073,Z2073⟩,⟨Z2901,Z6764,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4126 u86 86) u90 90),(R (R Z7682 u46 46) u47 47),(R u4 Z555 4)⟩,⟨Z1481,(R Z4894 u78 78),Z1481,Z1481⟩,⟨Z2285,(R Z5820 u109 109),Z2285,Z2285⟩,⟨Z3062,Z6923,Z3062,Z3062⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4303 u90 90),(R (R Z7842 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1763 u106 106),(R Z5183 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2606,(R Z6158 u47 47),Z2606,Z2606⟩,⟨Z3427,(R Z7079 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3756,(R Z7317 u47 47),(R u4 Z149 4)⟩,⟨Z1102,(R Z4641 u109 109),Z1102,Z1102⟩,⟨Z1977,(R Z5388 u90 90),Z1977,Z1977⟩,⟨(R u53 Z2754 53),Z6594,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3966,(R Z7518 u46 46),(R u4 Z351 4)⟩,⟨Z1302,(R Z4815 u78 78),Z1302,Z1302⟩,⟨(R (R Z2131 u106 106) u109 109),Z5661,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2927 57),(R Z6790 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4170 u86 86),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1519,(R (R Z5076 u86 86) u90 90),Z1519,Z1519⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5848,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3104 u128 128),(R (R Z6970 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4407,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1816,Z5226,Z1816,Z1816⟩,⟨Z2659,Z6234,Z2659,Z2659⟩,⟨Z3506,(R Z7115 u47 47),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3789,(R (R Z7387 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1162,Z4686,Z1162,Z1162⟩,⟨Z2020,(R Z5409 u90 90),Z2020,Z2020⟩,⟨(R Z2805 u86 86),(R (R Z6688 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4002 u78 78),(R (R Z7545 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u91 Z1385 91),(R Z4846 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2217,Z5695,Z2217,Z2217⟩,⟨(R u121 Z2943 121),Z6839,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z657,Z4234,(R (R (R Z7765 u46 46) u64 64) u128 128),Z657⟩,⟨(R u96 Z1637 96),(R Z5112 u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2482,Z5974,Z2482,Z2482⟩,⟨(R Z3207 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u91 Z958 91),Z4494,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1854 68),Z5264,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,(R (R Z6292 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3569,(R (R Z7144 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7193,(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z4589 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,Z5305,Z1928,Z1928⟩,⟨Z2718,(R (R Z6398 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z248,Z3839,(R Z7457 u46 46),Z248⟩,⟨(R Z1203 u32 32),(R (R Z4763 u78 78) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2057,Z5554,Z2057,Z2057⟩,⟨Z2865,Z6736,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4035 u78 78),Z7650,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1438 96),(R (R Z4879 u78 78) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u42 Z2245 42),(R Z5794 u109 109),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3001 57),Z6887,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4285 u90 90),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R u65 Z1700 65),(R (R Z5167 u86 86) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6100 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,(R Z7064 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3715,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1082,(R Z4624 u109 109),Z1082,Z1082⟩,⟨Z1965,(R Z5357 u90 90),Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z6506,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3878,Z7493,(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4785 u78 78) u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2079,Z5573,Z2079,Z2079⟩,⟨Z2908,Z6773,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z563 4),(R Z4141 u86 86),Z7688,(R u4 Z563 4)⟩,⟨Z1497,(R Z4899 u78 78),Z1497,Z1497⟩,⟨(R Z2291 u106 106),(R Z5825 u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4373,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1787,(R Z5188 u86 86),Z1787,Z1787⟩,⟨Z2610,(R (R Z6168 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3456,Z7083,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3761,Z7343,(R u68 Z159 68)⟩,⟨Z1137,Z4658,Z1137,Z1137⟩,⟨Z1996,(R (R Z5393 u90 90) u109 109),Z1996,Z1996⟩,⟨(R u53 Z2758 53),(R Z6642 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3981 u78 78),Z7523,(R u68 Z365 68)⟩,⟨Z1312,(R Z4820 u78 78),Z1312,Z1312⟩,⟨(R (R u42 Z2157 42) u46 46),Z5675,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u121 Z2931 121),Z6798,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4178 u86 86),Z7739,(R u15 Z603 15)⟩,⟨Z1553,(R (R Z5081 u86 86) u90 90),Z1553,Z1553⟩,⟨Z2432,Z5857,Z2432,Z2432⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z6989 u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4414,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u4 Z1825 4),Z5230,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z6250,Z2666,Z2666⟩,⟨Z3533,Z7123,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z175,Z3801,(R (R (R Z7394 u46 46) u64 64) u128 128),Z175⟩,⟨Z1167,Z4702,Z1167,Z1167⟩,⟨Z2025,(R Z5415 u90 90),Z2025,Z2025⟩,⟨(R u53 Z2809 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4016 u78 78),(R Z7562 u46 46),(R u65 Z421 65)⟩,⟨(R u91 Z1389 91),(R Z4852 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,Z5703,Z2222,Z2222⟩,⟨(R u57 Z2947 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z664,Z4242,(R Z7788 u47 47),Z664⟩,⟨(R u96 Z1644 96),(R (R Z5130 u86 86) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2489,Z6002,Z2489,Z2489⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),Z4500,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z5281,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2694,Z6310,Z2694,Z2694⟩,⟨Z3583,(R Z7159 u46 46),Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38541 ok38541)
