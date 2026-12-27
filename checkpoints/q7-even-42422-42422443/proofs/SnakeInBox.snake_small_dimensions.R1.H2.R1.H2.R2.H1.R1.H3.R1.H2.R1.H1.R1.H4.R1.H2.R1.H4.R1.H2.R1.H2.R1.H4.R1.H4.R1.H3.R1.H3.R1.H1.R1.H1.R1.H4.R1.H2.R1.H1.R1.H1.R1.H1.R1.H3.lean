import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23762 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1144027564110495822) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 9371972905825460846638) (lf 11342766245) (lf 11342766245)) (node (lf 14027440328) (lf 87970326233100) (lf 14027440328) (lf 14027440328)) (node (lf 141304224719037) (lf 1153029268558086192) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403029131) (lf 927843783054671900) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 963872580610654266) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348761) (lf 1153030365788028942) (lf 53332287348761) (lf 53332287348761)) (node (lf 3457325) (lf 1153042465382170712) (lf 3457325) (lf 3457325))) (node (node (lf 1220629) (lf 9371756724247253647390) (lf 1220629) (lf 1220629)) (node (lf 139100906021045) (lf 1144030862041153620) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132933) (lf 846777895082197014) (lf 130307766132933) (lf 130307766132933)) (lf 3482023)) (node (node (lf 2080563215) (lf 94565516623916) (lf 2080563215) (lf 2080563215)) (node (lf 5436416071) (lf 1022418282294476848) (lf 5436416071) (lf 5436416071)) (node (lf 16040911055) (lf 101165807943736) (lf 16040911055) (lf 16040911055)) (lf 837765197128482862))) (node (node (node (lf 1335435) (lf 125353251962980) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 927840485727911988) (lf 11745452195) (lf 11745452195)) (node (lf 1728659) (lf 1153029266142167052) (lf 1728659) (lf 1728659)) (node (lf 17249067261) (lf 936852088934760504) (lf 17249067261) (lf 17249067261))) (node (node (lf 94567664820356) (lf 113256140750876) (lf 94567664820356) (lf 94567664820356)) (node (lf 12148170899) (lf 9371900854828492554298) (lf 12148170899) (lf 12148170899)) (node (lf 14765670554) (lf 936836693356052500) (lf 14765670554) (lf 14765670554)) (lf 3342661)) (node (node (lf 84023517546408279848181766) (lf 9371783745845017919518) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1040415) (lf 1022418279878557708) (lf 1040415) (lf 1040415)) (node (lf 1044962122311188646) (lf 936836693758705690) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473789)) (node (node (lf 10805821584) (lf 9371900847131911159852) (lf 10805821584) (lf 10805821584)) (node (lf 14564335817) (lf 1022425980218163268) (lf 14564335817) (lf 14564335817)) (node (lf 1859763) (lf 972891879459455056) (lf 1859763) (lf 1859763)) (lf 954862085975212084))) (node (node (node (lf 188423) (lf 86867861291036) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 954865381221548086) (lf 103915728511117) (lf 103915728511117)) (node (lf 134705007239381) (lf 675618015739559950) (lf 134705007239381) (lf 134705007239381)) (node (lf 3162383) (lf 990900782289879110) (lf 3162383) (lf 3162383))) (node (node (lf 7600842271574514024582) (lf 1035953265466703900) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916265447589) (lf 963883575726948428) (lf 103916265447589) (lf 103916265447589)) (node (lf 16913244372) (lf 8560117993903508357140) (lf 16913244372) (lf 16913244372)) (lf 3424597)) (node (node (lf 10805780631) (lf 963857188119035934) (lf 10805780631) (lf 10805780631)) (node (lf 13624713411) (lf 1022425977131155478) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 990876586725834778) (lf 1941675) (lf 1941675)) (lf 8925921308)) (node (node (lf 125906229436579) (lf 963865983540707374) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827885064449117683724) (lf 140752723771472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547861) (lf 7674638258362913259556) (lf 16443547861) (lf 16443547861)) (lf 126452763508790))) (node (node (node (lf 1187973) (lf 95665028186140) (lf 1187973) (lf 1187973)) (node (lf 3154468879) (lf 1144027563506122806) (lf 3154468879) (lf 3154468879)) (node (lf 52232775720983) (lf 846773496498749454) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244315) (lf 1153035866970128452) (lf 3244315) (lf 3244315))) (node (node (lf 14027071633) (lf 8412490003615593103390) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 138546787516492) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600517712) (lf 747685509140365334) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473761)) (node (node (lf 12550627475) (lf 7895990184446622285868) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 15235022942) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501005) (lf 990883188224786470) (lf 8389501005) (lf 8389501005)) (lf 1144001175697211422)) (node (node (lf 127005338427555) (lf 963865983540887598) (lf 127005338427555) (lf 127005338427555)) (node (lf 131405666967695) (lf 7674512144379207122956) (lf 131405666967695) (lf 131405666967695)) (node (lf 15638143161) (lf 8560118003799113007142) (lf 15638143161) (lf 15638143161)) (lf 8926265420)))) (node (node (node (node (lf 548875) (lf 117656804655190) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 1035926877187260468) (lf 11879653541) (lf 11879653541)) (node (lf 114912791167120) (lf 7674584201973245181964) (lf 114912791167120) (lf 114912791167120)) (node (lf 139104664395965) (lf 7969930285327948841008) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11476787339) (lf 1035930175722176540) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526737) (lf 1135009369000869946) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691792317210304249880) (lf 1153042460416114702) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3424565)) (node (node (lf 83417800140907063963435012) (lf 963857187447685150) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138551150198964) (lf 9372081013107238862932) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003056068993060733092) (lf 972880883672088598) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391859)) (node (node (lf 88521357615255) (lf 8412553061706957799468) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973286981) (lf 936845487771353136) (lf 5973286981) (lf 5973286981)) (node (lf 16040714415) (lf 114361827065936) (lf 16040714415) (lf 16040714415)) (lf 963865986829303854))) (node (node (node (lf 1597603) (lf 126452763590758) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 9371900851529957670964) (lf 12550758539) (lf 12550758539)) (node (lf 51133264076821) (lf 936825694615896076) (lf 51133264076821) (lf 51133264076821)) (node (lf 3514795) (lf 7969876246530466807864) (lf 3514795) (lf 3514795))) (node (node (lf 81605370651179753903570950) (lf 116554675683356) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1482805) (lf 1035930175722487866) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 1044923084413141012) (lf 1810525) (lf 1810525)) (lf 3260743)) (node (node (lf 711652314142883974) (lf 86867861667870) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523309103) (lf 140752723214348) (lf 8523309103) (lf 8523309103)) (node (lf 15638257893) (lf 1044923084815794202) (lf 15638257893) (lf 15638257893)) (lf 3383707)) (node (node (lf 11208532131) (lf 94565516967980) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 124807723860036) (lf 5302231115) (lf 5302231115)) (node (lf 8389566549) (lf 140751448309840) (lf 8389566549) (lf 8389566549)) (lf 1035926879268028468))) (node (node (node (lf 1237127) (lf 94561624227868) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 102262098051126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 792721504877281294) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326223) (lf 990906279848018000) (lf 3326223) (lf 3326223))) (node (node (lf 5435957263) (lf 1135033558256893980) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025301) (lf 963886874261880908) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825498701903) (lf 103364025892884) (lf 69825498701903) (lf 69825498701903)) (lf 3178841)) (node (node (lf 12416393365) (lf 1134993975838244894) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 1022424877887946778) (lf 1613893) (lf 1613893)) (node (lf 1859787) (lf 792723705108496420) (lf 1859787) (lf 1859787)) (lf 126452897726492)) (node (node (lf 6641602578041397330052) (lf 1144009971319881774) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695823) (lf 127558583386206) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 936852087592583204) (lf 8523800631) (lf 8523800631)) (lf 138547391594550))) (node (node (node (lf 1253521) (lf 98962489376796) (lf 1253521) (lf 1253521)) (node (lf 131403519221927) (lf 1035945568885194806) (lf 131403519221927) (lf 131403519221927)) (node (lf 65426780905495) (lf 1153018271159943182) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178789) (lf 8117504250012521594950) (lf 3178789) (lf 3178789))) (node (node (lf 1543675923) (lf 783713200205316126) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 963883576398102606) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401323098192) (lf 882793497961725974) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424613)) (node (node (lf 51129237069845) (lf 9371729710346070769708) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217821735768226848774) (lf 1022418281489170468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 828759099197292592) (lf 15906676909) (lf 15906676909)) (lf 94566925910060)) (node (node (lf 1035923583082487942) (lf 7896134300734210031662) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071971074416656526) (lf 720660612170072076) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 134155989614776) (lf 936839988267057190) (lf 134155989614776) (lf 134155989614776)) (lf 138547391594572)))) (node (node (node (node (lf 1204357) (lf 1144031962157006934) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 8486340042399976734772) (lf 15637815465) (lf 15637815465)) (node (lf 14430150867) (lf 1153018271025725452) (lf 14430150867) (lf 14430150867)) (node (lf 1153060609204125884) (lf 1153035865627951152) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1155085) (lf 116553870311452) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 927843784262795322) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564368585) (lf 693635712783958036) (lf 14564368585) (lf 14564368585)) (lf 3309881)) (node (node (lf 954846693886673028) (lf 86868935229470) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 483375) (lf 9371981942711529554020) (lf 483375) (lf 483375)) (node (lf 108203214782563847118798918) (lf 891795195900248086) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3252619)) (node (node (lf 720663361889681550) (lf 954857684640301100) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7047159881) (lf 1022424879901212728) (lf 7047159881) (lf 7047159881)) (node (lf 13577312605488510795824) (lf 17181409440) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666572230702))) (node (node (node (lf 303109) (lf 139646903238768) (lf 303109) (lf 303109)) (node (lf 11068532859376786292772) (lf 1144013269855109172) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632900) (lf 1153042460281896972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3211529) (lf 891813887597920312) (lf 3211529) (lf 3211529))) (node (node (lf 96217938927759) (lf 117655261069340) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716797751741530148) (lf 9371972912422530613306) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057741) (lf 846766899831537684) (lf 68725987057741) (lf 68725987057741)) (lf 3457357)) (node (node (lf 963857191810515078) (lf 7896134291938117009438) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523276319) (lf 124805308383252) (lf 8523276319) (lf 8523276319)) (node (lf 1049465172316979368) (lf 1153018271965249562) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506559)) (node (node (lf 12013854883) (lf 1135001672419770412) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 1022435875957178438) (lf 1663171) (lf 1663171)) (node (lf 7852433461) (lf 120957017243740) (lf 7852433461) (lf 7852433461)) (lf 102263507337270))) (node (node (node (lf 598033) (lf 1144008871808172060) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 116553870311478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406036) (lf 972865489972428814) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277077) (lf 140751985410136) (lf 3277077) (lf 3277077))) (node (node (lf 9731956877) (lf 1144052852273938460) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 1135023662652096588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641437727) (lf 8117504222524730900500) (lf 52232641437727) (lf 52232641437727)) (lf 3342681)) (node (node (lf 14564139161) (lf 1134993975838375966) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115943860034904068) (lf 124806382223408) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941613) (lf 936838893184614436) (lf 1941613) (lf 1941613)) (lf 139647037456412)) (node (node (lf 8412526040113757855876) (lf 837765194645454894) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 52232104501263) (lf 7305550241306580729868) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248985321) (lf 1153042461892509732) (lf 17248985321) (lf 17248985321)) (lf 927843786880041018))) (node (node (node (lf 1646745) (lf 5100716060) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 139646433230902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118211661586583) (lf 936852086116188174) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162407) (lf 140750776680518) (lf 3162407) (lf 3162407))) (node (node (lf 10403094675) (lf 783713204097630238) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 9371909873022863589454) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 87970997321750) (lf 1892579) (lf 1892579)) (lf 3359083)) (node (node (lf 1279072873654468620) (lf 9371756731943835041836) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 127008023109831) (lf 936838890701586468) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523751535) (lf 972874287273410608) (lf 8523751535) (lf 8523751535)) (lf 94566926385196)) (node (node (lf 3288670247) (lf 954858784957300782) (lf 3288670247) (lf 3288670247)) (node (lf 53331750412365) (lf 747685508469276684) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007675) (lf 891816092124102704) (lf 1007675) (lf 1007675)) (lf 113258623926350)))) (node (node (node (node (lf 1204359) (lf 9060614240) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 954862082686812212) (lf 3959808043) (lf 3959808043)) (node (lf 1761491) (lf 936852085981970444) (lf 1761491) (lf 1761491)) (node (lf 17181958382) (lf 990888681353740336) (lf 17181958382) (lf 17181958382))) (node (node (lf 81000834017446539126980612) (lf 138546787221532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 9298086856935755857978) (lf 3691421747) (lf 3691421747)) (node (lf 14832787611) (lf 792721505279934484) (lf 14832787611) (lf 14832787611)) (lf 3522881)) (node (node (lf 47832447049751) (lf 7600896314765679738910) (lf 47832447049751) (lf 47832447049751)) (node (lf 450591) (lf 1144052852273938544) (lf 450591) (lf 450591)) (node (lf 131407277777063) (lf 1153042460952985622) (lf 131407277777063) (lf 131407277777063)) (lf 3375485)) (node (node (lf 87421510402190) (lf 927836087681400876) (lf 87421510402190) (lf 87421510402190)) (node (lf 15638012103) (lf 114361826566224) (lf 15638012103) (lf 15638012103)) (node (lf 2007267) (lf 140750643003460) (lf 2007267) (lf 2007267)) (lf 98964972421172))) (node (node (node (lf 1351813) (lf 86865042718748) (lf 1351813) (lf 1351813)) (node (lf 103915728511147) (lf 1144013269855240244) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530437) (lf 8117234003248553295886) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 8560280143281303289912) (lf 3326217) (lf 3326217))) (node (node (lf 6420178585566483398790) (lf 126450683084828) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 1135009369001164858) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995575837) (lf 846777894947979284) (lf 51132995575837) (lf 51132995575837)) (lf 3457359)) (node (node (lf 3825410069) (lf 954849988864278558) (lf 3825410069) (lf 3825410069)) (node (lf 1597507) (lf 124805308399638) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 140750106083354) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 95666437472284)) (node (node (lf 55528894308389) (lf 9371756733043346669614) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140365) (lf 972891876976427088) (lf 51132727140365) (lf 51132727140365)) (node (lf 2007221) (lf 17181179998) (lf 2007221) (lf 2007221)) (lf 116557158711350))) (node (node (node (lf 1187975) (lf 927837185984806940) (lf 1187975) (lf 1187975)) (node (lf 26941189349391) (lf 138546787221558) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 7674584203072756809742) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 140753059151976) (lf 3277079) (lf 3277079))) (node (node (lf 10805715085) (lf 6862963501421172195358) (lf 10805715085) (lf 10805715085)) (node (lf 3825655847) (lf 125351037239372) (lf 3825655847) (lf 3825655847)) (node (lf 53332690051161) (lf 1153042460818767892) (lf 53332690051161) (lf 53332690051161)) (lf 3342687)) (node (node (lf 10671579283) (lf 783720896786710572) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 124807858618438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584194605) (lf 140748495519780) (lf 7584194605) (lf 7584194605)) (lf 963857190736281630)) (node (node (lf 88859811084653856798556166) (lf 9297996778346138517550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 720657313635139596) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443449529) (lf 8560081975002093977638) (lf 16443449529) (lf 16443449529)) (lf 1144016568860000314))) (node (node (node (lf 1006739467) (lf 6442893340) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 139646433361974) (lf 1450033) (lf 1450033)) (node (lf 118761685827734) (lf 7305793436785970806798) (lf 118761685827734) (lf 118761685827734)) (node (lf 3309863) (lf 990906273539784784) (lf 3309863) (lf 3309863))) (node (node (lf 12013723795) (lf 6862999530218191224862) (lf 12013723795) (lf 12013723795)) (node (lf 103366643761306) (lf 1144027563506401358) (lf 103366643761306) (lf 103366643761306)) (node (lf 57731139018789) (lf 7674593214670058078230) (lf 57731139018789) (lf 57731139018789)) (lf 3375473)) (node (node (lf 2080595991) (lf 963864884029079596) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489772093574) (lf 1022418281623388198) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927759) (lf 140749300826160) (lf 7449927759) (lf 7449927759)) (lf 1144008872412823596)) (node (node (lf 7046766629) (lf 9298122879135705120814) (lf 7046766629) (lf 7046766629)) (node (lf 62127843418129) (lf 882793497290637324) (lf 62127843418129) (lf 62127843418129)) (node (lf 1711436586065690716) (lf 103365904941104) (lf 1711436586065690716) (lf 1711436586065690716)) (lf 113258758275150))))) (node (node (node (node (node (lf 548871) (lf 116557293027412) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 1135002771931398190) (lf 11879653543) (lf 11879653543)) (node (lf 114912791167120) (lf 1044923083876270092) (lf 114912791167120) (lf 114912791167120)) (node (lf 141304224653533) (lf 7674737344151785357360) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11476770955) (lf 954865381221548060) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 102261024456762) (lf 7583703057) (lf 7583703057)) (node (lf 103971162662587912732344344) (lf 8117504219226196017166) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3506477) (lf 140752253075548) (lf 3506477) (lf 3506477))) (node (node (lf 29139004465171) (lf 837756396002263070) (lf 29139004465171) (lf 29139004465171)) (node (lf 139100906021037) (lf 9371972926716181774420) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474179749) (lf 7674674279463350894614) (lf 128108474179749) (lf 128108474179749)) (lf 3506545)) (node (node (lf 52228882882575) (lf 1135001672419295276) (lf 52228882882575) (lf 52228882882575)) (node (lf 5973286983) (lf 124807187660848) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 1044936279357980728) (lf 16040911023) (lf 16040911023)) (lf 95666437718062))) (node (node (node (lf 1597579) (lf 1135032459349426276) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 927840486801653812) (lf 12550791339) (lf 12550791339)) (node (lf 1744981) (lf 7674737324360576057356) (lf 1744981) (lf 1744981)) (node (lf 17249059068) (lf 990895284463304760) (lf 17249059068) (lf 17249059068))) (node (node (lf 1171471) (lf 113257214492700) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 963872582355566650) (lf 12550824099) (lf 12550824099)) (node (lf 14765605018) (lf 972865490375082004) (lf 14765605018) (lf 14765605018)) (lf 3162439)) (node (node (lf 118207768879251) (lf 927828389892030494) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873583) (lf 124807187365900) (lf 3959873583) (lf 3959873583)) (node (lf 1071983720075411622) (lf 972865490777735194) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506557)) (node (node (lf 88521290481808) (lf 963864884700430380) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638077641) (lf 1022431477776384068) (lf 15638077641) (lf 15638077641)) (node (lf 1728691) (lf 990906277968969808) (lf 1728691) (lf 1728691)) (lf 963869285229969460))) (node (node (node (lf 319495) (lf 1134993975837704220) (lf 319495) (lf 319495)) (node (lf 130304812916909) (lf 963872580610506806) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510599237781) (lf 720660612304289806) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211535) (lf 108864268386374) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 125351842578460) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 1026933971449659468) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690001999) (lf 1153022669609173012) (lf 53332690001999) (lf 53332690001999)) (lf 3473749)) (node (node (lf 12416393367) (lf 963857189192777758) (lf 12416393367) (lf 12416393367)) (node (lf 14161584323) (lf 1022435872735952918) (lf 14161584323) (lf 14161584323)) (node (lf 1958115) (lf 1153042461221421082) (lf 1958115) (lf 1958115)) (lf 9060139036)) (node (node (lf 99517413531813) (lf 95663954509870) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947084) (lf 124809066037336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547829) (lf 8117360116132747804708) (lf 16443547829) (lf 16443547829)) (lf 126452897726518))) (node (node (node (lf 1253509) (lf 1135002771930857500) (lf 1253509) (lf 1253509)) (node (lf 3154436111) (lf 116554675683382) (lf 3154436111) (lf 3154436111)) (node (lf 48934106488855) (lf 7305703364793423233038) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 990899676470018116) (lf 3277083) (lf 3277083))) (node (node (lf 14027202705) (lf 774706004842872862) (lf 14027202705) (lf 14027202705)) (node (lf 3825655861) (lf 139646433361996) (lf 3825655861) (lf 3825655861)) (node (lf 1585320401457348696) (lf 792721505414152214) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490145)) (node (node (lf 12550627467) (lf 783720899605282860) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 127558583844968) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 91270203293734) (lf 8389500973) (lf 8389500973)) (lf 1144001175226662919)) (node (node (lf 783718705347707014) (lf 95663954690094) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071971074416656582) (lf 666609716973174796) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140753864818904) (lf 936852087726800934) (lf 140753864818904) (lf 140753864818904)) (lf 9060483148)))) (node (node (node (node (lf 286739) (lf 117656670568534) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 1144013269854765108) (lf 12416524453) (lf 12416524453)) (node (lf 14027391120) (lf 7674593209172499939340) (lf 14027391120) (lf 14027391120)) (node (lf 139104127525053) (lf 8117504237917893689392) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13624270987) (lf 102262098051100) (lf 13624270987) (lf 13624270987)) (node (lf 797232803100295312) (lf 1144016568389828666) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384981) (lf 140747018584078) (lf 14564384981) (lf 14564384981)) (lf 3522869)) (node (node (lf 83418980732527781374738436) (lf 86867861487646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138551150198956) (lf 1035945568885276758) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003074083391570215076) (lf 990895282181603350) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424627)) (node (node (lf 88521357615247) (lf 8486340038001930223660) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028805) (lf 1022435874480783408) (lf 7047028805) (lf 7047028805)) (node (lf 62129454063665) (lf 118759873577048) (lf 62129454063665) (lf 62129454063665)) (lf 1026916381478387758))) (node (node (node (lf 7158066364012550996100) (lf 126452897808486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 963869282746941492) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1153035863212032012) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 8117450199120411656248) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723237347941498886) (lf 1135023662652096540) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 29140480991253) (lf 102262098362426) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332555767885) (lf 140748226986004) (lf 53332555767885) (lf 53332555767885)) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 86868935409694) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523309087) (lf 124805308334094) (lf 8523309087) (lf 8523309087)) (node (lf 15638257865) (lf 140748227035162) (lf 15638257865) (lf 15638257865)) (lf 3408255)) (node (node (lf 11476967587) (lf 1144008871808598060) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 1044959921273897028) (lf 13893198019) (lf 13893198019)) (node (lf 8389566517) (lf 990910676015480920) (lf 8389566517) (lf 8389566517)) (lf 98964972896308))) (node (node (node (lf 1368199) (lf 954857684640038940) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 1135009369000722486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134705007206549) (lf 103364831592462) (lf 134705007206549) (lf 134705007206549)) (node (lf 3178773) (lf 114361826525264) (lf 3178773) (lf 3178773))) (node (node (lf 3288473613) (lf 1144040757645852700) (lf 3288473613) (lf 3288473613)) (node (lf 103915996881045) (lf 116554675683404) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332689936415) (lf 140750106034196) (lf 53332689936415) (lf 53332689936415)) (lf 3211609)) (node (node (lf 14563877013) (lf 1144001175227203614) (lf 14563877013) (lf 14563877013)) (node (lf 55531042086981) (lf 1044959918455324698) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859755) (lf 828752502127525924) (lf 1859755) (lf 1859755)) (lf 9060614172)) (node (node (lf 8412490009117514285188) (lf 7600896323561772761134) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 52232238784583) (lf 17181728862) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986798679) (lf 140750106165284) (lf 7986798679) (lf 7986798679)) (lf 139646903238710))) (node (node (node (lf 1384593) (lf 98963563118620) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 117655261069366) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151174) (lf 7305739393590442262542) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195173) (lf 936857580453101638) (lf 3195173) (lf 3195173))) (node (node (lf 1812111379) (lf 7600842271570151194654) (lf 1812111379) (lf 1812111379)) (node (lf 101716906541208) (lf 8412679181188222074958) (lf 101716906541208) (lf 101716906541208)) (node (lf 827491) (lf 936836693490270230) (lf 827491) (lf 827491)) (lf 3457381)) (node (node (lf 51129237069837) (lf 810742494550982700) (lf 51129237069837) (lf 51129237069837)) (node (lf 127007486189767) (lf 124807187562532) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484269) (lf 103365905481776) (lf 16980484269) (lf 16980484269)) (lf 837764097616855084)) (node (node (lf 1035923583015338118) (lf 927837187193028654) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071971074416623758) (lf 693631314737446924) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140753059381432) (lf 7674674293757002055728) (lf 140753059381432) (lf 140753059381432)) (lf 139646903238732)))) (node (node (node (node (lf 1335429) (lf 125353386082400) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 837768494254080052) (lf 15637881001) (lf 15637881001)) (node (lf 1745107) (lf 846777894411108364) (lf 1745107) (lf 1745107)) (node (lf 1139544861982818492) (lf 8117540266714912718896) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 42334217805837) (lf 6443073564) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318457376912) (lf 8412643141396086767674) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564368537) (lf 1153006176934510612) (lf 14564368537) (lf 14564368537)) (lf 3473723)) (node (node (lf 954862087049461892) (lf 1134993975837900830) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 483359) (lf 1144039658134306916) (lf 483359) (lf 483359)) (node (lf 108203214782563847118798886) (lf 7969930271034297679894) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3449251)) (node (node (lf 87971601793174) (lf 94564443062316) (lf 87971601793174) (lf 87971601793174)) (node (lf 13490512069) (lf 1022425979412856888) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 936856485370658884) (lf 974965) (lf 974965)) (lf 1135002772535476270))) (node (node (node (lf 565253) (lf 139647037456496) (lf 565253) (lf 565253)) (node (lf 11068532859376786292748) (lf 9371972909123995729972) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400632852) (lf 140746884366348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227913) (lf 8117504242315940200504) (lf 3227913) (lf 3227913))) (node (node (lf 113810124972175) (lf 1135024762163740700) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716797751741530132) (lf 1035930176393625658) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332555702301) (lf 846773496901402644) (lf 53332555702301) (lf 53332555702301)) (lf 3490125)) (node (node (lf 1677910037) (lf 927828391100006430) (lf 1677910037) (lf 1677910037)) (node (lf 8523210783) (lf 1022413882368851988) (lf 8523210783) (lf 8523210783)) (node (lf 893003) (lf 846777895350632474) (lf 893003) (lf 893003)) (lf 86870344319004)) (node (node (lf 12013887651) (lf 1144008871808729132) (lf 12013887651) (lf 12013887651)) (node (lf 1663115) (lf 124807858077766) (lf 1663115) (lf 1663115)) (node (lf 2072821) (lf 1044956070567280732) (lf 2072821) (lf 2072821)) (lf 8926101558))) (node (node (node (lf 598041) (lf 95661135872028) (lf 598041) (lf 598041)) (node (lf 8707709976289488437388) (lf 117653516156982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9002984002601856041108) (lf 990879888481943566) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162391) (lf 120958896291932) (lf 3162391) (lf 3162391))) (node (node (lf 10805715087) (lf 6420241643651337650206) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 1144030862041055308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418591) (lf 936830092662407188) (lf 69825364418591) (lf 69825364418591)) (lf 3244383)) (node (node (lf 1269787) (lf 1144001175227334686) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 124806919094328) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584194661) (lf 990882088713158692) (lf 7584194661) (lf 7584194661)) (lf 86865042718725)) (node (node (lf 1368103) (lf 8412553062806469427246) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 7674485122781442850828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248985305) (lf 140748494979108) (lf 17248985305) (lf 17248985305)) (lf 102263507779642))) (node (node (node (lf 1646761) (lf 113254932594716) (lf 1646761) (lf 1646761)) (node (lf 1071953480082866318) (lf 1144039658134208566) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 118761685926086) (lf 990895281644732430) (lf 118761685926086) (lf 118761685926086)) (node (lf 3211559) (lf 8117540284307098763344) (lf 3211559) (lf 3211559))) (node (node (lf 12013707411) (lf 9297942726354516951070) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 1026933971449806926) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859779) (lf 1044923084547358742) (lf 1859779) (lf 1859779)) (lf 3391851)) (node (node (lf 1279072873654419468) (lf 837764092583657516) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7896134315035445444742) (lf 1022438072698765348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 990888685782925360) (lf 7584211023) (lf 7584211023)) (lf 94565516541959)) (node (node (lf 3825541159) (lf 9298113871936450363438) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434573) (lf 792721504743063564) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072701) (lf 936852088397889584) (lf 2072701) (lf 2072701)) (lf 113258758144078)))) (node (node (node (node (lf 1335431) (lf 138547391594592) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 98962489573428) (lf 11745468587) (lf 11745468587)) (node (lf 14430134467) (lf 103363489021964) (lf 14430134467) (lf 14430134467)) (node (lf 17181958382) (lf 1153042462697816112) (lf 17181958382) (lf 17181958382))) (node (node (lf 774698310208405636) (lf 139646433067036) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 9371873833230728282170) (lf 3959857203) (lf 3959857203)) (node (lf 14832722075) (lf 828750302298963988) (lf 14832722075) (lf 14832722075)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 7896044219945569435678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1040439) (lf 124805308317708) (lf 1040439) (lf 1040439)) (node (lf 128108608413863) (lf 792721505682587674) (lf 128108608413863) (lf 128108608413863)) (lf 3391869)) (node (node (lf 88521290481808) (lf 927836088755142700) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399365) (lf 124808529936464) (lf 14027399365) (lf 14027399365)) (node (lf 2007251) (lf 936857584882286662) (lf 2007251) (lf 2007251)) (lf 837768495663366196))) (node (node (node (lf 1613957) (lf 927828389891653660) (lf 1613957) (lf 1613957)) (node (lf 103915728511141) (lf 9372080995515052818484) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530389) (lf 720658413281001486) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 1153042463234687032) (lf 3195149) (lf 3195149))) (node (node (lf 7600770206283894702214) (lf 7516979228) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996995749) (lf 1144016568390123578) (lf 103915996995749) (lf 103915996995749)) (node (lf 68725718556701) (lf 7231952420594004721684) (lf 68725718556701) (lf 68725718556701)) (lf 3178833)) (node (node (lf 5972893717) (lf 954849989938020382) (lf 5972893717) (lf 5972893717)) (node (lf 4765294659) (lf 1022413882503069718) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 7969930273233320935450) (lf 1958125) (lf 1958125)) (lf 95666571690012)) (node (node (lf 55528894341157) (lf 837765192095285294) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458639373) (lf 114355853836368) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980549861) (lf 140753058922600) (lf 16980549861) (lf 16980549861)) (lf 117656670355510))) (node (node (node (lf 1253511) (lf 963865983540641820) (lf 1253511) (lf 1253511)) (node (lf 3288719399) (lf 139646433067062) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721043) (lf 846767998940528654) (lf 52232775721043) (lf 52232775721043)) (node (lf 3293463) (lf 7674737355146901635140) (lf 3293463) (lf 3293463))) (node (node (lf 11879456909) (lf 7600833264370896437278) (lf 11879456909) (lf 11879456909)) (node (lf 3825655831) (lf 7516979276) (lf 3825655831) (lf 3825655831)) (node (lf 53332690051153) (lf 140747421237268) (lf 53332690051153) (lf 53332690051153)) (lf 3375457)) (node (node (lf 102815008776331) (lf 6862972516317008347180) (lf 102815008776331) (lf 102815008776331)) (node (lf 1026937276495052932) (lf 124808529707088) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389501029) (lf 828753601639153702) (lf 8389501029) (lf 8389501029)) (lf 86870479077406)) (node (node (lf 88859811120685952419553286) (lf 9371783754641110941742) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912858300559) (lf 6051198665889813790732) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248887001) (lf 1153018272770555942) (lf 17248887001) (lf 17248887001)) (lf 1144016568994218042))) (node (node (node (lf 1812045835) (lf 7516635164) (lf 1812045835) (lf 1812045835)) (node (lf 3288719405) (lf 1144052852273938486) (lf 3288719405) (lf 3288719405)) (node (lf 118211594469526) (lf 7674728318260832927758) (lf 118211594469526) (lf 118211594469526)) (node (lf 3326247) (lf 1153042464845299792) (lf 3326247) (lf 3326247))) (node (node (lf 14161207443) (lf 7600869293167915466782) (lf 14161207443) (lf 14161207443)) (node (lf 846779546229620890) (lf 9372081009808703979598) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280644) (lf 846773497035620374) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408241)) (node (node (lf 52228882915351) (lf 94564442882092) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486466157489704943750) (lf 1022424878693253158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735119) (lf 103366442352696) (lf 8523735119) (lf 8523735119)) (lf 810743599364210734)) (node (node (lf 3825606697) (lf 9371909855430677545006) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192721) (lf 936836692819181580) (lf 62128917192721) (lf 62128917192721)) (node (lf 14020088513050675347548) (lf 140750106263600) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 1135020364721520718))))) (node (node (node (node (node (lf 155659) (lf 1135023663256404052) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 1144009971320356910) (lf 12416524455) (lf 12416524455)) (node (lf 114912791167120) (lf 140748226920460) (lf 114912791167120) (lf 114912791167120)) (node (lf 141304224653501) (lf 891809489551409200) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 13624254603) (lf 963872580610506780) (lf 13624254603) (lf 13624254603)) (node (lf 91882494582086001678942224) (lf 1035930175722324026) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691760790363645214744) (lf 1153035863346249742) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522861)) (node (node (lf 29139004497941) (lf 927828389891850270) (lf 29139004497941) (lf 29139004497941)) (node (lf 139100905971885) (lf 9371981933915436531796) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229124) (lf 891816090379272214) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539313)) (node (node (lf 6375596055) (lf 1144008871808253996) (lf 6375596055) (lf 6375596055)) (node (lf 7047028807) (lf 1022424879364341808) (lf 7047028807) (lf 7047028807)) (node (lf 17114718415) (lf 140749837697080) (lf 17114718415) (lf 17114718415)) (lf 927837189676056622))) (node (node (node (lf 1335443) (lf 1144039658604183652) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 9371873829932193398836) (lf 11745452171) (lf 11745452171)) (node (lf 46734814781461) (lf 7969930265536739541004) (lf 46734814781461) (lf 46734814781461)) (node (lf 3416479) (lf 140750106329144) (lf 3416479) (lf 3416479))) (node (node (lf 43433863667727) (lf 1135020364117164060) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550824083) (lf 9298122885732774887482) (lf 12550824083) (lf 12550824083)) (node (lf 120960373571738) (lf 990879888884596756) (lf 120960373571738) (lf 120960373571738)) (lf 3211591)) (node (node (lf 118208171548823) (lf 954849988058906654) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523309111) (lf 1022424876948422668) (lf 8523309111) (lf 8523309111)) (node (lf 1908841) (lf 990879889287249946) (lf 1908841) (lf 1908841)) (lf 3539325)) (node (node (lf 10805772432) (lf 963864885774172204) (lf 10805772432) (lf 10805772432)) (node (lf 15638143177) (lf 1022435875822960708) (lf 15638143177) (lf 15638143177)) (node (lf 134155586912434) (lf 114359947477072) (lf 134155586912434) (lf 134155586912434)) (lf 98964972765236))) (node (node (node (lf 581639) (lf 1144001175226662940) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 102261024309302) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 8117261024846317568014) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244303) (lf 140750777450566) (lf 3244303) (lf 3244303))) (node (node (lf 1140973581) (lf 1135032458745249820) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 113257214492748) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701911) (lf 936852086518841364) (lf 69825498701911) (lf 69825498701911)) (lf 3539285)) (node (node (lf 14563877015) (lf 9371909846634584522782) (lf 14563877015) (lf 14563877015)) (node (lf 14161600707) (lf 124804636852246) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 140747823890458) (lf 1958091) (lf 1958091)) (lf 102263507337244)) (node (node (lf 125906229469349) (lf 95665028251694) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939107644646129676) (lf 1044959922616074328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523800679) (lf 1153018272636338212) (lf 8523800679) (lf 8523800679)) (lf 8926396470))) (node (node (node (lf 1384581) (lf 1144009971319816220) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 116555749425206) (lf 97318524510351) (lf 97318524510351)) (node (lf 47834326425623) (lf 7674638246268285353998) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490077) (lf 1153042464039993412) (lf 3490077) (lf 3490077))) (node (node (lf 7674638256168252850316) (lf 9371720695450234617886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11511025036863824265240) (lf 1144052852273938508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401457348688) (lf 828750302433181718) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3514795)) (node (node (lf 837756402512576650) (lf 8412499018511429255212) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 98530627489893313900199942) (lf 17181728928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 1044926383753330726) (lf 7315497005) (lf 7315497005)) (lf 783720902088310828)) (node (node (lf 8486285992611741450374) (lf 95665028431918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 936862535504150670) (lf 1153002877862707212) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140753864818872) (lf 140750106181670) (lf 140753864818872) (lf 140753864818872)) (lf 8926396492)))) (node (node (node (node (lf 548899) (lf 117656804786262) (lf 548899) (lf 548899)) (node (lf 15637749925) (lf 837768491838160948) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 846773496364531724) (lf 1728595) (lf 1728595)) (node (lf 1153060609204256988) (lf 936845485825196080) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 11476885643) (lf 1144016568389681180) (lf 11476885643) (lf 11476885643)) (node (lf 97318457409704) (lf 7822347331036307374138) (lf 97318457409704) (lf 97318457409704)) (node (lf 14564384969) (lf 720658413683654676) (lf 14564384969) (lf 14564384969)) (lf 3178809)) (node (node (lf 83418980840614172431630340) (lf 1026907583170396190) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138551150149804) (lf 139646433362016) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892455) (lf 103364160110614) (lf 1892455) (lf 1892455)) (lf 3473779)) (node (node (lf 88521357582479) (lf 837764096207568940) (lf 88521357582479) (lf 88521357582479)) (node (lf 5973352521) (lf 140752723509296) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488510992464) (lf 120958896832604) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1035923580733145134))) (node (node (node (lf 106501) (lf 1135033558861054054) (lf 106501) (lf 106501)) (node (lf 26941055131661) (lf 9371909858729212428340) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995510293) (lf 8117540246923703418892) (lf 51132995510293) (lf 51132995510293)) (node (lf 3383707) (lf 8560172056890246201400) (lf 3383707) (lf 3383707))) (node (node (lf 81605370723245044590043142) (lf 1144030862041055260) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 31339638464533) (lf 1144016568389992506) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057749) (lf 6493992585651732906004) (lf 68725987057749) (lf 68725987057749)) (lf 3391821)) (node (node (lf 963853893275631750) (lf 1134993975838081054) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3691372575) (lf 1022424877082640398) (lf 3691372575) (lf 3691372575)) (node (lf 15638257833) (lf 846766900234190874) (lf 15638257833) (lf 15638257833)) (lf 3441023)) (node (node (lf 12013838499) (lf 9371972904725949218860) (lf 12013838499) (lf 12013838499)) (node (lf 1695947) (lf 140752723673156) (lf 1695947) (lf 1695947)) (node (lf 7852564565) (lf 118757993988184) (lf 7852564565) (lf 7852564565)) (lf 1135006071070359604))) (node (node (node (lf 1630343) (lf 94565516541980) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 1144016568389681206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406084) (lf 891800696679612430) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195157) (lf 140751448539216) (lf 3195157) (lf 3195157))) (node (node (lf 5435957261) (lf 138546787516444) (lf 5435957261) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 1026937269984591948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825498701855) (lf 8117450179329202356244) (lf 69825498701855) (lf 69825498701855)) (lf 3227993)) (node (node (lf 12416458905) (lf 9371972897029367824414) (lf 12416458905) (lf 12416458905)) (node (lf 97926090784102505085681668) (lf 124805576917028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1663147) (lf 103365100175396) (lf 1663147) (lf 1663147)) (lf 138547391594524)) (node (node (lf 8412526037914533249156) (lf 7822257252446690033710) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523106831) (lf 140753059471464) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986798647) (lf 7674728330355460833316) (lf 7986798647) (lf 7986798647)) (lf 139647037456438))) (node (node (node (lf 1646737) (lf 1144013269854748700) (lf 1646737) (lf 1646737)) (node (lf 792729753094504590) (lf 1144031961552699446) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311441748167) (lf 7674674275065304383502) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227941) (lf 1153035867104346182) (lf 3227941) (lf 3227941))) (node (node (lf 1812127763) (lf 7895990176750040891422) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 8486466157483194499150) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 972865490509299734) (lf 843875) (lf 843875)) (lf 3424615)) (node (node (lf 51129237020685) (lf 7600869300864496861228) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151171) (lf 1022424878559035428) (lf 118211393151171) (lf 118211393151171)) (node (lf 138554371768492) (lf 882802294725836848) (lf 138554371768492) (lf 138554371768492)) (lf 94566926090284)) (node (node (lf 1384489) (lf 927837188266770478) (lf 1384489) (lf 1384489)) (node (lf 1071970524325265550) (lf 1153006176397639692) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1024123) (lf 8560118009296671146032) (lf 1024123) (lf 1024123)) (lf 139647037456460)))) (node (node (node (node (lf 1597573) (lf 126452763508832) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 9371783757939645825076) (lf 3154485291) (lf 3154485291)) (node (lf 14295916739) (lf 7674674273965792755724) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 972874282844225584) (lf 2089087) (lf 2089087))) (node (node (lf 80999653353768227677749252) (lf 126450682920988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318323159184) (lf 8486430117691059191866) (lf 97318323159184) (lf 97318323159184)) (node (lf 977398781112287384) (lf 738678309751390228) (lf 977398781112287384) (lf 977398781112287384)) (lf 3350935)) (node (node (lf 954862087250813060) (lf 1144001175226859550) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1040443) (lf 1144040757645934694) (lf 1040443) (lf 1040443)) (node (lf 108203214782563297027211302) (lf 8117504223624242528278) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3187075)) (node (node (lf 87971601793166) (lf 94565516804140) (lf 87971601793166) (lf 87971601793166)) (node (lf 14027399367) (lf 1044959920468590648) (lf 14027399367) (lf 14027399367)) (node (lf 958563) (lf 990899680899203140) (lf 958563) (lf 958563)) (lf 1144009971790233646))) (node (node (node (lf 1155205) (lf 1144052852743716988) (lf 1155205) (lf 1155205)) (node (lf 11068532857727317475340) (lf 9371981916323250487348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726246480931749908) (lf 720657313769357326) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260681) (lf 936849883871707192) (lf 3260681) (lf 3260681))) (node (node (lf 113811198713999) (lf 1144031961552699420) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916265447603) (lf 9298194943326812946490) (lf 103916265447603) (lf 103916265447603)) (node (lf 68725987057693) (lf 7674638249566820237332) (lf 68725987057693) (lf 68725987057693)) (lf 3359055)) (node (node (lf 3825410071) (lf 927828392173748254) (lf 3825410071) (lf 3825410071)) (node (lf 466993) (lf 1022424877485293588) (lf 466993) (lf 466993)) (node (lf 892971) (lf 936852086921494554) (lf 892971) (lf 892971)) (lf 86870478536732)) (node (node (lf 8338730055520019054755) (lf 810743594062610478) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140421) (lf 140752723689542) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007269) (lf 140752253616220) (lf 2007269) (lf 2007269)) (lf 113258623778870))) (node (node (node (lf 598057) (lf 837765192095219740) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 6443073590) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 87970460450830) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 140752253845596) (lf 3211543) (lf 3211543))) (node (node (lf 11879456911) (lf 6641602572536254922782) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 117655261069388) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364353055) (lf 8117540251321749930004) (lf 69825364353055) (lf 69825364353055)) (lf 3277151)) (node (node (lf 10404098780955983101962) (lf 9372080983420424912926) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 954873085387358340) (lf 15235252384) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8389533805) (lf 90170691665956) (lf 8389533805) (lf 8389533805)) (lf 86870344515614)) (node (node (lf 56628540203047) (lf 8486340039101441851438) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364581849158054887438) (lf 8117206980551277395980) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17248985273) (lf 6789194543922755797030) (lf 17248985273) (lf 17248985273)) (lf 102263641997370))) (node (node (node (lf 7379454317793767374980) (lf 116553870131228) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071953480082833550) (lf 1144040757645852726) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 118761685926038) (lf 103363623239694) (lf 118761685926038) (lf 118761685926038)) (node (lf 3227943) (lf 972891875030270032) (lf 3227943) (lf 3227943))) (node (node (lf 14161191059) (lf 9371729702649489375262) (lf 14161191059) (lf 14161191059)) (node (lf 103366643826858) (lf 1144027563506270286) (lf 103366643826858) (lf 103366643826858)) (node (lf 1859747) (lf 140748227002390) (lf 1859747) (lf 1859747)) (lf 3457387)) (node (node (lf 1302559) (lf 94563100704812) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 1044959919126413348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 96767761432624) (lf 7584210991) (lf 7584210991)) (lf 1135001673023848492)) (node (node (lf 7046766631) (lf 9371900848231422787630) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192783) (lf 828750301762093068) (lf 62128917192783) (lf 62128917192783)) (node (lf 1711436586065756268) (lf 972880885416919088) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1035941173053407310)))) (node (node (node (node (lf 1597575) (lf 139646903238752) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 98963563315252) (lf 11611234467) (lf 11611234467)) (node (lf 14430134419) (lf 140750105968652) (lf 14430134419) (lf 14430134419)) (node (lf 2097407) (lf 140749300285488) (lf 2097407) (lf 2097407))) (node (node (lf 79174300680324) (lf 954876376337989660) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550840499) (lf 954865382027067450) (lf 12550840499) (lf 12550840499)) (node (lf 14161633435) (lf 103364831641620) (lf 14161633435) (lf 14161633435)) (lf 3195205)) (node (node (lf 84023517438318590189256710) (lf 837756398552432670) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 385055) (lf 792710506875322380) (lf 385055) (lf 385055)) (node (lf 1071984270166999238) (lf 828750302701617178) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3416479)) (node (node (lf 88521290481808) (lf 9371873825534146887724) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270277) (lf 127558584074344) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 990900780410830918) (lf 2007219) (lf 2007219)) (lf 98964972601396))) (node (node (node (lf 1105927) (lf 954849988058529820) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 102259682132022) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 6124994650483552600078) (lf 121510330785941) (lf 121510330785941)) (node (lf 3244301) (lf 140750643232836) (lf 3244301) (lf 3244301))) (node (node (lf 7600842263877932630150) (lf 138546787385372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996995733) (lf 9372080998813587701818) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725718491165) (lf 7969822183543728963604) (lf 68725718491165) (lf 68725718491165)) (lf 3244369)) (node (node (lf 5973155865) (lf 9298113863140357341214) (lf 5973155865) (lf 5973155865)) (node (lf 5570601027) (lf 1022418280549646358) (lf 5570601027) (lf 5570601027)) (node (lf 1941731) (lf 8117504225823265783834) (lf 1941731) (lf 1941731)) (lf 98964972404764)) (node (node (lf 88253503491431971867082756) (lf 927837185984872494) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939109294114947140) (lf 124808529166416) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980549845) (lf 846773497975144484) (lf 16980549845) (lf 16980549845)) (lf 8926265398))) (node (node (node (lf 1384583) (lf 95663954444316) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 113256140750902) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775721031) (lf 7305658328797149446158) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 891820484667686980) (lf 3326231) (lf 3326231))) (node (node (lf 14026940557) (lf 7822194193255813709854) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 138546787385420) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690018385) (lf 720660612841160726) (lf 53332690018385) (lf 53332690018385)) (lf 3408225)) (node (node (lf 10671579275) (lf 783720898263105580) (lf 10671579275) (lf 10671579275)) (node (lf 1026937276696404100) (lf 124809066578008) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315693645) (lf 103365234393126) (lf 7315693645) (lf 7315693645)) (lf 1035914784774340638)) (node (node (lf 127004935774371) (lf 927837185985052718) (lf 127004935774371) (lf 127004935774371)) (node (lf 131405666967751) (lf 846758103201513484) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248886969) (lf 846777896155938854) (lf 17248886969) (lf 17248886969)) (lf 113258623778892))) (node (node (node (lf 1812062219) (lf 139646432886812) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688749) (lf 927843783054819386) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 882783598598979598) (lf 1777753) (lf 1777753)) (node (lf 3375405) (lf 140751447769168) (lf 3375405) (lf 3375405))) (node (node (lf 12013756563) (lf 7822230222052832739358) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 116555749523540) (lf 102816283967642) (lf 102816283967642)) (node (lf 107598678076773038304280612) (lf 7674638250666331865110) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3441009)) (node (node (lf 52228882915343) (lf 1026915279751790636) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 936839988602601510) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 936849888300892216) (lf 7449731119) (lf 7449731119)) (lf 95666437537838)) (node (node (lf 7046832169) (lf 95665028595758) (lf 7046832169) (lf 7046832169)) (node (lf 101553310987325458780586000) (lf 972865489838211084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1711436585663037532) (lf 7674728336952530599984) (lf 1711436585663037532) (lf 1711436585663037532)) (lf 1135020364855738446))))) (node (node (node (node (node (lf 286731) (lf 1144030862511161428) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 9372080992216517935150) (lf 15637749927) (lf 15637749927)) (node (lf 14027440272) (lf 846766899294666764) (lf 14027440272) (lf 14027440272)) (node (lf 141304224522429) (lf 1153030368069730352) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10403045515) (lf 102261024309276) (lf 10403045515) (lf 10403045515)) (node (lf 97318524526761) (lf 102262098198586) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691792317210438467608) (lf 972855591146553358) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3309873)) (node (node (lf 46732801187861) (lf 954849988058726430) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916332548268) (lf 1144030862041284692) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074085041039229092) (lf 936852086653059094) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359091)) (node (node (lf 6375596047) (lf 837764093791649836) (lf 6375596047) (lf 6375596047)) (node (lf 5436416069) (lf 936845486160740400) (lf 5436416069) (lf 5436416069)) (node (lf 17114718383) (lf 107764757299268) (lf 17114718383) (lf 17114718383)) (lf 927837189810274350))) (node (node (node (lf 1597587) (lf 1144039658738401380) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 954862084565925940) (lf 12550758563) (lf 12550758563)) (node (lf 51133264076869) (lf 8117504218126684389388) (lf 51133264076869) (lf 51133264076869)) (node (lf 3449251) (lf 7674728341350577111096) (lf 3449251) (lf 3449251))) (node (node (lf 81604190059559036492267526) (lf 1144027563506122780) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 837768498751226002) (lf 9371909862027747311674) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14094516378) (lf 87970863104020) (lf 14094516378) (lf 14094516378)) (lf 3227975)) (node (node (lf 118208171532435) (lf 963857187447865374) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959808031) (lf 1044959917515800588) (lf 3959808031) (lf 3959808031)) (node (lf 62129454243941) (lf 87971265757210) (lf 62129454243941) (lf 62129454243941)) (lf 3359103)) (node (node (lf 2617548835) (lf 9371909854331165917228) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1022438074846249028) (lf 1663051) (lf 1663051)) (node (lf 8389566565) (lf 1044949473497514064) (lf 8389566565) (lf 8389566565)) (lf 1026919680013271092))) (node (node (node (lf 1171591) (lf 783720896249823260) (lf 1171591) (lf 1171591)) (node (lf 130304812884109) (lf 1035930175722176566) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771093) (lf 747685508603494414) (lf 134704738771093) (lf 134704738771093)) (node (lf 3260687) (lf 972891881338503248) (lf 3260687) (lf 3260687))) (node (node (lf 3288473615) (lf 1144039658134208540) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025317) (lf 1144027563506122828) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690001951) (lf 990895282047385620) (lf 53332690001951) (lf 53332690001951)) (lf 3473751)) (node (node (lf 10805780629) (lf 86868935573534) (lf 10805780629) (lf 10805780629)) (node (lf 8338874188302428700867) (lf 124805308432410) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958059) (lf 747687708834709540) (lf 1958059) (lf 1958059)) (lf 126452763508764)) (node (node (lf 125906229502117) (lf 1135002771930923054) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114897932) (lf 1044959922884509788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523800663) (lf 7231952429390097743908) (lf 8523800663) (lf 8523800663)) (lf 9060614198))) (node (node (node (lf 1646725) (lf 98961147199516) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 1144030862041055286) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641372183) (lf 792711606051405838) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 7969930297422576746566) (lf 3522845) (lf 3522845))) (node (node (lf 1204243) (lf 6641611579735509680158) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 9371900865823608832078) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457315920) (lf 103364831658006) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391845)) (node (node (lf 15944730714125) (lf 9297942734051098345516) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 1022413883442593828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484325) (lf 140748629737510) (lf 16980484325) (lf 16980484325)) (lf 810742499852582956)) (node (node (lf 1035920284480454790) (lf 1144009971320061998) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781587041621250719886) (lf 720658413146783756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140753864687800) (lf 891803991993270310) (lf 140753864687800) (lf 140753864687800)) (lf 9060614220)))) (node (node (node (node (lf 1138821) (lf 1144031962022789206) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 7600896326860307644468) (lf 12416589993) (lf 12416589993)) (node (lf 5839167571) (lf 7674638245168773726220) (lf 5839167571) (lf 5839167571)) (node (lf 1153060609204256956) (lf 8560226095687728234544) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 13624369291) (lf 113254932774940) (lf 13624369291) (lf 13624369291)) (node (lf 797232803100295312) (lf 7896134307331279798330) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384921) (lf 720660612706942996) (lf 14564384921) (lf 14564384921)) (lf 3277113)) (node (node (lf 810731505810817156) (lf 1035914782559354910) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 483383) (lf 1144052852273938528) (lf 483383) (lf 483383)) (node (lf 57731273252903) (lf 140750106050582) (lf 57731273252903) (lf 57731273252903)) (lf 3539315)) (node (node (lf 87421577519247) (lf 9371783753541599313964) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047094345) (lf 124807187726392) (lf 7047094345) (lf 7047094345)) (node (lf 13577312605488510992432) (lf 12617777246) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95666438012974))) (node (node (node (lf 172037) (lf 138547391594608) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 98963563479092) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 990868890144440332) (lf 64327135043605) (lf 64327135043605)) (node (lf 3178761) (lf 7674737348549831868472) (lf 3178761) (lf 3178761))) (node (node (lf 96216999387275) (lf 117654187327516) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 8486529196882861523002) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555767837) (lf 6789140490831622602772) (lf 53332555767837) (lf 53332555767837)) (lf 3440973)) (node (node (lf 963857191877664902) (lf 1144001175227039774) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523276335) (lf 936826794463068174) (lf 8523276335) (lf 8523276335)) (node (lf 15638241449) (lf 846773497304055834) (lf 15638241449) (lf 15638241449)) (lf 3473791)) (node (node (lf 11476983971) (lf 9371981911925203976236) (lf 11476983971) (lf 11476983971)) (node (lf 13893197963) (lf 1022431477910601798) (lf 13893197963) (lf 13893197963)) (node (lf 7852564533) (lf 140751985180760) (lf 7852564533) (lf 7852564533)) (lf 1144013270325116980))) (node (node (node (lf 204817) (lf 1135001672419213340) (lf 204817) (lf 204817)) (node (lf 8707709976289488486540) (lf 113254932774966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117540287063797563540) (lf 936836692953399310) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3227925) (lf 118759873036376) (lf 3227925) (lf 3227925))) (node (node (lf 5436219409) (lf 139646433361948) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 116555749425228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418639) (lf 7969930269934786052116) (lf 69825364418639) (lf 69825364418639)) (lf 3277145)) (node (node (lf 14563942553) (lf 9371981904228622581790) (lf 14563942553) (lf 14563942553)) (node (lf 97926681115941660810297348) (lf 124805711134758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071986468854513834) (lf 882795697656070180) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 139646903238684)) (node (node (lf 8412526040113556504708) (lf 7896044228741662457902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 52232238784527) (lf 720654015100207116) (lf 52232238784527) (lf 52232238784527)) (node (lf 7986667575) (lf 7674737337554715590692) (lf 7986667575) (lf 7986667575)) (lf 102263507484730))) (node (node (node (lf 1384601) (lf 102258474139676) (lf 1384601) (lf 1384601)) (node (lf 1071953480082866342) (lf 7516979254) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311441649815) (lf 828740403070435342) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260709) (lf 972886377472131142) (lf 3260709) (lf 3260709))) (node (node (lf 10134659219) (lf 783713203023888414) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 963883577471844430) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876195) (lf 990879889018814486) (lf 1876195) (lf 1876195)) (lf 3457383)) (node (node (lf 1279072873654468628) (lf 810742498443296812) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 127008023044291) (lf 936838889090973732) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584211047) (lf 936845490254381104) (lf 7584211047) (lf 7584211047)) (lf 94566926254124)) (node (node (lf 2751782949) (lf 9298086850338686091310) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 738678309214519308) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 1153022671488221232) (lf 1040507) (lf 1040507)) (lf 963883579015348302)))) (node (node (node (node (lf 1138823) (lf 8926396512) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 927840484519936052) (lf 3959791659) (lf 3959791659)) (node (lf 14295916691) (lf 1153022669072302092) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529118) (lf 1153040263674527792) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 81000833945388945089052676) (lf 7516815388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 927843785336537146) (lf 1466419) (lf 1466419)) (node (lf 14832787659) (lf 747685509006147604) (lf 14832787659) (lf 14832787659)) (lf 3473729)) (node (node (lf 1237015) (lf 837756397210255390) (lf 1237015) (lf 1237015)) (node (lf 450607) (lf 9372081023002843512934) (lf 450607) (lf 450607)) (node (lf 131407277777095) (lf 936831192174034966) (lf 131407277777095) (lf 131407277777095)) (lf 3219847)) (node (node (lf 87971601760398) (lf 1144008871808434220) (lf 87971601760398) (lf 87971601760398)) (node (lf 14564270279) (lf 124807724630084) (lf 14564270279) (lf 14564270279)) (node (lf 111830139851395718072385586) (lf 1044942876427747396) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144009971924451374))) (node (node (node (lf 1220741) (lf 783713199668314140) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 1135006070466281524) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237843) (lf 7674512145478718750734) (lf 121510599237843) (lf 121510599237843)) (node (lf 3293449) (lf 8117540271112959230008) (lf 3293449) (lf 3293449))) (node (node (lf 113811198828687) (lf 125351037239324) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973740197) (lf 9371981919621785370682) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718556749) (lf 1153018271562596372) (lf 68725718556749) (lf 68725718556749)) (lf 3408207)) (node (node (lf 5972893719) (lf 9371873817837565493278) (lf 5972893719) (lf 5972893719)) (node (lf 21475295280) (lf 1044959918052671508) (lf 21475295280) (lf 21475295280)) (node (lf 614443) (lf 103364428546074) (lf 614443) (lf 614443)) (lf 94566925828124)) (node (node (lf 1351717) (lf 810743597954924590) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 972891875365814352) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 127554087092318) (lf 2007253) (lf 2007253)) (lf 113258757996598))) (node (node (node (lf 79791760605869320014184452) (lf 95662612267036) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349415) (lf 7516815414) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002018649834291348) (lf 140748226936846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227927) (lf 17181409374) (lf 3227927) (lf 3227927))) (node (node (lf 14026940559) (lf 774706000950558750) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 1144031961552699468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12913153249393488019486) (lf 990873288190951444) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3318163)) (node (node (lf 102815008776339) (lf 6641611587432091074604) (lf 102815008776339) (lf 102815008776339)) (node (lf 1026930679425286276) (lf 124807724400708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194637) (lf 1044925284241702948) (lf 7584194637) (lf 7584194637)) (lf 927828393717252126)) (node (node (lf 88858040197222780681601030) (lf 837765195719196718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 639588119208902668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443580633) (lf 846773498109362214) (lf 16443580633) (lf 16443580633)) (lf 1135009369605242938))) (node (node (node (lf 1138699) (lf 117653515976732) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 138546787516470) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 972895731106496662) (lf 140750105985038) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260711) (lf 1153040265822011472) (lf 3260711) (lf 3260711))) (node (node (lf 10403111059) (lf 810734797969588254) (lf 10403111059) (lf 10403111059)) (node (lf 103366643826842) (lf 9371972923417646891086) (lf 103366643826842) (lf 103366643826842)) (node (lf 1876069) (lf 846767999477399574) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 17044242358287) (lf 927836086473244716) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466154191170060422) (lf 140752723410980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 1044931881311469616) (lf 8523735143) (lf 8523735143)) (lf 1144008872278605868)) (node (node (lf 3825541157) (lf 963865985285799982) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192781) (lf 103364831576076) (lf 62128917192781) (lf 62128917192781)) (node (lf 1711436586065756252) (lf 990895283926433840) (lf 1711436586065756252) (lf 1711436586065756252)) (lf 113258624057422)))) (node (node (node (node (lf 1204363) (lf 139647037456480) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1144013269854945332) (lf 12550774955) (lf 12550774955)) (node (lf 1728707) (lf 882782499087351820) (lf 1728707) (lf 1728707)) (node (lf 2089198) (lf 1153049059767681072) (lf 2089198) (lf 2089198))) (node (node (lf 94567463469188) (lf 963883575726948380) (lf 94567463469188) (lf 94567463469188)) (node (lf 12148170915) (lf 954865383100809274) (lf 12148170915) (lf 12148170915)) (node (lf 14765670602) (lf 882793497827508244) (lf 14765670602) (lf 14765670602)) (lf 3227973)) (node (node (lf 84023517546404981246148614) (lf 837756399626174494) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1040431) (lf 792710508485935116) (lf 1040431) (lf 1040431)) (node (lf 1071984270166999206) (lf 103364831690778) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3441021)) (node (node (lf 10805821592) (lf 954857686519414828) (lf 10805821592) (lf 10805821592)) (node (lf 15638012101) (lf 17181728956) (lf 15638012101) (lf 15638012101)) (node (lf 1859795) (lf 108862389338182) (lf 1859795) (lf 1859795)) (lf 927840488210939956))) (node (node (node (lf 122887) (lf 963857187447488540) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 927843783054671926) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 8117243010447808053262) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260685) (lf 972886383780364358) (lf 3260685) (lf 3260685))) (node (node (lf 7600842271574581174406) (lf 139646433230876) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 99517816152213) (lf 954876376337989708) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980353237) (lf 8117396136133673811988) (lf 16980353237) (lf 16980353237)) (lf 3391829)) (node (node (lf 10268893333) (lf 9371900839435329765406) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 1022424877619511318) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 8117540254620284813338) (lf 1941707) (lf 1941707)) (lf 98965106622492)) (node (node (lf 99517413499043) (lf 954858784151748654) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344237589254090412032012) (lf 1044959922079203408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980549813) (lf 7231916400593078714404) (lf 16980549813) (lf 16980549813)) (lf 125353251864630))) (node (node (node (lf 1646727) (lf 1035923578652311580) (lf 1646727) (lf 1646727)) (node (lf 3288719375) (lf 113257214492726) (lf 3288719375) (lf 3288719375)) (node (lf 65427317923927) (lf 7674593210272011567118) (lf 65427317923927) (lf 65427317923927)) (node (lf 3162395) (lf 936856480941473860) (lf 3162395) (lf 3162395))) (node (node (lf 11879587985) (lf 7895981169550786134046) (lf 11879587985) (lf 11879587985)) (node (lf 3691307031) (lf 139646433230924) (lf 3691307031) (lf 3691307031)) (node (lf 53332555800657) (lf 738678309885607958) (lf 53332555800657) (lf 53332555800657)) (lf 3440993)) (node (node (lf 12550660251) (lf 7822203208151649861676) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 124809335013468) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 936839992696242214) (lf 7315693613) (lf 7315693613)) (lf 86870479208478)) (node (node (lf 127005338443943) (lf 954858784151928878) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 7231790286609372577804) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248755897) (lf 7674674288259443916838) (lf 17248755897) (lf 17248755897)) (lf 113258757996620))) (node (node (node (lf 9597722763) (lf 102259682131996) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 954865381221695546) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348821) (lf 891790797853736974) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440941) (lf 990910671586295896) (lf 3440941) (lf 3440941))) (node (node (lf 14161240211) (lf 810734801861902366) (lf 14161240211) (lf 14161240211)) (node (lf 103916399665325) (lf 1135023662652194900) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076771388835266596) (lf 1153018271696814102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457393)) (node (node (lf 6375596059) (lf 1035922479140749356) (lf 6375596059) (lf 6375596059)) (node (lf 4899528773) (lf 140752723427366) (lf 4899528773) (lf 4899528773)) (node (lf 17114718439) (lf 990893083829436472) (lf 17114718439) (lf 17114718439)) (lf 95666571755566)) (node (node (lf 7046897705) (lf 1144009971320225838) (lf 7046897705) (lf 7046897705)) (node (lf 101553901350691461164236816) (lf 990879888347725836) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141304224719069) (lf 8560172052492199690288) (lf 141304224719069) (lf 141304224719069)) (lf 1144027563976278094))))))
set_option maxRecDepth 524288 in
private def p23762 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44a088c0370221043e01b810e817b011c05e40c1808e0302291c4f10a45189e01b862682570124095412d809204b2098c049026104be024812e817f011c05f40b9808e02e205dc0470175028601a80a0825301240944115806e0452283c4ef0a0d142627785088a4313c4290451f89e2147a28ec4f10a39072601c81c883a300e40e841cd807207320e7c039039d0d5e01d835686ab00ec1aa435b80760d6a1acc03b06b10d7601d835c9d3f17b474f450b89de142a1edc04707b51bc602586f0940700ec77049b18a761862045c0b90112022c2a74967936209fc14089669363280c13d89b0883b0ddc27983450b49106e20d841d0055144e2bb851287b7035c1ed8fb69f77086c06b80dd04e23b2412643d987b23ae27dcc5990bc53ede04580ba9f573eac02684789f6b13d42a581cd04993ece1d483f107ad3ec623a8faf8b36179a7d6c5b70916179a7b7cd9509f2354a1d7c023075e3dba7d5c47908ea0d141ba4fa98822114a7d3c14f03493e961cb839d068d3e8e2f185e502a20baa7d0c5b7082616927a0cc43179e059c61a471b9e821c6a7cfc5a70ab617d62f685f49f3b0c543d846818e021a027cdc31b0ed13e666e58ccb055a38927cbcb3116363e560b38b469f27346c64c816717e517de2f685f68d731c0435c4f9197ee059c68f4f8f88da16927c6c1d304dd3e2e0318f8980c206927c3c2a70b493e1614e83230fad3e0e27c8bcc9f03099417e4f7f89563aaa7bec0370076114c22a847d095213827bdc48b08e51bae38086ea8c671c4431980569ec7015c7b181bc8dd31ba4389871e9ef3050c03a4f7788de065a364c6c90ca71c543294f69829a3da2384c71d0e12165a7bac4630fdd1b2e365864d8e2e19327b9c0e902393dc60a281289edf0ddc1f64f6d861e29ea385c7130e16165a366c7110d991b1e18a831b149511ae2e5846b0d8e144231dc7170c753dae0a78f6981be01d27b3c3a10bc53d9607080749ec719ac318463580ae18d43674f618d9a1c4435e4f5f808e09da336c7110cd93d76412882700e93d6e06b80749eb3054403a445788320d141b9444f889e166c22b4f578b0a187a7aac4a31ea7151430f4f51896a13927a7c5870c353bfe25f8efe9e9b037c0d14f4b81c601d2377c7010ddd3d2629f849e9e8f038c205807305293d160cf8b649e8715647814f418e3a1b7235ac7290d693cfe2e285770c2d3cf606a80ba9e7715242cf84a49e730d8c2884f3782be0be275ac4b30aca024c75a4f1b9d160bec74882a31e35197e38a865e9e6b18d402b4e8b8a9a089c1148e8a8d231b5c34846f58ae2185a29cc6f50a713cce17e8f318b463cbe15182a51e2f3c5c2534f2d8826127a312c6250e353cae1f985909e53088c2a74f27816e0fa2792c2e1066d3c8e0b18eb387663acc114816305f51b8e35686250dba1392203c4070d6918a631486e29e43161c30f441781ee04c2148c415082e00aa146c29100d60a3278fc3af075600aa28ac4ed0a2917f62d485fc9e3b081c10085068de313c427a81e48c5b18b437885389e370a9478bc3b31e2d3c6604781611e2f0ec40154f158502163a789c4f309ea00aa788c5c7099e185a787c7210d631c043584f0d8ab20fcc1d4809307853c2e0ab815b00553c262c78f078e361c7437d4f059d2e1be2781c2810b213c0627785bb0ace141a77ec15f1d311c9e77e87268ddb1c4c37646f38de614e2363c6ef0e021b1a29bc0db052514d629a85370b2209641eb4e8988263a2230bc5ef0c2d3bfe2de860c9dfb1ca438c4efb83c6160c0f34ef98096078c2c18ec89def015c34786358dee18d228cc33f06e909a6025851904d2079216bc039040206a40e642cd859a167416b4ef581be069204dc0350482026a779c41909413bc607a80f30b493bbe14e82f49ddb00dc2db85b902293bae2d184729dd33ba46b481ff1aed3ba60fd81fd1b053b9e01b814900e93b5628d83991da93b960d481ca9dc716e41684ee189de13cc1ab4edf840608041254edd9dba365c1c38da69dbb0e3c1c58d929a8f351c6b281ef1aad351e0fa81f91a8d3b560258ed49db7012c10280749db303c40874ed781e205240874ed583ce00a41bb4dbb9b76162c6d44ed389e21692768c5b905a90b1607882c5021d3b3e06c819a9d9b00d404d466b8e2e19aa763c04b1d8d3b261008ec89d9705340d14ec9809606a40f34ec783ce004c03a4ec58096080c0f446a38e2a1a8a1e2c1bb07891abe2b385bb0c1d19fe1d180748c4f03bc08943c589720d2c2d6809309d613fc37486270cfe1abc11a853707893b0e03484949d8311fc2714ebf8b120fb275ec15902ba00aa75dc4191d36129c75cc3b106e93ade75384e0880f1ca436d4401880201b42034eb587e20ea41e14eb38b46129a758c227045206860d084a69d5f0fc427242358aca08d2756c29d05a93aae23f84e08a0b13bc2824ea98a82184a34cc6570e221912315c62b0d313a9e74b86da9d4b1064751c3ad093d3a861d684a69d3f16ac2b185f48d77104c2524235812608d2320c6410e2a1aea74ec15f1d370eb474cc419094d1bce38e86f29d2f1ca43934e958b7a184a749c09317ed3a4625285a305f53a3e20c849e9d1b12ac2184e8b894a068620f84210055067e0cf806903413a2625f849e9d0f130c1d4836307a53a16034806f0529) (q (ReplayFast.packedGroup 6 0xfaa343c57f0c3d0a1631b86870509433618f8311062e2932865c3a3074201cc03882eb0b72178a864c0e30815431e06e8408a09b01bc82650c58236002c0eb50c3829a0692860c06d034942fe26e8e10a17b03842048071034927761fa83f713b942ee20c8472a17336e46d484db1b6942de07b8f3ca16b037c149806f034942ce06c8fa6a163419c08885b91de142be0718409215b01cc14950ab8aaa1a5e2d585f4866f0cdc2c786d70d2d42a62b585bf0c25429e0fb8031008204d479a45018a020d5a852c4430876127a851c50306ad428607e85a4a13f03a4085509d835a073284dc20103c54266237812ca12f16d4283509580d614c2849c0f1022118fe31f810aa123035c202508f81d6059c085508d81020272845c0790152025c844c63b0c85421e2218110a10b03b40aa811d0cae1982841c07f01a202ea840c0dd013941fe10481cca0fb082c0e542b185320b8c158507b8b5212b42fb50798dd213ea83bc0c71add41d603e80a8a0e7032462450718852042a837c41908e941b620d84748e270e4c389506b834e06f2834c23d03953a9e75384e4a0c7087c8319044a0cf052c08a5065843e0be2831c59d05f51c9e39385f882e7024c0b95061854a0bea82fc47f020e10ce2078432a0bb0364050505b828204ba82cc64d0ca9415e2c0854ea0ab034405050538b6241461718299020e0aca56ac3f115a9186e0fc8f348abb0be42a3861a89ff157427f463f8c7e1942827c319122141360348292a097088c17e50498dbe138a823c5b30bc541162b583030c1d410e07b812aa0832a5c1f88a86a07f16fc81ec56b0c1d40ee0db83490a1540e60348110a06f16041b8851c89fb06ec2d784fca06b16a42fb50338b7e183a818c21b049d40be10d8272a05b086c2a744ff869613fa815ca1d07e2288a814c2090525409e17885a4a04b1afc39550238b8614127f8c5b51fe1173614c85ab0b99408609f8128a03f071c28345cd89da1734385501d8b5617da80dc54d049d40660a2812e8b2f1a2c2cb5017840a07a2805c06b00de0672488c91120160c8453c50158b6e1142809c41108a1402e8058910a02301a4205500f853a0b42806c1410251402e18e861f0b0e2712804c1c7200f15a428550058b12153a801c29d0b4940062d4847f0bee3ffe38d84e28183156c2d385fa811302240604ffd843e3bba7fdc14d00e93fe61a183549fef15fc30c4ff58ac617d27f9c52506be14727f8c5291e213f9e083816e9e231474290853b0b063c447f381e29fdf104c2264fed8e4e17d27f5c5830a393fa60d681c89fcf06a42834fe5867e0dca79cc4b11f4a0fc479c87228863157423f85ad081e12ac1a58431077a1ac4361422588221132057c225015e09ca7f1c20703c53f860a482ea9fbf11fc73a46a1869a1a8402b4fdd8ace16ec3064fdb872e0e642f147098e121caa7ecc22304ed3efe2b38fbe9faf021c05c4fd5828604a27e9c2130a613f4610782ea9f9f18dc33c81d69f9b09cc13a822103cd3f2e0a4810e9f93088c17a4fc781fa0a9c01081649f8b021c0604fc39de2043a38bc55d0e2d3a361a5847f081e16b47464fc18ca618ba7dfc5bb0a093ef604380ba9f7714fc3064fb781ee05927dac3ad1d113e962588f738ac217ea37bc3f10ded3da6070819c9e7318a42704eab895a3aaa75dc20903a13a1e2d985e48e530844298471d81ee04a238bc34b09f51c5606a80be87cb15141f24713867e0dda388c5850c3114d62be85348117011c045470f85123eea386c4ef1f690ebe00b83ae88d713b423545cb8b963ce2380c4b51b191bfe0268eba8def15e4743451389da144a373c0411ee51b961078f688db3050c17542c582920b1227dc4eb09f5042601781088a2313b428841bd806206f21a6c03306990d3e019834e813300b404c4095805a025204bc02d012d047e020811e823b010408e41218082048208dc04102350436017810c814f00fc05340ab807e02aa054c03f015102b601f80ac83b3010c0ec41d78086075a1a8c03306a1076e02181da821700bc0854367808a0d9a1b2c04506c90da602283688d5b1c7435646bf8e3a1afa354c71d0dcd18e639486388cef1bdc33b466f8dee19ba31fc6f70c7d191e37b86468d4f1bdc354469f8e221a7a33ac7110ce9195e38886568c9f1c44327469b8e221a9a345c69b0d151a1634d86848ccf1a6c33346b38dca1aca332c6e50cc914e638085388daf1c0437f46898e261a22360c7130d811a5634a86d88d431a5435046d18d2a1b42355c6950d551a1e36b86868cf31b5c33c469d8e2e1a72338c7150ce1165e38785968e0f1c342cb46398e0e165a02bc63900ad18de31b80568c6318c402b462f8c5e015a177c5f105dd17ee2f685fa8bf317b42fc44fd89d613f227fc4eb09fd0f162b283c49d73013475c43d9809a0f627b8c4f31f493cf60248f709e3b011c79e4457809a115a134c20304d13be61008ef89df7012c77d409b81b6026a788c4ef1e3914660268518882f012420b4ee58af63c42770c2011dc93b5e01b8ed69dab081c76a4ed9806e3b620f1c04b03c5079602581e483cf012c0f341eb809607aa1bbc04d06ed0dee026837a86eb01341ba4373809a0dca1bcc04d06f107a602581e8839700e40e5409f806a027a04ec035013906d627a81b4868f13cc1a34113806e) (ReplayFast.packedGroup 6 0x176477851e38742100a8f0c5d321c9477e0bb8154a3bb0e7c1aa4253874a4762124c2490a82094a851c39f2145476e154810ca3b3053c8cd51d78a36079a8eac39906ed474e0e491290399474606c809ca39f0cfc1c98354a39b0e041b251cb842601d28e4c14f238f034c0d151958d22196a8c7c133232a463a821c1892085471603c80c50151470e872812aa3830e5c1b951bf81ee04b28dec46706c946ee34c91a2a10f03c484351b98022006403a51b7835a0a9a8d7d1af02210b1e7788110856f0b1c15b85a4a36b01a403582b505d546ce0708402a363043c8d7ceed1de146b621f8354a3573a1410d904ca353160428f51a785863b5a88fc083010a153a100c201223d46961e680a8a34705dc83a518b805e462a8d0c2430519467e03c83b7013146760a29042a33700d406c8074a3330e8420550a9860a42a21a1c34306b50996132826b0a9d042607582ad02111b2e08586cb0905421e0a590869d8701b476151978822122c2db8452a32b4164085467f81c619fa8c0c39b08920d528bbc24b04a2036c04e4f89810e3c4a386c56b0b321c342a585a1232a3e248bb918105a13e262a591851f1146563868b54a327162c5ad51918266463e074811aa31b0e848645179a2f22eac1c38bbea3173cd4328810aa30b00e401a8250a27b152c2d084ef09ea1664127824b227a461283fc4ef09ea41fa860c071218146261ce8356a30f06945a9518585a207328c1c13f01de04428c0d17d028e3bd4127517f828e06928bec14701b206928bdc03300622db28bcc38f07162e8a7b1c1a71ec545de0a681a501be0364127517588920d6a8b9c01700b202728b8c07f017945be5ae8b6109ba2d6a8b6c659023945ae0a38114a2d303c40895127827e449a8b3c4ef09ea45228b2c01f0139458e1ef8374a2c313e45ab51518286167c23a4f8b89e213d40f3473d96ae10ac5ae470da272181c182856b0e1a1cf239fc4ef09e610fc1ac470d80c21c345b2473d8ad60c1489c860716ca3e2c8a8473b8e7a1cfc03a47398e721cec03a515f87360d5a89ec037227945760a48114a2b70e6c8a9515589de13c45818b070a4e2c127c4cf890b321c348aa81a522b344ec2f45145862a45128abcb6909f22e428aac70d1f4d451e5af8b1b02d605b45a3911716613e268a3814d1f11454e06e840aa2a316648a38fa70bcd453e3948fa29ecf16641d18f669fb716647ed514d899e24ca5e1c15d1785452e26a8ae8a293082c0e64bc382b23c4a5a2cbb31786118c5a251478e1a430a8a2c31b1489450e0a991418a92167c253513f84260baa89ec0f101023c4a89dc4ef09e201c40378530a27315242cf849e8e1b01ac06f80d90e1944de03581a4a26b110c83351338746038c20451318b76184a80fc5c3203d18d631a8482a25f14ec2a08272a25b121435386cea25706c415351298ad2141284cc1452131449e077810ea24b0eb41f4447188e21692891c20503cd4486077813f0259447e0d481c8a23b036c7664dd784c6375a88dc20304221482113c2a3044e0bd288cc147021d3f8e2918fe30a3934b6285820d0a0932c66968c0702ce32c288bc14b1db144562ea85a4a08b31540c08cf09d63034c7eb48658092011c0cc485f82be3cc442f486190ba0bea42fc15f05fa21762a68eb090b7037c7d345598ab2218242cc20b03a120de2d990448cc7191c331460f8b66183a2e5c4ed0b95156642e841910b6108420f85a30ab2219430f86870a8e161442f837b05fa21641b1815f1f8a20dc2688c7f030234446cf8141025518e67fa8f071e29173e14c85cf0c71444e6b783351af90466263811919e13cbe0a1812e90bb3cbc2ac886510ba1284253854d0a8a152417d86190b4a18042db84c0a1f31c8436b858c90bb2174889855910ca43e47ab8858a1f321740af88370792132c20090f5833e3692797c7390e76214c797815f063220da2acc55910b943c60df90f89fdb0dc42394e9d87520f4a431c5250b19215e77e815f0a9a0bf2423cfed0c2d156687a85711d3a185c395862521e2218c2d987310c521cbc36b855910ae0fdc2ab85910502211c2b58613095213922acc303108e0a042ac859122270fdc42b4e9d898a3a7442d511181020be274ec4c9099a216474e8836a21f057c750510d8a4e15bc78a4231850208c278ac5591e29165e15882990b2d442e7fc8355067e11ca884c20d03a1105620a85e3220f0e7c1ab51058a5217a2881c3631dca133c39786b907a544061a483bca1ff188430e47038c421c42359c6b30e0543f620984a0a1f70ec41ab50f9853a3ab41678149022143de2aa85f88d531aa437d50f1a1e2155425885f88e0b112416646858d0a1c1227dc52709f543c62aa90f0a1eb172442950f1a1e217e2879c4b50bf13c167828616a1e312d442b50ef8832169280fc569203d17f625685fca1db100420580d707d9422e0b581772115048e012801f024641b2875cef10cf543a615681bca1cf04b4872c0fb01f21692871c07f01a20272870c36521bf1aac32450dd844207842c1826ea1b7110c33d50d3a1a618ba86cc42b21af03a408650d5853e0baa33dc1470221076628781d906d21aac33d50d38ca619c408d81d702ea095405c50d1805a033431750cf804a00840c4816487d70e8c20543518c761a7404c8351045613dc0e843e587ca))) (q (ReplayFast.packedGroup 6 0x49327f6c3711fda42dc23d485782be3cc442b52b9810247428fdd1fb02c94ade30f85451d1d18b62be83a90c594ad605b8196a42b151c1274577a426485424f45158aee1452959c5530a7128862cc84ef1dc20b3a50dca2114354ac625b8f72a55f06b42d252ad8c0e3882300c4190c0e18048138ef2944328bc1f98a20a557027c90e808509494a760af8ef2923b4a7448e8aaca5530aec2d252a787360f8a56ecadd097222f293ed27d1d313cbe9079124827f04fc79749a9863621e24b1c963135209ec4fe52a581b2430a8a6c15f2095452e8a584d32299452e8a589408bef12ec2fb52a3820e32aa48ed29d06422472950c31f13a14a7e0cb8193010e02f294ec3150626252a94dce511c7a10ac66549ff862227fa794c5871e514a660b181611e254a5e14e923ca15b01b485652959cae31dc0c18d0ea4f349e417e523d82be48f2949c39b06b9258e140827f12c53f067e0811ca5230dbc7f14683846613a43148682a51f1b7c274528d829e068a945c57f0a3940b62b5870d2059391e72386071ce54a261ce835ca50f1b5c370528584fe15d42c85283807600e42854d8797ee36241db8d86a503085413d8232a4ff447c04f527d9e2e49ee2a485a4a4f3087c1864f17853e3c5a93bd0330b49117e22f870aa4eb0bf417c829d06193c7611182fd05f20a8c15292210a8a0ecc1d88f1d009600aa939c59b0bd149c60b38bfea4df16241f45051a0a21f2a936c29d209526be4d68527135d49ae2ce85e8a4d30ea429c4ef79dee0b92159c2e30565499e025804d0a4549962a6824c8cef075c33b865891c7238c13d88f092df26dc13d896ea4c701a48b252619de2044a92fc3ad09453e1e01380291f0d49761f991f0a4b70eb47935259885636aa92bc30f14f1494e2b99252a4ab16241d6854e8d0b1a142c8525387e616328eec1c723ba008c8bb51d7853e475a65fc57f0a3d32f61ce8354884f32f42138cbea3af08748eb52518046009c0b251dd8b86477480f423381261594119524f9aea346c0bd8ce2a49b159429c524b841e0a2a628cced03063142924cc4b19ce060c6c74e2982da363265eccbf085210b47144cbb98a633bc0c18db0884f32ec2138cbca48f32346538183186949166008bcf03062f9a921c1492125490610f829d05fe0bea7fec2ff1ff93cae2b98f2aa47335d467181831891217642e9238a47f48ec17c523d85fa48ee2a3861ea4733cc417d5237a09a3d3291ad11f013948ce2168cc0a447036c050434186820d6a696d2231ae5072669681c906a948c61a08354a44732640b48d1aa27b44f491189b2940f281c18b8a7a86df01341b7802aa45f08140f2522d8b4648ae30f8545094d443606e8e6e89fb154c293910d0d5213f2914c211052944f6140827b140938de89e849e997f38dc65f842b1c55489e0248047032d48960718294a44709fc4b452218b460bc42524f1d84de3c7413b45079dd63cf423d41c99a5a01cc1cf81c90a0d23ce9108317063223ca910c913063a271a90fc0d505293cce42e8f329a5b142c69681c89e4f1624793521d8102027a90dc62d0df129065209219862a0c3c5334a4195420c6c520486182be2182797c0ef02550b46797812f027e0b4278bc5a305423c5a90bc4a10946108490ac3b30055484e20f83b1093d475e0df81b4a27b167c2a742318376085c1185111804208748bb4083813e020c88850a1826a428221cc53d2279105621c841483b30e140ec5001895a400220ec04d08393fd62aa8ff4a1170324845412380c6048a810c0ef2041440e2bd9102a35b15fc7f1434d87220d327b2c0491ec9042609c8108a34b03248d2519f8192467a766c3b11d99436609b90d8a1d307dc87441cd841a0732280c3a30a010f761cc83dc9d530c047545077840e475a835c39d2359172e0f7906a8af315e42e550638606418a834c20920d141ce064907690ab033c83945138b8a144a373c1330dcd0b1601b82c48ab3156442a5171828e424a804c0d122e11cfe1ce873e8b87170c8044fe587263f921ecc39507b13be60d48ef88a330e4c28c4ee180723b828fbc589016e09da819c2a123ed1b2e09d86ca9eb30c1481942c9841e3d62163c149022a0b241635211871a033c317520f81ba0282906c5c10a11482e2c48fd6a413010409b8632a047072481181caa0e301cc036829481570024055469f8a7e0fa21f3c58907cd073628181cc891303ac09d816920e10d3609e8488800700cc34f863300060d32903c0d51fad481632083fca40703840d2520181ba42328ffc53b0a8e092a8fec0e11f4d19fe108867ea3f7023c046854ea3f3038420543dd8a2e0f741ba51f7853e00aa8fac0290395426e0d4909aa3e706840b0802a9ecb05047b251f187520ef27fac2811fea47be783859084eb051c0cd426d84ea151c13651318ace44c2754ceef0b7e3aa21acc4f309de0d6227dc55309f546f60698fbc9d9b008c013841f02ca129273ac0d91cdf02047664acb959622a425b8892959712f425d8aca990f321c73a83cd1cdd197e0aa865f0c95463e074918ea32b0e1c19d83cb2379427e099909ea1430b948ca811a81ff03fc85051ed877205b403c91eca26f01bc89b51ed818a025a8e6c33b2399135e26d84d6a3d7069c0eb51e980660e1c79a51e7872e01d28d2c07d2349422e1dc908aa3cb) (q (ReplayFast.packedGroup 6 0x4d8e27784f52699209e27c88269f2b2c6c5a8822f16992e067ca8b3085170194030828a96432e045b4822f16411a8e3518364a6c30d242294b9396f2143c5c94b6796ce13e45c2535f89e213cc2378376a6a711149a9535d8282066a8a8c1751e9a2d92413c22f164910762778827104a038c10785a109e216641ca8f5d0592454420e5161a2c22d32599cb3308562e12594cb77171a08bc594535b834a2d429acc4ef09e242560369094a6af0fdc4d5466f85ca19bc2e5532989e213cc9945355850226824d7c4ef09e226ba9a9c39d06b14d462c58b8ca69f13bc27a823b269b08240e5519396c6464c5a84ba7837626ca5b9cb7309f22e9a9a5c59f09de13cc2cc839d08a20d6a9a4c5e7074a1ca27c4c0f71f114d1e1d28530a68734ac0b58c04a4974d0c6554f5b81be492a6e9c3a11eb530ce6e98e1d045e30ca9a2cd59180a08bc6bc534382da301293cd27905ed1a7e29d869ea68315a429490969ce309ec140878e9b6f122c2f14d639b6e358a736c2c305d5321664283d11cd9322e73e8e71079a322a99fc41926794a3e1d6928ea2070ea488153338afe499a973cd9d079a368a91ec39707420f8a90bcf2724fa4b9a6dbcdb70a1e367a84cd2131d7a485a60ac397213211bc01383729817302c60a820503c5074e91e81d326654cf6024804d08f54ce63fc87f700554cce405904f863624427ddc5b92005202e82789528fab024c5714221883249ea0e9d23d02ea4ccc0e9815f10ca217c3ea880b1d3608823eac15f10ca217c262881684431fdc264881683a748f455d933915722aac26284cd09922a8c48f8a971d4a12a411081d3149108862fc8561150d074e20c83ad1d363eec44487d50fa61c84377832f13ae074c1108ebea67348f455d8aab098a1334264891f1546106454b8e9b0fa61f545e185b30b4a4ce499dc9d7065e292299cce9b1d7e02dc2c48221036209da956c6210c3138ce9568e32a66f122c260533590ba3cc4304927aa1e33c4c2dc85a5083e104c878802aa47b48f499c93371eae132c790933513d94ce679088f1062e244299bc9471e420c744fe5335865a244291ed22d1e42275c18b8a48a45b057c916923ca6672aec4a988331062217a959c1372109479e02691e69fdb15ac30943679ea63a62055c419075a3eec7f6405780ae18cc355864501560d9a947c58507d91a16360928e8467155c2ba827d0d0a08ca93ec39506ed49de2dc8549076649da93dd27b094d1ba62dc841924f914ce27592b2878f03741f543bf878e14cc1df44ffa5621ba427f41d3a5ce074c8fb53318aaa17d2997c20d03954186089916920c14cb60838c9ca65716e401c803705a50b562dc82cf058e0b52469c28111a53b7e76f81e8a6530e641ba5323a6461c5a993c3ef09d14c960928474a37b062c8de4fbb8b020dc47dd818f07d92a3e26484c5151d4c8e37492b0937f0c6c18f89be913312bc2558898a6430c84787c31b107110ce23f84328dbb036c84646bf8d7e1b72337c66f0d1d3aae2a984b706963c3c958471b8e363b022fec3f50bfa1c6c755531f87ea13927bfcf7f1ee53c3e787925ca63b149c971531b87ea4a1298cc15f24814c5e2aa85fc9fff0db423d45159ffe41ea0e9c35f03a6145298ac5b70bcd10c61f883a908614c4e2c283e29f6f021c7db531187c64c3e1cb83769d83131c760530d84fe3caa985c08702c94c264c586dca60f067c6d151cb81be0a527bfcf0725093ad61d191ca9cff18cc3229304956f0eb49734ab585023caa559c3f109863dfa557c3f109860f24211847f095639fc73c8ec323c52aa62628a958b8e1bd2542c3f50aaa138438d85fa948f0e6c87649d584424952444c889156e0c6c523498b8c4a17e2444cab321fe2aa45428ab51eae2a542ab83f51e422754444898b0df64a124c5c4b10d5a18948f88eb5203a03041a4898a9423104424584749317262c55785c314213afe05b83ad1d7a0db475f50c5864222327b1c1ef1ec519d632b867521894c1603c80a6a60712642d2420184760802980c5b30c194bfe1ce803b008e035416452fd9c2e32dc2158e00a5f70c6448052f9828e3b6297bc65102194bd606d82948453027c90e822905f5401611190048d271b5c349518b81d2462a780cf010402147a510c5a1144117de2d485f68247016c09144ff8b5a13fa28ac5c50a294ac62d492b08e2f16b438b50d38086434a979d29f01aa065a978cdb1194e05b460052ef841a0b32976ce8f1d4a3ae2975c5672505100e0348402a5d3487404f83b31d314b9e05b8ebea5cb15cc1fa858ca5c715bc2c652e18b4a11ec775814525bf439409452dd869214947df4f2b8aae3caa74ace890a7e3a5296dc33f06ad4b6692f8ea10826130296bc3f70aae164296ac5710b192b861fa8ae09d5f13247574e9d87e23a72934cabf1d4a2b2281dc56124d118461ab84548b7f16fc3084705838e1c142e14235a07608d2969c4b309c92b0e1fa83f71585285e1fb8a16a5a30e7422a52cf869211527acc56b1eb14b362c4902ea59714642294fbb86e211ea11fc4a10946166c7dd4237846e08fc2a752c98b1240b2963c4f121dd4b161a491f0a58703e409852c18aaa17ea95fc36d068d3c4628291cf1e214af601281649fe70ea42c68ff307a53fb620c8fed1d354aee8728130a49b130477950b78752) (ReplayFast.packedGroup 6 0x14e2ee8bac80a30144170859910b617a2028c0df00a20954108829280a3014409e8b5710b62e92028c0cb05b201440f9804309de13d4029906920fe2c94154802d1ded014e0218b6d22f6069c7e7405183e613bc278837d03ae2cfc16e872903ae2cfc029805106fa2eac8bc838501c62e8420483c907be2ea45968183015a19d432241d789de13c41be81d70e522eaa0ebc37d16260e149af8ba0819707cc0658b6d034e0cd45c286690ce20b640eb46698d1a032c5b6804f03e62d5c3348b2d018a2c943cb911d003e0b6417282a9055a446459a479784822e5a334c66901962db40d3854b0b42011c3cb822b0e1a172c87482a9166a2e5c50082fd06111e5e023868d01962db402781f30a96168416c82e5172e0aa41568b3514020bf418340cb8f2e2e1406380cb165a2c945cb824520a9026e5cb8b2d164a01fc04d4797a69e2e5a39ec31b137509c627884f504aa098c0f58b7a82b71f6c3e6827109e213d40ad873d03ce01ac03781a3063224041718b528e7b150c2a5896902b63c2c13b873d0fb61f3413885a106321de43b0890105fa0b8c7c48b3d05be2de239ec5430a960bd6023804b04ed056e3e682f50fb6056c138830f142a0b8c1848b8e85eb25a43cb81750fb6056c3e682710a961684277853d09e20bd439e8b4b00ce00ec01c80350f5e0c34171824d22ae1ca45ca4969862e1f323edc7cd062e1f6c3cb8f0a8fb7150c2a584f10fb63b2413793631ffa1f341878a208fb709c42d087cd0a86152c2cc82d312d23ff418787db144209cc5009140944313bc558815b157a169c2ad84f1111209e455d85270ade163c783933092d309c42d0859905a60b3c0ad85430a9625a40258bb504e6280417e830a92d309c42d0859905a60b3c0ad85430a9609bc13b804714e51de618c830f1241056e38687cd04e213bc2788a751442056c18088891562263c18c83171242276c3bc8969269e2e2a4b4c54b09e225a45da8b7f23ee2e545c9851922ad25a62a1854b164209ca3bcca750e1a28840ad83010f9a0c5c4ed83191242150c2a5833505b62e0c1398b3b031a2d420adc70d02b61f3418b896882b729d43e682710b42056c5c68a150e7a4bea0adc4f50e1a13bc0e78a75164e152c2d082fd0f9a09c418c8b4b16d21de4472877702b52d2e27788250e7a2532593c7cd04e213bc5588b69131d28863e682710a96168427784f505ea2ac44c7831713b628840e78b69142928862a1854b0b42166451082cf26c609ba53ac30f0f9929ce5008f8106151f363e686231cda3f6a3e6cfdb0e1a2dfc53a8fdb0e1a4d8c4c285430a962ed47af89c904ee1f342778a7304e216842cc8b7503762f345ce8a0b0c0e0b4c5e3887d20aa2804593816b169529d62788a7509de3b6c5394fdb8a8613c427a854b1ebe272413781e700de01ac9ad827109e2150c2a58f5f139209bc27a81e700de01ac19a91869ebf1f2c3e6854b0b42433418e82fd02b6245276dc52714f139b613884ef09e216649a485e4976b13c427a8ba78406079a39ec73d0096150c2a58f5f0e792c8682a8b208e7b168439e4b9fa6a617a25c6d32b0f5d2e2e2a5854309e23b241374a01806e13d4279808701e200aa4b4c96909de280413884f5039e2da44dc4b8386021c3413885a10b324d3c1698b7f04e216642f4935310b60c3c277870f15612dfe9ac922896d30b8c0dd8b68962b01c403982ea84e309c458a839314052c561388b1514052dae0a682eb00d6430a58acb6b0e1a09c4581936509e201b4039839b052a430c591919316292c8e5918b5896e713bc279918896d713bc279827123124d943118fb896cf13bc279915e9667053477a4b23969e143c5b14827904e2f32589c38b07222e92588c1491cd92c0e27884f5224526be4d788ad11a212b445f49af935e2c0425d8b0e935f12d42578b08904f2dfc2878bb48e7b056c825427189ea13bc138820b03961c348b382c10c462e7a19bc20f244909c6138862304e21cf45918827066e1c344d7828116051cf61388827066e177c8aa86230e1a26bc140873d16072e0c107829501be2d5239ec70d16222ccc107829501be1cf45984337904e09c49b28bab16262d9c31184f1160a15bc2778b030aa60b843869355066d2d9e9b28271173a2c8e5918b378c0e188a591c59f0b32177c2264b13a6ca2e742118b11166e10ac2ef8bc496230b0c8ae482784e24d9427786230e1a177c5888827160e2dd45d58bc5174e10ac17382e9166e39b45ce4827a6ca09c43118b0d0bbe2c442778b1322aa209c5b984af119d209e9b284ef16261c3c13886230c0e09c4311870d136613bc58990c301be03645b5882716cd2c4638689b309de2c4c2cf8599089a114c3038ae3119e024c591917d0e1d10765e68bad09f22dda138c27109e213d410781e726ca152427784f3179a2eb45bb8b7f09f23ee45888a7302a20754287915114022ed44a68fdb083a3c9c1ba470fa2c22d8a138d3650a86152c277853d09e213cc5e68bad16ee2e3427c882516262c442c5828104fe3ee45e089ad14020544865870f1db62dfc138850f22c62ed20adc15702b63c4a599cb3317152e9e5898ba714711f6618787d89e17272418c88f48f2f152c2d084f509e61e544e48797061e276c78582fca6cf038486153658bba2d947e9806d21853f4e27784f11fa5)))) (q (q (ReplayFast.packedGroup 6 0x1f143ffcaa90f791f4e18d812a8f7304ac18d87b88f970c6c3df47618fa619dc3b846bd84e63bec13640ab81563a6a22ac41308a504ae35e8f21007600dc2db841308aa1fac25f88350ac212a4229847d103a04ac8cb880f00c6018401c806500ce20c420583f724b61ffc2618a850ae63df42d386e11eba1b5c431920c8257018c030819d0d7a3c8401d8037232e203c3b0881d0022018c09581190f95208601b803b0b7a104c25f84548aa315442ad85552506208253ac17d02ee33c2501cc5502f630ea500c41308a91af679086bc8bfb15542fe4895806e00ec44a4969994a49c469248959b2a496465248258b0e4ab235ec8070d9e1af23ecc1a50ee712bc65246bd8d7a1d3a39fc5b5200d1af635e8807106a12ec3d790350e3e1a242d890508d9f018c03085bb104a0694418881d00c200ec03387eb08160d2c1fb8d928d7b1f2c35e829d0fb11af63e587d9229a0c643b045fd898617f234cc7bf0b761f2233bc3030ced025603c80c5012a4c122ddc5bb25d519de10d856b230919b602580470a9a151413b45cb8b961d6426787568b97134c26a87ee87270e4c96d447786420c4c4ed44478876111c2d243ff87fe397c1e68e5c87ff0f441e78e5a86b70e8c500435986760d921abc67702350d362ed8b64850b1a648c841a789de13c429840cb871a0ff47b0848280a3014406584ef09e60d5a065c05114060d6459584ef09e6441c5b38b6312d22d340fc8031008e00ec27884f516b60e3c142935316ba069c5a891931626033c1a6866d24122ce40778f1300fe3e548918b4f0196172a1a6c0cf0d7a0d6c1a68b5e86b713bc2799174869b4d4c5ae84df07fe0ee48718b1a834f0a149a985990bd20a1402384f309ea00ec5ad81a7019a2c6c03f802b01de2ce49a98b5d09de45d45af84df015a03542cf84f1041e3b9c1c98b59164611dc2318b0a834f25a45a680ad169e069c06a828526a62d741388b6316b60e3c0fc8031008e00ec27a84f3069a2c6c03f802b01ce03bc59c81370e7d0d365a7804326a62d745b18b5b071e2d340fc803109de13cc44a8f350d9e1dcc5a9835b084611241a684df16bd22569a98b5d027a2d4c3b9c20f1dce0e4c5918b4709de13c4279835b08922d7c1dc816b11290a165b18b5b071e2cc48718b1b019a0a143b9813902762d4c97f8b5c8ee725a45a680ad169e069c0218b6303f200c401d84ef09e618c43268773168e29d48474773815a2d3c06a804709ea13cc0438f8900562ce4073873f85be434a142cb5b21c62c6c0668b3116c60e3c4b48b4d03f200c4023803b0a9614f427884f50b322d448c98f95049a1dcc5758f89167204cc142825515da05b45af8b550e7e181c2f4830d05520b9c7b181e5169d2bb627784f314ea2882575cb1b170221324b4caed15d625a2589c59908fa17a2575caeb0b322e7a576caeb0b321cfc2f44aeba2ce0b045aa4a0380a22dcc0288a03073e3ee21abd0c106ad2ac62a1854907d129d6211835a94e716642f44a218266462a500c4ef09e21ca24ddc44922e110d6207843492d3167c27784f30b320d6c1ab839d08a109d606c82748fb7036494647cd979a4d445e046f180b606921acd14106b21bc402884ef09e61f349a583568f9b028c02885430a9213c45b383e90a321f34338c671177a0f345d947cd80a21cfc27885190b3e11cc3bf879709de2bac5768ae90f9a149c57747cd80a21cfc2778b6709e6441c5e48bbf09ba2f123cbcb450f2e11742308b408f2f2ec42338b428eff050482146f1814601442a185490b3e13c45b08b6707d22d6c28c83cf16b244e439f8b5d22de11cc22e8ae88d1b2cc45af816d16350d6602880f106b2112489c435986b201c4088467383120672338c3cf07a22eba04ad089012919a63318154866f0b7c3bf40cb8552449a028c5490b3e127c0288b3501962d5c170c147240509c60238a0083af13c4279927c81972d5c0eb8ba31752014459a85430a92167c27884f3028e067c0d2817500da034c8a18b2d07d22d241e7837501962e8423d8b3f08ce2ba20ebcba31752014459a859f0b42166426e8ba5210e49ea065cba31752014459a80370a8615240248f8903122cb41f483cf1265014e0c691c680a301445c28053066a2e42028c053172213c427a8b5700a22e9c5bd40ad8406099c378409b81c24d72029cb5726ce2d5c86180ad170a2c0c5bd825b0a86152c1378053013618ec030805901b2034c5928b2d019601e404a816716922f0c5968ba30a8615245d483e9030e0f3c47540cb89de13d4115822f20fa2db2056cb3316ad026e5d180cf0192033404d8b8480a72c0c5bd81d7167e04cc0298043005e02b40618631019603845ab40cb84e22e8a056c1d7167e04cc0748655019605d405640cb823a032c5d44271871a45e42f08ba483af2dec0eb827104b62cb45c280d5041e095414941d78a86152c0eb8b8504de0b845d18bad066e187c0ad831b13890cde2c585dd17550b869b38b5683af150c0eb81db8c3e056a0ebcbad041e050c5bd80430ce600bc27885dd03ae2eac17585df03ea2e9409d863101860b845d18337052619a47fe8ba10a1e076c19288888cd3152c27884f3072a46e41ba91f702510b8606680c916ae2c94596818d1d9d014e0fa80531755032e22c84f109e611842338ba5261e2e82056cecb16ad) (q (ReplayFast.packedGroup 6 0x11b43c9856109ee16ac03080670ada101400780bd006a004c00a803b00ca07941ba878d07fe098415783d1185237a41dd828e855f004412b878f07e615cc23687930ac213dc2d5806100ce15b4202800f017a16b462f828f8bf6143c87c426188da00443c985610b5600d401c8c231b9e0eec2fd87210dae1a642c684f90f15095e130825684fb0f44701426184c20fcc1f8881684c30184008806504c20a3c033856d080a003c05e84f7006a0abc13e85c9045e16ec5e942af8aca0854030801100ca0984147857d0752019c2b6840509ee11b401b8039171232d46e08b87055e1bcc85b86fb0e4216442fa882e84af0984236877104ae1dd22ddc011006e00d4009803917c2302460782ad04ba302a130c2610b760184033856d080a15440078011017a00d400a803b0d0e0dd41ff83b717ae0f2c5e845bb8aa215b40088013002a019403383cf079a098c34381e506ea379a130c5bb09ee0184033856d080a003c00880bd00c600dc03285c904c230dc15682eb18d909862dd846d105e158427b85ed00c2019c2b6840504be098431c862d0e321a5a31cc01100c201941498b868b9311b441784f70b5617b42be806100ce15b4202800f002202f401a803900762dbc6e68c5918120eec7b9872104c240ea2ddc06100ce15b4202800f002202f401c83f304ae16ec5b78b7118b2155c12f82611e5618b437c45bb8b760044030803700ca0a4c13f8cb48b7713dc008806100ca0ab42dd829304fe37aa2ddc5bb08da00440308065052609fc34c8e111046177427c8e0e8b770044030803b00ca0a4c13f8dfc84af155c27b85ed0b56095c2fa45ad806a00ec63d83bb17a5095e1f985570afa0ea403080670ada10142a8800f002202f400980650e421c6435c86d70b22163429285ad07aa2cbc1af862d2516095c0f28c5e8b5b0fcc2ab80110026019412c825d0c5a078c5be45978b564b022b6cf570aa30aac418846d106a00443ca84f721561c8436b8555250a2074155883107ee1faa27bc2ab0f5e3d5c3d580110ef609fc0308065052611b43d68555006e00ec033879f0f4a10241fa92850df6189498b87a1232e1e8c2618e0c88db00440308065052600442a88e7108da13dc6fd455189ee00d401c82490ee213dc01a8039049200443b2846d04fe37ea236c62108d913de23684f70c42154227bc06300c213dc0d28011060a0a2c18080350f021dac3a2827b17e6024c3e7455189ee0c14008828b0aa2018c03081a5006a00e49a2455180221d9419187688a27078c65f45118c1a15ac18344f789ee16cc23686210b76019403385311f4513fe01b80351f2513de23686211fed11b6155846d1042201a236c2ab0d9d0ffe1ff8c7b18fa0f2c63c443582ce34c2213c2ad18250aae18f801106361df2095c5c7098a211a008c12b0fa6004415587b1229a0c843aa42ab862a04aa008c01102560a747ce40c18a7a152c2a484c11c6d00462a885130ada00443b3806300c200dc01d876d0e6e06941a58107193d0046008812b06361f2433b8f9c8023004425485130256018c030806500ce156c06087210e321bbc36b8e9708da086c213857106361e6415587c11d8e17141908f3f0a4e1d5496a851123ee0f2c3da42ab8f66030438f86c10aa216b4275812b0bde0d2c27f93231d5614943da90370f76171c207843505561c2a213c639025500462138551002200dc01d8513069612dc66684ff0256018c032831b05d61e641568e2a884f04ac18d87b2802315b4289855100c6018401c803b00ca019c00887670f5a15ac39d93010f4a06942578f6f1b66176c44a401180221f4c3e440118aa2018c030803700760044236856b2602176c2ee81a5084e0b8c3a087bd020e1dca236c56d1f3604aa008c5b309ee160c278856d0a261544211806300c20044009803b00ca019c28e82eb0bd2125423690370b4a102415382ed0cee1d843b4876d0ede0b8c1a583f71c4d13de28984f70aa2018c030803700ca019c29885970f521d1c08387d91029165e2b6812b0b2e1d9c3d68677062a1e6a2cbc5970256144c031806505d61724293863986361f122e4c12b006e172466082e31f3917262a8803b020e172417187408b9338e42168e2c8b2f15b4289855100c600dc01d806505da0bac2e486770ec2165c3b445c9806e00ec41787c90b2f149c1718e39246638b22b6c56d0a2606ec31c85510b5a13ac09585ef00c600dc01c803b00ca0bac3e285c905c6165c65784251b8d18e61158551025618540308037007200ec0328281052a37146df8dbd195a10b459b8dc28adb08ac289806100ca0a543d582810f3a1eac2a880610076019c1a587a508160fdc6fe45138aa204ac01c803b0a261e9c2dd85b50a121a643d687ab0a4a1d9c2d485710c71144e09585130f9604ac34c8f9a8a2704ac289856d0b760c6c3e44513807200ec74f87210dde1b5c2b685b50a26142a2b6c7cb0255144e2a0853b0be608ac0958061007200ec03282950ada16d428485290a4a1cfc4148f8d0a251cfe2b88f148d3300e401d873e8aa3203c3dc87d30b6e00ec01b9197025600e43df86990f76483429287b30f8a15442b887ff0e5e1b5c2c683f70f7928060208a20901f203c01b803b0f7216dc50087d30952030441087c890c7169c7d2480f8f7200ec01b91970e323a5c09587d30f76) (ReplayFast.packedGroup 6 0xca6191832914b5203e06a8074900f201c6178be302d22faa403c8071a8205b4648480782ce05ac66b480587264a9c1ae47ff835a073a3fdc9fd07e627aa3fbc3f707e2228a3f8c8bb11260fcc45047ed87e626623f5c06120822aaa030c06115060fd453e47e9899239f2198d21915410bd62a0853b05e90cbe19789b5066623da197c32f0662239a3f2c3f513c91f863f089ff15591f869508329064a270a3eecec503691f662948f008faf452c26684c9098a24c23e9c43f251101ce249807480df01cc03784948f9f0fdc75347c98f9226b418d897c8f970ec43ca47c98f9226247908965245a0c7447047c986223c844b247c5a61213923e0c06905d5055e152815705ed1efe53c8a5b07ee29c23dec9b326ae265a119c7ed10660fdc40f4215842a08ca3ddc6c120911ee603890108f6b083410982d28f67155c1fb92e28acb159478147b1898a3a5c54a47afa5a211423d6c2cf053e078a3d5c0dd24691b2609b84870d92018a3d1c57307ea1e8a3d4c53f0a8a447c8e847a781da477a33ac28104f627921abc4ef0b6a1692003c569212d00160f886750c8a029c002800706ad1e9629485b50bc90efe1c98343251211ca11ac0930d621a0411a83be8f471384943858c8f43027c050801f20711c9e2aa872715511e7e04081648f3b0fcc37943c1805a00cc1d4855707e60f023cdc36309a231fa007c00f1ba51ba600786e88f33003c8784795801e49da3c9c00f23cd1e3e0078f328f1b003c99a478b801e42623c2c00f1d7d1e0e00792908f03003c42e477d801e3af22bbc00f0aed1dee00788568ef3003c78e436f801e0dba3bbc00f10bd1dd60078f168ee7003c4304771801e3d923b7c00f20651db600791f28ed7003c5e14769801e3cc23b3c00f20d9106e007841a8ecb003c7b546e5801e1b923b0c00f1d151d560078f1a8e9f003c78f474d801e3c62148c00f0521068600781a08057003c0154075801e01d23a3cdf31be20f346304745a65e17aa3a0cc1d045e372a39fc59f259e014239dc125032d1ce62cf859b25751cde20f841906f51cce00783a11e951c2e62b818119e9190609a811a87fb0f3c26d818307fa19048e246f38ac23dfa01bc38d006d1bbe0a590b08a0f168c283455f88b22aba118c55f046118b6257862c834f0e8c0d34673828219ca367c31b0ef10dfe2568898840308041a1435986fe0d6234cc1ef23d51a5e06293048cff16e480742cf8b720b3a33ec18b1d6118f62b491dc85a316e41684415866a35ca100c59b082907660fa81d8812f155c92e4013801e0e941088f6a80130b2c100400383124082000c3b7000618f404b80010012004a33bc183026603a4233846d22d900de26e80368c7336e40c38c568c5b16c482f46278c4636e230dc00f25323cea0d1c047009a0f940d145fb8b66184a2d6c411091640520d1c5ad0fda200440f83f1034612cc3a845f9830233aa0d1c047034517d65ff8da30b930edc6ca41a39906016c02c804d03464b9a2ddc04d009211e22d6c5ad0b760c843ab45bb899215f22d6c7f30eb613542bec5510a2515b62318c868ac734441e68d168aa3016c02c81a28a2701340238da518aa0f346cf44ff89be3692169c5b905a5112e2dc844b0c4d13de0078eb4888f052c22390b088db191c35380a900120d921a7c33b06fe0d3a1ffc4111ef50b2600785e31f5e084c7fd42af8baa03fa155c14b087642c2147c5730dae1ae41f98ff28517021c1d7426184c22c3c25988d084c312c425e88be84af16dc6db4251866a36120eac00f0b464cf495f802a80cf050c36c85b925bd0196018861a80c704dc08e406187ee0fcc548403b801e01d416482110bc900e600780e30cfe0b242f24037827611840c184870d921b9a01ac00f00923de200ac2db2321004e01983b7070e1a82008c53b0a8e0942007c00f0022004c3c0830f0ef9004e0078311062e1ec2007c013001e16e401b80391d5a0bfc15580150eee158c3a780110f2a1fac25e92810d021c842fc4015801e16e401b80391d5a0bfc00a8011006a39c43b24035802a003c2dc803700723ab417f827f04f61dc200ac063002a0184008806500ce00d4399831d0e7100d6007806100c616e401b80391d5a066c00882ff051600d45f98c9916a213fc0b69003093235ca00ad297001d004e00785b908da0aac0088037006a00e441a87930fd2004c00a8ead05fe1dd43a68565042a09ec0499281163a2c7c33e862d1eae1fea00ac46d0fae1f2400883230f25004e007801508da00ec2e18013105d0056008828a802711b4008879304fe00440308065052611b4155883510460044009806500ce0754298857f1fc611b43e482ab106a005412b85dd0e21095e23680110f26003c7c2932a802b11b40308037002a00ec03387fb06e6465c402840910360fd46fe8cb51c2210ac2ed8e0883ab11b43e480650022004c0f18793055620d465f882d0a4e07546ec400f88da003c3f48011001e15b427b87830fca1f7485585550e421b5c94283f50fc1003e2b68011001e1e143fb857508da1fec2b084f7215609fc39086d70b220fdc3f8400f84ae00443c7857309ee11b43c985ab07e6003c7fa8764801f1544007801104ae1e3c1f9857308da1e4c2b084f70026019413087210dae1634292851284c3158434b400f8022095c3c783f30ae6))) (q (ReplayFast.packedGroup 6 0x262032cee30eea06440c187350eb62dc201ecaf30882000421b843f0bb6002c59f80110c3d002e0008b7f0c3d0006579822b037a08ec12182390c0e124c2ef85db10b610fc2218033086e1104211918d17120aa416985a103ce2a5400085870b0a4bcc38a8b1d0d26351c598864d0cd6002c0328ca08003110c2ef82d303ce16848c684930922176c42d843f0a9e126c3ba805d008e00f402c8293165e095434980331dba2cd40008f410cde060c73f41bd95e610dc5c68b8f0c3d002e086800b01d206f466f4b8f8a76151c2a1882d04992e365798607086e11045c4c309170b2e145c3c5430c3d2e162d282f124552de6108880e96eb2fec0b68da296d333bc0bc8d24968f2df43f88d88921f35cc5b48c9890471fc4696858b16e90e2e1c58e0d196a31946078e03104633f2486cd2d16f224342c58b46921b243c293890c83cf080c0f346118826484c30849eb93d646c2579c61f0a8a3cb256ccac315e62b0c1f98ad8970714f42a5824e970314fc80d4b7f8a7648525becbf71c5232725bdc24724692de65048d2902d236ca3f8c7f10fee0fd44474b759952300c0b38d2896e32dc46504b73872e0de25b8cd2102ce2fea5b7c14b1f852806504911314022d0c19a8b6896db46fc0cb4b6982da2fca5b3c16d18052d8e19a8d74835706ac0e74b5f8d9e240c18a891492af0a0413f895696bb340416f8ddc902b14fc932450f8fd60c443fd429184fe1fea12cc02b05220d1a02bd2870b2100fe01f8a091b4e20546be8d9b189e2c6c42a8d5f005e04e41c2850f00ad08b6116825901291a3e3478c9c9683388466282ad1b912c860a291be9637369462783d11b3500fe0228043007e31724d9d07f041208ec7f485a48fdb08ec1464033805e00cc0168bde89f3474c84e8b1a8003108c9068001164235f45a084f88d2726cc646813519350bbe491892885371fb44ba4219942e01843fd829b0aea08642c7869305dd285e50d83f5142d2d5e1bb9312806300bc018802d17b52d466ba818519c52d3613f89dc969732fc8958ed296931c3c7ca87c88e7f166439f4b47968e340c16c8cf8968f0b6c16f8dde968b0b6c16f8d5a81a313cc7c340bd81a201fc05e4b439ae6162c6d945698ad22822027c041009d234e13f88d28ad33b74774856909f10eae2c283e907ca0eac1bb4b0f87a238ba504ca0919412a4616c8ce090ab21540678b0e87172a441c547ff8ffe073c58dc4f50b492a461c3838f1bfd282664c858b195115a61f785690b162c6a500cd690b16360a27ccedd140233aa1fcc50f1411013e021803f187900060008b411b0607e46a5400187de3b74000804f07f213e2000c3ef1dba15a459089b3152228040008ce889f32fbc6a780cd00010fe606683fb07f2300c5fc84f915b12d060fb81ff1aad2cfe83f8209255e474a59ec04b040601d24dacbe717ea2c945f8468f9af60ab46a64065967a323464d8ca9192a325c4da8135071e01943478b24967b032461a4b3b807e30fa59ac1ed165a26c23efc3f707ea1f7a3adc9230eb52cc676e89b5136218c24d9c139026633924d8c9b31361203e023880e965f030c58e804700e92cb602580748717383c1c58dfc9643328476e8c9b191a2f646548c9f026a2c82593cf570c452c9616e82e4964307fc0004b1f8412083c1664b1d963e2c72491c3f707ea248a2fcc5f9189d2c7e06680c9179d2c765fd80c5189d2c6e6b78d7719c60e3c5004855a0e621546324375873e0cfc1c9852906e92c4e14f82a10ede0dbc1a345a79f3e169c83c40e584fe257205ac0b501c9278e2c192668ff727743fd89e2961f031c6274b0b83ce3b247684aed80962bb205ecf2101792bb63b7802b03523b42575c13b026633b2557c4f50a7a168481182d2952b47840964a9197ce2fe41c58a00950b035c42b4a75a2a6456c1d0845294bb17a4249848b025915a66548a0119e514162b485b50a0928862b591d10499280e3739059213d1a8601986a093ff034c0d249eb857a111a4f2c3cd234a437c1ac42bf8b720afc2d249b5808600fc62341f5936a07d40fe81f11bc107d64da8dd503ea37b24dac1f303fe07ec6ec49b383ea07fc6ad49b19aca07cc6c141e38406078a4d6ceb3005509767c88c9c800b09740024183830629d45014183988633740c18d268cdf2fc45ec8be717ea2fbc09982dd03e60ab433749999d863e9a4c4ca91061e297233bc381079619da4bec42d077605b4448482387a2208a4b2c96512fa30c41da8c2092fb0edc1dc8e6492cb398461583bb1cf5239e64583cf07963202470c9b10c191d063a08dfa91333a6440f4435886a304244ac2d3060d21c61af90ba8be317c410c857524364a12430c29d108f211c437831706361564790888c908f211c790885f861e0c444294847861e211a42ec33f1dd5215e1cd840a908f0c5443e483585723b5a418cdb502d232aa417c28112bd0ef62ab86d70d620ef496e858c89ef053407084f6905b16e495448298b0640b2007c047001d208e06286769043082411d82948a0703b41c686c8811b021c046827284d3140c8fa90a2846f06a4134839f0a063b8487d8236903f053c24a4207a136081c3d64433895e2aa48128432903b11fc55484c51d6d079e0d881e6903721c444d832510fd205e6c983bb17f520566278d5f04ba35ba3f6c3f70fd9) (q (ReplayFast.packedGroup 6 0x68c3ed81b121c63a94283cda90c7208aa0d8c1a30a22174c779921d03621c3420c85a501fe18da0d1cb4f0916144420c81a30362067c5a1849e83631064909933f093e1e542508549091a176c2e9862301fe409c5a592ed25c1068e20c81a31e924c020d1cef30b663a9420c8b4f091a14442ed86210346127c90985450a921e542d280ff204e141c15381b11d712abe13f8e0a8bb30c5c188890288ef0c7423b4511955e17845a98b4f0bb210643e6929d0a220ad42d24b538bbe2aba5a7cea508012abe5578ef2968f3fe48e7847a941309f41e78a08968714fc03b93010ad12abe5578e8f0a7e484c94e8419267e4c043ca8308968333fc16d8dee836306c428f4aaf955e3e9c02c85d302b2057420c8e8f253a484c95b876b0aee15343ca862321de06b459fca21060d2abe7528401253a4adc88982ef85de2aba49ecbcf02da30d2002cd7918ae031c00247a784a235e225dc07d0f4d12e625d892d097224f259ccfdd25110ed61da8e79185e0edc731481796c63602407c4f309e215242a193108beb203c2fa43bba1c62cd21dac3bb183e0ed461443bb87720eec72f426f8a761504137480f901e205a59acdb11a4e05ac600428984fe0a044b0428785120a1c03a4537993a14dc6c64b319b62349c0b48ca6965f218477141eba13607ac14f82ce963b01648cc81a295e746dc15381b304951726557880f0b912abe5578315063628f2557c7bf061e2a2a2e4c5c917fd25a64b48aaf17d205b46474aaf82d605a45ec4a9596ea3282534cf050b21282661c8bd502ce31124d8c9b11b69280606b8fd6936b4d0c6da49b1980a0eec6cc49ada2ca19ea4ccd0951f4d2626260897d8826129a418c8311b61239e4738c85191509161858309048a0b4a499c0c90ced243606480cf18d121566d98b6719511f4e91683088a23144418440d1873a3fe43e98cbd0b6a034241fc14f1e9920ee65d924502da491a25dc4bd09762492418cd9d07a2314a411cd4319b2059c618400180021872407c3b9076a2fe23adc14b13d51aee3b78ed08cdf30146da83b91b5115a66da8965249622441bf8892800b35e462b856919ea00146b3466b854600aa31bc08105e205922c5c06b05d515a66c28cf505ba359a29bc1691a3d143e4188d2a8883059c60e443984163fa221bc241244510b62d285e5056a3e8a1d5cda319422fec4be8d928717035401d4347a49636d2177c3f307ee262213eccd1184e059c69e40659b7635e2005c2bb1fd100067ab800b0002052c849800b047200040a5806483cf04d40f34065a35e044427a8549003e0682019c621170a0c2a000c00100163b0c1778e6f00de18840198145092a0e7413e83468067002c31084c100163b0c177861f0002176c2ef899900ca3b0c7de806f052a478c9098cbd1402215401942ef8002002c310861f0a8e3b0c8f18fa7014249d418582ee868f3b0c8f18fa701420c34177c4c1168d09f60a285df0bb62abc54a4229853a08a212cc523235a06c476941f584fa31920f2c3351ad500fe11381571359002e000800b243a027c042803f08861aea01fc5db0002002c04f802323824a2c00f8021014201ac911905d20aa487420084930bbe04b40c8818304563c840f281f5007d06661158d888017002c2218af28183110c250403d866a37da005c00b007a10042ef85db0b6e000430f86870a8a150c2c38b7315e610dc21f83470b4a03046c4828d0ff609fc6b540c180020a343438b7308023e9c069819f0efe0164916815d0efa1dbc0d6850f1682255c1c5400b8c3e151400580010c3e161c146803d0802176c06088231b11030630f8543092616dc7d380d3033e439c0cc403d8c420004186830b053a187c2a18fa08003000401e80c10bbe3b0c8cc806f1d86187c7ab85870a6e266488987fb211a419418887ea8473017c02d84948457248c17783f31265079e16e80048183000401e8ec300de187c2c3829316fd00f601e870d000203020dec4f116c22d4c5ac8b39169e2c8c23382dd14d103062a180c08133052c8494033941200cc2b4842d1b2e35b42c58d9280ef0e7491840658b0e161494f403d80023b0c01e908d1e423d5c0008ec3233201bc01e86ef1f4e177c2ed868716e62c8494f8fbd0c421304343829303d207d450087f1007d00f60008ec3007a3e9c03b85870afe161480481950dde4064804800100de07a40008ec31f4e06540c185db0bbe09048f18245000e1884260806480ef00047618b7b007901964868076807b00f430f800100de3b0c2c382930b0a18847d38193017e060c03b8ec323c6177c2ed86ef00c901de41d883d107e21042fe884280cb1304500404f9e420a4a01ec145152900ce5a18da2801710dc2534001800200cc040800b15e610fc2ef8441086e45cc846806b01b6126c21c85a501fe1a1c30f8f5716e647fc0d6825880672bcc0008441086e10fc2ed8505001645cc253927b0a7e1534042877522ee027403584f88017124c5798441088610dc00082450016020431085df22e6438c95c8b89170a0b4c3b791bf032e4942005caf30002110421b862122e62e243ba927a80031a1c57984410886000401e85db0bbe3b8c1508a5d0016079c2498491163e203c33f82a910b610fc115918d165e0eac032819702ca01dc349804f00663b7459889b10c6e18ec34889b51b0e) (ReplayFast.packedGroup 6 0x1d3e8268fd08e2b13646c5470f89b236ba313ca9907e22a22300c5b908322c4a2ebd0551e5d14569788e6f1661141e4d488be891b1fdc44b43f395c60fc457c432993ce0ca454540d1882a35fa01dc03b0b3e4cf406842659006204c1a587e281a300ec2a4859f093e00ec06882510c0e3d12128c5490ed63a62068c265007703442d990ef083200ec005881904a2409c3b4425181a200ec005871521fe2c32068c0d1083200ec245800b08fa2bf412882ed1f76074c40b86230dde1452128c03b00162064128848f091a0fca068c03b04a2123c245848d00164cfc06883f395560c2c143831113f90e2e023804d07c90dc63a783e8807700ec128848f091a002c1b885b306060a3442d8825083243bc81382a51d361dec79e89110ef2181c1c5818307570c6c4a9437180760bb4128848b0016074c068883f102e189a068c4c1253900ee01d825107e6123c24685b30c42122c79083711fee1fb44708243060a3f4474380d10e510dc6790828c8077002c300803b0756181c2d98251091e12341b890ef267e1e2c1438b3e86e3175c005837087570944247848d007616cc1c5800b0bae0eac864885b24b63ddc18a88e7152d0eae2eb82510076122c377828d060a1c3a15dc311140900ee245800b0a0e00ec4058b068077002c283803b091611f425683ab05760c94488403b80762c62283c48b0a0d1c26187891084a31c241288817883218742e98b848e13094487f83f38916106499f83f28bef12d480e45618ac212c41f887c48bdf4ac42fb88928b8b17bc2e287091e7d1e961878a7086570b9c03a425184a2174c311860706564a74877922105460a941d983b1163a00aa195c00b065618063d2860090170c8449d47a5862a0c8448f460195760c4c4a9432b84a2188c30385df0ba6002c8778ea51d1e2d3c2a683b3267e1e2c59f81ad1442444c40b87eb061e0caa128c00b0c020944827877ba67e1dea38ac3151555094699f82510b6643bc20c860109161bbc005870f1eb220b43ba921d062a074c619898c8e1f122c00586090e1e0c5454f470f80160c5450981d3020e336a304c31511151806005880b001620cc3bd85d78016495c55d4251891e122c0058507033e094417681d31b7114560cf851511764a8c51745159956175c25685148baf23340838a3684a30c242dc90ef12224b7c15a82511681141e20c933f249a057c1f9c3090f9608621d5c48b001611f45868b19160e26bc46785f70e4618a4271925703a50dc618a933a865729e453784c914bd0bbe01092bc85772a7c555907b0e4618a40e984e280ef24ac1f8893480772ae41958950801700ec2eb800b091a0aec27784f10e524d3c03b860710b63a94028834909de2d6c3878ad8857700ec132c48b0a9208662608e8e80ef2f04028834909de13c42cc848d091e0e2c3948ab1083a2b6201dc2191d4a01dc25f82191d4a002c247848d00ee181c304838b0c1608642eb826507ca1fb4146804d06e20db4182803b00d60d54285914e84cb16241d6826522490866245821900ee002c15d86211e9e468498042bb80ee123c4f5848d0432002c42d85d7086e0fcc2ed82bb060608ec003835d05de1fc41d542ef85de2a5215dc0770b66141c30082bb21dd180603b85070016175c42d8219091e27ac21b83f30bbe0b4c2d18b3f05424cf42bb450780ee175c005885b0432123c4f5843707e6180418343f396720fca10cc00b00ee181c10c8e87041e182420c842c843301dc303861d04310346068850a843301dc304800b091e1234303838b10b6175c28380770016181c42d85d704320c041778da884334cfc20c800b0a4a123c24680770c0e18241c5885b0bae09e44d981950ef6054c18380d1050e401c6d48ad90aa608621c5c04707150fce4b290b9068e224a03bc48b00ed09ae135871480ef175c005843709820fcc790862310b63bcc04c807687e70fcc31184c1256d0fce005904d216a10dc2eb89eb00ed0dbe1b783f307ea2b1a2b4c3cf0796313203bc4c10ad201dc74747838aaa3c2487b45d7a31a002a23dce85259241320d1c55523de43da032c5710ade253a005c1a3107a002c03287cd23fa2d92032c00b22764d640d28b64801701942ed848b00150dbe1fb83f28017068c5a1814f00ca0e942eb800b216606940cf8059031203fc2608b470c161064877877b02ba11ec1b78b4b0a16093484a85470366086c3c1436fa1de10640358843167e142c1b7909480172d0c0cf87a500ca2d0c0a785d703460e94260860b034a425444c84190dfe43bc03b847b0a16049c0054b3f85460a7c18347a580ca2d0c0a785d70bc2068c1d287a50a5a2d640d2805911321064963854d0f960ecc3c6909d167d10d621a8cb696b313040d14b1396264b1a5a9c0d72331002e1068b4b20c6002a5a5c82d236d2d0e03285e10bb61e9a421d0ef105a3fa2032c1a300ca210c247848b098210642d981a500d610b257ac175033d26b6846809d010a3a62032c1a3108601942459199098201ac20c85b30859210e0d1883d8c0e4cda3c2c905099224520d8c4b90361169e3c28e9a83d7405c0f5455b8ab6169a3cac55525c91ba609990d68c7303644d64269841a09a231bc39b06a9144699f86e880730e8401c43f395ea0fcc56f41b190862104256883c8347122c0d180991e761d6a0d1c511169e))))) (q (q (q (ReplayFast.packedGroup 6 0x3db455e42bb850a05cc3d28b090c5a1b143458804851f0a140b987a515ca12cc15d8b0908260fcc8878afb07e2139437086b90dee2c5c5038583051e2c621f9c3090c46395a142c77705090f1625a84b314b10a160b9830902ea188c6c883c525b2056495c818b0efe446460e8c771a1e332c18f831b050a1a5a1e2c17306121e9431184011c9a2b542628e5682e705cc3d2436f80b21bc21aec16719a9015e1fb805682e71ddc0b94235828e46c20b9c17306ba08d4553435d82e6085e18a821686631ee49014235861e29b210bc31b148505ce10b81730e1a15ac11a8a39143e12cc2ab83f70cce28a41ae84e90dc21b7c35c86d70d824a1474689b91466086c92a8529144a1bdc51a423586620fcc7da8401046a138c50b8a22866312cc18a8a0c80af015c27242bb895e0f1210bc173042e0aec55d8a8b07ee12cc333868315410aee10b81730662199c1b783ad08664b2415d831107ee1a0c4fa436f86de2be458384c307890dbe1b783110d02130c57386838c5a11fc342468186de0f142728ad315ce27d43708557075215cc35c86d725ca0f4c37b852506be3fac58246679f6a100425284e3897e104c7da870d0b662d9c5b68da310b642cc5b78fa7093e3e8440a827d00b20ec40d6877c866312cc118c30f14b5085e262831b062a085c1e2823114fe0cc454f42319f6a12fc20087eb1cf1085e2598a3c82e705cc1188fb516b20fcc51c8a1506ba25c450f83f70502085c34143f3898a0fcc23f84e3062a1b6c3d88a1287e7289c1988a18878b18b423f87ba866313143e78aa882e708c41e483071f6a0f141f98433066218b423f81070d8a1b0433386df02e61ef427443319f6a0cc2219c3c515162b4c188862d08fe279c360925b0dbe4c9a1f9c175098a0c6c6c7905d22d6306c66481671a6e062c3bf8c751a1a0a148e243c5896612bc2d8831514fd08c611883f3078a283c18a8a2487e70c1c4f98b58878b08d451c8971156a287a11ac4c31dca1cc431484e51d5e285c50e4231860e16cc4f9823107e610cc34084c515ce2be41e28a9b133a18b41b78567042e08d436146818d022b9c57c836f0d7d1a063408adb0d7d1a0618a8a8c88672b1455f8433158d0fce25984af157d08c6261823107e616c435f8ad313422ad4583423189863b94397872d0e621a0436086290c5a08c475784e507ea2b3a118c4a9096644c45678a7f132208c45664b6d9c8e39da56acad515820fdc5774ad587ea2b521f9c3f507e52d9e23e8fef0b923f948938e6908c6345235fc4af08fe1afa5b1c79514d52b861f88ae08d7f1afc3164b5b9856181c6134b59895e12cc50c45b1895e12cc5694433820e16c42194af788ba119c68443c595ee2894563899d078a2b9a5a7c34506f52d2e68d8d7302d62fca5a3cd7f1a3a05ac5fa49958cea26524d2c27b13492d0e0af925e95ff0c34146913d1bf520168298a7a8ee7057c3b487728b8b160c13945298ace16cc2948f1089db13b42e246c78d8e3db2296c5b915fd14ae8ea83e486d716041b5852b0a39077629681dd2351077e0ef852d0a3d0d061a0880495ff0cac2f341438286439a39ec31f0e79148e7218e3f08c234120f0c58303c2148a3d2c7a515b348b43d28f2115fe2b644e84aff86222bfa55acab50d663c322dec5bd097e3fba59fc0c9240a41d259cc301053a057c17b4865863629ba3d2c7a50eef057c432877693c7394468784611cad20a6854882913c6125c3e54b318b060a3e2ab828e964f14947f54aad8c46178a3d2d1450f4a2ab258ec5b522092c4e593871095ff291418b89d095fb25a4303825c95c70c0c8324add86063fb256dc3150fd52b6618789c28db31b640c84acb86120c2c14f81bf05a5291e2cf876a946f15ac980442d8bca0b9c2164a2196da0652042d08d013a02144be476b8b421dac93d41e7818e079a0ebc54303ae0fb2057cefb015d27ce25f8e9493d716e42f249b38b3617924d7cc131972059c69949a98a7e151491a49939a3e05ec673498d82fe061466e417d989605f468f493b9ae613646ba493595d6328a495d0f7206a24ea491c5990b3e4d8402848d99be60cd471042bf97060afc12448bb91b20c3c46b458b962a1ee42c5840a884f2f742138c0680ef248c03b4887910e36ba44cc47716bd225e1f1920b07c9224e2fd862287d7038c1f548879b7213746d441e583ca35ea331c5d50286470a25dc4bb0cc6468a421c2db0c8120fe3ba8ee2902f2fdc0b58d1e8fef2b2c3fb480b9a4e05e4678448d8fe212323d0c3ad08011d5625a84af13e517462e885a48b93104c80a44a586de0fca1aeca2908fe28b21a1c71510160d0c3aa882d1d2a205c90e835d16fa22fc190884086bb3aa48b443438e2a202c8988e95102e17ec29f835d094a10841a1883f0a6e1e8408887b91d0a17d46b5899305022b6a1aec80b22621c5474a8817107e48745be80f1022201c43dc835d0b92362241fc887062a22fa3bcc4ff0ef120f61c98a46905b057c3aa481d99de36742318daa90330c6c52448178b663fb2409c3f70956207235fc6bf09c1202e3118d9090070dbc586470f8e1e36d23fbcadd15fd0cae174832a8ef336ac6d884dd1b4513fe3bc84fe880701c420147158e2a36323f1c1fd1e691c5638a8d8e89ff13fc6d6470f8e1e36e23bcc4d909b6368216ac1bf05a9) (q (ReplayFast.packedGroup 6 0x2c000429b9a4605ac5fe41b384b6244206dc1b316d6036a13bc18908e90886508825707fe0e6401a4173844218b206dc27701b6138c0b9427782e6036c0d9849b0246145c13b82eb084e063c14d834689372844285825684ef05cc0d980db04ee0bae2d985e304260bac837427784ee057c24d45ffa32e0dd41ff45178366145c294908c8a2f438c13b450b824a44fa13bc173036609dc06d86d90426178c12b85b30a2d0ca6533831713e906ce0d980db02e617fc28585b31d0e0ca42f380ab0ace26622ffc1b301b605cc28585b3065243fc2f3853f23fa00ec77e87dd1c99142e0d980db02e616cc2f384e380763642194c5b30c1e00ec2f341b38eee036c0b983290936062428580df0612449c02481b309c5126e06d83091b210ca60b980db0a163eb409183291f62216c24d84c10dba2df22d3ce3b198605b460b451f9a72332c0b48e548a17036c0b9851f0b4e00ec18483290bce062428545a781b6389419a8dfa8a3f036c3d345178982143a285c59d24f113a606c80848937130429b4427898225a21d9c411072a11ca153c2a71c21086e897821a865300ec7d842a79c0e31a470089e51a610a6e24c8474846b08d434b4277824605ca12dcb5d05b60b6467b4123a24e2844091425184a227542d340cb876e032a11ac4110245088612d872c83673a6412889a88353362c3458d8e81b71a140b9841901b63a947478ef3253a100429f854d0a8a15240ac8623112616cc01d90ef08ea44ac0c4818f04ee1de43f040db82e6106434280db035206cc31184bf0bfe1b7c57e80df10b64c940d241b382e606a474c85491d36100406d86850366188c89b86070bfe08d45c082211fd22dac37884e9135e189c21382e3053506ce0d480db0d0a188c25f85ff0dbe2bf20d4c173083206a40c481b310b611d20d9c1a90312062c0af815902e61064342817506de188c86082510c0e17fc8fc847521de177c895826d03ce1b6c19441a982be126c0ac84a902e61a140d4851f076612fc30185ff22d24cfc0d9918d086605cc20c876b21de0a9c8db9111051a3c9c362862683674cfc20c876b21de11d423982a7236e04948e781b32222142c7e8854f0bd241c428b87288a3f147c2ef81a903c9147e1d985ff0c0606a40af815902e61064342933f0ed643bc23a8af32256063c136877c87671a1431141a98d0a2cda06dc17301b6064606c89ac81b7438c0b9933f04a206a42e9803b21de1dcc1d98e99032214fc4d492e9024e036a1d9c173267e06a401d82510ba643bc34281590ee60a9c8db86230c06444497441a982e64cfc12884190d0a11d423981270fca3a6429f854d0a8a0ec41d989a925d22cdc8bb802b00da1dcc8db81a90dfe174428f47e582e61a14311815f083211d4093933f04a2181c30185ff25d2423487780db81b62bca20dc02b08363ffa31ac4dd0c691d9e23c804d0ecd00fe17b885d007d086e10d87bd04991f763f5831509490bae09282ea8fa7205c6c647cf8ad648722b4c56916351f0626e8d708f7f2bac49a813719191ef68178ef904d90ca619487e10f7e0fdc55d832314091eee1e783cb18c51ec63ee824c8efb0a346b586db22791cf65488ce485370a6c4c041e79c42341c6f981e718e11cb612f8c5a8de334d466281671831109e213822f19611b7e8ae811520ce456493046818e1a1a0236dc3150e791b169968a4083cf079c6f144a5894a200a361c3f11b111a167ab86848d83104496584728d7f312c1318d5c8d0b18843424697a24e44d423a4635871a18d2091c1150226419c091468582e64adc34284c08d1713746c4468582e62844893868705091a0e4ab896e8c4f189c50d4285a32e14641ff4173850a18740b94681843e15ac5bf8b810a9d11462098450850b05cc31081730fa60a12333ce4f08c63432142c7a5050a05cc33386811eae10043138d888d033c8419892b9216a062c7ab861f0c4e2dfc6f98c7112ae097c4db4667850a1e9496c84010c4e2e6c6c48d35046a33140b481671c92306426087a912f918b66eb8c608c4f285c81544e389c634e2294c06b0f8113fe0a090e689d332cc60681671a5d138e2208cca88bf054424a4285850a43fc0b9445b88b613fc219445b87de1de43038d8f09ba362a219cda30c0e3622147c40115aa36a2142c7a502e60a1491683091e4210cc25a828e886710cc552831113f110ce200845b1c96130c2198a9888b7189c5708433862227ba147c173245a0c2414287a5080240742d587210e3e1c8c36b8629051e2b547248d8909d2130423e8f210b6e10cc5b585e91c4214941718b6288672b0457786f313d10a3e21984c10b5617b491684011e42116c3f5828f0622130c2b087e488b72e6c5cc84e91f420a5c725845b08bd0a3e14787ea886748b42008e531c92130c3f58f21051f0c444ee89ec850b2c4c0b9c285051e05cc50a830f141505ce0b987a5050a0a3c5168a3b143e057c96c8a2507e7130c2b0428f8eee05cc3d28285051e0c24553831113f610cc5788ad707e2188c15dc4011c990a3e3bb81730f4a0aec261828f096a40743918665050a0c241f992d902a605c404884330c462bfc6c890b503161dfc5bf89e323fa4492219d25b156e0e5431191f91b210fce54d830f14c10aee3bb817307e50a3e14281730f4a0a3c2618afb05760a140b98413221e) (ReplayFast.packedGroup 6 0x1ea454e922d0f5a27c418e89388f5b3c843d642578076095a3d6cb010f570c6c53147a9862a0c445808f2113e10fa6140827f12ba0fa4790899687d30a041f44799853a153a3cbc17521e91e362658f508efb1e3456b877d1e4227823c6c31b14a51df63be922d063a249a3beca81061e294a3adc621106d1d262db841108391cfe1de86e08e5b0af4893455990a60c3c2ac470da15a4322148c29112c626541f8899b04f627b221ec2b9087a19c233ad0cd0ce91c2e84d87ac8de30c6c46b46758db619d2236c0c9079a11b2377d12507ca160498746c5911a0c3c43e467593920c3c4ed40e58cea03944ca46c184fe20ba359c5570126159435983c28ccf2fdc9118d6a8a47148c57b8666869f49441a7469f87521ac488042578b72179c15a854e83af095c7d6821303ad00ce0198f8e89ff00cc27f41438066050a34ec0331f8510b6019842c8cc700cc331468d806627522e8c0330ba10b5601982d48cff00cc3ad467180664452318c03323f518b601990268c4f00cc91a461b806649fa2d2c03321cd16860198b6e846f00cc11b459f80661eaa2cdc0330f51019e0198066855f00cc157459980664012155c0330555111e01984468b0700cc377454f806643ba2a5c03325bd152601993028a8700cc794453d80664952163c033058d14ae0198fba81ff00cc07f42b780660ada27cc03323c913d601991ae88e300cc23844f380664392278c03321d5022e019808a89df00cc7d0442780663bc220fc0330a9d107601985a487fb155496a43e9863625d21f3d0210bfd0ece18d88728763164c96043afa43e1c2a1b8c6871eae1b021adc58506e104be871812e869f008c01483b1034104be097818284cb167411a8fa882272bb48eb40bba3060454089916900d2007c2108ea10176060a057cc511b5902861328d8e80d70284911806b015d0d361d6926e85a30c5443742c980660a7488a867e851f0c6c482428b931a202a138cf0724a509960c38c4a815f438c04f80a104da0084057424da1c618b492441db875a3a841f4869f083e151c0ed4229a48208a20eac3ad1e460a8c0ea42458ed21dd4184422180661264813420b8b3a179a0efc3111101076e213852a825f04bc931813083af08847d640ad877202b20e5d2c305a106f61d083b280a304d402841a78b06077a0adc29d0f3104fe2db8a5c819b166c16440ad819a0ff203fc78d094101460f98b2480730634810403384ca00e402c8fa7006500e601985990e5900ce5aa9139170e16640198039166e179201cc34d027d00ce09f803309e213cc2cc85df02a217848a080ad160600ec987805100722c8c3a44051a402178403f85df0a9614f41268051069213bc31340ad827e178403f85df0066152427784f109ea13cc01d815b261e069c46088c3104e1f3491780ad07ce2b0c5e041a780a23e0c5bb415b8bc201fc2ef803300a20d24277841d116d01fe02883490b3e13bc2cc820b058213e2039c0db033d00ce0d38b5500a2099401981bd00fe19c416583490a7a152c2778b650bb646341268b4880df18c434e834e80672d54019868d0b3e01bc38692aa80df09940de83a1007600cc39f845f0b421a3411c861b048900ce132803b037a0e842a1807f1f2e2d8401986070c3201bc29e85991dfe08e4523406f82b61c342a185490b4213bc29e84f109ea13cc3eb8eff051608e4037845f0eda072c44a403384ca00ec0de85490b3200cc523804700b2075c8f1403384ca076c2ed85df00fe2d847cb84f109e600ec98781bd0b3e16842cc919d04e20b4c03986c5006501ce27884f304ca00ec98785430a92056c3eb83ed008e035c378826507420c2c26081c300e509c627884f304ca00ec98785430a922e1c0ad87d707da011c378830883b701fc5b08f97037a150c30c815b04ca00ec2a4859903b61e9452384c50992011c0eb87ee83b7150c30c815b09e213cc132803b261e0e842a485a10b321f5c1f680471402035c378830906561794169835b171501fe2788265007606f41d085432102431c03f83ae837b09943cb81db04e2099427884f30b324c3c14785df148e012402581bc851f2d84132880f03b61e942a1861902b6131414741db84ca1e5c1328543101e2d843eb81da8d8b070c7c581bc84e309942a485e1074a176c138814b0d8a429424a46c58b3e16842cc8fad0d8a49ea138c2650b4213bc278827104ca176c2a1861902b61df43cbc03b16a91df640787d7179519c689a914684e3036c3da934684cb04fc0d3c5990ef904fe132914104e21f24539813f034e0e8c035840a827f167c8b78ab1265211cc3d2813f0f2e2ba43388b2a8f9309948a091a716a909962cc82650efb067c1b78a468e5b291c0cf42658a92167c24f8b5504ca181c396476b898a13243f7426584ca16642f185e71ece3f4a396c923098109965aa9141124601442a184ef0b3245bc26082650c0e1bc45238619123910ae215810c8de3152427a84f302c61db236cc2c104991b162cc80992486179a34bc0db03351a2e02f805908151a163e786128c5b03dc3cf4627883a2ca43e4422b91a6238a03bc0770455145e82c86e8865b0cb41938a4486bb30b41ae8d3e8a170b6c54844e39d0a1e9a25ec4bd096612d449644bd925212f44a4449b927a314a14dc29b1b55109e27883ad20ad08ae115894685d7))) (q (ReplayFast.packedGroup 6 0x1a2c1f2933f00b6199c40884c31001073e02f8047009a1a2c1f2933f00ba073c3f788010ffa12d439341cf8d160134023862311cd017e023804d0d160f9499f880d0ff2239c0e784c30c46011c026868b07ca1fe40248563267e012c999805f0f8e0b7c6f341cf80b61e943af40a5896a36d202fc80d0afa1fe202dc1cf009a0124052847902ea016c02c805f033a102417a8233080a185c404440589a2131c3f942f580b2017c204805b02ea06740268049014a11e4335423382ea172a052c1cf02ea0124023855103064cfc00c801702ca016c02f849504664ccc21582f5105620343c880a50ff108ce02f8059080a012402385f90c8e198411945cb8b9620042688810888f111c771466b809a01246cf8cf11b5a144c7ba46678ed618fa330c4cd09aa1fca323c0470092411231fc7a50771185e0ba804d008e4a3c024856d0f6e04643f745c18ae229a22a9c5532639150e75b8616814b029402680470f350bd633682f50a850c8e3db878706461f422b6d333009a15b43ae933f0eb2130c1b18e6b07ea1d7a2bec363105515b6265857c89e715b473543cd879a381202ec74300ba0c6c3a8405d8e96016c02c81a509e6156413f805900ba016c0d284f30526016c02c81a5008e01245a881970e6913ce02580470b0e3f6400c8017008e0124913816503061cd2239c4f31fa90f9e24585b709de0f9c508444fa026113c23985c1072518d6310904686af10641ab45c381fa19ac0b243cd98ce0f3470644fd851a44f400741eb83d6096a13dc27b10990f8e4d289f6874f09fc2ac42d79c160b5c706438b89ba137c70c4345927635c216bc4d91c11085638983e283bb036c43d41d18b721dbc20e41cf8d160e2a02bc5570aea09fc02b41bb882211d2081c8e51202211414085b3042a25340dd819f09fa253c1d381031ad6352416b88590ffe073c88481d10a420d140ee870b238249ca081c5b3051a3a1475d81a70d3a353464a9225243e4bd43038107020604146a8849b17de18fc6a943a7801e3aec6ac421592a6067c1dc856711ca0a04422892f07ee12cc0498215156a199c47a8937060e16242cc87d9074e019435945038642293227cc319061e247a25dc28d001d117643c90ff063622fa21ac4f3201910ae24580008773242c18d894b1e420c5c477439f8b86407c1cf85db22150d963d288408677259c0074337871a4342153c03b1d85003e6bc800f033d098e03d908482ab438483a400f801e35e2090c2bd0839028e3308154801f003c70e402d81b6233a007c3b919fe10ac0ba802d1c2e053c0908d3101da028c634804701a6003c3c980751c22381c1ce84671c02465434d86ab0da6197422e88430dce0cdc70d40a3824234c40168e17029e0ee467f842b014611642338e07009a0e5c3c991d9103e030c07087a51c22136c2618e1b0976110c21a40a3814604840168e1702ea098c1d0839d072e0a9a131c3b919fe048469880ed005a385c0a7842b02ea098c03a91d923fa030c6088e11079e41d484586451c36195c08e86e7026a0cde65b8def09f2436a131c121077233fc69880ed02ea013402c8e0707a2098c32c86a5218637ba131c6470d4e47148d28359182238448ad8e00824300b470b81211c22098c65b90871c360b1626d87a484c7062c63481211c220f3c486802d1c2e053c1dc8cff085605d409980e90cee381c02683970f26476460891c50c8a193c32b811d108611646f78ec30a52108c8ed4121831631a40168e17029e0ee467f842b01c20e8459680751bb609b41318336805b0ee467f817508c20b14698818b18d200b40a38cb70dce00dc32c8e110c8e04843d68c10824305d48e283c9080500b6860836f058a34c41dc8cff08c204dc020842b067604840d2919b22e20b840618c11084638440168634858b0ee467f846102ea07bc70883b919fe03b403186550c9a03840a9847d21820b841b28cb7213e215c97e41ef88c21374281412180aa0ee467f8461026e05d419d81ef1682048432e86d105c242fc24341ef86760b146e281f903de387c6ed804b09ee38442ddc4dd0f490cee0c58c69077233fc230847d085632dc07480371c22038419d8075165a16ec6ed826d04c61e2222bd25f08ad1a961dc8cff026a05d408e84671c3911760ba84d71c0e0f2c70e442ba26e35e21b2d15308690cee65b837d07420e6c1ca8e171c024bf4703813b06760f4422e83650d4a1934085842b0e5b0aa406d43b98282067c0d283b9196e062469880eb1c3a036407084350f9a3842029c14100a50ee61dc872d1bf50ee60018d3101de05041dc8e1b21b619ec2248e17204238040ba818d1c3a0e2463481a505c203647088c11079e0edc26e8b3e8773000c69880ef02821f842dc900d224206941708175031a11c470e80d91c2231a470388e71822136c1dc8381167d1f860778141021d1f360ba818d18d2243403e83cf0cd319a405447c981ee0624806463f82da18fc8f647b582d601ec95947ad80e2454a156c0e9214e0ab497b47ab8f5631bc71a83cd1c611eae3d58c6b079631b23d5c3cf161d158e2b18c408e1700ec2f4445788ae12821d2c3a500ea084c97745b59a2e38d416e8de88a2f13cc79e450984061c2a21cc5170dcd0f9e27983e71faa49aa1f6c3570b6a1424894926b056e10e21f1c3ed150a0f8a3d4c7ab1602) (q (ReplayFast.packedGroup 6 0x22a425893071e4248b42ac83111105015e25b85a90f3a15da029c61703be014c2d982250c26183431084010be6117402b87f121ea17cc112805308ba10042d9861300fe025401d8778812b077c02985b3044a184c3068621080217cc22e80570ae61fc42ab88b5012a1ae436b8e9d0dee4c342c6835f11962c9c2ac409580fe08942d980530c1a18843f881df0be6117445a8095115a100430982790b7a17247f281e1176e2ee413b42798dc2077c20080570fe211f42734277916a16cc2de85c91fca078473383631196448427784271a260a5c15e846908ca1c1c4368fcb0b5e2c7446341e1916a366c231912119d502561d48573095610c4559873f118d01fe11280532182077c2d986130c1a188420085f308ba015c03f88b503be0ea43f885570abe2eec909836f115a0dcc87e8e6b02be0d8c44688cb0be207842ac407f9de600ec20c827680af130c26484cb116a170c1b78ef3253a00ec20c8779219e11d2029d0ff080212a411285f303be0ea42b987f10aae1174029847d00fe015c27085590dc21ac435c86d707863ecc2b28617012a21440ba8279033e181c6d4407f80a617cc22e90ff080212a411281df0fe2130c26488b5097e00ec2c1860f0bbe2cbc4368e3305c621f2029d0ff0be6117420081df0696130c26484cb116a170c20c8475217604941ba818900a6430477a8e9900fe1bfc2a6888d0b8a217a1bac8870c0e1b0a1a5d0ff03be1fc430b85f308ba12a437184a90aae47c41ba834b118d0dd625483a90be611742b983bd0dc2139202bc5f308ba12a402b434b869612fc45642bb8a6a1562112c2250c16180c3f882ba844b15ac2f981df0fe2100422e82250c0a0dd42f9845d21fe14fc6d184ab1b4a132474488ac86eb100429f81df033e430482e8e8f093e15442098ff90c02130c1da42258802159c2b5853f044a41744b28201093d08962f9845d080242e20efc225114a185c453862106ea095413f800f051a1d6c0ef4375844a229430b88a70c423d3c2ac4225844a0ecc45342258fe2191c45084b107ce089444e85a90de615da112c5b708561d241ff82250b5a113c1ba82b90bd10f9e2f984c10c6a0f9a323c89f0fe210044508647098e18d42e14647a1ea18d6790922d03be156221ac5b90a22062421a42d186360b4230bc31b062a0c842e1877710dd117622e88bc8c03221418788768bb71084015456f863a170a27ec31b10ed11ae99088b4889f10440dd9127089d103e31184fc880f0a046b8435787e21bdc20384e081fb03f436d89da838f4c5c256871a81fb275c7ab89cb13a20fd4343861f21fe15144ec80fd0aaa27344be8f2d0ab2054c25490f70f8a1c8c2618665139e05bc080828481fb275c343888913a23d5c4e583f50ade103c87f89d90aaa16a498b87210dae4b9498e852513a60d5c30f836701fa14ec84b8ff5236e071c4ad440f8ade273c000840f08fe0d8c2fe84c313b211ac29286348b97058c129452f81fe1e7a13cc6d70d62155c1e18591012209e481844bb897614bc56944bb959e172c5688621097629fc7a7831113bd12ee31088250eb60fa425d45cb8f52176c49285cb1592131c2f98891033e130425a8db08b971ea42e589250bb73c844ef8311245a29fa2e5cacf0b962afc20083f509961e5a2e5c45907921c0c26092688433106426882188a5f0c6c52841c58a5e071484b408b8a8e150406b808a8b8715f478788448b6b3f242ac408fa42643f47968413083a023c00b457d907215ee18b85779e42156200bc0170b85074600b81d0874b005c1d2434f802e0d3a122c017048915b600b883e86b7005c1ad452d802e14b227bc01709ed00fe00b803e84a3005c128441b802e106a2b1c0170ee5154600b882c8a43005c300432b802e0caa1a1c01706850a1e00b82868a27005c35d40cd802e0332279c0170e65004e00b801282b7005c0ad44d1802e1f2a202c0170f1d01fe00b807e86df005c3c54323802e1e0217ac0170aed0b7e00b877484a7005c3b64239802e466a119c01704a5073e00b87688343005c3b24085802e1b9203ac0170ec1017e00b874c80bb005c0d0402b802e00aa02dc01700e901665a2873c80973c8491686211626012c026ca3f062e272a025c62116260126188830f1379011e25a90f6803b13bc260401b8b7213042778413057a114a00ccd750f8235ba00bc05f002e188430e801780b64cfc00b8047009a1a2c1f288110cce4cfc023804d0d160f943f7836f0a25005e023804d0d160f94024880100b6011c026868b07ca007400d801700324ce402c933f0cce012c99f84048097011c026868b07ca012c2ed852106de358c3fa4059808e013434583e5267e016c31f86670fbe39f2024c68b009a011c47380491066016c31f8233039d012602f933f0d16016c02e8059009a011c267857b1dca1cbc35c82df0c7e0124643823913e612fc042867f06de4bc2024c047009a0124345856308c63a743f342df899e073e345805b009a012c024863f07ea0bd473585df0bb60d8c2da85210f85017e02d863f00be073c16f8047009a1a2c1f2933f06461fbc1fa836f16350c8e023804d0d160f9426884c3245a3c8419144d1a67e0004202c047009a1a2c1f2836f0cd50bd6345804d008e01241fa84f30ac50b7e0e78047009a1a2c1f2805b0ada1d5a119c047009a) (ReplayFast.packedGroup 6 0x9d460e83b70efa00366c8819f1b22011401f800d22e24ae460e84230006343c72881371c7a11640c58e5718ee01ec06284dd079e032a022c03f1c7a003472883890006343c09b84591a7203b472b817b00c619743688487001a394472b8d9109ba01ea006cd91008a34e40068c7701a6062c946400d8b06110c72a803f1c7a011469c807d1c9a0e1c6c892f91cae10440018d0f015a3074040800c80fb0b846c840458b06054c022407b85c23932022c411018100fe01f84450b0500fe6c880031a1e394472b8479067e00fc8c089bb1c9a34e40bd81ee807f000c72b8e5108b236446878e5522fa307401f8d39037645c201fc17b0f69003690981d08007364472b807b1c9a00fc00183cf007231da001c03f204200fc0018d3901de0034728807b1c9a0e3472b84dd008a11640ba818d18ee032483a86450c921a6c366869509ae395433d844b223211242118e3d0906473409e8e451c4a0ae4238403f808a332c01f807d031234e40c8844080fb00fc66581410336036422081fe807f003402284591ca201ec726838d1cae137466587c91a7203ac365929b0846473c01f817f0b8500fe72b807b1c9a39141e58045001a063401f83e510e60c3c440407b808a003472880e1014e34e403d80a9013605d40c6812718ee19ec03e8ccb012e04ec07580a30882036c260903f241d02a60538ef3008901ee17080450846029c69c800d1ca2332c0de813b01d602a4085864f00f5039e1ef8e4480f7029c69c81411ed205d40c6807b18ed02a68a98440814f03843394045a0b61dfc69c800d1ca2395c0ba818d18ee01f48908ccb008a16ec72680e1012e029c22080db241e166c2dc903d1311029e66580eb1ca204ec03e81750147197c085409790ae4a6a03dc07d0145011669c8ccb01d6395428f865f091100360a0807b01ce00340938f68801b039c1d087710f9234e403d846f08b2050472b8129031a31dc116800d1996436c779400d98ee01f40ba80e1074239140808045001e097c06380a7001a19141c2864f1cb213dc1d2820d1c4a036c0848dca808b39141078013163e2cf40d0911b1c4a39646f28f9905b20fe2006c02f18ee01f40f680450152025c322800d0c6604e47128213041e081472c817303b23792073c7c91a7201ec2378e4508b2395c72683810796039c0ba818d18ee03244f2809708da38f419c86d509ae41ac72a40e780f611bc3e48f3d01f2395c7228e4d079634e430e82f702fe247407391c907c9039e3c28937064a246203dc141025a40643bf8d390412307403d80ef199611040738e5702ea06340ab8c77018a0892116ce5707920f4460a8e44844b01bc30084c30cd1082606c8141034907fe3e48d3883e738940fb8dcb1c4a07cc0fd81ff1bca37ec11b8e5883fb0e5c40f846f1a1e11640a78e5704721e4c60e80e101a6393463b9295079e471432286570dce160c66541e185420b3a0d7c3830712391419f8e3c834308240d040e3867e0f7428090770a3606bc1ec841e806b083c1cd80e30069077e1d08494839b080c0d04155839a00a4851409787a2055204ac31914e1023e56c808f063a0ee2047cf2115b20ee418c89c280ff0c3c537406f8a0e15ec43c405780ae01bc30b80530fe2077c2b9855711a222b42d48eab256201fc25b8ff5118e1c8429288510d624b14282406f80ae014c0ef85730fe2023c037847d0916025404b88af06ca133c772910306661cbc45c8b310ab1025e26484b10a86164c79c40958bda0ea42b98557117e098445a84c306ae025c79c84e10f46232c1af85950dc214947f585390d721b5c15d406f811e16dc02b805303be1fc403788bf012a130c45a8749142221840f0409584c2025c1af8095217622d20f0c2610aae21b4893859708aa1a7c3904097875215cc2ab83d313161ada04ac8bf06be0d8c46580950e42218c7f888c6812b16dc2b985570dae16342928aac80df023c21181df075215cc3f88095099e3b94881872f0d721b5c1e983fd06be1494037836511720ccc7f5855880df155c26785c70b823b9439786d707fa07f41d485730d720f5c06383d306c2011435883c10e561894258854310c6025c240806e812b13f404785ed0b6e077c1d485730fe2155c20880950a9e12a411281e109aa0ffc1af82590d621ae436b809707860f541fe85910692149411683ed0a6622da12cc7210b2e218443441e18ae60782112c573099207860f086b910e20f4a0f0c7210e5e0ec437a409588263a3c268844e811f1fc40ef805300ae100446886230fd2117202bc08f00ae10ac2db805303be15cc3f88557012a17a40f086b70d6a1ab437c858d0aca4a1442785590b0e08944628527119214740d3839308aa3f8415c84ee844b16dc2f48505203e0d248f884a90b92109c7e541e1811e015c04a845d085616dc2f4805303be1a1c46486f711661d2414282b9024502562ab81df0a4a494c047805700a615cc3f880950e9228442ff8401024610d415e8d88812b1be435a86fd0dda14944598579119215fc45985b707521174261841307a60d7c7908258811f015c2db808f03c2025437d408f895212c43d2808e83c3077c790930d0ab102562ab898a80ff155c13892b080af014c26080530fe2015c455840108ba0dfc03f82eb1c9101fe22e8f210ef2156485a8aae80af077c3f8840100ae)))) (q (q (ReplayFast.packedGroup 6 0x16e430685410a7642a4037809b0e1e029c00780a321722d4c13940a7a15216fc18085b9012e3f747a38437103621844b282010839028e2ac83a704f5026604d870f215216fc04b809b0602028c33a806b136a0d1c6d480991f6a1f72051c5bf00761ee420083a11f6a125204dc5b90c1a14fc74790a90b72183489b91cb2182025c2a0853f0a7616fc180849f0826207c29680d304e619d204bc5b911c102060c5819e80fb0a241f1407b826a0ab203cce9b03b501d617686c680c70bfc0ad405f80be172a02ac0751d2101460c78fb6808b123c03881251f55010e10e87b0807f0024504403d88b6221a01cd1831f5a4482006c7c90019004e105859d00261792006c2f7054a4032004d0e3001200e46924009807e00f40049127057a460c3a49120801300f4006803f0072010c6d5804500122ffa022c2051621010e01e867f007d002601f800d007a00e45a3800919de03b45b488430ca604d402083371b46035c021820304ce0a4a021c03901a100260fb81fb1aa600245a54039807200fa01ec03f0fa6034c0a386970086003401e82670a11010e3e980d3218500f601e8e22801b00fc0068039828e27fa006c00d007e00e467790fd230500e608b8192801b00fc00687d305862d1c1658d5303ee0aa48108b6919de142c07690a0801b00fc06d912700722da4677800d029605246d58b470a16048c48484611669003601f9127007233bc0768d6100862da406d800d022a043c07a80f3008a030c06b80d51b462d2c0f88671168e04d4285811b0ea6196432991e9242236ac2228d94808b00fc07980f5003e00e489380db001a02e412a867119de03b45b48d610fa62d1c28586410cb619e434c8d531042105201cc045007d003601f89b5001a011415482cb0586374471d80391a320b6c71d81f701da05e48504045828e034c34b403f92d2034c7d3835d007e201c3d284dd034a1ee413e403f833e25a2017c5290335000e6c8802f007e31dc0638dfb018a30740648e4d018600540018d0f001a332c4f19295241e08f459980971f3210e201fd0e3002a000c687800d199604cc60e89e3033e05d40c58d390882098a017c0151ca2014401780451c9900be01780151ca2000c687800d199603a409989e3252a018c6c8865d01c2025c368803f090900be02880151ca2395c26e8e4d005e0df41c180e7212100be00a8e5100a2395c26e8e4d01ae364400189e31a1e00346658133005e010403c842325360e6c31b80552122473c19c862f07921a8c7224079802a39440288e5709ba393403c83db1b22000c4f1807b07920f7c1f08e4508f201f41b483590a1a085471e407d802a000c4f18e511a1e00346658133225901ee0068ccb0006343c8de90831a7211040bd8a0280f3005472880511cae137472680d71b22000c4f18d0f001a332c0748133005e01040ba80630caa1964326803f1e6a015471e929b21b21cb40854055873607b40f9814d00b5014600a800313c600fc00a8e510006343c0068ccb01d21b240018d0f030a395a01fc0151ca2000c687800d199603a40998055071a0e241c88383035e393471e8e591c8a364427b8e25007e047c32d869121463e64172403f8006343c16e80e31bc900560018d0f001a332c074813300a2005469c80811b2200fc08587db088100fe01f8e4d1cae000c68780151a7205ec04083b91b2201e40068ccb0c96194432986e708ce130c2628e45072e01f403d88fb0e222402040c0031a1e395c00a8d3902f6014401f8e4d001a332c07481331b2201e406d810b1406192c32884670ca639141cb807d1086389203cc0031a1e395c00a8d3902f6014401f8e4d001a332c15486e90872192c328845908ce194c7229191072e01f471289eb05ba026a00ace5700a200fc726800d1996000c687807902ea36440c58c77019219dc72283970146036c15486e90c96194432980150101028e0068ccb0006343c01f8e4d00f2014472b8d91031631dc06486771c8a0e5c0ba80e90266042c8c7865105b6020603e8e2480f336448e48e5700a200fc72680031a1e003466580e9026631dc94a80c90cee0f3c1dc8e4509b6364472a814f1d9e4a3460e900b01be01e48e281fd0c8a190c21f864f0c7638f4086919f070e0edc15483510e8101466c88af5007e000c687800d199601441ce83971c8a020437384671cad020671e8e4d0006343c32c86a7232a395a028c423007e39340018d0f001a332c0748133005e01046c8881f08b2047432d86590d2201f4712807b00a237940e6800f019e07ec79a83811c8a44dc0fe407d8006343c0068ccb026600bc02080850bc2003c72c80cf071e1f8a03dc2a90006343c0068ccb026600bc0208e251f32068400780cf03f63cd48f4838f1c7a055472c403fa3fa3642006cd9100f6364401f800d1a72030c0698c7700fa020204dced51bc9020672880031a1e05dc0768e5713c60f3c8dd806280fb364401f80d9183a034c63b800d1a72000c6878e57079e422c72a84430b0500fe8bf8d90801b00fc72a8d91001a051c0018e5709b601f404089e31282067406992948103364403e8081183a395c01f8e5522e2000c68784451c7a0e1c05691c918ed0206274917080fb00fc72a82c51cad00fe0788d9121b6394401f87a5008b137472b403f9b2203c486d800313c636448b884491c7a) (q (ReplayFast.packedGroup 6 0x269a02cc5b3259240f4164889880ab483c900822902f10146028803d00aa00ac30183ad241e48048ad9081078e454c2cf92c91d423efc0109273215a03ca02ac03d000a1c0c05383ad00aa4b24026870d0d0101560158005033e014430180a7007a1c0c1d68f471ad61a0c2cc804c80a300140cf8d90807b00f474d84190056001438184bf075a16cc2a78475003e42ec8e781d500a20d3444c403d800a067c38180a700aa01646c7803d077201e451884d3145501e60158005033e438c12e8087093203ba02cc5b300aa00ac002819f014e0eb405685c30396007c1458087024e059201ec005033e00f202ac34d00aa00142d983ad051a11ec2a580050e06067c0538899044e3ff40f1832f1fa200f402c8a7080ab0014381819f11323c8c02a8083013a3ff429481e480ab00140cf86811ad60284115401b814e02b41958b2e800b1c0c1d68055003601e40598069014e03b400281550662288203cc0550e0601e42058395156e19d2002c0550e060eb40029199003500160158005097e180c02a87031d86094433a4005800a029c01580ed097e0eb4307853b247a01e48cc90ed029a3b0a03cc3ad00aa1c0c00dcf270ce900160158607014e03b400d85b9000a179c2f182e705d204b40a1849903264304066815701a601e2002c02b014e03b400d860700aa16e40ba8703097e0a9c7d38583012e064c24c842d025a1a4c33a925b156e02dc1f58ed50009025e0a285a480ab029c59c80ec80570eb43818055012e3b34251849f05de1084015808711324b242c4808d869a3d1c046409b8d9e2d7c1898502812f029c07690a924263a941b780550e060eb404b9137239619d486e9216812f1c0c05380ed012e3a8c2d180550182181404d80f48183047404b409b9d4a1e9405380ed21520dbc92f8ea31f6a1c0c2fd868d051a026c1a28779227a01f488684c5180236c497884af05961b046aa822f133d026e15582a71cde1454487913d098a01f202acb4301820eb4744819f0e06029c04d812500aa02b2092c301053a0476092834280ab029c381819f013616cc02a811d07720c845184055875a088c2cc860500aa1a148308b7c823b0a343418d73095e28a419088fc8137067c38180a7012e4c0404d80ac814f1c0c053811d055205ac4a98319027105ae08e80a7209d047615487771eae036c0538609119d029e15483ad0e06029c7da80db00de05dc9648777033605ac08e828107d206ec300416ba4b62adc1ca83ad25920c1c8fc816a82ef1c0c15480a701b615640bb8617062222320bbc3ad0ac6057c18184a30c0e0262053c703075a029c0bb8179a59222620bbc0a702ee067c38182a9060e06ac0bc828d031a35aa0d5c5b30bf60d0c2d08b7d0f9e14da0bcc5890b660aa4053830702ee12fc0bc853d0d1a1b7c30d82a9060e183c2d9819f15fa494431881c9055e06ac34740a782ee067c38182a9075a029c2cc809b0c1605e6301800281370eb404d86050686015488b87cf16f9029e0bc81770e060eb474485b3033e0aa405381070dbe0a3464c818d850205ec89e417982ee16cc0cf870305520eb49648add15c60c0c25f9169265a029a0bbc703075a170c744817902ee0634964831d0ab106360cf81b5075a3a242cc85890ace180c302818d0bae0d0475283430bea3b0c91e840a82ef1c0c03785c3033e0aa41d681bd25920c1c6c7818d099a0fdc428828102ed06f62e18559062243120ddc8511026212a0dac56f0ab105e6381806f0b86067c15483ad02f202640cd818d0b320fdc2b38da9241e4a4c4d8860b1b2105e6964883708ed01360bc890106262852024c049009906be3038e7c83431e843bc419d8a4e1c5c354855283370c1c001419180ae063630b889a82f30c540bc417b86421bc20bcc32111f103fe0bc83cc803f009400f80ff00b905e63dd81f482ef36240b5cf471ad505a62c390290021056e6dc818519e904d665d90e3026a061467741578746038402d4155a17605361b6814c8037006c0a7c60704ad006e01d84c100360ffc0a683530725053620c8e9b029705740e841498ae63d0a0a0cf2101f904f6160813ba02e06d209cc1dd122104de6ba81871891028e14680a3247104d69789169077504ce2a3853b0db2093a090c5b9024104b62dc82b50839049e24c852a824b177c22341238ac6067a029c0531145047e82e920f1b1102ee8b580ba823b3a943018250823712340374117a4920ee2087c0e105c2430c771410d81b2189a085c31b10f50426185800281eb0b4436240f3a29247fa017c14d005d03be295834f03a103b606d80ac81d7137c21487a881cf05ac0b48be481c7160489240d7801e0cd42d340d19ca633240b68c1a819f148c03e402f81b600ba065c20d046503267eb8fc5140201b45ab40c792a60ee42628942818741c4042404180822cea060c56b060617ea056c0ad0c2e21b205cc309000502b67ab886700ae21aa054c28d0675026e51b809701b6067c11f809701363b5c2718ed8813708fc90e924b0135029e4df8328813736d404b807281330a34051800e812f16fc854809b1d0a3d1c21b8ef50cde025c04c8a5506362b7a04cc099014d026e04b85bf060219d405385b90c1a150429d85bf060242a40358273013602a43d2819e815326d41a3808d01e21e940b2409b81361c3c5a990b8814f) (ReplayFast.packedGroup 6 0x2c5431684190cc608848d385df08a200bc65d80af248e028c04540a7800a0c2404940a39eae102407585f8813f0014184402f800a024c18485d508e6024c2ea85df080a469c110862d0b861144017808b000a10642e18f211eae1a1c25c8fc50e6e20744188930813b148c924817311d902661b784a108ae128c2d1928b0a9a04ea04bc5370a5e2df2049c08b0b162dac046c5df0352023a045c0050c45014602883b881072a6c2618aa680f3363c0bf8d1e80ef420c1358b7e80e3484c20985b90a261ebc0e0861080d70014186406781ce324c0b68bec808f25ec023806712e60c544c2406780ce25e420c898500d6133426488d7221e25da035c00500ce25e420c898300e21cac31288490bee01aa038c00500ce25e44c289831e7e25fc05589770ac225d2033c45900ce2122023c9811eae011a035c52b12d5019e0028983130a12d40bd80051306019c4bc89850f4a1c9c4c04047808e019e0338f2112b1019e916831112e5011e002897707ea260c46b80470e4618a43c68848808f00144c18047109101667248c73198e342c4998e4080af00140844055800a02e2029c0050c4602a2028c22b0031011669d8ccf02ce3092019c10b119d00ae3948531038647fa007c29f05a90016002800f0056014402a805701b616e40298419080200cc03384bf00b23d642a78511052e13441cf815d077e148402284f500d60fd41fb807080d7185403584c9062a397c6698889148210bc21284ec80d70c5403540718636293a035ca7d151a22240ce8a9280cf014c20c800f00ae036c2688e8e80b30014028805500ae003c02980db0066019c254814f00b1019e1fa87eb07ee0c3c5274059801e015c06d8053000a10042dc80030a9e144414f815d086644dc8e5818911b2177c3b34053801e015c06d803300a6085c01540578c2e00aa02ac02b062a015400780db005600cc40c405580a6003c002805505da057c0e988b11de6100408d81af0ac5015602a888a80a700ac02b80671dca1cc4314805900a6014418a806b150d019e01580530c120166015805300ce042a02bc053001e001445180db00aa00cc54b405380ae014c02a802b00a213142e386f50e6218a400280590fd64b4c53e4059801e01640294057805618540028191000a00ac02884c50b8e1bd4398862900ae0fd439786d70292015400780db09ce139423f84a9097642a44f98301130d015e035805680a70014029888e80d712cc7574067801e016601980da80ab0c54015c02b00a31e94007402b805643fc002889b00ae233a01ec03d05ad00ae87f802a807b0e2c70984db1c2900ae002803d080212946c4803d000a1294200802b226e048c028805900aa003c06d80d90c724ae4861856c80b344dc860800f01b642d4143885b166646ac41481470c7a14c49358ee280ab15ac818867480a3047c8e58c191be6014414087d480a3263c1878984807b00f40158005094a16c420084331b51013615a820a807b0014015800f01b60c1485e803d2182207c028905d060201342d88093094a2d6a028c9a1133a265c4d383f109863f7a026c231151500f620c851100761f2423a40339672003a015c00f01b612fc20984d1093d009e24b84d0801f43fc007819f000a1004013832100ee3622013c00508021294007801b833e362200bc4f91221003e87f809b0b661014007849d0c59003e2d9840505e2153c181830121fe001474480170932067c39c801b0772170c00787d7063636c425789068037067c190831914e221f453384af0269005e2d9862d0809003e0818952800b0eb4053802b002e182c303800506021664181828d0d06003a002c703000a026a00bc02b097e005c002819f075a006c08a915d00a1006e01584bf002e460c00283ad003641bc013909301e201c403487b9112e00cc928816506ee021c07140338056049c013c0050e060eb401392c915c62262013c02b004e005c25f82c6804f00ac25f8017004e0444002819f075a0142013c02b000a067c00d84bf004e009421082a103c200cc30185d1007a07147df835500da0a540f2403d800a067c9a681e480671abc3a2401b802e00ac25f8582802f00cc00b801b005600140cf8703075a097424c8059024e22642c480ef010e023200bc5b3003600f40158005033e1c0c25f80a7075a00cc12e8499003e0134791819f04ba145c20e82a3002e106c7b8849508be014623d81e4806716cc002803d0a2e00ac25f90e300a23c8c19181612102027c04e87cf0dba0f9410f8ec3049600cc0d6841a80a300ac00290e30b6612fc1d6801f069e1e7c74d8ec323321bba00dc0a7015a16e459780050b8600f40cf85df05ce145c7ac8099075e00f405380ad165e054417385df1eb2183c29d8051000a067c035826f016a2c2c1b5801a80a3029c01580ad0b72001428b85c3033e12fc5a981df01563f34051403d805600140cf8703097e029c1d6803d0b66014405685c3165e0b9c033906f00aa4b243868079240204ba03cc56b0b86067c127808b10c215240c1405580de3d1c02a8617115a2144467847f080d015630b88b480a300f401587b90b6600140cf8703075a01442a580551b1e097424c847500b23d1c6b580790772020c269877d1d26268a041c9ab1d262b7a03cc005033e1c0c03c80c70502239426288de80f31334263877d1d26))) (q (q (ReplayFast.packedGroup 6 0x2860e980a1015602cc04580b902be351205cc0fd063e2aea059c0ab03a602be0188053245a02bc8008aa2815f108c9168847025e036a055c1d300fe00c402984ad0846247c49587230cca02ac20c852b11fe3f9c2e140ab80fe00c40548052814301fc050904f1e42254a054d001128502867908033011f206455d40339e42453414e80db006501fe03f81750e12074a03fc42300a600c42568175033e028c6d840538c7e01fc0ba808f00de108c55581d3033e363c17f8a2f020e014c653408f811e27f479088651619023e31f832704aa074c0ba819f051a258c6ba405382ea02ea018c0b300620c6405c8053245a02aa029c031063202e402980db01c5014e0af8615263249b40294031861e02a2015c61f0b0e151c29d8f570d0e00c4050802b02163b7c02480af0d7e1562015cf570c3e00c42c3861d005610042ef8687011e36242a3853b07ea03542378f771dbe06ca06ac5691b1d030e3bb8846806302f4061402b9eae023c018868701aa3d5c30f80a3142210443a483ff091616dc14280f70a32113413288350e0a04fc1cc802a81ab0d9c08840c3818603545bf411182263d5c0ca8193247e02f489081108227187c08980790a8e161c17c88f10622247a089c61f0b0a044c03c83b90c3a177c20081a8822701e41dc81e50b0e161408583f5215e3622088c25d108d043e38784f3217103ce2618a60802b177c00a803b218646d42778ec2819b033479080f282170a3c49b8f2111d60c5c4824109a0a6170a064c0f501921064084892b0e4619940a985c302de14ac18d8907020e23da064c61516bd011e17882f31e6d00be0238321005d01ae04585e6805f00bc03589a10826022c02b800280d701ac83d85ee80d7011c01787230c52032408584ad1d82269c20c802f10a2067c02b870100d625c411a932c8217032401789aa81930c84023406b8a56026a02bc0ed0a5601aa023c04702f62392023c057005f00bc08588ba805f067c06482a900d6000c02382e3005e35ea064c10f019223542dc852b053a153c20988df11ba40042618f5711b50326087819f1eae044403580c912d90446087852b1e42104c08884c720020c744af41119e420a742dc854f063a2582087c3b902170c640234057a45a03a4085922d00ae48b407680471e42001414685b90d0e079427f81ea8217011c9168f210216015c0768005051a1a1c0f2843503d5042e91680e981b6211a072c19f1b690346178801c819f12cc25784ba8193132c6c740c5824a128a061c16916fd02be7fe80da803f007c7e282fc813b01ac00140938a4e1ecc7838862811b28f4044831b15150226541809d0efa023448b8093150e071c04484ba813b2a1c7a98e8f0112028a046c87f011a036c0978089150d02363be8093150e3d5c0448a7d097617f45414089812616dc21580670a4a2a0c43f84b521ee1c8436b87951eae29f2033c5e9000a178a02fc2990565013e8bf8ec3088610ec87e849f09a24be2020c067104500f611d87bc803f088c04440118352045a002c02f00be022c2ee85df0baa00f40028027003e010402782b70186407c0518453011a29d4008883c809f168c00e40418baa00bc2ee85df007a017c0458139000b0ba402784f5013a04b416082ff0832050c00284a303420322002c4210832001417787a51eae00c62008778800b484c1b780590f3e021c002806f107618fa002c0310f7e02bc2be800510aa36ac67792f1093601045ff839108c232946a980c501d207e47e040af997620ec05792470c0210a408c8874813b13d4909800f06de0164791809c819304545b4863e818700bc174843d0221017e045802f00be104c096803d011a01f67ab840080bf028c01e802f0baa177c04582e900fa152c02f409d8e2a025c037405fa42641bc173861f1eaa3d5c34385470a8a161c064837b03d2127c14685a300be03b404e405f80be04f4777409992c604da03ed22d0f4a03b438a40598bb60742012c021004a044a027c4ef0572114201ec19f007a151c30f808a807b00bc17382e90baa013c909836f0042009486a81d109de153c0a1803d0946057c0c5917100fa39d40768aed021e030c13681730ab219d43d280d102163d5c3438b4f00b101f6027803d094600bc17492b901163bd4099861e807b175401782e905ce013c1b790d50a9e050c909802103a2177c2ee83ad093a022c79087a1007a06fc8608098807b3d6c3d2803d00fa039407782910962345473984611cf1013e9b3802f0272158c1738027009e177c09a8671056e129c14f90c3218205740c581890ece1af406c82490cea3d5c343804b06f2033c3a3404f81be013c0454135805e009c09a4139804e04b409ac4990249029e2f685cc805f029c017922d0115001600284b8803b001400e412f800a0862093c005081d0496002898882470014122411f800a12f208ec005078901d60028074823700145654115800a1fda085c0050ea9042600281b08207001493c40f5800a4932079c00511e503be002896681db001418540eb800a292a073c0051225038e00288cc819b00144aa40c7800a271a060c00514f502e60028950816b001455e40b3800a29da056c00515c902ae0028b188153001455c40a3800a1302049c005151100be00280a7080a14a40178fd71e42188a017c093014e14a476584050baa) (ReplayFast.packedGroup 6 0x3bb401584f0801f4304403808b00963d5c8d9803e800b003c008800d003616e40138061000a008c01080c5010e018c0038d8900664922010c00d0036009c0cf8063018900160088061001e003400d8027000a008402c805d24a205d47ab8f21004a0b3484d8029218242d404081892366079a014c01100c2362403e8010804b0194008402180520092007c0050022003400d805506de0084038800e80ab006c2dc819f012d00160338011001a006c30e8005059a3b8c0d6805480cf0044006801b0b72007405185a30856019c2298269059a0196002861c80c712640a540619eae005c006806106223c843fd405f82b6001a021c0c30086211c006846b00de001c263819f00be36e2021c043108e185c43e83190ef6001a02fc043011501562d182a105e9014e1908319018101467ab801700a200340038847001a014c1898a4480a712d40298313147d014e2aa83f509961f12028c007001a0c4c075402f805e4112000c001011500c60628051033e00c2028c05101f6128407c801c80a340841d681311e7a02a407a404981c2036406980df00da067c0ac80ed0236086c33a868706b60de402480ff066a1eaa016c11b06dd006606c80df005a3c842ee87a5001a006c7ab817501c2034c06f84ef040e0b7c00c8189169a079a016c00d0036104c01640479d1e1064268801a808700344234003808617ac590803b0005010e3e487a700862c841f5888680871f243d38211031e1cec7d680a3021d00c61458193000d006e074819f013e03a400d8007049a027c423804316fa00c400e404381d2006c078930b224e027c9248006806303a47e3801a805f06140c38c3a8037027c017801b006100ce3dc854a8063363c017c073108d00ae21593148037211c0748007132605f489390e304b90066006842b01da37d46fc8d6b09ba43048d98df2800f005c00d800d01160064015801b001a00bc48090ab0e3e1a2448a8007021224fa003c01900360034017802b12022454855871f0d1216ac02f82b1036e1c8436b86eb0ec6155421180310b860414003894d0372010c032894f014e149c2a984fb00660cf42c7807f05061a82021c02f003600340158901003242ac38f87210dae245418b88f50b561a2415881b700be04040188007129a13ac2db82e30e3217b40d38fa30a4a156c1a49197128a173c2068453033e17846c240338032024c1dc4007800e4d04292894f125e1ecc1dc403180560272017c019005600bc2d5831b11ed00be00c801b001a022c1dc85710aaa04ac18d8909011e032200dc02b0036022c02a401b803605041dc80190056006c47c90ab0e421b5c2ba827f25ae0232015c01b005e240c00d802f005600cc490402b8c2a00aa017c00d005700ac2e1811f01160392015c5b900561e64017808b003600c2019c317028100be30e809a8057006c015802f006317640a0402f803600ac48d83b9095200644908727002d00ae14e801c80370c3c00d83110065006e176809a8033039c18d80cc8023022c001400d9e4210147ab800d209a0584146816300c63b64916923700321564856801721921fec00d824101a22a52006c4051eae48b40cf8011001a034400b82eb08023c843bc8fc50132014200fc0cf022900460068019002e48b47ab819f0802187c29d85450afe161c3fd8da9000a101488982f101a2484c0b1823b0482010c129400d805605d47ab800d0c3e01dc2c3819f0c3a00140f2801f00210036790828d247e00ac0ba802f1ad6003433e8cfb03023182017c01701de0a04017402b805648ec777402b805600c4002855c806300ac294858b0c3a177c01883b91d9606a2018c019006100ae00c8f57005648fc200801700621f240cc402b808e006412d802b040648fc018900b03c9011e00c922d00673c84474403181b6011c2da402b844e3bec30f401980320954856904d051a005c85a802b248248b43a7803100660ee2018c25500320a3401590b5043e005c38681cf05f60bac0184033a4824194081803305d62de493540338206060c1528128805748b400c8255051a00ac12082430c3e151434387ed05e2010c0b1825309de028c909402b8032095482692070e3a004685a828d002e3d5c01590af0002004200cc01704fe0062018c01d0ef1007e03c802b082d006600c8175033e007c00c817504aa493c91c8f571f89007e00c817504aa067c0ba81371eae007c05f859d00d2152a00cc61d006248b41dc80170aea170c25a819f0066068c2e983ef003100ce1dc85c3096a005c0cf803305d635aa019d0f70f061c94292862b1e4a17a2018c615245a0332016c121057d005e00b831900a5005e018801702be48b40298033063600b2018c053006223c479083aa80630c5c0294017802e014c018808906362aea044c30f00a500c63d280531eae0c3c01881d30112158454b40a98b6e17fc033408f8832122c98a852b0a52075a029c0531222023c045800310f6028612b80da811f3c84916808f149101fe1c3838f0ab5014e5358053082600c4488807f05da443c0e98a5714be1584537407f806201fc7ab87a514ae0fcc52f407f94920c5453c405394ca014c03f8f21061e023e18889c480ff014c18a925680a702840a981d3011e108c03f8053006203d4054408f83a602bc047402d824e4904016408f811e1ddc03f904f12a5)) (q (ReplayFast.packedGroup 5 0x5c00180090b46001c06d8001000a022c00e85a3001626cc7d782ab0a1e010406582d280170b0c28792a500810026004800301b616e420e4009800a00040914007800e00040048545018900260018009000a036c2dc800b0242104c278400b800a003400180ed0012002c30c90c11eae46cc3d282eb0002201c025800f07ea1364022400b848e0432004c009000600040ca400980061e947ab800505d6000405e800700120a6c26c8b34800f001400081230039000e01880018006000419080068003000c30a808b0002001406d87a500160044009834721720e8488680dd05fe0cac016401390b6005485980d68023002c06d85b90002004c22880108027000c30a808b00161c3c3d240118016000c30a808b000206240408331003e33647408d191d06322401b8e7a8017028c0058011002647f45908b53032d004e0088491087e124c0058b2108461e9406d80030c2a022c000800502be03b400980190656016c6cc8da91b0a070c1c383fb19ea32ac03d8d588033057c5908197016219d2009c01500923e9a008c0030c2a022c06d8005009a16e42a4400b81b6000c30a808b04ae0012001c00300220034023800300220014006801b0b72002c0008371014500460028003011600440098007033e026c04a82f1096a1d240518db480270014001808b014100460608053061e001c0af80b48007000c0088013016a014c0af80068027000c03a8011800600347908011018e0c4407540038aaa006487984b50e421c8c36b8629000600347ab8f210022004c18889c1137a130c98f4013947e4c6c07e4011861e0c5c07e4003800a006404580210002057c076801100060292008c00501da036c2aa90f30e4619940a984b502e2024404580010102430433a803d0436021400982d28007057c06d85b91b7219d400880b7256a496c9668b210006028c01a84548023004418780f314d90086003819f082e056a00cc63f012a0034196831302810046547808280030014008800d234e022c01c80011ffa036c97c805e800300148d38001002200340458faf00ad00460008005234e006c2dc806b000a006c15e85b90002107400c87a51eae126420991710021006607880072042067c985802e80231de420190928003421c00880050076013c0008db48023001401d804f1642000402f87a505d612d4259811d063602b2002c005001a0042002c0050032008c00d401980220064003831900a10066006801b0b72001401285e900323d5c3d28021226606a2012c42b0b0500860f28019800a051c776819f034a0094008802109ea10ac00c85e8804b00140398023857213bc1634021828e) (ReplayFast.packedGroup 0 0x86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23762 : (runProg 6 (evenMask 217) (s23762,get4 s23762 0) p23762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h31 h32 h64 h78 h91 h96 h102 h109 h111 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u95 := (R u31 Z1553 31)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s23762 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4552,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),Z5302,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R Z6790 u16 16) u111 111),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨Z3197,(R Z7666 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z206 65),(R Z4815 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1197 32),(R Z5523 u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2249,(R Z7021 u64 64),Z2249,Z2249⟩,⟨Z3531,(R Z7845 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z440,Z4951,Z440,Z440⟩,⟨Z1533,(R Z5773 u112 112),Z1533,Z1533⟩,⟨Z2598,(R Z7238 u30 30),Z2598,Z2598⟩,Z3830⟩,⟨⟨(R u31 Z722 31),(R (R Z5098 u91 91) u120 120),(R u31 Z722 31),(R u31 Z722 31)⟩,⟨(R u4 Z1825 4),Z6450,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2844 117),(R (R Z7441 u16 16) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4678 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R Z5366 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6862 u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u124 Z3291 124),(R Z7691 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4852 u78 78) u112 112),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u121 Z1271 121),Z5550,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z7076 u16 16),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3641⟩,⟨⟨Z518,Z4978,Z518,Z518⟩,⟨(R u32 (R u31 Z1563 31) 32),Z5986,(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,⟨(R Z2663 u123 123),(R Z7301 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3877⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z5156,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1862 68),Z6602,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2943 121),(R Z7474 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4274⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4744 u78 78) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,(R Z5421 u91 91),Z1116,Z1116⟩,⟨Z2174,(R Z6914 u111 111),Z2174,Z2174⟩,⟨Z3382,(R Z7750 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z333,(R Z4889 u78 78),Z333,Z333⟩,⟨Z1325,(R Z5654 u102 102),Z1325,Z1325⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z7126,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,Z3710⟩,⟨⟨(R u68 Z577 68),(R Z5022 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1692 65),Z6206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),(R Z7392 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨Z899,(R Z5213 u91 91),Z899,Z899⟩,⟨Z1947,(R Z6670 u64 64),Z1947,Z1947⟩,⟨(R u121 Z2980 121),Z7506,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4780 u78 78) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u31 Z1143 31),(R Z5463 u91 91),(R u31 Z1143 31),(R u31 Z1143 31)⟩,⟨Z2196,(R Z6972 u30 30),Z2196,Z2196⟩,⟨Z3445,(R Z7807 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u68 Z378 68),Z4915,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,(R (R Z5703 u102 102) u120 120),Z1394,Z1394⟩,⟨(R Z2475 u64 64),(R Z7189 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3761⟩,⟨⟨(R u109 Z644 109),Z5064,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1770,(R (R Z6338 u16 16) u111 111),Z1770,Z1770⟩,⟨(R u53 Z2761 53),(R Z7419 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4118⟩,⟨⟨Z956,(R Z5249 u102 102),Z956,Z956⟩,⟨Z2013,Z6742,Z2013,Z2013⟩,⟨(R u124 Z3098 124),Z7586,(R u124 Z3098 124),(R u124 Z3098 124)⟩,(R (R Z4486 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4596 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z5322 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6800,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3203,Z7673,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z213 65),(R Z4821 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1211,(R Z5530 u102 102),Z1211,Z1211⟩,⟨(R Z2268 u60 60),(R Z7033 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3566⟩,⟨⟨Z461,(R Z4957 u91 91),Z461,Z461⟩,⟨(R (R Z1549 u78 78) u96 96),Z5788,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2610,(R Z7252 u30 30),Z2610,Z2610⟩,Z3835⟩,⟨⟨Z732,Z5109,Z732,Z732⟩,⟨(R u4 Z1833 4),Z6471,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2848 117),(R (R Z7447 u16 16) u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4694 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z5381,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2149,(R Z6871 u111 111),Z2149,Z2149⟩,⟨Z3337,Z7707,Z3337,Z3337⟩⟩,⟨⟨Z303,(R (R Z4861 u78 78) u112 112),Z303,Z303⟩,⟨Z1288,(R Z5567 u112 112),Z1288,Z1288⟩,⟨Z2348,(R Z7080 u16 16),Z2348,Z2348⟩,Z3647⟩,⟨⟨(R Z540 u91 91),(R (R Z4995 u102 102) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u31 Z1568 31),(R Z6026 u64 64),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u124 Z2694 124),(R Z7305 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3881⟩,⟨⟨(R u65 Z840 65),(R (R Z5174 u112 112) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),(R Z6618 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2952 57),(R (R Z7478 u16 16) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4294⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4753 u78 78) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1123,(R (R Z5427 u91 91) u120 120),Z1123,Z1123⟩,⟨Z2180,(R Z6934 u16 16),Z2180,Z2180⟩,⟨Z3390,(R Z7755 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z341 4),(R Z4896 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1330,(R Z5663 u102 102),Z1330,Z1330⟩,⟨Z2409,(R (R Z7134 u30 30) u111 111),Z2409,Z2409⟩,Z3725⟩,⟨⟨(R u68 Z586 68),(R Z5040 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1712,Z6262,Z1712,Z1712⟩,⟨(R u117 Z2747 117),(R Z7399 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4032 u78 78)⟩,⟨⟨Z911,(R Z5221 u91 91),Z911,Z911⟩,⟨Z1977,(R Z6702 u111 111),Z1977,Z1977⟩,⟨(R u57 Z3012 57),(R Z7525 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4792 u78 78) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1162,(R Z5476 u91 91),Z1162,Z1162⟩,⟨Z2209,(R Z6981 u64 64),Z2209,Z2209⟩,⟨Z3488,Z7819,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z389 1),(R Z4922 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 Z1436 124),(R Z5718 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7194 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3778⟩,⟨⟨Z659,Z5072,Z659,Z659⟩,⟨Z1790,Z6358,Z1790,Z1790⟩,⟨(R u117 Z2786 117),(R Z7423 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R Z968 u91 91),Z5259,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2027 u111 111),(R Z6764 u16 16),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7620 u111 111),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩,(R Z4506 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),Z5335,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2112 121),(R Z6828 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3207 u125 125),(R Z7677 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z228,(R (R Z4839 u78 78) u102 102),Z228,Z228⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5535 u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u124 Z2282 124),(R Z7065 u111 111),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3586⟩,⟨⟨(R Z488 u78 78),(R (R Z4962 u91 91) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 (R u31 Z1555 31) 32),Z5856,(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨Z2634,(R Z7275 u111 111),Z2634,Z2634⟩,Z3854⟩,⟨⟨(R Z753 u111 111),(R Z5128 u102 102),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1838 4),Z6502,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2883 u64 64),(R (R (R Z7452 u16 16) u30 30) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4718 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5402 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2157,(R Z6880 u64 64),Z2157,Z2157⟩,⟨Z3352,(R Z7715 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z315,(R (R Z4872 u78 78) u120 120),Z315,Z315⟩,⟨(R Z1310 u30 30),Z5576,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2362,(R Z7085 u30 30),Z2362,Z2362⟩,Z3675⟩,⟨⟨(R Z545 u91 91),Z5003,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u31 Z1572 31),(R Z6110 u16 16),(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨(R Z2715 u120 120),(R Z7342 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3885⟩,⟨⟨(R u65 Z851 65),(R Z5188 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6634,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2956 57),(R (R Z7483 u16 16) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4767 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,(R (R Z5444 u91 91) u102 102),Z1127,Z1127⟩,⟨Z2185,(R Z6941 u16 16),Z2185,Z2185⟩,⟨Z3417,(R (R Z7762 u30 30) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z361 68),(R Z4903 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1337,(R Z5670 u102 102),Z1337,Z1337⟩,⟨Z2419,Z7159,Z2419,Z2419⟩,Z3732⟩,⟨⟨(R u68 Z592 68),(R Z5052 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1738,(R Z6302 u16 16),Z1738,Z1738⟩,⟨Z2753,(R Z7405 u16 16),Z2753,Z2753⟩,(R Z4048 u78 78)⟩,⟨⟨Z916,(R Z5228 u112 112),Z916,Z916⟩,⟨Z1995,Z6724,Z1995,Z1995⟩,⟨(R u124 Z3089 124),(R Z7563 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4380⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R (R Z5493 u91 91) u112 112),Z1178,Z1178⟩,⟨Z2230,(R Z6995 u30 30),Z2230,Z2230⟩,⟨Z3498,(R (R Z7831 u64 64) u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z418 65),(R Z4933 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1479,Z5724,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7199 u16 16) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3801⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z5087,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1808,Z6379,Z1808,Z1808⟩,⟨(R u53 Z2808 53),(R Z7429 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4174 u120 120)⟩,⟨⟨(R u4 Z976 4),(R Z5270 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2032,(R Z6780 u16 16),Z2032,Z2032⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7645 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4526 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4660 u112 112) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R Z5353 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6842 u30 30),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u125 125),(R Z7682 u111 111),(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩⟩,⟨⟨Z251,(R (R Z4847 u78 78) u102 102),Z251,Z251⟩,⟨(R u57 Z1239 57),Z5540,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2328 109),(R Z7070 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3619⟩,⟨⟨Z512,Z4968,Z512,Z512⟩,⟨(R u32 (R u31 Z1559 31) 32),(R Z5871 u120 120),(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩,⟨Z2646,(R Z7289 u64 64),Z2646,Z2646⟩,Z3873⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R Z5141 u112 112),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u68 Z1854 68),(R Z6545 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2932 121),(R (R Z7467 u16 16) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4736 u78 78) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1104,(R Z5414 u120 120),Z1104,Z1104⟩,⟨Z2164,Z6897,Z2164,Z2164⟩,⟨Z3359,Z7728,Z3359,Z3359⟩⟩,⟨⟨Z328,(R (R Z4884 u78 78) u112 112),Z328,Z328⟩,⟨Z1317,(R Z5582 u120 120),Z1317,Z1317⟩,⟨Z2366,(R Z7118 u30 30),Z2366,Z2366⟩,Z3684⟩,⟨⟨(R u4 Z560 4),(R Z5014 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1659,(R Z6174 u16 16),Z1659,Z1659⟩,⟨(R u53 Z2736 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z879,Z5207,Z879,Z879⟩,⟨Z1939,Z6655,Z1939,Z1939⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4773 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1132,(R (R Z5452 u91 91) u102 102),Z1132,Z1132⟩,⟨Z2189,Z6953,Z2189,Z2189⟩,⟨Z3427,(R (R Z7768 u30 30) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z371 68),Z4907,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u31 Z1346 31),(R (R Z5687 u102 102) u112 112),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2455,(R Z7169 u64 64),Z2455,Z2455⟩,Z3757⟩,⟨⟨(R u109 Z638 109),(R Z5058 u91 91),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1762,(R Z6322 u16 16),Z1762,Z1762⟩,⟨(R u53 Z2757 53),(R (R Z7410 u16 16) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4088⟩,⟨⟨Z940,Z5233,Z940,Z940⟩,⟨Z2004,(R Z6733 u16 16),Z2004,Z2004⟩,⟨(R u124 Z3094 124),Z7576,(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z4418⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R (R Z5505 u91 91) u120 120),Z1182,Z1182⟩,⟨(R (R Z2240 u111 111) u123 123),Z7009,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3505,(R Z7837 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z427 65),Z4938,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5749 u120 120),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2576,Z7221,Z2576,Z2576⟩,Z3826⟩,⟨⟨(R u31 Z717 31),(R Z5093 u91 91),(R u31 Z717 31),(R u31 Z717 31)⟩,⟨Z1816,Z6406,Z1816,Z1816⟩,⟨(R u53 Z2818 53),(R (R Z7433 u16 16) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4188⟩,⟨⟨(R u4 Z986 4),Z5283,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2046,(R Z6785 u16 16),Z2046,Z2046⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7649 u30 30) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩,(R Z4540 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4564 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z5308 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6791 u16 16),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3198,Z7667,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z207 65),(R Z4816 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),(R (R Z5525 u102 102) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2264,Z7023,Z2264,Z2264⟩,⟨Z3533,(R (R Z7850 u64 64) u111 111),Z3533,Z3533⟩⟩,⟨⟨Z446,(R Z4952 u91 91),Z446,Z446⟩,⟨Z1535,Z5778,Z1535,Z1535⟩,⟨Z2602,Z7242,Z2602,Z2602⟩,Z3831⟩,⟨⟨Z723,(R Z5100 u91 91),Z723,Z723⟩,⟨(R u4 Z1827 4),(R Z6454 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2845 117),(R Z7442 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z5369 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2136,Z6863,Z2136,Z2136⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7693 u30 30),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z281,(R (R Z4855 u78 78) u120 120),Z281,Z281⟩,⟨(R u121 Z1279 121),(R Z5555 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z7077 u16 16),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3642⟩,⟨⟨Z523,(R Z4991 u102 102),Z523,Z523⟩,⟨(R u31 Z1564 31),(R Z5990 u30 30),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2665 u123 123),(R Z7302 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3878⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5158 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1863 68),Z6606,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2944 121),(R Z7475 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4278⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4749 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1117,(R Z5422 u91 91),Z1117,Z1117⟩,⟨Z2175,(R Z6917 u16 16),Z2175,Z2175⟩,⟨Z3384,(R (R Z7751 u30 30) u111 111),Z3384,Z3384⟩⟩,⟨⟨Z334,(R (R Z4890 u78 78) u120 120),Z334,Z334⟩,⟨Z1326,(R Z5657 u102 102),Z1326,Z1326⟩,⟨Z2406,(R Z7127 u64 64),Z2406,Z2406⟩,Z3712⟩,⟨⟨(R u68 Z580 68),(R Z5025 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1694 65),Z6214,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2742 117),(R Z7394 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z901,(R (R Z5215 u91 91) u112 112),Z901,Z901⟩,⟨Z1948,(R Z6678 u111 111),Z1948,Z1948⟩,⟨(R u121 Z2981 121),Z7508,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4782 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u31 Z1146 31),(R (R Z5466 u91 91) u112 112),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2198,Z6975,Z2198,Z2198⟩,⟨Z3446,(R Z7812 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z379 68),(R Z4917 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1395 32),(R (R Z5704 u102 102) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7190 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3762⟩,⟨⟨(R u109 Z645 109),(R Z5066 u112 112),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1782,(R Z6342 u16 16),Z1782,Z1782⟩,⟨(R u53 Z2762 53),(R (R Z7420 u16 16) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4119⟩,⟨⟨(R Z964 u91 91),(R (R Z5251 u102 102) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2024 u111 111),(R Z6745 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7591 u30 30),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩,(R (R Z4488 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4606 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z5326 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6812,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨Z3204,Z7674,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4822 u78 78) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1229 u96 96),(R Z5531 u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u124 Z2271 124),(R (R Z7035 u64 64) u111 111),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3570⟩,⟨⟨Z462,(R (R Z4959 u91 91) u112 112),Z462,Z462⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5797 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2611,(R Z7253 u30 30),Z2611,Z2611⟩,Z3837⟩,⟨⟨Z733,Z5110,Z733,Z733⟩,⟨(R u4 Z1834 4),Z6474,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2878,(R (R Z7448 u16 16) u30 30),Z2878,Z2878⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4696 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5383 u112 112),Z1076,Z1076⟩,⟨Z2151,(R Z6873 u64 64),Z2151,Z2151⟩,⟨Z3339,Z7708,Z3339,Z3339⟩⟩,⟨⟨Z304,(R Z4866 u78 78),Z304,Z304⟩,⟨Z1296,(R (R Z5568 u112 112) u120 120),Z1296,Z1296⟩,⟨Z2359,(R (R Z7081 u16 16) u64 64),Z2359,Z2359⟩,Z3651⟩,⟨⟨Z541,(R (R Z4998 u102 102) u120 120),Z541,Z541⟩,⟨(R u31 Z1569 31),(R Z6042 u16 16),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u124 Z2700 124),(R (R Z7306 u16 16) u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3882⟩,⟨⟨(R u65 Z843 65),(R Z5177 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1909 117),Z6622,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2953 57),(R Z7479 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4758 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1124,(R Z5429 u91 91),Z1124,Z1124⟩,⟨Z2181,(R (R Z6936 u16 16) u30 30),Z2181,Z2181⟩,⟨Z3412,(R (R Z7756 u30 30) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z346 4),(R Z4897 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1331,(R (R Z5665 u102 102) u112 112),Z1331,Z1331⟩,⟨Z2410,(R (R Z7136 u30 30) u64 64),Z2410,Z2410⟩,Z3726⟩,⟨⟨(R u68 Z587 68),(R Z5041 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1729,Z6286,Z1729,Z1729⟩,⟨(R u117 Z2748 117),(R Z7400 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4036 u78 78) u120 120)⟩,⟨⟨Z913,Z5224,Z913,Z913⟩,⟨Z1982,(R (R Z6706 u64 64) u111 111),Z1982,Z1982⟩,⟨(R u57 Z3013 57),(R (R Z7530 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4795 u78 78) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,(R (R Z5477 u91 91) u120 120),Z1165,Z1165⟩,⟨Z2210,Z6985,Z2210,Z2210⟩,⟨Z3489,(R Z7820 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z392 1),Z4926,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5719,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7196 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3780⟩,⟨⟨Z661,(R Z5073 u91 91),Z661,Z661⟩,⟨Z1797,(R Z6362 u30 30),Z1797,Z1797⟩,⟨(R u117 Z2788 117),(R (R Z7424 u16 16) u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4134⟩,⟨⟨(R Z969 u91 91),(R Z5261 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2028 u111 111),(R Z6776 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7637,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩,(R Z4510 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4652 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R Z5336 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6829 u30 30),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z3209 u125 125),Z7678,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z248,(R (R (R Z4842 u78 78) u102 102) u112 112),Z248,Z248⟩,⟨(R (R Z1233 u96 96) u120 120),Z5536,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u124 Z2284 124),(R Z7067 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3594⟩,⟨⟨(R Z491 u78 78),(R Z4964 u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 (R u31 Z1556 31) 32),(R Z5859 u120 120),(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,⟨Z2635,Z7278,Z2635,Z2635⟩,Z3861⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R Z5131 u102 102) u112 112),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u68 Z1848 68),Z6506,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),(R Z7462 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4720 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1100 u30 30),Z5407,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2159,(R (R Z6882 u64 64) u111 111),Z2159,Z2159⟩,⟨Z3353,Z7719,Z3353,Z3353⟩⟩,⟨⟨Z316,(R Z4874 u78 78),Z316,Z316⟩,⟨(R Z1311 u30 30),(R Z5577 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2363,(R Z7108 u30 30),Z2363,Z2363⟩,Z3677⟩,⟨⟨(R u4 Z548 4),(R Z5005 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u31 Z1573 31),Z6122,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u53 Z2724 53),(R Z7343 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z3974 u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5189 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6642 u111 111),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7484 u16 16),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R (R Z4322 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4769 u78 78) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1128,(R (R Z5445 u91 91) u102 102),Z1128,Z1128⟩,⟨Z2186,(R Z6942 u16 16),Z2186,Z2186⟩,⟨Z3422,(R (R Z7763 u30 30) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z365 68),Z4904,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,(R Z5671 u102 102),Z1338,Z1338⟩,⟨Z2420,(R Z7160 u111 111),Z2420,Z2420⟩,Z3753⟩,⟨⟨Z599,(R Z5053 u120 120),Z599,Z599⟩,⟨Z1746,(R Z6306 u16 16),Z1746,Z1746⟩,⟨(R u53 Z2754 53),(R Z7407 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4061 u91 91)⟩,⟨⟨Z917,Z5229,Z917,Z917⟩,⟨Z1998,Z6725,Z1998,Z1998⟩,⟨(R u124 Z3090 124),(R (R Z7565 u64 64) u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4802 u78 78) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1179 u95 95),(R Z5498 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6997 u30 30),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3500,Z7833,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z421 65),Z4935,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1490,(R Z5732 u112 112),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7200 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3803⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5088 u91 91),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1813,Z6386,Z1813,Z1813⟩,⟨(R u53 Z2809 53),(R Z7430 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4175 u120 120)⟩,⟨⟨(R u4 Z978 4),Z5275,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2033,(R Z6781 u16 16),Z2033,Z2033⟩,⟨Z3158,(R Z7646 u30 30),Z3158,Z3158⟩,(R Z4528 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4666 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R (R Z5356 u102 102) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2123 121),(R (R Z6845 u30 30) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3259 u95 95) u123 123) u125 125),(R Z7684 u64 64),(R (R (R Z3259 u95 95) u123 123) u125 125),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4848 u78 78) u102 102),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1242 57),Z5541,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z2330 109),(R Z7071 u16 16),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3620⟩,⟨⟨Z514,Z4970,Z514,Z514⟩,⟨(R u32 (R u31 Z1560 31) 32),(R Z5970 u16 16),(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨Z2649,(R Z7295 u16 16),Z2649,Z2649⟩,Z3874⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5144 u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1857 68),(R Z6546 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2933 121),(R Z7468 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4258⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4740 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,Z5417,Z1113,Z1113⟩,⟨Z2166,(R Z6902 u16 16),Z2166,Z2166⟩,⟨Z3373,(R Z7729 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z329,(R (R (R Z4885 u78 78) u112 112) u120 120),Z329,Z329⟩,⟨Z1319,(R Z5583 u120 120),Z1319,Z1319⟩,⟨Z2367,Z7120,Z2367,Z2367⟩,Z3689⟩,⟨⟨(R u4 Z561 4),(R Z5017 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u1 Z1663 1),Z6186,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),Z7383,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z3984 u78 78)⟩,⟨⟨Z882,(R Z5208 u91 91),Z882,Z882⟩,⟨Z1942,(R Z6661 u111 111),Z1942,Z1942⟩,⟨(R u121 Z2977 121),(R (R Z7488 u16 16) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4775 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u31 Z1134 31),(R (R Z5453 u91 91) u102 102),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2190,(R Z6961 u30 30),Z2190,Z2190⟩,⟨Z3428,Z7797,Z3428,Z3428⟩⟩,⟨⟨(R u68 Z372 68),Z4910,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u31 Z1347 31),(R (R (R Z5689 u102 102) u112 112) u120 120),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2456,(R (R Z7171 u64 64) u111 111),Z2456,Z2456⟩,Z3758⟩,⟨⟨Z639,Z5059,Z639,Z639⟩,⟨(R Z1763 u102 102),(R Z6326 u16 16),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2758 53),(R Z7412 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4096 u112 112)⟩,⟨⟨Z942,Z5234,Z942,Z942⟩,⟨Z2007,Z6734,Z2007,Z2007⟩,⟨(R u124 Z3095 124),(R Z7577 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩,Z4420⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1184 32),(R Z5508 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2241 u111 111) u123 123),Z7010,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3506,(R Z7839 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z428 65),Z4941,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1498 u125 125),Z5752,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2581,(R Z7228 u30 30),Z2581,Z2581⟩,Z3827⟩,⟨⟨Z718,(R (R Z5095 u91 91) u112 112),Z718,Z718⟩,⟨Z1817,Z6418,Z1817,Z1817⟩,⟨(R u53 Z2820 53),(R (R Z7434 u16 16) u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4190⟩,⟨⟨(R u4 Z987 4),Z5284,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2050,(R Z6787 u16 16),Z2050,Z2050⟩,⟨(R Z3183 u30 30),(R (R Z7651 u30 30) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩,Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z5309 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z6792 u16 16) u64 64),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3199,(R Z7670 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z208 65),(R Z4817 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1205,(R Z5527 u102 102),Z1205,Z1205⟩,⟨(R Z2266 u60 60),(R Z7026 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3534⟩,⟨⟨Z452,(R Z4955 u91 91),Z452,Z452⟩,⟨Z1544,Z5782,Z1544,Z1544⟩,⟨Z2607,(R Z7250 u30 30),Z2607,Z2607⟩,Z3832⟩,⟨⟨(R u31 Z724 31),(R Z5101 u91 91),(R u31 Z724 31),(R u31 Z724 31)⟩,⟨(R u4 Z1828 4),Z6462,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2846 117),(R (R Z7443 u16 16) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),Z5372,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2145,Z6869,Z2145,Z2145⟩,⟨Z3331,(R (R Z7696 u30 30) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z301,(R Z4857 u78 78),Z301,Z301⟩,⟨(R u121 Z1280 121),Z5557,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7078 u16 16),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3644⟩,⟨⟨Z526,(R Z4992 u102 102),Z526,Z526⟩,⟨(R u31 Z1566 31),Z5998,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2666,(R Z7303 u16 16),Z2666,Z2666⟩,Z3879⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5161 u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1864 68),Z6610,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z7476 u16 16) u111 111),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4750 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1119,(R (R Z5424 u91 91) u112 112),Z1119,Z1119⟩,⟨Z2177,Z6928,Z2177,Z2177⟩,⟨Z3385,(R (R Z7753 u30 30) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z335 4),(R Z4892 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R (R Z5659 u102 102) u120 120),Z1328,Z1328⟩,⟨Z2407,(R Z7131 u30 30),Z2407,Z2407⟩,Z3715⟩,⟨⟨(R u68 Z581 68),Z5028,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1700 65),(R Z6222 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),(R (R Z7396 u64 64) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3994 u78 78)⟩,⟨⟨Z905,(R (R Z5218 u91 91) u120 120),Z905,Z905⟩,⟨Z1949,Z6682,Z1949,Z1949⟩,⟨(R u57 Z3010 57),(R Z7511 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4783 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R (R Z5469 u91 91) u120 120),Z1158,Z1158⟩,⟨Z2204,Z6976,Z2204,Z2204⟩,⟨Z3456,(R Z7814 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z384,Z4920,Z384,Z384⟩,⟨(R Z1418 u60 60),(R Z5707 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7191 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3763⟩,⟨⟨(R Z646 u78 78),Z5067,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1787,(R (R Z6346 u16 16) u64 64),Z1787,Z1787⟩,⟨(R u53 Z2763 53),(R Z7421 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4122⟩,⟨⟨Z966,(R (R Z5254 u102 102) u120 120),Z966,Z966⟩,⟨(R Z2025 u111 111),(R Z6747 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R (R Z7596 u30 30) u64 64),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩,(R (R Z4498 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4608 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),(R Z5328 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2083,(R Z6819 u30 30),Z2083,Z2083⟩,⟨(R Z3205 u125 125),(R Z7675 u111 111),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4825 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5532,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u124 Z2276 124),(R Z7038 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3581⟩,⟨⟨Z464,(R Z4960 u91 91),Z464,Z464⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5849 u112 112) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2613,(R (R Z7254 u30 30) u111 111),Z2613,Z2613⟩,Z3839⟩,⟨⟨Z736,(R Z5111 u120 120),Z736,Z736⟩,⟨(R u4 Z1836 4),(R Z6490 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2880 u64 64),(R (R Z7449 u16 16) u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4234⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4702,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1079,Z5389,Z1079,Z1079⟩,⟨Z2154,Z6874,Z2154,Z2154⟩,⟨Z3341,Z7710,Z3341,Z3341⟩⟩,⟨⟨Z306,(R Z4867 u78 78),Z306,Z306⟩,⟨Z1302,(R Z5571 u112 112),Z1302,Z1302⟩,⟨Z2360,Z7083,Z2360,Z2360⟩,Z3672⟩,⟨⟨(R Z543 u91 91),(R Z5000 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u31 Z1570 31),Z6070,(R u31 Z1570 31),(R u31 Z1570 31)⟩,⟨(R u124 Z2701 124),(R Z7310 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3883⟩,⟨⟨(R u65 Z845 65),Z5182,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6626 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u57 Z2954 57),(R (R Z7480 u16 16) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4764 u78 78) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R Z5430 u91 91),Z1125,Z1125⟩,⟨Z2183,(R Z6939 u16 16),Z2183,Z2183⟩,⟨Z3413,(R (R Z7758 u30 30) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4899 u78 78) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1335,(R Z5666 u102 102),Z1335,Z1335⟩,⟨Z2411,Z7148,Z2411,Z2411⟩,Z3727⟩,⟨⟨(R u68 Z589 68),Z5046,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1734,(R Z6294 u16 16),Z1734,Z1734⟩,⟨(R u117 Z2751 117),(R (R Z7401 u16 16) u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4042 u78 78)⟩,⟨⟨Z914,Z5225,Z914,Z914⟩,⟨Z1984,(R Z6710 u64 64),Z1984,Z1984⟩,⟨(R u57 Z3014 57),Z7540,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4798 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1176 u95 95),(R Z5480 u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2217,Z6986,Z2217,Z2217⟩,⟨Z3491,(R Z7822 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z398 1),Z4928,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z5720,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7197 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3787⟩,⟨⟨Z670,Z5077,Z670,Z670⟩,⟨Z1802,Z6370,Z1802,Z1802⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7426 u16 16),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,(R Z4142 u102 102)⟩,⟨⟨Z970,(R Z5264 u120 120),Z970,Z970⟩,⟨(R Z2029 u111 111),(R Z6778 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7641,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4512 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4654 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),Z5339,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2117 121),Z6833,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,(R Z7679 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z249,(R (R Z4844 u78 78) u102 102),Z249,Z249⟩,⟨(R (R Z1234 u96 96) u120 120),Z5537,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2290 u112 112),(R Z7068 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3613⟩,⟨⟨(R Z492 u78 78),(R Z4965 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 (R u31 Z1557 31) 32),(R Z5865 u120 120),(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨Z2639,Z7279,Z2639,Z2639⟩,Z3866⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R (R Z5134 u102 102) u120 120),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u68 Z1851 68),Z6526,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2916 57),(R Z7464 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4730,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1101 u30 30),Z5411,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2161,(R Z6886 u16 16),Z2161,Z2161⟩,⟨Z3355,(R Z7720 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z317,(R Z4875 u78 78),Z317,Z317⟩,⟨Z1315,Z5579,Z1315,Z1315⟩,⟨Z2364,Z7112,Z2364,Z2364⟩,Z3680⟩,⟨⟨(R u4 Z554 4),(R Z5008 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z6138,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨(R u53 Z2725 53),(R Z7356 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z3976 u78 78)⟩,⟨⟨Z859,(R Z5193 u91 91),Z859,Z859⟩,⟨Z1935,(R Z6650 u64 64),Z1935,Z1935⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7485 u16 16) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4770 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1129,Z1129⟩,⟨Z2187,(R (R Z6943 u16 16) u111 111),Z2187,Z2187⟩,⟨Z3424,(R (R Z7765 u30 30) u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z366 68),Z4905,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,(R (R Z5676 u102 102) u120 120),Z1339,Z1339⟩,⟨Z2421,Z7163,Z2421,Z2421⟩,Z3754⟩,⟨⟨(R Z621 u45 45),Z5056,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1760 u102 102),(R (R Z6310 u16 16) u30 30),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2755 53),(R (R Z7408 u16 16) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4062 u91 91)⟩,⟨⟨Z935,Z5230,Z935,Z935⟩,⟨Z2000,Z6727,Z2000,Z2000⟩,⟨(R u124 Z3091 124),Z7567,(R u124 Z3091 124),(R u124 Z3091 124)⟩,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4803 u78 78) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1180 u95 95),(R Z5502 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z6998 u30 30) u111 111),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3501,(R Z7834 u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z422 65),Z4936,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5737 u112 112),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7201 u16 16) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3806⟩,⟨⟨Z705,(R (R Z5090 u91 91) u102 102),Z705,Z705⟩,⟨Z1814,Z6394,Z1814,Z1814⟩,⟨(R u53 Z2810 53),(R (R Z7431 u16 16) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4182⟩,⟨⟨(R u4 Z980 4),Z5276,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2038,(R Z6782 u16 16),Z2038,Z2038⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7647 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4670 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R Z5359 u102 102) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2125 121),(R (R Z6847 u30 30) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3260 u95 95) u111 111) u123 123) u125 125),(R (R Z7686 u64 64) u111 111),(R (R (R (R Z3260 u95 95) u111 111) u123 123) u125 125),(R (R (R (R Z3260 u95 95) u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4849 u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u121 Z1268 121),(R Z5544 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u109 Z2339 109),(R (R Z7072 u16 16) u30 30),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3633⟩,⟨⟨Z515,(R Z4972 u112 112),Z515,Z515⟩,⟨(R u32 (R u31 Z1561 31) 32),Z5981,(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,⟨(R Z2660 u123 123),(R Z7296 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3875⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z5147,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1859 68),(R Z6562 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2934 121),(R Z7470 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4266 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4741 u78 78),Z88,Z88⟩,⟨Z1114,(R (R Z5419 u91 91) u102 102),Z1114,Z1114⟩,⟨Z2169,Z6904,Z2169,Z2169⟩,⟨Z3375,(R (R Z7747 u30 30) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z330,(R (R Z4887 u78 78) u112 112),Z330,Z330⟩,⟨Z1320,Z5586,Z1320,Z1320⟩,⟨Z2368,Z7123,Z2368,Z2368⟩,Z3691⟩,⟨⟨(R u4 Z566 4),Z5019,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1668 1),Z6190,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2738 117),Z7384,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z3986 u78 78)⟩,⟨⟨Z885,(R Z5211 u91 91),Z885,Z885⟩,⟨Z1945,(R Z6662 u111 111),Z1945,Z1945⟩,⟨(R u121 Z2978 121),(R Z7502 u30 30),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4777 u78 78) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R (R Z5457 u91 91) u112 112),Z1135,Z1135⟩,⟨Z2194,Z6964,Z2194,Z2194⟩,⟨Z3430,(R Z7800 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z373 68),Z4911,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,(R (R Z5691 u102 102) u112 112),Z1349,Z1349⟩,⟨Z2459,(R Z7173 u16 16),Z2459,Z2459⟩,Z3759⟩,⟨⟨(R u109 Z640 109),(R Z5061 u102 102),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R Z1764 u102 102),(R Z6330 u16 16),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2759 53),(R (R Z7413 u16 16) u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4104⟩,⟨⟨Z947,(R Z5247 u102 102),Z947,Z947⟩,⟨Z2009,(R Z6738 u30 30),Z2009,Z2009⟩,⟨(R u124 Z3096 124),(R Z7578 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4812 u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1186,(R Z5521 u102 102),Z1186,Z1186⟩,⟨Z2242,(R Z7013 u111 111),Z2242,Z2242⟩,⟨Z3527,(R (R Z7841 u64 64) u111 111),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5770 u112 112) u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2582,Z7232,Z2582,Z2582⟩,Z3828⟩,⟨⟨Z720,(R Z5096 u91 91),Z720,Z720⟩,⟨Z1818,Z6425,Z1818,Z1818⟩,⟨(R u53 Z2822 53),(R Z7438 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4194 u91 91)⟩,⟨⟨(R u4 Z989 4),(R (R Z5294 u112 112) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2052,(R Z6788 u16 16),Z2052,Z2052⟩,⟨(R (R Z3184 u30 30) u64 64),Z7661,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4586,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),Z5312,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z6796 u30 30),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z3200,(R Z7672 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4819 u78 78) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1209,(R (R Z5528 u102 102) u120 120),Z1209,Z1209⟩,⟨(R Z2267 u60 60),(R Z7028 u111 111),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3550⟩,⟨⟨Z459,(R Z4956 u91 91),Z459,Z459⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5785 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2608,(R Z7251 u30 30),Z2608,Z2608⟩,Z3833⟩,⟨⟨(R u31 Z725 31),(R Z5103 u102 102),(R u31 Z725 31),(R u31 Z725 31)⟩,⟨(R u4 Z1831 4),Z6469,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2847 117),(R (R Z7445 u16 16) u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z5378 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2147,Z6870,Z2147,Z2147⟩,⟨Z3333,Z7706,Z3333,Z3333⟩⟩,⟨⟨Z302,(R Z4858 u78 78),Z302,Z302⟩,⟨(R Z1282 u91 91),Z5558,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z7079 u16 16) u111 111),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3645⟩,⟨⟨Z532,(R Z4993 u102 102),Z532,Z532⟩,⟨(R u31 Z1567 31),Z6022,(R u31 Z1567 31),(R u31 Z1567 31)⟩,⟨Z2667,(R (R Z7304 u16 16) u111 111),Z2667,Z2667⟩,Z3880⟩,⟨⟨(R u1 Z814 1),Z5164,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6614,Z1871,Z1871⟩,⟨(R u57 Z2951 57),(R Z7477 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4751 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1122,(R Z5426 u91 91),Z1122,Z1122⟩,⟨Z2178,(R Z6933 u16 16),Z2178,Z2178⟩,⟨Z3386,(R Z7754 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z340 4),(R Z4893 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1329,(R Z5662 u102 102),Z1329,Z1329⟩,⟨Z2408,(R Z7133 u30 30),Z2408,Z2408⟩,Z3721⟩,⟨⟨(R u68 Z583 68),(R (R Z5038 u112 112) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1706,(R Z6234 u16 16),Z1706,Z1706⟩,⟨(R u117 Z2745 117),(R Z7398 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4030 u78 78)⟩,⟨⟨Z908,(R Z5220 u91 91),Z908,Z908⟩,⟨Z1950,Z6694,Z1950,Z1950⟩,⟨(R u57 Z3011 57),Z7514,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4356 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4787 u78 78) u102 102),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,(R Z5472 u91 91),Z1161,Z1161⟩,⟨Z2207,(R Z6979 u111 111),Z2207,Z2207⟩,⟨Z3458,Z7818,Z3458,Z3458⟩⟩,⟨⟨Z387,Z4921,Z387,Z387⟩,⟨(R u124 Z1435 124),Z5716,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z7192 u16 16) u30 30),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3776⟩,⟨⟨Z657,Z5071,Z657,Z657⟩,⟨Z1788,Z6354,Z1788,Z1788⟩,⟨(R u117 Z2784 117),(R (R Z7422 u16 16) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4126⟩,⟨⟨(R Z967 u91 91),(R Z5257 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2026,(R Z6749 u16 16),Z2026,Z2026⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7615 u111 111),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩,(R (R Z4500 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z5329,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2086 57),Z6823,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3206 u125 125),Z7676,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4838 u78 78) u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1231 u120 120),Z5533,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u124 Z2278 124),(R Z7053 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3585⟩,⟨⟨(R Z487 u78 78),(R Z4961 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 (R u31 Z1554 31) 32),(R Z5852 u112 112),(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨Z2623,(R (R Z7256 u30 30) u64 64),Z2623,Z2623⟩,Z3841⟩,⟨⟨Z742,Z5114,Z742,Z742⟩,⟨(R u4 Z1837 4),(R Z6494 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2881 u64 64),(R (R (R Z7450 u16 16) u30 30) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4714 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R (R Z5399 u112 112) u120 120),Z1088,Z1088⟩,⟨Z2156,(R Z6878 u111 111),Z2156,Z2156⟩,⟨Z3351,Z7712,Z3351,Z3351⟩⟩,⟨⟨Z310,(R (R Z4869 u78 78) u112 112),Z310,Z310⟩,⟨Z1308,Z5572,Z1308,Z1308⟩,⟨Z2361,Z7084,Z2361,Z2361⟩,Z3674⟩,⟨⟨(R Z544 u91 91),(R Z5001 u102 102),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u31 Z1571 31),Z6077,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u124 Z2707 124),(R Z7333 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3884⟩,⟨⟨(R u65 Z849 65),Z5186,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),Z6630,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2955 57),(R (R Z7482 u16 16) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4310⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4766 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1126,(R (R Z5443 u91 91) u102 102),Z1126,Z1126⟩,⟨Z2184,(R Z6940 u16 16),Z2184,Z2184⟩,⟨Z3415,(R (R Z7760 u30 30) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4900 u78 78) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1336,(R (R Z5668 u102 102) u120 120),Z1336,Z1336⟩,⟨Z2418,Z7158,Z2418,Z2418⟩,Z3729⟩,⟨⟨(R u68 Z590 68),Z5050,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1736,(R Z6298 u16 16),Z1736,Z1736⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7403 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R Z4046 u78 78)⟩,⟨⟨Z915,Z5226,Z915,Z915⟩,⟨Z1986,(R Z6716 u16 16),Z1986,Z1986⟩,⟨(R u57 Z3015 57),Z7546,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4374 u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4799 u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1177 u95 95),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2224,(R Z6989 u111 111),Z2224,Z2224⟩,⟨Z3493,(R Z7824 u111 111),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z415 65),(R Z4930 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R Z5721 u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7198 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3789⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5084 u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1805,Z6377,Z1805,Z1805⟩,⟨(R u53 Z2807 53),(R Z7428 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4162 u112 112)⟩,⟨⟨(R u4 Z973 4),Z5266,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2030,(R Z6779 u16 16),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4658 u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R Z5352 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2119 121),(R Z6838 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3232 u64 64),(R Z7681 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z250,(R (R (R Z4845 u78 78) u102 102) u120 120),Z250,Z250⟩,⟨Z1235,(R Z5538 u120 120),Z1235,Z1235⟩,⟨(R u109 Z2326 109),(R Z7069 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3617⟩,⟨⟨Z493,(R Z4967 u102 102),Z493,Z493⟩,⟨(R u32 (R u31 Z1558 31) 32),Z5868,(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨Z2645,(R Z7280 u111 111),Z2645,Z2645⟩,Z3868⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R Z5137 u102 102),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u68 Z1853 68),(R Z6538 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2929 57),(R Z7466 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4734 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R Z5413 u120 120),Z1103,Z1103⟩,⟨Z2163,Z6895,Z2163,Z2163⟩,⟨Z3357,Z7723,Z3357,Z3357⟩⟩,⟨⟨Z327,(R (R Z4883 u78 78) u112 112),Z327,Z327⟩,⟨Z1316,Z5580,Z1316,Z1316⟩,⟨Z2365,(R Z7117 u64 64),Z2365,Z2365⟩,Z3682⟩,⟨⟨(R u4 Z555 4),Z5011,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z6162,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u53 Z2735 53),(R (R Z7359 u30 30) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z3978 u78 78)⟩,⟨⟨Z864,(R Z5204 u120 120),Z864,Z864⟩,⟨Z1937,Z6653,Z1937,Z1937⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7486 u16 16) u111 111),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4772 u78 78) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1130,(R (R (R Z5450 u91 91) u102 102) u120 120),Z1130,Z1130⟩,⟨Z2188,(R (R Z6945 u16 16) u64 64),Z2188,Z2188⟩,⟨Z3425,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z367 68),(R Z4906 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1340,(R Z5679 u102 102),Z1340,Z1340⟩,⟨(R Z2423 u45 45),(R Z7167 u111 111),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3756⟩,⟨⟨Z637,Z5057,Z637,Z637⟩,⟨(R Z1761 u102 102),(R Z6318 u16 16),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2756 53),(R Z7409 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4080⟩,⟨⟨Z938,(R Z5231 u120 120),Z938,Z938⟩,⟨Z2001,(R Z6728 u111 111),Z2001,Z2001⟩,⟨(R u124 Z3092 124),(R Z7568 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩,Z4414⟩⟩,⟨⟨⟨Z175,(R (R Z4804 u78 78) u91 91),Z175,Z175⟩,⟨(R Z1181 u95 95),(R (R Z5504 u91 91) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2239 u123 123),(R (R Z7000 u30 30) u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3503,(R Z7836 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z424 65),(R Z4937 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5742,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2560,(R Z7217 u30 30),Z2560,Z2560⟩,Z3823⟩,⟨⟨Z716,(R Z5091 u91 91),Z716,Z716⟩,⟨Z1815,(R Z6398 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2817 53),(R Z7432 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4186⟩,⟨⟨(R u4 Z984 4),(R Z5281 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2044,(R (R Z6783 u16 16) u30 30),Z2044,Z2044⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7648 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩,(R Z4538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4672 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z5362 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6860 u111 111),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125),(R Z7687 u64 64),(R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125),(R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4850 u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u121 Z1270 121),(R Z5547 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z7074 u16 16),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3635⟩,⟨⟨Z517,(R Z4975 u120 120),Z517,Z517⟩,⟨(R u32 (R u31 Z1562 31) 32),Z5983,(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨(R Z2661 u123 123),(R (R Z7297 u16 16) u30 30),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3876⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5153 u120 120),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1860 68),(R (R Z6566 u30 30) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2942 121),(R (R Z7471 u16 16) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4270⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4742 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,(R Z5420 u91 91),Z1115,Z1115⟩,⟨Z2173,Z6913,Z2173,Z2173⟩,⟨Z3376,(R Z7749 u30 30),Z3376,Z3376⟩⟩,⟨⟨Z332,(R (R Z4888 u78 78) u112 112),Z332,Z332⟩,⟨Z1322,(R Z5653 u102 102),Z1322,Z1322⟩,⟨(R u109 Z2380 109),Z7124,(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3708⟩,⟨⟨(R u68 Z574 68),Z5020,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z7388,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z3988 u78 78)⟩,⟨⟨Z895,(R Z5212 u91 91),Z895,Z895⟩,⟨Z1946,Z6666,Z1946,Z1946⟩,⟨(R u121 Z2979 121),Z7504,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4779 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u31 Z1137 31),(R (R Z5460 u91 91) u120 120),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2195,Z6965,Z2195,Z2195⟩,⟨Z3441,(R Z7805 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u68 Z377 68),Z4912,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u31 Z1358 31),(R (R Z5692 u102 102) u112 112),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2465,(R Z7188 u16 16),Z2465,Z2465⟩,Z3760⟩,⟨⟨(R u109 Z641 109),Z5063,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1765,(R Z6334 u16 16),Z1765,Z1765⟩,⟨(R u53 Z2760 53),(R Z7417 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4108 u120 120)⟩,⟨⟨Z950,(R Z5248 u102 102),Z950,Z950⟩,⟨Z2010,Z6740,Z2010,Z2010⟩,⟨(R u124 Z3097 124),Z7582,(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4472 u102 102)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4814 u78 78) u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1191 32),(R Z5522 u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2243,(R Z7019 u111 111),Z2243,Z2243⟩,⟨Z3530,(R Z7843 u111 111),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z431 65),(R Z4948 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1531,(R Z5772 u112 112),Z1531,Z1531⟩,⟨Z2585,(R Z7237 u64 64),Z2585,Z2585⟩,Z3829⟩,⟨⟨(R u31 Z721 31),(R Z5097 u91 91),(R u31 Z721 31),(R u31 Z721 31)⟩,⟨(R u4 Z1822 4),(R Z6446 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2843 117),(R Z7440 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4196 u91 91)⟩,⟨⟨(R u4 Z990 4),(R Z5297 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2056,(R Z6789 u16 16),Z2056,Z2056⟩,⟨Z3196,Z7665,Z3196,Z3196⟩,Z4550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23762 ok23762)
