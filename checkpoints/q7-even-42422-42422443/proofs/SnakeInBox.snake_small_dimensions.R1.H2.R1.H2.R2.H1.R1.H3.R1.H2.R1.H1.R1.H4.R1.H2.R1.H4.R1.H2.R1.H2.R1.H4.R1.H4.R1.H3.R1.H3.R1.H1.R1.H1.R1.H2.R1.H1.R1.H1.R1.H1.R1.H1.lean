import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s15800 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 990873291411587086) (lf 548875) (lf 548875)) (lf 3825524759) (lf 9076870067985174806694) (lf 1835104)) (node (node (lf 10805715085) (lf 7969714098252183502870) (lf 10805715085) (lf 10805715085)) (lf 112163609419970) (lf 17114718439) (lf 113263388508236)) (node (node (lf 4228079631) (lf 127554355527716) (lf 4228079631) (lf 4228079631)) (lf 114912858300615) (lf 136905641107641) (lf 16845471756)) (node (lf 33538124849165) (lf 136903762043033) (lf 3244369) (lf 15235072038))) (node (node (node (lf 1138699) (lf 7674566188674247294990) (lf 1138699) (lf 1138699)) (lf 11584834534455803985946) (lf 136904835899593) (lf 126457662455886)) (node (node (lf 10201768082) (lf 14765178902) (lf 10201768082) (lf 10201768082)) (lf 4899528773) (lf 1085498367650955440) (lf 126459138850916)) (node (node (lf 12013854883) (lf 107763951239216) (lf 12013854883) (lf 12013854883)) (lf 62128917192781) (lf 139105000128700) (lf 1022420479438716948)) (node (lf 1433647) (lf 138553499295948) (lf 3490145) (lf 1044959920468590648))) (node (node (node (lf 1206988890464952330) (lf 114358739402766) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 1548349) (lf 811083) (lf 136354877866086)) (node (node (lf 2214797333) (lf 108861986488346) (lf 2214797333) (lf 2214797333)) (lf 14564335817) (lf 1859763) (lf 8486529206778466173004)) (node (node (lf 126455515504802) (lf 990899682778054716) (lf 126455515504802) (lf 126455515504802)) (lf 8855446076609906966728) (lf 3211529) (lf 1022431474957811738)) (node (lf 105015105904807) (lf 15101305041) (lf 3252619) (lf 124809335324742))) (node (node (node (lf 113261375774858) (lf 990893083023835156) (lf 113261375774858) (lf 113261375774858)) (lf 140200551866543) (lf 7315693645) (lf 112162668904506)) (node (node (lf 7969822190145161576596) (lf 990896382364074016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 121509793849541) (lf 974935) (lf 1022398488668962828)) (node (node (lf 11879653541) (lf 127556637229126) (lf 11879653541) (lf 11879653541)) (lf 14564384967) (lf 3309873) (lf 16845635616)) (node (lf 132503030849709) (lf 13134568226422340206660) (lf 3441023) (lf 15571116136)))) (node (node (node (node (lf 1335443) (lf 6789077437138304417806) (lf 1335443) (lf 1335443)) (lf 1396180759831953430) (lf 57731273498665) (lf 2031736)) (node (node (lf 14027071633) (lf 990888685111476246) (lf 14027071633) (lf 14027071633)) (lf 125358017413317) (lf 17114718383) (lf 138552156323916)) (node (node (lf 1297089471455625232) (lf 101166210285606) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 114912858267791) (lf 1121531563521802424) (lf 828740403405979662)) (node (lf 103915460059301) (lf 1008925627905540248) (lf 3424599) (lf 1022431476434206768))) (node (node (node (lf 5033271307) (lf 91268994875406) (lf 5033271307) (lf 5033271307)) (lf 105016045559979) (lf 9150666052579048063176) (lf 125358687682646)) (node (node (lf 1237015) (lf 7674566195271317061658) (lf 1237015) (lf 1237015)) (lf 5436416069) (lf 2023669) (lf 139653278580836)) (node (node (lf 10773348923201055662114) (lf 118759067680816) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 101553901350691461164236816) (lf 210015244697710) (lf 124809334915092)) (node (lf 34637770711055) (lf 17114603735) (lf 3457381) (lf 1022425979681292348))) (node (node (node (lf 112709673787531) (lf 5903633724897170210836) (lf 112709673787531) (lf 112709673787531)) (lf 139100906021037) (lf 1958115) (lf 102266124582956)) (node (node (lf 5972959257) (lf 90170691190816) (lf 5972959257) (lf 5972959257)) (lf 630859) (lf 16712114405) (lf 9150548944137946316878)) (node (node (lf 3825541159) (lf 114361826410556) (lf 3825541159) (lf 3825541159)) (lf 14430134467) (lf 3326217) (lf 15234973722)) (node (lf 8781505959783715651750) (lf 15101206689) (lf 3449251) (lf 1022435876628267088))) (node (node (node (lf 3288473615) (lf 1044956069761974292) (lf 3288473615) (lf 3288473615)) (lf 139650796044462) (lf 7584211047) (lf 126456320278586)) (node (node (lf 12483518610) (lf 990900780410650656) (lf 12483518610) (lf 12483518610)) (lf 114912724033677) (lf 17114783975) (lf 1022407284762116108)) (node (node (lf 15637815465) (lf 14765719640) (lf 15637815465) (lf 15637815465)) (lf 16577650887) (lf 3440955) (lf 1022420480512458788)) (node (lf 797232803100295312) (lf 1099005867797004484) (lf 126455380754476) (lf 7674566187574735667212)))) (node (node (node (node (lf 1188989886728962064) (lf 5903651735997144842254) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 16644513960) (lf 108807751488355205353373736) (lf 123158993305676)) (node (node (lf 10403094675) (lf 101165136543766) (lf 10403094675) (lf 10403094675)) (lf 118211393151171) (lf 62129722695761) (lf 139651802185806)) (node (node (lf 15033704592) (lf 14765309990) (lf 15033704592) (lf 15033704592)) (lf 13893197967) (lf 2072827) (lf 1044959917650018318)) (node (lf 97318390243469) (lf 2834506) (lf 3359067) (lf 11811971120))) (node (node (node (lf 13624254603) (lf 990893082621181966) (lf 13624254603) (lf 13624254603)) (lf 103916399583387) (lf 9150666052579047833768) (lf 138552827412566)) (node (node (lf 117657945956498) (lf 990888685379911706) (lf 117657945956498) (lf 117657945956498)) (lf 7047159881) (lf 2007219) (lf 136355548954736)) (node (node (lf 125355869667493) (lf 103366441533496) (lf 125355869667493) (lf 125355869667493)) (lf 132506252353743) (lf 1720444884563640382) (lf 1022405086409916438)) (node (lf 105015240155307) (lf 15034138830) (lf 3506535) (lf 16845865020))) (node (node (node (lf 112161729937549) (lf 6789122476433113088020) (lf 112161729937549) (lf 112161729937549)) (lf 16912982188) (lf 1859787) (lf 125355869110316)) (node (node (lf 12416393367) (lf 990888685782564896) (lf 12416393367) (lf 12416393367)) (lf 13758980235) (lf 8121147495) (lf 9150611998930776129622)) (node (node (lf 7046766629) (lf 127555966140476) (lf 7046766629) (lf 7046766629)) (lf 22817734724) (lf 3162383) (lf 1022413883174158368)) (node (lf 1450033) (lf 827491) (lf 3391869) (lf 16846028880))) (node (node (node (lf 5435957261) (lf 6789095455934860443670) (lf 5435957261) (lf 5435957261)) (lf 13624713411) (lf 7449927759) (lf 9298077849736501100602)) (node (node (lf 2214813719) (lf 14765260832) (lf 2214813719) (lf 2214813719)) (lf 936861435992506508) (lf 66527500640313) (lf 1022421578413490188)) (node (lf 12550774955) (lf 1777753) (lf 3547567) (lf 1044959919126413348)) (node (lf 1080961228892078224) (lf 108203214782563847118798918) (lf 113262180548666) (lf 7674638245168773726220)))) (node (node (node (node (lf 1384601) (lf 990876589946519566) (lf 1384601) (lf 1384601)) (lf 136351858360472) (lf 132506789404873) (lf 138552156323916)) (node (node (lf 12013756563) (lf 104463671476246) (lf 12013756563) (lf 12013756563)) (lf 1035941177416278210) (lf 132507191877809) (lf 138552827412566)) (node (node (lf 11208532131) (lf 103365904662576) (lf 11208532131) (lf 11208532131)) (lf 1712209) (lf 208915598770236) (lf 1022405086275698708)) (node (lf 792728653582860428) (lf 139103322218701) (lf 3490139) (lf 1022431476971077688))) (node (node (node (lf 11476885643) (lf 990896381156114446) (lf 11476885643) (lf 11476885643)) (lf 9224227824150620029082) (lf 892971) (lf 136354743648356)) (node (node (lf 1677910037) (lf 103364428267546) (lf 1677910037) (lf 1677910037)) (lf 15638012103) (lf 2023603) (lf 8412643151291691417676)) (node (node (lf 95668787273890) (lf 118759604551736) (lf 95668787273890) (lf 95668787273890)) (lf 132506252353741) (lf 3416479) (lf 1022435872735952918)) (node (lf 131403519221927) (lf 53332287299617) (lf 3482023) (lf 15235317828))) (node (node (node (lf 95667176464522) (lf 990882087907393556) (lf 95667176464522) (lf 95667176464522)) (lf 69823216705583) (lf 1663147) (lf 113261375242286)) (node (node (lf 14563877013) (lf 990893083829141536) (lf 14563877013) (lf 14563877013)) (lf 12249124497688531386436) (lf 8523800663) (lf 9298194966416557129828)) (node (node (lf 11342766245) (lf 14765555780) (lf 11342766245) (lf 11342766245)) (lf 1540295949653041174) (lf 3195173) (lf 1022431475360464928)) (node (lf 11216124826914795094032) (lf 1859779) (lf 3506557) (lf 16846094424))) (node (node (node (lf 9731956877) (lf 84672461881366) (lf 9731956877) (lf 9731956877)) (lf 14161633475) (lf 16175194343) (lf 9298086856935755857978)) (node (node (lf 4228128791) (lf 990893084097576996) (lf 4228128791) (lf 4228128791)) (lf 1695823) (lf 136905775456473) (lf 1022435872064864268)) (node (lf 1417261) (lf 8120967257) (lf 3457357) (lf 1022418281623388198)) (node (lf 4094107685) (lf 131407277777063) (lf 139650460008506) (lf 103363488743436))))) (node (node (node (node (node (lf 1204363) (lf 81373390077966) (lf 1204363) (lf 1204363)) (lf 4228177943) (lf 1908841) (lf 1867876)) (node (node (lf 11879456909) (lf 990879889018322966) (lf 11879456909) (lf 11879456909)) (lf 1026932878649893058) (lf 16040911055) (lf 117661435084876)) (node (node (lf 4228046863) (lf 990888686185218086) (lf 4228046863) (lf 4228046863)) (lf 114912858300559) (lf 136904835801273) (lf 1022399588314824718)) (node (lf 97318390292645) (lf 136904298930377) (lf 3342673) (lf 16845684774))) (node (node (node (lf 1006739467) (lf 990879888481452046) (lf 1006739467) (lf 1006739467)) (lf 1414163272302936090) (lf 136904835899561) (lf 131955220676686)) (node (node (lf 10201768082) (lf 127553416003606) (lf 10201768082) (lf 10201768082)) (lf 5436416071) (lf 132507124760752) (lf 131956697071716)) (node (node (lf 8338730055520019054755) (lf 108863462883376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 101553310987325458780586000) (lf 139104999932092) (lf 1022425976996937748)) (node (lf 34637904994343) (lf 16913244364) (lf 3514795) (lf 15235219512))) (node (node (node (lf 1207006482650996746) (lf 118756785979406) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 4094124077) (lf 811051) (lf 138553901154406)) (node (node (lf 3825410069) (lf 114359544709146) (lf 3825410069) (lf 3825410069)) (lf 15638077641) (lf 1728691) (lf 9150611993433217990732)) (node (node (lf 1384489) (lf 107764756545596) (lf 1384489) (lf 1384489)) (lf 8855446076609906966672) (lf 3227913) (lf 1022435873004388378)) (node (lf 105015105904783) (lf 15101304993) (lf 3375481) (lf 1044959921408114758))) (node (node (node (lf 1187857) (lf 990895282047123476) (lf 1187857) (lf 1187857)) (lf 12819316910) (lf 7315693613) (lf 113262180548666)) (node (node (lf 1269787) (lf 104464342564896) (lf 1269787) (lf 1269787)) (lf 112713566560397) (lf 17114800375) (lf 1022399588180606988)) (node (node (lf 12416524453) (lf 14765654096) (lf 12416524453) (lf 12416524453)) (lf 16577667287) (lf 3424567) (lf 1022408385884373028)) (node (lf 132503030849681) (lf 13134568226422340206628) (lf 3506559) (lf 990869992742436876)))) (node (node (node (node (lf 1597587) (lf 7010438366023221690382) (lf 1597587) (lf 1597587)) (lf 1515577) (lf 66528037642343) (lf 2064508)) (node (node (lf 14027202705) (lf 96767089967126) (lf 14027202705) (lf 14027202705)) (lf 1630279) (lf 16040714415) (lf 139651667968076)) (node (node (lf 10805772432) (lf 990895283255083046) (lf 10805772432) (lf 10805772432)) (lf 14027448463) (lf 9187586568371679461560) (lf 1022420479036063758)) (node (lf 95119232770189) (lf 1117015867454570648) (lf 3490135) (lf 1022435874480783408))) (node (node (node (lf 9597722763) (lf 990888684574605326) (lf 9597722763) (lf 9597722763)) (lf 105016045559963) (lf 9150666052579048063144) (lf 126458199326806)) (node (node (lf 712727) (lf 990879889286758426) (lf 712727) (lf 712727)) (lf 5973286981) (lf 2056437) (lf 131956831289446)) (node (node (lf 94569275629730) (lf 14765391920) (lf 94569275629730) (lf 94569275629730)) (lf 123709085573325) (lf 1720444884563640382) (lf 1044959918052671508)) (node (lf 91277957943850287122169870) (lf 17114603727) (lf 3359079) (lf 1022431477239513148))) (node (node (node (lf 94567664820362) (lf 6789077440436839301140) (lf 94567664820362) (lf 94567664820362)) (lf 12685099180) (lf 2056431) (lf 112161729380396)) (node (node (lf 5973155865) (lf 6789149504627947126816) (lf 5973155865) (lf 5973155865)) (lf 647243) (lf 16980549861) (lf 8412724217184495861838)) (node (node (lf 7046766631) (lf 990910677894496316) (lf 7046766631) (lf 7046766631)) (lf 14430134419) (lf 3178765) (lf 16845586458)) (node (lf 8781442908838841073806) (lf 123709890961569) (lf 3187075) (lf 124809335406672))) (node (node (node (lf 5435957263) (lf 14765162516) (lf 5435957263) (lf 5435957263)) (lf 17047216302) (lf 8523751535) (lf 131953878499386)) (node (node (lf 12483518602) (lf 114359947362336) (lf 12483518602) (lf 12483518602)) (lf 121510062301325) (lf 17114783959) (lf 1022408384273760268)) (node (node (lf 15637881001) (lf 15571058792) (lf 15637881001) (lf 15637881001)) (lf 14430036119) (lf 3506491) (lf 1022431475628900388)) (node (lf 1080961229026328744) (lf 1099005867797004452) (lf 139649520484396) (lf 990879888347234316)))) (node (node (node (node (lf 1253521) (lf 6789095451536813932558) (lf 1253521) (lf 1253521)) (lf 16644513944) (lf 132506789404901) (lf 125358016593996)) (node (node (lf 10403111059) (lf 990895282181341206) (lf 10403111059) (lf 10403111059)) (lf 127008023044291) (lf 62129454063665) (lf 123159664394326)) (node (node (lf 123156108083344) (lf 990893084902883376) (lf 123156108083344) (lf 123156108083344)) (lf 13893165199) (lf 2089211) (lf 15234875406)) (node (lf 103915728511117) (lf 2834458) (lf 3391835) (lf 15235153968))) (node (node (node (lf 10403045515) (lf 101164599672846) (lf 10403045515) (lf 10403045515)) (lf 105015911276699) (lf 9150666052578913616040) (lf 131956428636256)) (node (node (lf 14362542231) (lf 96767358402586) (lf 14362542231) (lf 14362542231)) (lf 13490512069) (lf 2056439) (lf 138554572243056)) (node (node (lf 1368103) (lf 104465953177656) (lf 1368103) (lf 1368103)) (lf 132505178595473) (lf 17114783935) (lf 1022407285433204758)) (node (lf 97318524510351) (lf 17047486670) (lf 3309929) (lf 1022431477373730878))) (node (node (node (lf 5301985295) (lf 7969714097152671875092) (lf 5301985295) (lf 5301985295)) (lf 1564735) (lf 1859755) (lf 138550008840236)) (node (node (lf 14563877015) (lf 96767761055776) (lf 14563877015) (lf 14563877015)) (lf 927853687049044106) (lf 8121147479) (lf 9150621006130030886998)) (node (node (lf 3825606697) (lf 990906279982137406) (lf 3825606697) (lf 3825606697)) (lf 1761367) (lf 3244303) (lf 1022418281220735008)) (node (lf 62125695688749) (lf 843875) (lf 3416479) (lf 124809335472216))) (node (node (node (lf 3288604689) (lf 7010456384819777716246) (lf 3288604689) (lf 3288604689)) (lf 14161584323) (lf 8523735119) (lf 7896134307331279798330)) (node (node (lf 2214813711) (lf 127554087092256) (lf 2214813711) (lf 2214813711)) (lf 990906280989769868) (lf 1693419988264484952) (lf 1022424876948422668)) (node (lf 12550791339) (lf 6510288983) (lf 3227975) (lf 15235055652)) (node (lf 12550824099) (lf 108203214782563847118798886) (lf 117660227125306) (lf 990888684440387596)))) (node (node (node (node (lf 1646745) (lf 84671925010446) (lf 1646745) (lf 1646745)) (lf 34638710399003) (lf 132506789404841) (lf 139651667968076)) (node (node (lf 14161240211) (lf 107762206408726) (lf 14161240211) (lf 14161240211)) (lf 1035945575462789314) (lf 132506789224625) (lf 139652339056726)) (node (node (lf 11476967587) (lf 990896383437815856) (lf 11476967587) (lf 11476967587)) (lf 53331750412365) (lf 25502392380) (lf 1022407285298987028)) (node (lf 846773498580123788) (lf 138553499295948) (lf 3539291) (lf 972878681226281016))) (node (node (node (lf 13624369291) (lf 104463134605326) (lf 13624369291) (lf 13624369291)) (lf 9224227824150619963546) (lf 909411) (lf 138553766936676)) (node (node (lf 2214797335) (lf 990896381961420826) (lf 2214797335) (lf 2214797335)) (lf 14027399365) (lf 2056419) (lf 9298086866831360507980)) (node (node (lf 1035923583082487970) (lf 1044956072177893432) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 132505178579089) (lf 3514795) (lf 124809334931478)) (node (lf 105015240155279) (lf 193520556769360) (lf 3391859) (lf 16845930564))) (node (node (node (lf 113259362508938) (lf 990883187419037716) (lf 113259362508938) (lf 113259362508938)) (lf 8523341883) (lf 1126030763894587562) (lf 117659421818926)) (node (node (lf 12416458905) (lf 101165807632416) (lf 12416458905) (lf 12416458905)) (lf 12249124496039062568972) (lf 1040503) (lf 9372081021903331885156)) (node (node (lf 11879653543) (lf 114362497499206) (lf 11879653543) (lf 11879653543)) (lf 1540295949585793046) (lf 3408175) (lf 1022435873407041568)) (node (lf 11216124826914660876304) (lf 1859747) (lf 3359103) (lf 127558584336488))) (node (node (node (lf 10805715087) (lf 6789122477532624715798) (lf 10805715087) (lf 10805715087)) (lf 8338874188302428700867) (lf 17114734831) (lf 8855401027962940342330)) (node (node (lf 4228128783) (lf 990895283120865316) (lf 4228128783) (lf 4228128783)) (lf 44535523106831) (lf 136905775456441) (lf 124809334849548)) (node (lf 33538393350181) (lf 103972048137830297584074776) (lf 3457359) (lf 1022431475763118118)) (node (lf 4094107669) (lf 131407143297191) (lf 1671244) (lf 114358605185036))))) (node (node (node (node (node (lf 1335435) (lf 5682272792713718054926) (lf 1335435) (lf 1335435)) (lf 1396180759832100902) (lf 62129454243941) (lf 1884262)) (node (node (lf 14026940557) (lf 87970996813846) (lf 14026940557) (lf 14026940557)) (lf 125357748953282) (lf 16040911023) (lf 125358016593996)) (node (node (lf 1288063580033433614) (lf 96768163708966) (lf 1288063580033433614) (lf 1288063580033433614)) (lf 14027448519) (lf 1121531563521933528) (lf 1022405085873045518)) (node (lf 103915728511147) (lf 136904298930329) (lf 3424597) (lf 1022418282294476848))) (node (node (node (lf 1812045835) (lf 87970459942926) (lf 1812045835) (lf 1812045835)) (lf 1414164371814563866) (lf 136905372803273) (lf 136353267253326)) (node (node (lf 1220754) (lf 6789122479731647971354) (lf 1220754) (lf 1220754)) (lf 5973286983) (lf 132506722107568) (lf 136354743648356)) (node (node (lf 1351717) (lf 990906279042613296) (lf 1351717) (lf 1351717)) (lf 101553901283135817486237712) (lf 1139548161054572732) (lf 1022431474555158548)) (node (lf 26941189316623) (lf 138553499295948) (lf 3375461) (lf 16845832248))) (node (node (node (lf 9887797121270329483274) (lf 14765113358) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8389107771) (lf 614443) (lf 136355548954736)) (node (node (lf 5972893717) (lf 14765211674) (lf 5972893717) (lf 5972893717)) (lf 15638143177) (lf 9224480056518695862450) (lf 9150621000632472748108)) (node (node (lf 2751782949) (lf 108864268189756) (lf 2751782949) (lf 2751782949)) (lf 8855446076609906933904) (lf 3260681) (lf 124809334964250)) (node (lf 105015105872015) (lf 15101272273) (lf 3408249) (lf 15235334214))) (node (node (node (lf 1140973581) (lf 103364025614356) (lf 1140973581) (lf 1140973581)) (lf 139650796044462) (lf 8389501005) (lf 117660227125306)) (node (node (lf 483355) (lf 990899680899006496) (lf 483355) (lf 483355)) (lf 121509793849485) (lf 16712130791) (lf 1022401787203895308)) (node (node (lf 15637749925) (lf 127557308317776) (lf 15637749925) (lf 15637749925)) (lf 14564384919) (lf 3473719) (lf 1022413883442593828)) (node (lf 132503030833321) (lf 13134568224772871192612) (lf 3539327) (lf 82472767504396)))) (node (node (node (node (lf 1597603) (lf 990874390923231246) (lf 1597603) (lf 1597603)) (lf 991289) (lf 66528037642341) (lf 2080894)) (node (node (lf 7674638256168252850316) (lf 6936804516513626652694) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 56630687948871) (lf 1974385) (lf 131955220676686)) (node (node (lf 123156108083344) (lf 103365233573926) (lf 123156108083344) (lf 123156108083344)) (lf 131405666967695) (lf 1121531562716496056) (lf 1022431474152505358)) (node (lf 103915460059277) (lf 1117012018962432152) (lf 3227993) (lf 124809335144496))) (node (node (node (lf 10403029131) (lf 96766553096206) (lf 10403029131) (lf 10403029131)) (lf 103916399648939) (lf 8855486620552901755048) (lf 131955757547606)) (node (node (lf 10201784466) (lf 87971265249306) (lf 10201784466) (lf 10201784466)) (lf 5973352521) (lf 2007267) (lf 138553901154406)) (node (node (lf 1026915284316102818) (lf 127555160834096) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 132505178595533) (lf 210015244697662) (lf 15234924564)) (node (lf 91277957943849737030778894) (lf 17114521807) (lf 3408231) (lf 124809335242812))) (node (node (node (lf 112159850864778) (lf 7969669061156398088212) (lf 112159850864778) (lf 112159850864778)) (lf 16912982202) (lf 1958091) (lf 113261241024556)) (node (node (lf 10268893333) (lf 91270202834976) (lf 10268893333) (lf 10268893333)) (lf 13893214411) (lf 2023543) (lf 9372081009808703979598)) (node (node (lf 3288670245) (lf 118759872987196) (lf 3288670245) (lf 3288670245)) (lf 117661905731730) (lf 3195149) (lf 1022407286104293408)) (node (lf 8781505959783715651726) (lf 123709890896033) (lf 3219847) (lf 1044959922079203408))) (node (node (node (lf 2214731789) (lf 127553281785876) (lf 2214731789) (lf 2214731789)) (lf 4765294659) (lf 7584211023) (lf 138550948364346)) (node (node (lf 102264984453258) (lf 990910676015448096) (lf 102264984453258) (lf 102264984453258)) (lf 121509793800333) (lf 16577781975) (lf 1022413881831981068)) (node (lf 3959808043) (lf 16577650839) (lf 3522875) (lf 1022435873675477028)) (node (lf 1080961229026328720) (lf 1099004218327990436) (lf 1425454) (lf 87970325725196)))) (node (node (node (node (lf 1384593) (lf 7010456380421731205134) (lf 1384593) (lf 1384593)) (lf 136351858360472) (lf 136904835916005) (lf 131955086458956)) (node (node (lf 12013723795) (lf 103364159832086) (lf 12013723795) (lf 12013723795)) (lf 127008023109831) (lf 132507192074449) (lf 126458199326806)) (node (node (lf 123156108083344) (lf 101166881374256) (lf 123156108083344) (lf 123156108083344)) (lf 16040714383) (lf 2056379) (lf 16845488142)) (node (lf 103915460010125) (lf 23220273178) (lf 3440987) (lf 16845766704))) (node (node (node (lf 11476787339) (lf 990895281644470286) (lf 11476787339) (lf 11476787339)) (lf 105015911211163) (lf 909421) (lf 126459138850916)) (node (node (lf 14362534034) (lf 990893083426488346) (lf 14362534034) (lf 14362534034)) (lf 14027399367) (lf 2023651) (lf 138555109113976)) (node (node (lf 6912598055) (lf 990899682509619256) (lf 6912598055) (lf 6912598055)) (lf 123709085556937) (lf 17114718399) (lf 1022418280549646358)) (node (lf 105015240155303) (lf 17047404750) (lf 3457387) (lf 16845881406))) (node (node (node (lf 9961593105863934074890) (lf 990879888884105236) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 516155) (lf 2056395) (lf 139649520484396)) (node (node (lf 10805780629) (lf 6936804522011184791584) (lf 10805780629) (lf 10805780629)) (lf 1679437) (lf 991351) (lf 9298276023513268551766)) (node (node (lf 7046832169) (lf 14765506622) (lf 7046832169) (lf 7046832169)) (lf 48934106488855) (lf 3522847) (lf 1022424878290599968)) (node (lf 62125695688745) (lf 1876195) (lf 3441021) (lf 1044959922616074328))) (node (node (node (lf 5436088337) (lf 7674539171474529533974) (lf 5436088337) (lf 5436088337)) (lf 13624729795) (lf 8523735087) (lf 8855364999165921312826)) (node (node (lf 4228128795) (lf 990888686051000356) (lf 4228128795) (lf 4228128795)) (lf 990904631520952460) (lf 1693419988264484920) (lf 1022425976460066828)) (node (lf 12550758563) (lf 8120901719) (lf 3342663) (lf 16845668388)) (node (lf 12550824083) (lf 108203214782563297027211302) (lf 131953878499386) (lf 96766418878476)))) (node (node (node (node (lf 1646761) (lf 6789122473134578204686) (lf 1646761) (lf 1646761)) (lf 1414164371881812010) (lf 136904835915945) (lf 117661569302606)) (node (node (lf 7748434236364146507923) (lf 114359276273686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1035945575865450695) (lf 132507124957392) (lf 136354475212896)) (node (node (lf 12013838499) (lf 104465416306736) (lf 12013838499) (lf 12013838499)) (lf 62127843434573) (lf 139104664395965) (lf 1022413882368851988)) (node (lf 846771849111306380) (lf 15034196172) (lf 3318163) (lf 1022435875017654328))) (node (node (node (lf 7453250302387237781643) (lf 7305793436785970806798) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 9224218816401005428890) (lf 909387) (lf 139653278580836)) (node (node (lf 3825410071) (lf 104463939911706) (lf 3825410071) (lf 3825410071)) (lf 14564270277) (lf 2056403) (lf 8486466156383682871372)) (node (node (lf 126455112851618) (lf 14765457464) (lf 126455112851618) (lf 126455112851618)) (lf 132506252353737) (lf 3383707) (lf 1044959918186889238)) (node (lf 131404458762415) (lf 193520556703776) (lf 3424627) (lf 1022431477910601798))) (node (node (node (lf 927837190414786698) (lf 990888684977258516) (lf 927837190414786698) (lf 927837190414786698)) (lf 516143) (lf 8389533805) (lf 131953073193006)) (node (node (lf 14563942553) (lf 990895282852429856) (lf 14563942553) (lf 14563942553)) (lf 121510062301387) (lf 7986798679) (lf 9298276032309361573990)) (node (node (lf 12416524455) (lf 990910678565584966) (lf 12416524455) (lf 12416524455)) (lf 14564384979) (lf 3457327) (lf 1044959918857977888)) (node (lf 97318524526761) (lf 1876069) (lf 3383707) (lf 1859804))) (node (node (node (lf 11879456911) (lf 7010483406417541988374) (lf 11879456911) (lf 11879456911)) (lf 1613893) (lf 16175194319) (lf 9298122885732774887482)) (node (node (lf 1812127759) (lf 103365099356196) (lf 1812127759) (lf 1812127759)) (lf 12322920481182758551566) (lf 136905641238745) (lf 1044959917515800588)) (node (lf 26941055082509) (lf 136904298930391) (lf 3490127) (lf 1022435873809694758)) (node (lf 3825508373) (lf 9076870068535266394310) (lf 1687630) (lf 14765096972))))) (node (node (node (node (node (lf 1597579) (lf 5903633721598635327502) (lf 1597579) (lf 1597579)) (lf 1396180759832100886) (lf 66527500755045) (lf 1966192)) (node (node (lf 11879587985) (lf 6789149499130388987926) (lf 11879587985) (lf 11879587985)) (lf 125358017388738) (lf 17114718415) (lf 126457528238156)) (node (node (lf 1318945) (lf 990893084231794726) (lf 1318945) (lf 1318945)) (lf 131405666967751) (lf 1121531563521933496) (lf 1022413881966198798)) (node (lf 97318390292621) (lf 1117015867454570696) (lf 3408215) (lf 1022424879364341808))) (node (node (node (lf 2885787659) (lf 990883187016384526) (lf 2885787659) (lf 2885787659)) (lf 105016045559987) (lf 136905372803241) (lf 138552290541646)) (node (node (lf 1245333) (lf 7010483408616565243930) (lf 1245333) (lf 1245333)) (lf 7047028807) (lf 24831246434) (lf 138553766936676)) (node (node (lf 6778363941) (lf 114361021104176) (lf 6778363941) (lf 6778363941)) (lf 101553901350691461298454544) (lf 2089087) (lf 1022435872601735188)) (node (lf 34637904994319) (lf 15101255887) (lf 3424613) (lf 1022424880169648188))) (node (node (node (lf 1207006484530069517) (lf 127552879132686) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 8389107757) (lf 13355938164704931299370) (lf 139654889193596)) (node (node (lf 3825475609) (lf 127553684439066) (lf 3825475609) (lf 3825475609)) (lf 5302231115) (lf 16980582645) (lf 9298194953222417596492)) (node (node (lf 3288670247) (lf 990906279847919676) (lf 3288670247) (lf 3288670247)) (lf 8855446076609772716176) (lf 3293449) (lf 1044959918455324698)) (node (lf 131404458745999) (lf 15101272225) (lf 3424633) (lf 16845946950))) (node (node (node (lf 2214731791) (lf 114359142055956) (lf 2214731791) (lf 2214731791)) (lf 17047216314) (lf 8389500973) (lf 125356808634426)) (node (node (lf 10403070090) (lf 107762877497376) (lf 10403070090) (lf 10403070090)) (lf 121510062301381) (lf 16712130775) (lf 1022405085738827788)) (node (node (lf 12416589993) (lf 1044956074325377112) (lf 12416589993) (lf 12416589993)) (lf 14430134471) (lf 3359035) (lf 1022418281489170468)) (node (lf 132503030833297) (lf 128108474179749) (lf 1409068) (lf 6493974566855176880140)))) (node (node (node (node (lf 106663500726410) (lf 82472901722126) (lf 106663500726410) (lf 106663500726410)) (lf 12416516248) (lf 108807751456828358694338600) (lf 113263388508236)) (node (node (lf 10134659219) (lf 990893083158052886) (lf 10134659219) (lf 10134659219)) (lf 12027664488512367419458) (lf 62129856913489) (lf 138552290541646)) (node (node (lf 15033704600) (lf 990896382766727206) (lf 15033704600) (lf 15033704600)) (lf 13893198023) (lf 1121530463204868280) (lf 124809334865934)) (node (lf 103915728511141) (lf 1117015867454455960) (lf 3277145) (lf 1044959919931719728))) (node (node (node (lf 11476770955) (lf 6936804512115580141582) (lf 11476770955) (lf 11476770955)) (lf 103916399648923) (lf 9150634525732254580904) (lf 136353804124246)) (node (node (lf 117657945956498) (lf 91269800181786) (lf 117657945956498) (lf 117657945956498)) (lf 7047094345) (lf 2007251) (lf 139653412798566)) (node (node (lf 125355601207458) (lf 990895284463042616) (lf 125355601207458) (lf 125355601207458)) (lf 114912858316945) (lf 210015244632126) (lf 16845537300)) (node (lf 97318524510375) (lf 139653010866382) (lf 3457383) (lf 15235252284))) (node (node (node (lf 112161729912970) (lf 82473304375316) (lf 112161729912970) (lf 112161729912970)) (lf 138551150198956) (lf 1958059) (lf 117659287601196)) (node (node (lf 10805780631) (lf 7674638256163890004000) (lf 10805780631) (lf 10805780631)) (lf 13758980291) (lf 8523817079) (lf 8486529212276024311894)) (node (node (lf 3825541157) (lf 14765490236) (lf 3825541157) (lf 3825541157)) (lf 5973254165) (lf 3244301) (lf 1022408385615937568)) (node (lf 8781505959233624260750) (lf 1013430876934635680) (lf 3375485) (lf 15235416144))) (node (node (node (lf 3288473613) (lf 5903651740395191353366) (lf 3288473613) (lf 3288473613)) (lf 13356277955) (lf 8523735143) (lf 8412634134196832010298)) (node (node (lf 102264984453258) (lf 1044956070567280672) (lf 102264984453258) (lf 102264984453258)) (lf 990906280989769924) (lf 2039929) (lf 1022420478901846028)) (node (lf 11745468587) (lf 9076770979996205891734) (lf 3350935) (lf 124809335046180)) (node (lf 1080961229026295952) (lf 57731273252903) (lf 1523770) (lf 90169349013516)))) (node (node (node (node (lf 1646737) (lf 7674539167076483022862) (lf 1646737) (lf 1646737)) (lf 136351858360472) (lf 136905372803303) (lf 136353133035596)) (node (node (lf 14161207443) (lf 990896381692985366) (lf 14161207443) (lf 14161207443)) (lf 963883583378350274) (lf 132507192074417) (lf 136353804124246)) (node (node (lf 2617548835) (lf 990895283926171696) (lf 2617548835) (lf 2617548835)) (lf 8781587041621250719886) (lf 25502392428) (lf 1022399588717477908)) (node (lf 846773498580123812) (lf 23220273178) (lf 3473755) (lf 1022420481854636088))) (node (node (node (lf 13624270987) (lf 103363622961166) (lf 13624270987) (lf 13624270987)) (lf 9224227824150620029098) (lf 893003) (lf 131956697071716)) (node (node (lf 1253401) (lf 101165404979226) (lf 1253401) (lf 1253401)) (lf 14564270279) (lf 2023635) (lf 139654889193596)) (node (node (lf 127005338443943) (lf 990910677626060856) (lf 127005338443943) (lf 127005338443943)) (lf 132505178579145) (lf 1148555360443678910) (lf 1022431474689376278)) (node (lf 97318524477583) (lf 1843297) (lf 3285391) (lf 124809335308356))) (node (node (node (lf 113811198713999) (lf 87970862596116) (lf 113811198713999) (lf 113811198713999)) (lf 4228341807) (lf 2056363) (lf 112161863598126)) (node (node (lf 12416393365) (lf 7969822190140798730272) (lf 12416393365) (lf 12416393365)) (lf 44535388872717) (lf 8523800679) (lf 8486529217773582450784)) (node (node (lf 7046897705) (lf 1044956072983199812) (lf 7046897705) (lf 7046897705)) (lf 1540295949653041222) (lf 3244321) (lf 1022425977802244128)) (node (lf 62125695672361) (lf 1892579) (lf 3473789) (lf 15235481688))) (node (node (node (lf 5436219409) (lf 990876590483390486) (lf 5436219409) (lf 5436219409)) (lf 14161600707) (lf 7449731119) (lf 9150512904345811009594)) (node (node (lf 2214780943) (lf 96768029491236) (lf 2214780943) (lf 2214780943)) (lf 990906280989720716) (lf 1693419988264353848) (lf 1022431474018287628)) (node (lf 12550758539) (lf 66526963769431) (lf 3375437) (lf 1022413883576811558)) (node (lf 102266595197074) (lf 131407277777095) (lf 136351925076026) (lf 990895281510252556)))) (node (node (node (node (lf 109962438312080) (lf 7010483402019495477262) (lf 109962438312080) (lf 109962438312080)) (lf 1414164371881811994) (lf 136905372803301) (lf 123159127523406)) (node (node (lf 1220629) (lf 1044956069896192022) (lf 1220629) (lf 1220629)) (lf 1035945575865442498) (lf 132507124957360) (lf 138553498501216)) (node (node (lf 11476983971) (lf 990899681972748336) (lf 11476983971) (lf 11476983971)) (lf 62128917192783) (lf 139105000128732) (lf 1022418280415428628)) (node (lf 846773498580074636) (lf 16913268957) (lf 3375457) (lf 124809335210040))) (node (node (node (lf 1155085) (lf 990906276760911886) (lf 1155085) (lf 1155085)) (lf 9224227823600260169882) (lf 909355) (lf 131956831289446)) (node (node (lf 5972893719) (lf 107762474844186) (lf 5972893719) (lf 5972893719)) (lf 15638012101) (lf 1859795) (lf 8412724216084984234060)) (node (node (lf 126455515512999) (lf 127555697705016) (lf 126455515512999) (lf 126455515512999)) (lf 132506252353681) (lf 3178761) (lf 16845553686)) (node (lf 131403519221903) (lf 15101305049) (lf 3506547) (lf 1022435875957178438))) (node (node (node (lf 113261375783055) (lf 96766955749396) (lf 113261375783055) (lf 113261375783055)) (lf 1040447) (lf 8389501029) (lf 138550143057966)) (node (node (lf 14564139161) (lf 103364830920736) (lf 14564139161) (lf 14564139161)) (lf 114912724082829) (lf 974951) (lf 1022395190134030348)) (node (node (lf 15637749927) (lf 14765572166) (lf 15637749927) (lf 15637749927)) (lf 119311441748119) (lf 3244337) (lf 15235022880)) (node (lf 97318524526737) (lf 57731139018789) (lf 3408255) (lf 2056412))) (node (node (node (lf 14026940559) (lf 7674566193072293806102) (lf 14026940559) (lf 14026940559)) (lf 6778626117) (lf 16175194287) (lf 9298276008120105762874)) (node (node (lf 4228079639) (lf 1044956070835716132) (lf 4228079639) (lf 4228079639)) (lf 12322920480632667160590) (lf 136905641238713) (lf 15234859020)) (node (lf 33538393350157) (lf 136903762043081) (lf 3211601) (lf 1044959919260631078)) (node (lf 4093943829) (lf 9076870068535266394278) (lf 1753174) (lf 127552744914956))))))
set_option maxRecDepth 524288 in
private def p15800 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8f21f6c3d507d9149628885248a47144429145218a22148228fc5110a3d0886072856b044105fe0bf817b0fdd20a602c8035006e116a359c8af119a03cc414465f8d66197c0e9865284ef0a6c1ec827709890276262809d130126ce229817702ea13141a5c3490696003a4c4c8df12920ee44a6498188a6114401e89c08afb002c00182d284f309e41698003069914c623783f2822311cc17e8531022215f24bbc07f06061f42180c3010fb309d414c47d1806e016a3e3c4c9083e14123ddc4e708fa0f5c20b89e08db304bc0cc450f87a20f4c36c43e9899225dc1f4450d8a1a12a428747b58ba60f3a3d2c0dd0229174e1c185d28f070e041b747758a0a27d428347619156220c07e88228e5f11f419684a288af0f5c22b471589c612ca324c4e31399115e20b84e508ad17360c2845a8b5311f419884a28b4f105c23c849e8af716e42bd458d889e128a2a1c981094d05160a2877e897b282400840478022282402344b388f614da22bc47907fd112e273837d0a090da61ea84c9083e0fa2193c5b90b5109962898515037609a20f1c5c10a8600420dac1b5095612cc4fe89e5084e112c13284a313f216ec20b83dd091a1d84193850303c6007c06980d90e5e1e941b481fd0ee90da639f87a513660da21d7c5a70b9217521b4c2010f05078e03e81e30e2a144c28a80fb0b990c9e3e884ab096616ec3b0807509de14243ec82ad01920ee419385810b8216341bd8353075e0a6c005826f0f760d3c1b4872e875f0d4c289845508961f1c1aa873f01a2007c03e8317076906d625584b313fa2794213844b04ca128c2dd8417091a13bc17c87d10ec201d40da85090fb203241dc86490fa21f6415682f9097a12cc1a9837b0b1a17042c08329075e115c1b7807d0e03034400f43af85aa0a644da80070f760b5c4c48700836b06d41c0801f00fa0d8422b41b585f2144c14e845700fa007c1c283ae827706d409d45bb940216ec28446498a260ed22e9c385003d16ee06d89fe8abf174c2dd84a688af1f443e382fb0e2909964fc89e513fa27ec1324333848e09143244265896612ac19985090936105c21383dd091a1e543ec801f016e036c06887610e7e01cc13281a108ae04f44d9800d0eea0a140a687bb0556076600885430b82157c0ec42658a26145409f82650f06080c3da49fb867e0cec4fd4a098a9a1502503c55702110cce503833f0666144c1d94a07884e0f144fd832d0a26007c1c083ae940b034c0564a03867e007a2b1c5c90ac516f62e485bd094d172e2e0858c8aa3172c2a844578a26115c225851504ce07222e6c2650f6915fe2bf854d8b9a1532500c0dd13ff021c00f49e593fa12cc22584ab093e127428389ff13c927e64fe84b3089612ac4fc8603083e127c24e89e50a0d27f6259844b0956109424e82c10a0927e64fc851513fe1ec420f86a7083e27f24ffc4b30956141406f850693fb091433349fb87361f7a4fcc515049927de0b389f581be083a4f9c07f003d27c606f801e81d71454074c0eb000603a24f7c1e113db11fc0e649eb872210dc28b49cd8a2612244e6456d8ada15c42cd459f8a2613a424085368b23167c2c8420989c208222e8c5d10a6d16262e4858893d3168c2be49e781be27960b3808b003d278e2b8856c8b5f16e42d749e1852a0ff24efc01d03e1277603e805a841302ac10443f1851a0fc24edc42b02ce08622a2c5450021174625c82368b6b11ac29444478b6a111a29cc5390ba127660b9845a8a7b0e4c2c8853d0b9e145a4ebc5dd0b21275600b801b0219168626d852c8a7714ec2d049d3812602d21c5c46b13090e1e1b9835883db0e1c00d838a83d707b400a81ea87eb0f4c1fa49d187ae120c14a84ed0801273e16689a2939b098429b49cb87ae0f6c09d45998a7616624e4c5170b9e14f42c889788b27174c2c949c785a20b3c00749c58a520d0e1a185929387002c07349c187b20f6c00749bf89b214a22bcc5b90af126f61cc852293770f5426583ea8bb70f544d145b78b6e176a2bbc5770b2126e62ed85778bba15da4dbc5910b6f17742e7455d8b721572057c06100be000c00980ae8a8b16dc2a249b584de0a620dcc3f9037204ea4d9c159023204ba4d8c087022926be0ad81b5027126b60c9804a93570d741b184c487f70f5c1fd845a9353046409649a784ea0b3414b49a582b605640cb496d84ea0a5a187c30f12da0a7414d830504de0bba4b6c2b3056a0bba187c30f12d9268e28a817108b52686166845a933f06d413140a1812202824cec2630912099a1b4c0d701410d9e1b483670989266e06d810a93330ad41828344932f23cc24988ea932b064c0f8499387ae144c27484c49323065402545598b9a15624c6c1591319263e06d8112931b046409e498b836a056c09f456b8ad614ec2cc83929313020c02649878a22132c290498589b6097c29849838586007a4c0c5bd0b9215a24bfc08f014925f600983888acf17742b3459f8bba167a1a1c5390bbd0d061a08017068510d61e88463086925ee1ea83e892f30b2c1c84977857a14124bac0e5044925ce23382470a3110d609383e4842716442c9853d0a72173c2ef8517086a14a2108c213003208424b8c1f302790886072822092df17742ed41118a76178a087c10f002604424b6c275053d10ae009801903e110a6214801d0855) (q (ReplayFast.packedGroup 6 0x12fc1eb83d906de0c1414c47d78fc21f5c27887a296172c2c1ea83d70c7e101c31b4b0b87aa0f5c205840d0d412c261eb83db02792c1e3e583b90fa515a612485ef07ae181412080e509be15a42ca8223088a0e5a582c3d507b605940974b038f720d3c3eb4b0186162a2a57fc1e709452bf61ea83d905092bee1eb83d906c20a6a57cc7d70f9e0ee43af4af785ce0aec1414af5895a147a579c2010e6119161ea83d70c721914578c4050c812bbe06b80a695db07f43b74aeb85760214174834695d304f40e44aad810a2ab2573c163025d2b960f0849e95c70244570c02d13812b7e1ea83d7003600642164add8b36278c10f439585960e520fbc08b0689048609081f695b709bc1424ad982ba04f2066c08f019a02c256bc11902552b56041804a95a7100450883fc95a303640504ac98106022c1784a538932116a521c0870f49175e52185e08b23115c2d384d902b62b2229dc4c714a5136623c8417093911b626c821287e30ce424e43bd87a60fc21ddc59107750bf618f82cb08da117428b85d70b9e17642bd89d70a760bf41de8394959f002409c45c388da0f4c20585c2959b034405945738ae6173a503c1e3140d13ce20684f2959705840f4423782e209ac11b4ac9811607a2563c41308f21272562c3270b2d04c60b2813095870afc1444a0f81ba265204bc41d141e100204aca05012a025c27cc4fd09f21312560c097012a131255fc02b00f2012c0268a8b00b22af6166848b14992aee172845a957307cc0ba823c956f01d42c0832305f22a2a55ac9a105012ace22c82f29563125422d4aaf81160d1a556c2eb068d2aae0428344955303b41a34a598032296214ec2b905392a9e22682f2954b007400a83449547024c5024aa181021e9254fc2a703c52a760458345045f00740f740ed85be116a04cc099005a08bc0764a9b8132131254cc11d025d2a5e0ac8138952b0d4c1c44a9387ce0a12548c30506d60a5a547c02d0099105613785c1082a0a12546c02300a92a2e015807900b52a260b0812e8ca70f9c14442438ca6090c3364a87831a012a10cc0d704312a160e2826a95070ab43e64a81837609aa53fc7bf0efa0fbc3ea4a7d80fa06ec132882894f7151c2b08410842f006c00e821694ef005453b4a7981a2085a53bc013042d29d600d82168b830acc2e04a738b0a1782538c191025929be0dd807d03d114b626d852c94db03640534a3181ba28c41c44a6b896208f21adc2fb06b529a60fa823c94cf04f40e54a6581020142531c0cf0165298603d805e94bf00cc0734a5d80f2014240fc0fd103d296e1308173139a12e411f4239847208ec25c844f0a6d0f9623083e494b3004c0f74a5782e608fa16dc2c905b50d361a6800701cd16ce13085b294ab131c2824a538492148221ec43d072129461318536943b0dc450e425b8b3616644f185e304b50a5624184ed052a0ff2527c12707c510fe12f85a084b7096c297843f044929360b7845a9497039411143e584fe0f92524c2cb08ee0bfa2dbc22f098914b628b85b70a59291e2208390948b11cc4c2435981560dd41ac443b89b616542cc85bd0bc610ec4c244df87a6137c2de4a438b0a13da0d5c05308ee06aa520c4390a2d28fe00e8a3d80320e3a51dc45903350e1e05584e1070d28e6165805308ee0bf251bc0d3016528d616683b09467057409f45b3891205cc2d94a31802e044a517c013068d28b611580e893c3033c05649b793c226dc2dc4a2b8916116a514c22b04cd289e26782128a7314e428b4a2588be145a511c03500c12886017804a943f036c00f421393d6084c1c885df087a14a250ec4030a09286e08e812a943309bc14b4a1780a620ca50ac3990a3d284e07888989423057c09c4a0f824204e2506c4cb0a3d170e1f884f30ae6170a210c5390b0d0fa621083e89417096c295855f0bbd28262cc84a6940309fc4fa49ff806601624fec09313d3034405645b181be0e3a2d6c167041d162e16585ad0b62164c4f4858b072e0bfc07e835a86af0dd41c883570b1216524fdc9ef072927e6019806087c311841f049f586a216e24f7c9b70a3127ae2c9853913d517262738019070214342e4850893bb00cc4ee49e58066016a4f0c4650a2d26fe03f805e937b15ec2cb43bb86f20eea4cac08902190ef607983bc8f07209407c880e8bbb058409845d1898e141a2c1c16908590d461a885830b29152604980ac83b7151c2a481da8b93132421643e184fe0f822e3c07d00bd1706137829a8b7f0dd427945b985920e421f4c3d507d10fc626e83f08b67144c2e8453187a614c22d5c4e70f05168e068820e8b3b020c4ca43e187a20f821f9c3d307e515ce2ee85aa8ae317042b945558ae215522c5c5a30b15111e2dc84468b0b17242e345838b9216122b7c56f0b0515d62b785748ac316742d945498b3a1582253c5bf094d00462a480108a8f151c00845418a82004229fc53f0021049613f846105b600fc0ce812507c926b612d80e5043d0f8e1e883e287cb0f441f247158a261c52259c513096506d628881b4935305bc4f741b982b606e24c0c0831359233628889bc915f11cc4df47ef82b226a229bc5130a6d08fe28a823e82470f6c091427b87b209ea200c3d708010fae1ea83ea87ff0f5c1ff43fd87ae0ff211bc515046d08e628a82388477145411d423d8a2a) (ReplayFast.packedGroup 6 0xcb423e849c944b05cc51543e387c60ebc51249d987aa2f320f9c51513b105d60ba81f28a970a8c2a54a4f8a222eba231c463149d047608e8ae695cb13a45d843f186720bcc17b8aa7059e2d441f842258672128a10ec255044905b60b6821c8d7311fc572452b863e0c8435c448b8a22122a1a1c3430a55104e209898c97ab05bc23f81e1039114ae239852a97a7113424f41838306116a5e8c33909492f3e0b8819a840f08341034ba582e207a2245c48b175d104e23c841292eb12042748ba48523117428b427b852209ea16dc18105b5171625484b286af0b2c1ab45438a721712221c4d5088309540728443072e1114220854312e9110e12a80e50885164e26785b48a5314a42f085930bbd2f361eb84290fc10e462ca83908827104c24f4bcb8a6e121c1d84a4b889e066a36bc40d0dad0d5e14683568acf159c5254bc980f6016a5e3c94d12a213c44984bc58ae22e442514bc389d613124e2c9c50b71096e072825b07252f064358969069e2562523c081131d164e2de8593148d15fe196857f0ab50d0e1a1897893b311fc4ec4bbf929a250c1a78864977b008c0328044949b11fc5264bbb8a2612244ec422f802e08ba118c23108b5156e1968b9e8357156c0d54bb99072225c07b88e0976f0cb45dac2cd05e12ece15d8288972b03945ca43bb863e0eec4bc4ba996f60b145d44bb189020ff25d7c569149916c615e8288842f085c2d847f785ae1fda5d1c47f04d515fe56d831686b70bcc5d182f4820b02ac270835b02090b1e13f82c689a313941fe44698afe0c8a1f9c469081613441f94ba787a62e9a5d6c34f11d9128623c84a08b7f134c2df4bab80362ea600c8432974f13742de458b890213a41ff44438b2a166c2de89e3088608921dec28d0b160ef25d2c13307fd2e8e19a828497430cac5cfc2cd05e52e7626a85bc973729dc4cd4b998032004c0f4455b8b26156a5cbc16703d10b8e171845a94af098452b4b9585920e5a5c9c02f00992e460418050971f113417748dd89ca0ffa449c83511ba03dc44949c3800e270a5c6c0f111a12e2e00b801b021502c606980b09713021c08549379536039a49ac93710c20d3c49a41f383e62e1c11f43f588e20a342c583f4809f00b4027455d8aba15921f1c45f07c52ae65c38ab88573138c29b429785720a5a5c3c0050012039a5bfc2c913f5280e19e8a0289eb083426a84f495530214554445588aa2dfa04bc4b9012d170e26e85c286af134c1ab49b38a2a26ca1acc4e106b1172600d85c8970312045c04415857e10525c2c2470bcd2dd618589be967305945ba43f785720fda56bc3c515ad0ef623883bc951b01945464a7182c229c2298c4d70a6104ee0ad813a8b3b059c2ce4adb80562ce2159c2b315b5269603c89a497070af457e4a1985662862180c2b5060126d615989b4970313a45694b7f953600ec0774b7d883e0da423c828107f92dee162838e93e3059c4f84571810a0142094c01d002e07a423f81f0822f052c1ef811702510fae26483ea8a970bec035854f0a9615c42a8828f000201525bcc07f061627925bbc48b062d194e15f865296eb0f9c0974b738196078a2c7c0830b1d2dc62a68b5c96df02141758a8e96db070c22d498382d2260a01cc03b0072116a1fbc3f7060e0a6254bc119152d268623e89a096d713ac2594b6983660b6603e8828858f0b1c16c4b67898e28525b2c4af096e14225b1c2b505312d8606a810a8bcb17942974b5f80f627922c7c02d00950dd626e83750b8515162a2858f06f52a6e04d8a9a96bb008c032804296b7006400a810a96b303b40264b57856e007a548c2b515212d1e185807f00b512f60128071097a2d1a5aac30900b52d4e1e580dd071d2d4615f828492f725ec0974b4f85da01325a6c0df0a060b141c64b4b86a602ca5a4c08100950a0613782b305012d1e03882d700852d1601280429687037403d8112968305741074b3f883e127a59ec2b7052d2cee015807900992cc60098017071d09c61388282805f00bc018845a95af0b040698b3095270afc549415982b22b5a59cc07900950c0e040801e837f0c0c186845a836706cc0df845a821b0f0c0864b37801a04ba59ac3110fa125f600b897c965b0acc1898a189307022c4c14569895a15a4290419d88a60f541ed819d009a00540418b2c96670d5439e4b3186ca0e223cbc03313811d063a183b90e810676229819c8e430ee43ce471f8e421d9c3cb81ff0e3d1dc6033870c833b0674544819a8e331c64062875a8ec70f541eb86a50d461a8620586a08d8b101436241458ec605143b84727819203043934b2f80f200ac02c4b2d825e065a595c02500812a261ea83db15112ca606c838e964f0af41424b2187aa0f64590476981aa0452390c7690e4207e438d476983f607f43b4476382a2052c3b14b2587aa0f641434b2380da01d437b4b2185da0a1a58fc7cd07721f524d2c02b00b91e3e4d2813c8eef1ddc3c781470efd1dde0aa814b0eed2bee15b8afa963b1c9c1dc87248e471c8c1aa871696370f7c31a4b198c8a1f8258bc0cf02152c5606a80a696170244052464596161912589c5fb04fe180a588c2bb15f929d61ea83d702d629d42174b0f87aa0f6c5734a3d87ae0f541628a3d085d1d561ef87548f471e8c39681fd0ee5076e03981da8147000c0514b0d896a))) (q (ReplayFast.packedGroup 6 0x1eca278c7ab138207fc392440980ce2c043894407860a0dea184c30906f70f5c1ec8b6286470b0c611428380e61bb4383807516021e22084c0d3181d035e0dd805880031ee45c187b907aa0f645a88000808f0f541ed877714e20512010c07d182500060008047161e1c6c0a24001808e306c000802101ae02843a180f112fe1ce2010c00108121efc0108c1b0f720a0c57b87c900ea1f543938a9f021100863dc828315ee306c0838af880031ee41418af718360c8c60d837b0f720a0c57b8a83004203241ea83d90a8200442a68575050e1ee41418af70812306c1dc87bd076e032425a84bf05aa0bb437b840700862d74000870d0f2e0dcc1b78c1507610dee3dc828315ee306c19182830f722bdc5418c1b01920dea084c5570212306a191c0630ee22c8c0158b4e8043306c3dc828315ee1f3403a8b1f01922a0c1ea83d909e21bf42a080110a9a15bc57e8287002e0b540218b5d0646008438882f900b513c63dc8b210505011e3dc828309e2011c60d8c2f15ee2a0c1ea83d9050e0bb437c86f7077201d41bd44f188a60f541eb83db028613c40aa815702a2052c3c287670ef204b40c7878e89e3050c1eb83db0f42052409e877e86f7281c60d4047808e306c0368c2f0f720a0c57b8a83140d011e60d8c2f0f720a0c57b8a83163e0dec58e84f10f3a055c60d806d0f720f541ed83d915fa0a1c00e82d5008e05e4096878689e3306c3dc828315ee2c7c03684b5095a142c61784bf07ae0ee43cc84f102ae101c20487bd153e153c1b98c2515fa1c3400e879716120dbc5ff86d2881330043dc440798361ee41418af700da1d04613802507aa0f6454f854f0f8a010a1bdcc1b00da30bc3dc828315ee0f541ec8afd050e0acc00d82d501421d0401280430a9e0dec54f87bf07721ef21bdc37b02ae1c82141c7b916221ee41ea83d9050611445fa437b82ae05443cc8b0f0ed50a0e60d87b905060dec03a87ca86f730643ed83d50f7212fc61a82b318361c9c1418c1915062c1c25a87d30f820dec3a28ae106de3084203437b98361e2c2048b4b18361ee41418b0718322a0c61a8727164a0b543e585cb0fa6101c1bd83a715162ccc38745cb8b962adc079870e880f0f541eb862b080e18a2204c0f10e75101e20484070a8930d6053878b8f161ee2619c2a5140d1bb6039806d0dd930c606480bb0e7130be0648c2d818e1e72599c0f318351dc603a87708f871f5459987c2983330643dc4c2b88920f541eb84291606128a614c49d1631309e1ea82b30f7930961ea83d9050e1f2c16a82ed16ba1bda611c3d507ae308a5b9c2a516e5308e24d858298431f4c1aa873a96c302045b04c1f8102307a5fbc7e117ee1f3a60fc3c70f490a0e1ea83d905760a0a570c09315c130761e28a0e98371ee43af8afd002e006c08687dc98330f541ec8b50982f0b0459449c1811e2702051c0a300952c5e06a810c8ae30bac2b849cb81aa265214dc3d707b20a6a1bdc90b06f506de0ad81b7139502260448b16982b0be41474c13837627fa608c0db0b59303e1b280b2981b064c0f54c0b80562602602c1cf180e0732383c06700e61c1a381cc0501e203cc3814c09896a12b4283850901b215725f9c4b507aa0f5c2568bf30a0d301e1eb83db02b604f23a7c74f0ea5301639880fd0e09003e1ed83d90066024400743cb81ba0f2c4d84c038c8e2bce12285f88e9f2bcc3a74c0187aa0aca5ffcbff0f792b6656c875695072a0c15882af0f912a0e54187d495ef0f541ec8af697ff1f341f7877a95b31d3c1f7875c8f8b0b5414347818f021f823c5c01b15f91c6e1eb83db15b11bce3b6834f0e351b8637986f9069e1b823c0c78107de1f123b9c7e10f720f7c3b9471d8e3a1e2a5fec2f107452fae1628b0297c305ac5f54b0382d22f82576c44909451e9e37787a705ae1eaa3b2cb030e591d560a781530ec90a0e17482828e9b1d543a6479f89ba2b9a394c72915da1e7a5fdc14f140d1e1e0fe876c8e3b1c741a787868dff1dcc3c9817d0dfd2fe61ea83d7002e00542164bf789261e4a0c7c3d507b6063c0b0812c8f6f1dbc1ef87b697eb0bcc1434bf38a120b142c1479781261e5a5f8c2c5085923ee0fd81fd11f52fbe5988bed85820d125f5c2c317c129561be8a5497d3113c24f42cb85920b2c34049f3858227ca5f3c45d13912f9647889690772258a2aec425084e007a268c41709a106b6104855d03592f8e4a08863069e252a499c21112651496124817114d6149214dc2b505352f861eb83d5085d2f7e20083ff04ea0a5a5eec16502592f6e0178980911b225407b8836905f20bc07b888c94d302945858a6894e7103420386aa912320cc44880f711b519f6221867c922f11ec24e457b80a615ec4bc490b86f21802279c4cf0b2629cc2794835922e20d40d2890a97b327bc4bc444189c211021dec4dd0779279e4f385b89493117c4e441ab835625e22bdc5970af629222b9c4890a6d145e1b281ec87e711741f985730a2d2f5e18f897913cf26f451c43e9899211ec27183e887cb16e456283e4856f0adc14d43e9883e2cfc3e383e9093a279c28340ef806603ba2dfc52f13d6177a0d7c15b023e06bc09c454388ba150c2df42ff8af60bfa2c7c1930b1d2f3605980ad09ce2b025d8c4c70a3d2ebe494885f069e24820fac1f5047d2b9e50485b89457) (q (ReplayFast.packedGroup 6 0x102c36040bd8e1a02f218dc48d0c220c6c18f860e8313062422d43fb8a26162c572896d07f50236046801e8c9b19640e9864c8d4b25ec54c87248d431c4439140bd8e2e212405e88508aa3154435086a48e2301cc38847238e2201dc03787e88acb1c8c0a7815711fd0a0e2b282828e6b054c0a388ca8aa31034578452f80ea1542141c2830a5e2044081886e8e1b030438647338046078c234854f03a60102392c3db098915461548a0682f705ec328446988d21544546472391f2054449d4721905a22cc07e888a8e3b234c41680f711151b5e46980f11115015602a883b11c603dc44c469d8dae1a7238bc0c3018202e443d45658a5e159407d80f910091c4e4ce8b6d04c50abe1578965054e256a157c2af05462582388c71100da01d43f847118fce01c4467470f915a209407e88848e1b031c05d884a80f301e400f46d788161b5a383c48714a1015e02b808c8e0b230c47580f11139031606080c48dfb205c07b88748df7228c07b8846818b031405c88808df302ec064884c8def071454b46f5810a0d1a379c36b016912f615484bc8de3114417846ed8dda244c0a688f88ddb053c0a988f48dd724240a389148dd3031c5fd46e782b604e22b2c873114e03dc40a452f8a5e040407a80ff100d14be14180f301e2202a23bc0e50bdd119e0e18a22887b051c0a9888685af043c1e18bb08303258c3fe82d712b105fe0a7815311ed05f60c0817f02f906b609a828d03590f9e23389c885ff0aec1a3427184be27ac28d85df0b9e14bc4eb843c8413121452741ad80a611dc10481ad0aca111417f41b988a2112418b4183823206e415f83e70fde060c4e3827081bb03741c440a981521d8407880f7103114a626d85288c67057c00f461f92862ecc4a4431b86420c6c31146118c66184418e861e8dcb138457346e39166230c24988c68dc3007400c83888dbf070c4bb845a8da70c744f346d182a6281a107c013041d13de10684d509ed1af600d8a2e86d30da4354418b810a062c0178b588b4f0f5426484c487c30f8450e8a008b43178c2d0436789ca131c20b85a709b2174428282c101be10620f4c2490a2a11f4166832d14561cbc0b481e9002e01f456486bd062e2bf44d0822d06cd1b3e1d7839e85870b0c1a346bd859a2b2403e85c1062d18ae20f849c8c53139c1be87c68b97138c28445bd87ce23222c0c2450cc1154e3f9892505ae247a278c4b90a11044e150811282fb1fe40be88fc864b11ec5d1403b80760b4a09fc5131785019609f8a3302be143202ac783020603ec4424045804601942a785530b02011402a81d3064911862788a96858f1184163457f88fa15fa2c9c51514490436067810c88e311345ef43bd88e20ef21a4c07f16a909ee1a4827a8aff0b342bf457595fa2ad222ac45108a909ce1398b508aaf228442280f711e11536079880c8a7f03c4450450b81f6040c43f43e18b722b141f044f5957e0c5a278c98d082e1ae40ac44d1862a0c4422d44b781a202b4059836d15810cde1bd845707ae06d42d384d9066e06bc4d38a52806b25dc02f805b068a00d423f845a88d3019429f416b896e14145b2816b143d08162c2856309aa083427a8205080625d20d3c1a7034a243a0d1c82b104e068c41c445980d201bc3f1411b823604ba21ac01f13e205a428344198116260c4f88506881328e44de8394866f11e419b841909390f7e22c82f0879b0ddc49c418192321fd40c088f6875f131c290437b88f21342184c46513de16e215ac27f12e60ebc21a429f92de164a14dc3d10b790a3e2328b7e8507229c40f887c84db2b741c9421b91ca2eb442a420384fe10d20dbcb5d05f611a2089c26d002215d454a828e81af061c510406b843601ac1e4811280d7035c0db800104fa11441778b3b0f9601ac38741b784360f0c089c10f0435035e06b82030506044c037802b0ea2018c3b4806f000209f438e4113836e0a0c089829b040600ac031800104fa0f541eb8323053e301c4c787310eb61d7456c875706aa1b3c587874c853f06dc14182030056301c3a7829f1361044e25a84bf02260dba14fcc070646006c06a8b0d15120a6c14f87170e6607f439a429f895a12d4285829f00020f54379834f12161cac39183df0da10a7e3ce82010ef906de10180d700de0194038802b00c61d6439b870d0f1206dc3bd898f04021e62141c06304061e9410dc02b0ebd080e06b8203078a01c43e7420381ae01c425a84bf04060dbc1d3837b0f9d080e06b802b0406086c14f82b505060f2439842b587921d6a14fc00104fa114417a83cd0ebd0a0e0378065005600041ea83d707921c143a88757064606dc1aa8ad90d7a09fc367421b81ae01c4015875907861f2a101c0d700ca01c41eb83d905360a7c189870c82270ad458640d781ae00ac373820302260f0c37d4203800209f406e86e0822700ac37380630225035e01586e700c62c5c37d402b80da019c0158b230dbe035c3718b7901e21b9206bc06d0056019c36f8797005601b414180670dbe06dc3758b2306461bf418486f507de114c26083d70dca080c377823d0cd2086c06b4203805601b414180670dbe06dc3758b2306461bf418486f507de00041ea83d7031e2c6c37440d78de206ec5ba402b80ea10241ed828307aa29c43b58771036e1dec0158c0b00c613c439b820301ae) (ReplayFast.packedGroup 6 0x15942c5427b9762051c126825102e213241c08995091a09041af850b154a0664360852e828f139c1c0837f091a141c17a808515d61bd416f8aab0c6609ec17c87dd122224ac3ef8147157e1e741fb858a85eb2ec4246824106be0bd41a0435f875a182c138860c85eb139c1c0899505ea123428585b70a5e13d41af85568b6f03a4297458f87022f322c5c86b127a24ac422895f12b2030c034811285eb2e0c17a452f918a23c407988448a1701fc5f644f58a2a16da0d1c1a30bd90af650682bd031616c222ac06700e620aa096c1951322005409644058b1611520efca8b165e2cec56d82cd091507760ef81dd003d07e6431886103f22162199c4050ca1090e199824288ab1b14361439b800e0a121a6c6df105108ce0378071124d080605e8735087a22dc45f81530a5d0256246834106a1013e0278ad1012907be44688de833b1bec479404f809e03a404a40ef863603ba04dc88b01f22472027c09b0756013c04a8b8713862cf40ce826117020dc42e1419d813602545c383c707562a8c02a859f13ca27744fc8015091205cc57440ef92a6142c41f409b83da013e04a80e9012a07bc01680ef077e0f142718513013614040278717126d026e04a80ef078a0efc0f7804f005a138c38b8513013613f449b409b8c9203bc1d58095077e2a8c5c389c3167a2b940a0819c809f03bc0f783bf078a138c04a8513013608cc27e804e833b24f445082011221013e016804f01ce067454d4233812a03bc1e283bf03de2a3c041874c813700b4289858f0456026407382b90136112427c874c83df07bc28180ef077e0e141e285ad0e9907be04a8aa301de0f1c1d581ef091227e429a805483df03bc04a83bf078a0eac28982b903de12b426480e9138608d459382f70076116a0f7c2b909c60254289850703de03a41198b050e3d08ce54d823283df115415c40ef812a03bc32480e881df1234077897d17da121c370809503de03a4271853716f208ac1d7839f170e04e42f688451256069448840ef89c62f2c07784fd012a144c24682c507122b7c54d80e9046708cc1a684f8835b09740d640ef89c602540778bcb145a1b3a077c97d0dc20e6c51a870309c6025428983b11796121c07784c909e903be24384e30a26141c07780df0c922d5c59783168e07138c04a839b179628b41d7878e87371c0c4be86e1012a1c1c1d7839a8e0f12343a680e90c9207ba381c6fd08ab28b404a40ef8a0e115406f8b57062e00840778bf715351bf62718bca86a30c6c4b142cf83261c0a0c5c2f7141a0bcc1678284812b28dc04a40dd86a225e204ac095077e0f1c29f40958e7612344be809505822fb41c4848701be036406e82eb0a2612343ee8aa9144224f4435818b031a23ea08fc11f02711ace38788910d661d0410080f3101d037628981ed09c60254160838901b212344be8bed06162b5c3c3873b01ba1c1c37e8649157a092a383c3af073e06a237ec51303da138c160838901b21e1c246897d17da2f2c166848709c6144c22d82290e0d17462498846882b063422d409583da138c3cb84890a6e25f4370873b012a037c5ab84150f060ec42a6c2cd16ed105604a80df07120af439d8bb5076102560f68797091225f4370873b0a2612343cc86fd012a0ec40178abd00950256370848d0e7607b44be87970f321bf427184890a6e192404a85d1076215341668b77082a0bc23ccc51317e607c455e83b0812b07b4370897d0f4a0e7c04a479792fa1e94370848d03de1e5c5a68a370ee11e5e370848d12fa07bc37e81ed0e76144c3cb8799075e131c28f83b105ca121c3cec02f150e116a3ccc797165e12344be86e103de07b439d83b10f160e7c24382cd062e105417747978dc212344be81ef0dfa07b4271873b0a261e5c2e883b1090e0b3441482f1082a0c5a3cbc73b0f1f0ec41cf8b9e8f170e7c3a6473591ce1fb446988ad0e6a12f23c4c2f715660bcc0cc82cf15261d323c3c4ad098212fc04e47838a262afc59781bb0df91dfe451888b092622723bdc39b0e990256289874d0dfa025429f47798376171a3bbc08308691dc639b86e301e21c1435f849311451dae3b088ad110a03fc47147698fea1ffc24987fa8ec31d8445e80f910f11d8607a8a128243167c27489930802089c0e28acf02411d5e42f886d0926219a3a7c0f3107506260c48a1a8e9b258c495849312d51d260c98b908e8b1d0c387473b8e8a0efc1e3873a8e8b0e743a2454d8a2615320b7ca5d165e05bc268474594621cea1a3c2c1068d1cee51b853e887b03c421e87e5097a226a37ec48d07ae0f545f88bf68daf1b5c39d86fc8e871cec3a0c81b01ee21e239dc0f301e2203a39cc07d086914fe29f88f08e2722245c688b08e0707ac4e6824e8daf21fc41080fd11511afe36b88b28a7f14fc462454d86221c4a0d4c6bf015215343b041a78e061d220d1c1a7034606a448d4737932e234a2f4c8830206208a202c4050bd11c965c1845a8e2f2e0c38b472385a200f22e1c6090bfa17fc2e186048e2f114417742f588a20bd2388c601063e17f2386c45318091b2e2f381d30bd906a60d4890289eb0b341778b83056613d2360cb87025d005e00b801307191afe05488768cb3083430446119106238407f88aa834f069c0d141b995f606e2295c18708b50c7629586cb0a560c7435f458b881a)))) (q (q (ReplayFast.packedGroup 6 0x2ec404b411f81de025c288802d091a047c07580b9157a0e7208fc0970a3a00b452180ef009212341bf84e707021ce41b28361057a0e742a681eb049209a414140ef87660d9404b8511009200b42468a4301de047c59880eb01720614124848908b603a459a831b0dad047e04b811f176103be246802d012e0ecc08f8511009203bc5ed819c823f025c28883630a3a0ecc1ae8341005a0f2c1b2848d023e2cc407580b90912173459a8744823f1234016809706c60ecc28e835d06820f2c1b2837f0702047c124873903ba098c141411f83d6273412541158fa206ca05cca59045e0e3a04bc0b9005a045418a831104a20e7c04b4115822a00b4521836500a9045601680b9075a2a040168a4306ca28b43a241138d3a0c8420240ef8912303455340b9873e00b45218049091a0d941b183b3059e03bc29b8489154e171c05c40ef873e1de451681a881d710ac59889df071d02e61d280ee812b117429e4049891a00b416081f7155e0b3404a80b905820124054838e817b06c40de845a817310ac2458a58812b0d942468095141e0a5402a40a989ce0e040544095983a123401682c103ee02541cf8a2d0a5d025e3ef85cc812b06ec132830d05b10126263838e805b00b425a83d507ae0f6c2568095091a01245fb82c1155a02f42b487e10aa20ccc283812b0dfd02361ea83d7091a15444ec4049805a1124229848d15be2fe41628633017a15a402487a5049608ac0e48aa313fe0152024c095073a00b404a80bd06ca15a4536848d17f22b7c08a8b8300921bc403ccadb034d015e37f85e680930b1425a84bb155a0a543c3402d821e00b2022c045009203fc080880e8093206c0818878808b20ec44c80fd117900b60248095091a011401682c516f6006421884ed073e14741fb4049812a0e742468045005a0b145bd8019086202540248ba916620bb417280bd0a2214743ce83ed0906065409f4049808a02540168b7b01a6015c3a2839d091a0b145bd80190862034c06f8ba916622ca404b81d505e201243b04057805a12345f7809516620d1c173804517520b145bd80190862120c16684ed06ba0e7c288851d07da0624262404985c202e4024846700be071c392404993a201e4268402d805a0e7404a402d812a0af41b2802d00ae012203cc1c1023d015e04a82bd012a00b42468aa5008a057c00a84fd0a060e7c288858f036e1aca024c38113e61234119402d808a13f41c084e7058a00b404683650092011424682c5005a10b404a84fd07021d141ae836100f2007c1cf85111356015c1d98481024102f61cf8094805b0d94022809509ce13f405e802d02261d12016c02d01d5044e0ef839e817b025405e82bd0e8902f6273804509fa29b402481130d42059428183810e0a0d8405e885711b607f44644113806603aa04bc2cd0fa1015e2418057012d02f60af8143002a0b143b080bd16a2001c02c805b038602e426840bd8d7e02f421e8201118222fc18f8112811b03ac016808c83af0394136404986ca139c02284fd03ae108c1628381003e012407580790e8904fe1ae83b3143604fa0ebc365008a108c27e838109ce12340eb89f306ba0d04119c74306a1075e02282c503ae108c27e838109ce02343888704811b03ac019808c81d703ac49b41d7808a108c1c082c503ae01141d68503012a0af41cf851114da07543a2876109a208a413341d7865e007a0eac0bd11d6234c42b88db0fda22b40a984bd11ce07f42de40b98e9603c439f4045812a02e424682c1008a0e3c0698b53052a0754516805483ab123405c82c1012a2ab40228b5316522fbc1c780d3052a0eb41cf85110a3a0a0c1ae8363060e099a0dbc30d059a0e7c2888829157a164c12540b9812a0d8c1ae804516621e940db839f0a3a0d02022c2f7183a02541ce836505ee01145508768808b0bdc04a8b43008a0af4390404584660bdc1b082af14da1d5c3bf80b916860b541a9835f07ea25944b082fb008a078c0ea81d70a962ef21fac233012a29b43ab80b9092605544ad8a9f0a9e2d1415e86e286bf174442042f786ca0bdc15e809485ef123417b873706a30a5438742f7891a06dc17b80f101ee0a5440d42f7891a21e40798295101d0af6273835d073e131c1a042958616142a04ac3650129067615e82f6812b02540ce829504820d7c3888962852b12345068ba90e99067604a819d091a09041af8bee833b2834087848d17de2ea414a85510616067213dc9551142040c42241b786ca1dc204cc2a3013105be26e83f4828f1124386412d81821be2095c1630255030e2738a5481530b0420c409980e206da04ac0950a061d343ee848d01320eb455280950a02140c273877481331f7c04a8381132a0ecc28084b70616155a04aca6d06ba02540a384e7015200b404c8b8701d62ec42d3812d0f161ca427c40a986ca02540a380c301520eb41a840a9983e1f7c1d988a10fba05bc05440c3828e02541b28717183e1f7c4508abf0151025613d814709ce2ec43bd84fd012a030c3ee83f786ba0d0627a80e8818724ac49e815310d6030c3fe82f9118a24ac037896306c20d944af88a105461ccc0788845168623c204ac27b01290c1e04e822705050bd626b89c484f72ec40a3878904a1051e5d8838106fe12340a384ab095a13f4128827b15d61bd416f8aab157e065420a82f9060e) (q (ReplayFast.packedGroup 6 0x128c21486450faa0d3c39540a3813230ac00d816901320852008c0110639011e0b38218802302640088aef0056064c04180a3003600640b281f08057026422483d507ae128c2148bf70fae1ac2008c3a305ee0b541888317076e026422483d507ae128c2148bf70d621f5c38d804701320f5c1ea8449094610a45fb802b002215bc19487ce81331f740a2817b17e60364000827d08a22a2404c8ac918121c7a04cc333028a12d4256817b0a0e05a4191831b058a2fcc06c852108920f5c1ec83b706fa0e1415b811f01ba1ddc0db809882f705144fb831a828b03640a2831b096a12b42838b0514da1c7a0a2c0d90636140c0a28b0f02f5051606c833b08a605140fb82eb03360c6c25a84c107aa0f6c25685210a0e2f7438f8ad106810cee06c8453028a07dc175819b0636140c03b41f781b20cec0a281f7096a114c2568507160a065c134871e86772c3c18d850317ee2bb419d4341847a090c3d7433b800209f41ea87730c6d05ee2298197000209f41ea87ad0f1a1f6c3b787b702f501de03b82f2866712b406c85210749036606c87dc82c718dc13f861481b30c6c06c802d86fa00b206cc16306362bbc06c84b5095a0efc1c482c50a0d058e25a84ad02c6141c58281630f450cbe027860685e7114c0cc800104fa0f541794163865e0f5c1ec831b005a0adc2818163000209f41ea871b0f021dcc31a432f877e0c6a0b1c00104fa12d425f84bb07aa12b40b186a4828b00041ea8b1282570dac059407787b604aa015c02b0eb201dc3a84117800205142a085450ab21db43be81170fa90cb60db8be285430a84000431b896a12b418d85088133000413e87a70f561bbc38580990f510c76000827d08a22ff218dcaef06190bee30285ff077a17f20a6c2fb0eaa05343b340bf986202fa183c307185a1d6a18bc00105520aac3e443118e4e1c62186c00104fa1d92183c0cb01921d4a17dc7550f0902fe3ad80bf0e610bde0c982508323064456542f5865a0e72179c7730dfe1942178c1930ae10bb6224849f17c2128a172c31108fa0c2c5b484a285c3125c22d40eb8a2611ec075845a840308043754101820203ec07a881a85bb213c07b8802827f292c0cf8a3b0bb604ba07ec13f05ba207407e887a85bb03cc078880885b3171428f42cf88f62e4c0428afe858720bc46a42a185420aac3df42c1928e0ab44a542bd8946129423c842e856b0ec45b583b2855f2edc16685c1022505b61e8816c854f0e645d0429b927e21b40fe8900841b083435a429589ce2d941b742318fb20dba0a0ca1109420502096c5150461031609680c4845b21a44b3834f12ad0316062822d017e212206bc08301ae2aea06ac9cb01aa26c4251420f802a083a13ac37709ed05b6504897881df0964077816c840b081434a427188fa0b3428883af0ad21734397426d89c20a6c1c8426984d2012c00980a684d3000c052426786720bca0e9c1d30cb5099633e86d4826f04dc20e88dc84c709d401d41e9898e0ebc2c881e884af1034231403180620bba119c1731749078623f81e1094508be226849c845b04b40628852840305240a9890483ef000413e86f083cf15443518a730d61040e00d8013068903fe07f8839112e03f445d40ff8206206407f880c83bf25dc24c8b68817b02f413441dd8116126c16141d789fe13ec2624101915a209408088e281f303e42f48bb883ab143428484c9158500761448287003a2cda0e0c3730c5d06f615882a712b901260248646805309742f640278052009c22341bb910623a41aa88ec83730dcc1bc8696836f2e1430541b1865a26842ad844f030e128a0c4ca590b59061622684a2822711f419681130e5d05962248c2b093900d603f803482bf11ec25141038202040c43b413f90e2204c07b88a4824311e420d83fc815302a430840f9824203e407b88388243225c07d880c815302a407c80f1117502a643b80f5112d01be05488d100de1faa054c07300da1fca046c4cf087e08342eb402d824200b457a837f005a2bf42248451095a0e04273839d01520234564843482430e7c3ee802c823f1ce44f984a282272da418b40ef93c61792016c4e7015200b426380ef176214541ce81131356089c25983b2805b02a4016838106fe037412841138a2a268411689b281df00b41c0837f0152092c06ec1e503ce007a016c02d01ba144c27380a908f612cc113835d09f2127a016c0dd0702139c01680ef0966094c12081d681df11ec59f8371011a0482016c0dd09ce00b4335824103ae094c12b85370912197206ec0a9027e02a406e824104e2044c08f87bb0e5e1ab40778688822725e42cc85e314890376120813f06e21adc0898bd901ba117c13e8368827f2ec41ce872f076504863308a010ccd047e138868e82271adc34883090e5e1a2a077c46f05e903ae16e84a2815300b4303409788be2f62046c49f09460cec2ae40498bd6186c15a863c805b012404680970092000413e802d031e12340548bf30b3a1bc205cc75d0e8e03c439e40a987aa0f5c24687cf0152044c4ec40a98f9e000413e84b507aa0f5c256848d06fe0e0439c858303721dcc18e4097805a01240c78323000209f424687e10ee61d8c25680a8809303bc1d680ef012e1444024802d091a0dc408f812101d602e45068193157a16c40c0861b0c2613cc30b4121823e) (ReplayFast.packedGroup 6 0x5841da418780ee0374212838509fa0df40b087770e5e0ed20b0c33901ba109c03b847b044a020c0b0847b044a01dc04181b5005e0f0c1e38b610096061c0c78bc080ef074c06e841f07e20ce45b3807683a7037420f83bf07e1064603b83ce82c32d9c3da85d300ed037606e8bd1067208bc12e826701060bbc24e847f02c20fac0c881e50ba63044286419182520a140038b4882c3020c0c840dd97a20ce412e83cf070a0e0c06e822f04ce0bbc04185d302c20fac142800715a902ae05581d2856702ac40742af86fa013a150c30516c50a3e4bc8577058d018605f83ce806f288c01b806084fb28541cc8339044a132c1f88b8f094a11e45a882bf000e10bc00a804a82d7144450a88cd07320894265816b07e109de2c681ca84d3158c0e9425d877e02fa110c30904ba10e422f82210cdd09761848519040f081c2e7414583c205144bb89a884b70c2423285b90b2e15e432a86a904fe0b6c1f2420793ae25e434041df8d061a0432b81ad0d0d074e26a8206829b0394122851913f6173c2228566806f00dc08240bf83be096c0a680be832f11ec0e98bc4817f0e642fd85ef172a16542cd85550b12039405f84430c1102fe0748511098e0eac2e585fd0752065c2ff8255078202fa0a6c1df04b605342f6826907520e642fd85ff04ba02ac27085b90b2a158c26f82070c0a0d9c3044269873209a20a6c39914b6270c1d5803b029909a630385fb04d217b40508649075213a430483ab0c0a102c17d426987561b4c2fe425b83be0e6430685fb04b310ec2dc42038bce080c301421984820eba10ac9c3007507de2fd85fd0c0629144dc82c6838f08cc09b41a7937e071c0d341f3812615244f485c883e301fc4f241df878201da000c00105c9076e0008ab083af000417040eb800203aa0e9c001059d04b6000812c83a300040eb40bd800202f20dfc00103bd06c600081b08367000429541ab80020d320d3c0010dbd060e0008182832f000425b418f80020b8a01ac001006905ee0008b9282d700045ed41698002273a0b2c00103e500e60008038829b00045dd414780022af20a2c001149900be000802e828300040df413b800206ca09bc00114a5049e0008abe823f000455d4117800229f2076c00101d9044e00089a2820b000422d41018002131203bc60b00ee044c1d583a902022724524845d0c0601e41f48104822701dc1d183ab075227ac2c38117022625e44e48599087211742ec86070a3611ec112824103a216cc2f6825d0355045e27180a10bfa272421c845d0c0e11ec38a822504a607440d541138c3a0d6431241058c5a11042fa41018be2110430e40778c16183408981050426135c03b84d90c0901de080807704be16fa080c3a70201044e1d181130c1904563038be70bf9044e51386090a2a044c26c81150426133426b87c70c42292431a4115874e035a089c46d13d6177c08980771309044e1d385fe820b096c51385f6820311b412d85f281af00041da8101059a268423e872f02262b1c06b82b307bd040600083b5055e11f406b872e81df024c1b740d980d608fa023c001134611c402380d5801a001416940bf8156041443a40918122297a05cc5b90d15028e323861b0bf2300c072828e814327342f6409d8b8e01f6000807d022902660e9864e80f3182422185ee80ef11ac239862280d712c427840578bda09642f7405184a60402023c6e7028100ae23a80ee8023121409b400f895e05aa000c7dd000212b403b400180a2003c04c80570022011c03c8c17031e0264000827d07aa1f5c3b986388023003c02b8079002228b401584b5089214dc17a83b2802301ac2b4805100f20bc4203800f00ae114c26083d707b60044125823f0276027404c84b50976145c51f8a6f0f0d027604c800107ae1f5c320872d069e29fa008c00f00a2015c03c82f100d600ac2b4808b096a112422980110e362e5c25981cf06160eca03cc09900ae047a03bc52100d7003c1cf405780a20264581801b06462fac00789b115f21802028c06b00a215a41ea809907ae10a422484a30ae20f542b483db17ba015a028c05100ee003c4e5807900a201dc0078099013a2754594409d8892127c04c8bf70d621f5c5878a4705e501e60288077001e026422483d507ae03542144077801e014403b848d0132112403584a305da2c1460b8407029a0a84183806b08060f54305860307c61e4c3af812703b501de04c83d507ae10a4035405180a201ae04c8449093e2c62028c00f013228f4186400f8782003a015c0991631003e1df800e8023059c04c84b5097e130425d84ad14f229bc04e400f878600442b484ad0a420144577802b00d6003c0508a2d028e2e62035c97f005615a40358169034e29bc3b54051802212b4290805100ee063c2b487a301321124051849d13b501de2b4809908920f5403b4051873215a45c8802b0ad2014404c8a7680ef0f5c251802b085201da008c3c3002101ae04c8449093a191405c4011863a03644bf80d915c6004418b83b7013212d422484c109760f541eb83db095a01ac05f807914e205146038165093a1f5c0538269003605e408b835304ee19143e14165813230ac00d80a6828b2bbc06c407988a600ac587819700f103661ea83db01b229c40a287a3013229d20a2c099023f112461440d98132000422483d507ae))) (q (q (ReplayFast.packedGroup 6 0x1c8c08083b113161774091834a813f2e645c4409b94da02fa03fc11700fe128a04bc18d156502460c680ec80c7018c300407f80fe06aa047c47b0225021e08a860a80f7280c251407785f20d12031c90b0381009e013860a80b7031c03986d0808f238c3a788bc807b07ac006403387660b340b281e8801b00344698033021d00e604989e0806700cc00688d280670f0c4954027848a17ba006c92b020e00e438e879500f600e444581070d7e1c7404d8b79124e016c019804701e200f43c8800d125a129403b8a0703c6153c3038321091e124402180270b2e0e4a006c039020e1afc38e809110be026c516891900c6021c5d781ff11ee2a4c0068b38810f037c1df850316f501de0a8814b11ee1bdc482406380c6245408380390d7e1c745bc892701360ee44948ad1145a01dc42f407b824e1fd2031c039020e1c7435f8033008e00f448a8b79124e016c37488f70136281c37b820080b70ab415182a91252248c490831306c2286201cc1091252016c01c88b312fe217c03183b9124e2de441680fb123a27a4516891500ef07ec48c40638212018a01cc10900ee0dac491836d00b603cc07a882d123a27a4043803901e620b44948795013e24ac03d83b9011d01ee494892b013e00f43ca807b011f2ebc01a8926810f24540a1820102ae05fc08c813d038a24b41fc8ad280f701d4619403586160f0415d803480ef02d402dc1091252002c001808f012622cc07980f5105a247402d83150616249c1dc807701661e5400d801300b2070c2ba8bae80ef0e9c300405b812622cc079882d00060424494805b00fe249c1dc80639256012605f8600808f018c03a805b0616249a01ec0bb0182222c01cc97f10bd00461e886e4801f003c4db801109c612cc1d58005005e00e401e8681012e1a1201ec47b09c6160412382610c96011c0ef4039805e0eac00884e30966001419e83c907820f1401c8581048e098432581df02e2105c1fd40399766094c0da822104c22dd400f8acd019a02d42868be30afa08a40ed401f835208ac449401188f6138c3e383c50c55003e017868b05920014017830904822bcc123869b017219542cb859502e20c9c2bc8ba7024a1abc35484e516f900161be800f0a1a00141e480db17121292002c01104b20012008c3a7000a0df4007844b0962030c31483a9017e0f3c18c80110db60a3c366401184b60c2435c8241046e2bca002c3a9005e1a2c1be84e7001e112c25784b10a1a030c31483a9005e007c1d38005094a2fa419f80bf00720dbc008826b00be0152008cbe9094a11fc35c8011007a115c02481f1150a02a2024c9ed0e8a28a40db8892807b0a84003800d00b6299a008c15d0022072c1508007069100e606885a3025602b44fe8b410242000c01c805b047e09ac19281ca800b007c1be800f0a1a030c0178167000a03445018048800b003c22584af06fa139c1b7801f074e00bc0da807b08ae0a4c002899f00ee06fc0d7813704c60a0a002c00f089612bc273837d06de0e9c258850d018600bc0da804902ce0cfc01e823304c60b4c11f8005135d01ee007844b095e0df4273836f0a1a059c00f83a7018618a401781b5007201dc180803c80ef003c1be80c3005e01261d183ce807b0cfc0e3401f86fa003c2868c11003d00e601c850f0d8e19c426b846f141500e62c082070a35007e00783c90949003e1be801f0072003c20b802f074e00f436386bb09ae097c1a1403d805e0e9c00786290c2629243074039805e0ea4345800f86fa003c00fc0bf1761003e20b8425084e18a4273837d005e06d41d183a70072093401e83cf003e125c04382331712041400780cf0461007e1d184250512109c20b858d003e02040c0401f803e266c0678251052a0a64003800d009a1b6201ec02f049a0e9c2138629036a0cfc24d849502f609440b88113033203540974039805e0e8c1be83a70c52109414484170752139c1a981b5076e00e4074803d00920f3c5e48077010e2e2400780cf06de1f6405e80fe80ef163403b80810336090c4a087f7128d01de2c68425084e13bc00f899b009a02dc2a9819b08b204c412186ed12960b042a24049807200bc1d3862907520c640fb80a2807b000c00280e9005e0e8c31484250512109c1be81b5007a0cfc24d849502f604bc052819f04862f8a01ec37d074e105c212800705320f3c01e80db036100f621284270aba0c0c5c4807b030a163401e4039805e0e8c31484250512109c1be8039079e01dc02480cf0606060203bc37d15720e9c212841709ce0d2c06e80d6809300bc1d1837d00720f3c1d38425082e139c003829906de0a54107800e80732ae4017837d074e1094213841709ce06d419f849b092a05ec09f8049000e000c0bb8039053208f4261806b13d20dba024c37d005e0e8c1d38425082e139c1a580dd01ae00bc31483a900ee012206bc37d074e109421384170752139c1e78bc901ae021c2dd823314d503764e180e7053203ba06bc58d047a08ec4b8826b064a09da03bc3a70c5200bc18c81f6805f06d403b816101ae139c1da82cd08fa1cbc01781b315a9035e0c3833916ce064406b818700ee0374212833909b202041e183a7031e0bbc3ec810b133606c60678b650b55063e20f89b50aba09cc06785aa81af058419c81b501ae0ce426c830f036a063c0d8857e831f) (ReplayFast.packedGroup 6 0x13ac00c402589de084432c879b17390066003810f042e07b428b83ad0bfa014c05080e900b9005e003810f01c603cc108865911ae042407e400b8c1a001c485808c800f097401f8a0d000e0b5c00588cd162a0eac1d483c917362e2c5ad818b0032025c0c98195057a10cc1fd80308017001c1e3800717162c5450682891781001e015803f001600941d4803b00722cec50685111762005c0bd804d0a6a12040038003050610a40f38287016208b200bc085002e0f3a012c025007d00ae005803f005601b41d48043065e0f3a021c3c505d22f02005ca0d007e002c01d8a15119a12a44e18a2d06b6113429b403b941a00fc037837107520eac07489c3009e00ec034804280df2c2c506806117662f02034c47b025a148a005c00b007228340348bb3078a2f02034c00b141a00fc28883cf06e20ea4027804308f62ec416c806900fe034c0d44069807e013c1b88a0d071a0b1448b80438c2a058c4fa400b801606741e7400b854e28345b38039007e002c02183a90165010e3a28a15095200fc2888b75034e15ca005c211078a0ea407080b5078a0cd400582850085017632c80fc807300e44bf80a500062d1c3a240518d92110c339403f80a22334306805d00d201c430180790492179c01f806f0c0d0146028825d0a4501460348051049217ec2dc8597064e080a028c2410bde183423b805080e3182402ecb670bf601a430184c707a216e41f08599099a129a028c56b135900fe28888cd073209f401f83f08087196449a403183ce0a6a00ccb49073600c2004c0b3016a006400580090272010a025c24300a100ae0538013014a000c0268b671616026c025852514da14444bf83cf119a0b7c19c832b0bde0904048807100ba17b40158535050500ae015860c80e328340538bab0412079c4b5406f84ae0a7c2d24051849e006a023c051008d01b623d816a80d30974506406784ba24f202dc8fb11f207fc497404190ba216c0d28800806b014c2fe403194ca00c45a440058786007401a850d000a0ed42938bb1015200bc0ea8417053a107c0da806703c2010404e800f00b618c201ac00509c60ed200ec20f1336018419f801d092a00bc0da817b017e2bbc20f8bb30662001424d8bb1006a019e128832c806b107c2138035049a067c08d819a806b107c0b88113033209e408e81d0803b00740b3803500c20cfc01781b5066203a410a81c6806b018419f833d017e00740b387010352018419881b50139007603080bf15de00140338b79159a2fa45e98061036a00bc27780c510d601a447688d111de05541a788e5006a01bc060801c80d325a401784ef118a0d3c03480f1113d01a6389815500e600d44ac406795de019c0028acc80cf02fc4b580bf00ce05540a8814b11ea11844814067817e031401784ef076e019c22a8035017e2f0201ac48d050200d41ee81bd14f5019e06288ed11a2208c15880690a8a06ec140821a80b717b431386430c3218ec029828d04fe20f2024c5d50b0a09d2019c3af17620e7413880330495010e200829707fd01062d4815f076900fe0b585dd0252020a01cca6d079d00d65618bb3094900962898196804709741cf401d8282269200dc01b003a0edc012801d076e0c6400d894d004621945df834f129e0b9c067861e804b043c4c4401d8082006e00e801b112a043c46f80f1117207bc01287b1024e253c1cf8987073a0ebc4e18b31164e2ed44f24025804a22e400d8895183a030a012cc1d16f2006c0f74023962a2c2c45c88df003603c444a401d877e253a00dc1090036007401187f900e202244a4401d803a1fe4011c01b0092253a00ec035129a00744a2836b00460334498894d01962efc596803f050220dc2a082d516e1007601c88b9004a00d4498894d0196006c152805b16e6151c2a785611656010c0bc82d512fe21945df81fd129e23f41e18653003a0564485895107ba24341f7840e80b700d44bf803f177d00e601c801a8093020408640358036168c00a899a803700d4566803513a600d406688df009204244c487b1117203cc41b8b0100fa006c3fc40498212010201fc931029e019a01ac8df007e0d941b5894512fe012402d87f9006a0102033c0bb11f900d64a682a511be03241db8989129e006c03382e7177d006e4a789890f62006c01a8bbe80cf24c40ee808b12a22f1c0ab85470ac22efc5d982ff07ba1234208405b86ca237c02089891602253c41b8b6f01e622e2024c36511be01244c489fd117203cc4f4883700062d1a024c365008301244a7403f80ea01b403389490ff22c0441b4023855a02f45488948803720dc46f8931001a03cc0f788b9004624340d28093140a253441b815311be031c03985490de6006c0098945054a016c0ec8469076e262424680768047024c502894d11be0034011803f02a601cc2a486f3128a2dcc02d854f076e26245ae804105aa05e40be86bd08261fba067c987074902ee49887b10292054c0ab890d123202ec4a840c381e2237a060c47f0276127a05ec2a505562514137894280b70a9402d40bb9526002c0c1407d96ea0c2c03e40b98d96181a05bc0b30e89020e3a4898105a2001c0418193144204dc0eb82ef13760a12056c48702d102a65368b150321028e1d7853b0c92138c263851108f60d9c5d883e90e2a0e745168229044e01fc0f480eb023e)) (q (ReplayFast.packedGroup 6 0x34005800f00262e6405b4013800a0974001800d004a00641d4801312fe2b3401980268027003c0058005001a1d12007c00b0006001400680250752005c51689d300e600b2005c003000a009400c83c9013e00ea002c3a9008d000e0028003003500161e383c90009000e00c825d07560ea4005800f0005002e00e850301be0f142d6800a801b0eac00c800d00be171c00a80130079000e46c8037106227e400188b501e2223a01bc0f301ee22d44e9888e805b003c10882c28053006c0128070804f009c54b8038804b0094108865900cd00960128029015a00b2014c515004a00a42f68147005b1964108804b127900a60d08659005209ac4994025842219643008515021e236c02e85fd0c1200943068009001a00b40158037142d0096046825f077214b421b8024805f017430485ff0092146a013c0410bd9006e02180270035003e1d483ab001e0024017804d0882015a017c6590012082c02785cb0992011433286670cc613840b6400f8cb2149c0078659004600bc1d582cb00de09b40264009891a0022002c0050c0d00fe0478606803b0074303403d80f6181a000c48d000100be0178606801f003c303403b82be181a01ac3370c0d00c61bd860680470fa430340218afe181a00fc7bb0c0d003623d8606801712943034009805a00242f64003816602d400980028013003400483ab0bf9002601a800b001a0eac0d08607055e00c41d4807900a6097429a801f00120acc2ff401f80a6181c15783a90342019400f8695026a209a00fc1ad0c09003630081a10c0e007c0f58021007a003401d809880430eb40d081eb0c0e00345eb864c803f1804303801f075a01845eb8054803f00d40058535076205a4303804f0c02007c010806b0096043c028852e8043083c566898f009614fa00fc03503420084005822b003601cc00f8b2f179d007e087801f13fa008c2ab401f8016043c115823514d2007c4e983650a920eb4300810300c5007e005810f0456006c00f88908043002c115801b14b226c40c480210a922244053801f83f6007a01ac03f006a01a41d8403f806a181c034807900b2094c108804f0c1201b401f8077079a0132036c29100da17543498563015501b614885d50b0a01f413a8204806b08441d5860700d2013c0d080310cb200d44194069875218041d6860700ba018617e85fc80b30eac5e54005800a0182022c0e5029a091421c8437044615b41cb402d80f2273200fc2dd10ad002e00584e3002e2f2a005c01f005a138c2b98537090e002c53080e9008900b61b284e30ae6167c032801700b6180429b84870e2a043c5f28a9d137e068a00fc01f06ca138c29b844f0e2a167c0f9807f01b1007e2718537090e15cc00b8059021e007c00b871500b2043c016860109c614dc227823f098601ac1b7820f1332018e02d8be4803f090400b89f900b6007a02cc4e30a6e121c2b98017047227e402d810f01f1000e0018058808320d402081fb1062241c0d28912800b0eac0024047808e17fa028ca5716ea2f92023c4410bdd00ae03c80a08033098400bc0470a2600640a2857300c6005a00cc0470ae6018c12e84890572167c1d483ab0102020c027802b00a201d400c808500d20dd4036408581ca095445e405188ba021402889c90ced0146334845d0816150c4e48050810b039446240838d62110c334867506ae19ea023c3a90756011c2598081015e27e4530876a808f011c2cf83a9075617b4311863f035a18b2023c3a9009e09741d58031008e274c13d40818752011c03180e8806302fc018407f93fa07d44f440798a66018e03c8063075601fc27484eb010612240b9825d010207240e6813316f200ac027815f0d5605bc346408380f2018c1d584eb13a627e412e827a8103018c0b98489075613a44ee81cf02b605d409e407980c60eac27584b914ae01e4023c04714c60112031c05b09c613ac0f6806312d101e603c89f9047d01fe27585fe80fb04d41f94071806601cc00d403d80e200f203cc173144500060008086804f000401340778002083203ac00104c901ce00081b680e3000432f406f80021a9a036c0010cf101a6000867e80bb0004305405b80020e7a02bc0010cd90156000868e809b000434c404b80020e82021c0010499008e0008022807f000434f403b852210841c3403980b607e2019c00104a1007e00f80f8806326fc53083ce80572de45af83ce804b133c12f8a450222178407b82688033000436e84430cd1005e000804a801701544fc876a800f0f4c3cf40018002182400380170bfa002c019800b0c1a181c2358528802f25e4005860d0b2e166419385af0bc6168445785ff002e18141b3838b0c0d005e27382530016183426384d70b6a181c1d7802d0a0a1f1c20186030a62118c09985e717aa14ec02b400b801611dc2b58017001611dc00c82530bde086410f4019800e180427186fd0ae61c541d685ed0c0e17f418f8408802f0004304400b8002002c30480070145002e00086090c9214ec05c853b0c9200f2000c0070c02002c0008017075a0eec2fe40178bfe13bc005800109a606e402782110cb21e6c2af8587070d0006003890b0c0e002c23d80070a22005c03f80010569005e00580171086001c277821703da0eb42fe89790b2a19643848b9c802f001c00584ef002e0e4c2ca802503da) (ReplayFast.packedGroup 3 0x5d0002084c26d80018c1a000402385ef08ee0eb42fe83950b3616644f185d914820872000c0290c1a00040018023075a180c52485fc80070014000860d000617fc00385fb0012179c02d830f00420f9c2fe4009800628d401f4007800a001c30240058c1a00040018601000a00240128073005d00262ff8001004600d430180110bf50016000860d005200c400f802b051615ec2fe400180ba00040238009000900060008477012a0172000c00b074e0002005c05d0012043c02d88f10c1a11ac04a80f50b7d0016306845d071614e42ef40038752000c0028019004a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15800 : (runProg 6 (evenMask 217) (s15800,get4 s15800 0) p15800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h90 h91 h96 h106 h109 h111 h118 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u15 := (R (R (R (R (R Z4738 u14 14) u32 32) u78 78) u79 79) u96 96)
  have u26 := (R (R (R (R (R Z4786 u14 14) u32 32) u78 78) u90 90) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have u45 := (R (R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96) u109 109)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s15800 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6897 u46 46),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u27 Z1349 27),Z2665,(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z371 68),Z7197,(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2843 117),(R (R Z5587 u32 32) u96 96)⟩,⟨⟨(R u15 Z719 15),(R (R Z7566 u64 64) u128 128),(R u15 Z719 15),(R u15 Z719 15)⟩,Z2004,Z3094,(R (R Z6028 u64 64) u128 128)⟩,⟨Z1093,Z2278,Z3691,(R (R Z6446 u64 64) u128 128)⟩⟩,⟨⟨⟨Z175,Z6940,Z175,Z175⟩,(R Z1471 u61 61),Z2706,(R (R Z4854 u14 14) u78 78)⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z487 u66 66) u78 78) u90 90)⟩,(R u4 Z1822 4),(R Z2908 u118 118),(R (R Z5638 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z7666 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2044,(R (R Z3206 u118 118) u128 128),Z6130⟩,⟨Z1129,(R (R Z2398 u78 78) u109 109),Z3762,Z6526⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z7026 u64 64) u128 128),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,Z1500,(R u53 Z2731 53),(R (R Z4895 u14 14) u78 78)⟩,⟨⟨(R u4 Z557 4),(R (R Z7382 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1862 68),(R u121 Z2943 121),Z5693⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7744 u46 46),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2077,Z3352,Z6270⟩,⟨Z1166,(R u111 Z2482 111),Z3854,(R Z6638 u46 46)⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),(R Z7124 u46 46),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,Z1594,(R u53 Z2759 53),(R (R Z5509 u32 32) u96 96)⟩,⟨⟨Z595,(R Z7457 u46 46),Z595,Z595⟩,Z1955,(R u57 (R u27 Z3015 27) 57),Z5958⟩,⟨⟨(R u68 Z1008 68),(R (R Z7832 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u111 Z2220 111),Z3550,(R (R Z6348 u64 64) u128 128)⟩,⟨Z1212,(R Z2581 u58 58),Z3883,(R (R Z6710 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 (R Z1367 u25 25) 27),Z2670,(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z378 68),(R Z7234 u46 46),(R u68 Z378 68),(R u68 Z378 68)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2847 117),(R (R Z5596 u32 32) u96 96)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z7587 u64 64) u128 128),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z2010,(R Z3101 u128 128),Z6057⟩,⟨Z1107,(R Z2290 u106 106),Z3719,Z6470⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z6970 u64 64) u128 128),(R u1 Z182 1),(R u1 Z182 1)⟩,Z1475,Z2713,(R (R Z4870 u14 14) u78 78)⟩,⟨⟨Z493,Z7301,Z493,Z493⟩,(R u4 Z1831 4),(R u121 Z2930 121),(R (R Z5642 u32 32) u96 96)⟩,⟨⟨(R Z887 u2 2),(R (R Z7681 u64 64) u128 128),(R Z887 u2 2),(R Z887 u2 2)⟩,Z2056,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6154 u46 46)⟩,⟨Z1146,(R u111 Z2433 111),Z3780,Z6542⟩⟩,⟨⟨⟨Z258,Z7038,Z258,Z258⟩,Z1535,(R u117 Z2742 117),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),(R (R Z7410 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u53 (R u45 Z1879 45) 53),(R u121 Z2974 121),Z5722⟩,⟨⟨(R u4 Z978 4),(R (R Z7758 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u121 Z2123 121),Z3359,(R (R Z6290 u64 64) u128 128)⟩,⟨Z1177,(R u111 Z2489 111),Z3861,Z6654⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z7168 u46 46),(R u4 Z340 4),(R u4 Z340 4)⟩,(R (R Z1603 u79 79) u96 96),(R u53 Z2807 53),(R (R Z5516 u32 32) u96 96)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z7470 u46 46),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,Z1963,(R u121 Z3036 121),Z5974⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u111 Z2232 111),Z3593,Z6362⟩,⟨(R Z1229 u96 96),(R Z2607 u118 118),(R (R Z4763 u14 14) u78 78),Z6787⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6917,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R (R (R Z1442 u90 90) u91 91) u96 96),Z2692,(R (R Z4842 u14 14) u78 78)⟩,⟨⟨(R u65 Z418 65),(R (R Z7247 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1802,Z2871,(R (R Z5607 u32 32) u96 96)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,(R u111 Z2018 111),(R u121 (R u117 Z3136 117) 121),Z6094⟩,⟨Z1114,(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),Z3733,(R (R Z6489 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6988 u46 46),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1481,Z2717,(R (R Z4874 u14 14) u78 78)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z7339 u46 46),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,(R u4 Z1838 4),(R u121 Z2934 121),(R (R Z5647 u32 32) u96 96)⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R (R Z7696 u64 64) u128 128),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,Z2064,(R (R Z3237 u47 47) u61 61),Z6174⟩,⟨Z1157,(R u111 (R (R Z2449 u79 79) u109 109) 111),Z3791,(R (R Z6568 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z7071,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,(R (R (R Z1552 u78 78) u90 90) u96 96),(R u117 Z2747 117),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R u68 Z580 68),(R Z7430 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u117 Z1907 117),(R u57 Z3001 57),Z5804⟩,⟨⟨(R u4 Z986 4),(R (R Z7768 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),Z3382,Z6302⟩,⟨Z1182,(R u57 (R u53 Z2512 53) 57),Z3874,(R (R Z6672 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z7177,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u65 Z1692 65),(R u53 Z2818 53),Z5530⟩,⟨⟨(R u15 Z706 15),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,(R Z1973 u118 118),Z3072,Z5994⟩,⟨(R u117 Z1058 117),Z2242,Z3620,Z6394⟩,⟨(R Z1234 u96 96),Z2634,(R (R Z4815 u14 14) u78 78),Z6823⟩⟩⟩,⟨⟨⟨⟨(R u68 Z171 68),(R Z6928 u46 46),(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R Z1446 u90 90) u96 96),Z2698,(R (R Z4847 u14 14) u78 78)⟩,⟨⟨(R u65 Z430 65),(R (R Z7264 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1814 u67 67),Z2895,(R (R Z5623 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),(R (R Z7651 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2030,(R (R (R Z3180 u58 58) u61 61) u64 64),Z6110⟩,⟨(R Z1125 u118 118),Z2388,Z3739,Z6510⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z7005 u46 46),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1496,(R u53 Z2725 53),(R (R Z4891 u14 14) u78 78)⟩,⟨⟨(R u4 Z548 4),(R (R Z7361 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1854 68),(R u121 Z2938 121),Z5657⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R Z7726 u64 64) u128 128),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z2070,Z3331,Z6214⟩,⟨Z1162,Z2472,Z3830,(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R Z7091 u46 46),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,Z1568,(R u117 Z2751 117),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u68 Z587 68),(R Z7440 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,(R Z1945 u46 46),(R u57 Z3011 57),Z5855⟩,⟨⟨(R u68 Z999 68),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2212 u41 41) u47 47),Z3489,Z6326⟩,⟨(R Z1207 u32 32),(R u121 (R u117 Z2550 117) 121),Z3878,(R (R Z6688 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z7187 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u65 Z1703 65),(R u117 Z2833 117),Z5540⟩,⟨⟨(R u15 Z711 15),(R Z7518 u46 46),(R u15 Z711 15),(R u15 Z711 15)⟩,Z1977,Z3086,Z6010⟩,⟨Z1076,(R u42 Z2254 42),Z3675,Z6406⟩,⟨(R u26 Z1299 26),Z2646,(R (R Z4825 u14 14) u78 78),(R (R Z6847 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6900 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u27 Z1358 27),Z2666,(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z372 68),(R Z7198 u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1761 u66 66),(R u117 Z2844 117),(R (R Z5589 u32 32) u96 96)⟩,⟨⟨(R u15 Z722 15),(R Z7574 u46 46),(R u15 Z722 15),(R u15 Z722 15)⟩,Z2007,Z3098,Z6034⟩,⟨Z1103,Z2285,Z3696,(R (R Z6448 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6942 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1472 u25 25) u61 61),Z2707,(R (R Z4855 u14 14) u78 78)⟩,⟨⟨(R (R (R Z490 u66 66) u90 90) u106 106),(R (R Z7292 u64 64) u128 128),(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z490 u66 66) u90 90) u106 106)⟩,(R u4 Z1825 4),(R (R Z2909 u118 118) u128 128),(R (R Z5639 u32 32) u96 96)⟩,⟨⟨Z859,(R (R Z7672 u64 64) u128 128),Z859,Z859⟩,Z2052,(R (R Z3208 u118 118) u128 128),Z6142⟩,⟨Z1134,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3763,(R (R Z6530 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z7030 u64 64) u128 128),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,(R u26 Z1505 26),(R u53 Z2732 53),(R (R Z4896 u14 14) u78 78)⟩,⟨⟨(R u4 Z560 4),(R (R Z7387 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1863 68),(R u121 Z2944 121),Z5695⟩,⟨⟨Z970,(R (R Z7747 u64 64) u128 128),Z970,Z970⟩,Z2080,Z3353,Z6274⟩,⟨Z1169,(R u111 Z2484 111),Z3858,Z6646⟩⟩,⟨⟨⟨Z334,(R Z7133 u46 46),Z334,Z334⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u53 Z2760 53),(R (R Z5510 u32 32) u96 96)⟩,⟨⟨Z599,(R (R Z7460 u64 64) u128 128),Z599,Z599⟩,Z1957,(R u121 Z3026 121),Z5962⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u111 Z2221 111),Z3575,Z6350⟩,⟨Z1218,(R Z2582 u58 58),Z3885,(R Z6727 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1394,Z2671,(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z379 68),(R (R Z7237 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1765,(R u117 Z2848 117),(R (R Z5597 u32 32) u96 96)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z7593 u46 46),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u111 Z2012 111),Z3102,Z6062⟩,⟨Z1108,(R Z2291 u106 106),Z3722,Z6474⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6978 u46 46),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1476,Z2714,(R (R Z4871 u14 14) u78 78)⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R Z7303 u46 46),(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,(R u4 Z1833 4),(R u121 Z2931 121),(R (R Z5643 u32 32) u96 96)⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,Z2058,(R (R Z3233 u61 61) u64 64),Z6162⟩,⟨Z1153,(R u111 Z2435 111),Z3784,Z6546⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z7042,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),(R u117 Z2743 117),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨(R u4 Z566 4),Z7412,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u53 (R u45 Z1885 45) 53),(R u121 Z2977 121),Z5732⟩,⟨⟨(R u4 Z980 4),(R Z7759 u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u121 Z2125 121),Z3372,(R (R Z6292 u64 64) u128 128)⟩,⟨Z1178,Z2493,Z3866,(R Z6658 u46 46)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u53 Z2808 53),(R (R Z5517 u32 32) u96 96)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z7478 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,Z1965,(R u121 Z3037 121),Z5978⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u111 Z2233 111),Z3595,Z6378⟩,⟨(R Z1230 u96 96),(R Z2608 u118 118),(R (R Z4767 u14 14) u78 78),(R Z6789 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6921,(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R (R Z1443 u90 90) u91 91) u96 96),Z2693,(R (R Z4843 u14 14) u78 78)⟩,⟨⟨(R u65 Z424 65),(R Z7253 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1805,Z2878,(R (R Z5618 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z7639 u46 46),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R u111 Z2021 111),(R u121 (R u117 Z3142 117) 121),(R (R Z6098 u64 64) u128 128)⟩,⟨Z1116,(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),Z3735,(R (R Z6490 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z6991 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1485,Z2718,(R (R Z4885 u14 14) u78 78)⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),(R (R Z7342 u64 64) u128 128),(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,(R u68 Z1848 68),(R u121 Z2935 121),(R (R Z5648 u32 32) u96 96)⟩,⟨⟨Z917,(R (R Z7704 u64 64) u128 128),Z917,Z917⟩,Z2066,(R u111 Z3256 111),Z6178⟩,⟨Z1158,(R u111 (R (R Z2451 u79 79) u109 109) 111),Z3799,Z6578⟩⟩,⟨⟨⟨(R u15 Z301 15),Z7077,(R u15 Z301 15),(R u15 Z301 15)⟩,Z1553,(R u117 Z2748 117),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R u68 Z581 68),(R (R Z7433 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1919 u109 109),(R u57 Z3002 57),Z5808⟩,⟨⟨(R u4 Z987 4),(R Z7783 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2189,Z3385,Z6306⟩,⟨Z1186,(R u57 (R u53 Z2518 53) 57),Z3875,(R Z6674 u46 46)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z7179,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u65 Z1694 65),(R u53 Z2820 53),Z5533⟩,⟨⟨(R u15 Z707 15),(R (R Z7488 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,(R Z1974 u118 118),(R (R Z3073 u58 58) u64 64),Z5998⟩,⟨(R u117 Z1064 117),(R u42 Z2243 42),Z3645,(R (R Z6398 u64 64) u128 128)⟩,⟨(R u121 Z1279 121),Z2635,(R (R Z4817 u14 14) u78 78),(R Z6825 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),(R (R Z6931 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1450,Z2699,(R (R Z4848 u14 14) u78 78)⟩,⟨⟨(R u65 Z431 65),(R (R Z7271 u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1815 u67 67),Z2904,(R (R Z5624 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z7656 u46 46),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2032,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z6114⟩,⟨(R Z1126 u118 118),(R (R Z2395 u106 106) u109 109),Z3741,Z6513⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z7008 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1497,(R u53 Z2726 53),(R (R Z4892 u14 14) u78 78)⟩,⟨⟨(R u4 Z551 4),(R Z7366 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1857 68),(R u121 Z2939 121),Z5661⟩,⟨⟨(R Z966 u67 67),(R Z7728 u46 46),(R Z966 u67 67),(R Z966 u67 67)⟩,Z2072,Z3337,(R Z6218 u46 46)⟩,⟨Z1163,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3835,(R (R Z6628 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R Z7103 u46 46),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,(R u15 Z1569 15),(R (R u117 Z2752 117) u118 118),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R u68 Z589 68),(R (R Z7443 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R Z1949 u46 46),(R u57 (R u27 Z3012 27) 57),Z5862⟩,⟨⟨(R u68 Z1002 68),(R (R Z7822 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2215 u41 41) u47 47),Z3538,Z6330⟩,⟨(R Z1208 u32 32),(R u121 (R u117 Z2551 117) 121),Z3880,(R Z6694 u46 46)⟩⟩,⟨⟨⟨(R u68 Z365 68),Z7191,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1706,(R u117 Z2834 117),Z5555⟩,⟨⟨(R u15 Z713 15),(R Z7527 u46 46),(R u15 Z713 15),(R u15 Z713 15)⟩,Z1984,Z3087,(R Z6014 u46 46)⟩,⟨Z1087,Z2267,Z3684,Z6426⟩,⟨(R u26 Z1300 26),Z2658,(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96),(R (R Z6873 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z6901,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u27 (R Z1363 u25 25) 27),Z2667,(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z373 68),(R (R Z7201 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2845 117),(R (R Z5592 u32 32) u96 96)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z7577 u64 64) u128 128),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,(R u111 Z2008 111),(R Z3099 u128 128),Z6042⟩,⟨Z1104,Z2287,Z3710,Z6450⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z6945 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R Z1473 u25 25) u61 61),Z2709,(R (R Z4856 u14 14) u78 78)⟩,⟨⟨(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),Z7296,(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106)⟩,(R u4 Z1827 4),(R (R Z2911 u118 118) u128 128),(R (R Z5640 u32 32) u96 96)⟩,⟨⟨Z864,(R Z7674 u46 46),Z864,Z864⟩,Z2053,(R Z3209 u118 118),Z6146⟩,⟨Z1135,(R (R Z2400 u78 78) u106 106),Z3775,(R (R Z6532 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z251 u2 2),(R Z251 u2 2)⟩,(R u26 Z1507 26),(R u53 Z2735 53),(R (R Z4898 u14 14) u78 78)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1864 68),(R u121 Z2945 121),Z5699⟩,⟨⟨(R u4 Z973 4),(R (R Z7753 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2081,Z3355,(R Z6278 u46 46)⟩,⟨Z1172,(R u111 Z2485 111),Z3859,(R (R Z6650 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z7136 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R Z1601 u91 91) u96 96),(R u53 Z2761 53),(R (R Z5512 u32 32) u96 96)⟩,⟨⟨(R u45 (R u15 Z615 15) 45),(R Z7464 u46 46),(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,Z1959,(R u121 Z3027 121),Z5966⟩,⟨⟨(R u68 Z1012 68),(R (R Z7842 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u111 Z2222 111),Z3577,Z6354⟩,⟨Z1221,(R Z2585 u58 58),Z3886,(R (R Z6763 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6913 u46 46),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 (R u26 Z1398 26) 27),Z2677,(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z384,Z7238,Z384,Z384⟩,Z1782,Z2859,(R (R Z5604 u32 32) u96 96)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z7596 u64 64) u128 128),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z2013,(R Z3103 u128 128),Z6078⟩,⟨Z1110,(R Z2292 u106 106),Z3727,(R Z6478 u46 46)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z6981 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1478,Z2715,(R (R Z4872 u14 14) u78 78)⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R Z7306 u64 64) u128 128),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,(R u4 Z1836 4),(R u121 Z2932 121),(R (R Z5645 u32 32) u96 96)⟩,⟨⟨(R Z913 u66 66),(R (R Z7687 u64 64) u128 128),(R Z913 u66 66),(R Z913 u66 66)⟩,Z2059,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z6166 u64 64) u128 128)⟩,⟨Z1155,(R u111 Z2444 111),Z3786,(R Z6554 u46 46)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z7048,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,(R (R (R Z1549 u78 78) u90 90) u96 96),(R u117 Z2744 117),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u68 Z574 68),(R (R Z7422 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u117 Z1900 117),Z2999,Z5752⟩,⟨⟨(R u4 Z982 4),(R (R Z7762 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R Z2131 u106 106) u109 109),Z3373,Z6294⟩,⟨Z1179,Z2495,Z3868,Z6666⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z7172 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u1 Z1663 1),(R u53 Z2809 53),(R (R Z5519 u32 32) u96 96)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z7479 u46 46),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1968,(R u121 Z3039 121),Z5982⟩,⟨(R u53 Z1038 53),(R u111 Z2234 111),Z3596,Z6382⟩,⟨(R Z1232 u96 96),(R Z2611 u118 118),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96),(R (R Z6792 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z6923,(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1444 u90 90) u91 91),Z2694,(R (R Z4845 u14 14) u78 78)⟩,⟨⟨(R u65 Z427 65),(R (R Z7256 u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1808,Z2891,(R (R Z5620 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z7642 u64 64) u128 128),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u111 Z2023 111),(R u121 (R u117 Z3149 117) 121),(R (R Z6100 u64 64) u128 128)⟩,⟨Z1119,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3737,(R (R Z6492 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6997 u46 46),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1487,(R u53 Z2721 53),(R (R Z4889 u14 14) u78 78)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R Z7349 u46 46),(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,(R u68 Z1851 68),(R u121 Z2936 121),(R (R Z5650 u32 32) u96 96)⟩,⟨⟨(R u27 Z935 27),(R Z7708 u46 46),(R u27 Z935 27),(R u27 Z935 27)⟩,Z2067,(R u111 Z3257 111),Z6190⟩,⟨Z1160,(R u111 (R (R Z2453 u79 79) u109 109) 111),Z3806,(R (R Z6600 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R Z7078 u46 46),(R Z304 u3 3),(R Z304 u3 3)⟩,(R u27 (R u15 Z1565 15) 27),(R u117 Z2749 117),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u68 Z583 68),Z7434,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1924,(R u57 (R u27 Z3003 27) 57),Z5814⟩,⟨⟨(R u4 Z989 4),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2198,Z3467,Z6318⟩,⟨Z1189,(R u121 (R u117 Z2538 117) 121),Z3876,Z6682⟩⟩,⟨⟨⟨(R u4 Z352 4),Z7182,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u65 Z1698 65),(R u53 Z2821 53),Z5538⟩,⟨⟨(R u15 Z708 15),(R Z7508 u46 46),(R u15 Z708 15),(R u15 Z708 15)⟩,(R Z1975 u118 118),(R (R Z3074 u58 58) u64 64),Z6002⟩,⟨(R u117 Z1067 117),(R u42 Z2245 42),Z3651,(R (R Z6400 u64 64) u128 128)⟩,⟨(R u121 Z1280 121),Z2639,(R (R Z4822 u14 14) u78 78),(R (R Z6828 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),Z6935,(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R Z1469 u25 25) u61 61),Z2701,(R (R Z4850 u14 14) u78 78)⟩,⟨⟨Z436,(R (R Z7282 u64 64) u128 128),Z436,Z436⟩,(R Z1816 u67 67),(R (R Z2906 u118 118) u128 128),(R (R Z5635 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R Z7659 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2033,Z3203,Z6122⟩,⟨(R Z1127 u118 118),(R (R (R Z2396 u78 78) u106 106) u109 109),Z3756,Z6514⟩⟩,⟨⟨⟨Z225,Z7009,Z225,Z225⟩,Z1498,(R u53 Z2728 53),(R (R Z4893 u14 14) u78 78)⟩,⟨⟨(R u4 Z554 4),(R (R Z7369 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1859 68),(R u121 Z2940 121),Z5675⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z2073,Z3341,Z6226⟩,⟨Z1164,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3837,Z6630⟩⟩,⟨⟨⟨(R Z330 u67 67),(R Z7114 u46 46),(R Z330 u67 67),(R Z330 u67 67)⟩,(R u27 (R u15 Z1570 15) 27),(R u53 Z2755 53),(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R u68 Z590 68),(R Z7449 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1952,(R u57 Z3013 57),Z5866⟩,⟨⟨(R u68 Z1004 68),(R Z7823 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u111 Z2216 111),Z3540,Z6342⟩,⟨Z1209,Z2560,Z3881,(R (R (R Z6698 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z366 68),Z7193,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1712,(R u117 Z2835 117),Z5557⟩,⟨⟨(R u15 Z716 15),(R (R Z7530 u64 64) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,(R Z2001 u47 47),Z3092,Z6022⟩,⟨Z1088,Z2274,Z3686,Z6430⟩,⟨(R u26 Z1302 26),Z2660,(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96),(R (R (R Z6880 u46 46) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6902,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u27 (R Z1364 u25 25) 27),Z2668,(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z377 68),Z7216,(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1763 u66 66) u106 106),(R u117 Z2846 117),(R (R Z5593 u32 32) u96 96)⟩,⟨⟨Z758,(R Z7584 u46 46),Z758,Z758⟩,Z2009,(R Z3100 u128 128),Z6054⟩,⟨Z1105,(R Z2289 u106 106),Z3718,Z6462⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z6967 u46 46),(R u1 Z181 1),(R u1 Z181 1)⟩,Z1474,Z2710,(R (R Z4857 u14 14) u78 78)⟩,⟨⟨(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),Z7298,(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106)⟩,(R u4 Z1828 4),(R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u61 61),(R (R Z5641 u32 32) u96 96)⟩,⟨⟨(R u26 Z882 26),(R (R Z7677 u64 64) u128 128),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2055,Z3211,Z6150⟩,⟨Z1137,(R u111 Z2432 111),Z3778,Z6538⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z7036 u64 64) u128 128),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,(R u26 Z1518 26),(R (R u53 Z2736 53) u61 61),(R (R Z4903 u14 14) u78 78)⟩,⟨⟨(R u4 Z563 4),(R (R Z7397 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u53 Z1874 53),(R u121 Z2973 121),Z5700⟩,⟨⟨(R u4 Z976 4),(R Z7755 u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2082,Z3357,Z6286⟩,⟨Z1175,(R u111 Z2487 111),Z3860,(R (R Z6652 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z7162 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u53 Z2762 53),(R (R Z5515 u32 32) u96 96)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z7467 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,Z1961,(R u121 Z3028 121),Z5970⟩,⟨⟨(R u68 Z1013 68),(R Z7844 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u111 Z2226 111),Z3589,Z6358⟩,⟨Z1224,Z2602,(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96),Z6781⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z6916 u64 64) u128 128),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R (R (R Z1441 u90 90) u91 91) u96 96),Z2690,(R (R Z4838 u14 14) u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z7244 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1787 u3 3),Z2865,(R (R Z5606 u32 32) u96 96)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z7601 u46 46),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,(R u111 Z2014 111),(R Z3104 u128 128),(R Z6086 u46 46)⟩,⟨Z1113,(R Z2294 u106 106),Z3729,Z6486⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6982,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1479,Z2716,(R (R Z4873 u14 14) u78 78)⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z7331 u64 64) u128 128),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,(R u4 Z1837 4),(R u121 Z2933 121),(R (R Z5646 u32 32) u96 96)⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z7693 u46 46),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,Z2060,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6168 u64 64) u128 128)⟩,⟨Z1156,(R u111 (R Z2448 u109 109) 111),Z3789,(R (R Z6566 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z7052 u64 64) u128 128),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2745 117),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u68 Z577 68),Z7428,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u117 Z1903 117),(R u57 Z3000 57),Z5802⟩,⟨⟨(R u4 Z984 4),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u42 Z2151 42),Z3375,Z6298⟩,⟨Z1181,(R Z2506 u128 128),Z3873,(R (R Z6670 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z7173,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u65 Z1689 65),(R u53 Z2817 53),Z5526⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z7484 u46 46),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R Z1971 u118 118),Z3052,Z5990⟩,⟨(R u117 Z1053 117),Z2239,Z3613,(R Z6386 u46 46)⟩,⟨(R Z1233 u96 96),Z2623,(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96),(R (R Z6805 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),Z6926,(R u68 Z170 68),(R u68 Z170 68)⟩,(R (R Z1445 u91 91) u96 96),Z2697,(R (R Z4846 u14 14) u78 78)⟩,⟨⟨(R u65 Z428 65),(R Z7261 u46 46),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1813 u67 67),Z2892,(R (R Z5622 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z7648 u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2026,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z6102⟩,⟨(R Z1124 u118 118),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z3738,Z6494⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7000 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1495,(R u53 Z2724 53),(R (R Z4890 u14 14) u78 78)⟩,⟨⟨Z546,(R (R Z7352 u64 64) u128 128),Z546,Z546⟩,(R u68 Z1853 68),(R u121 Z2937 121),(R (R Z5652 u32 32) u96 96)⟩,⟨⟨Z950,(R Z7723 u46 46),Z950,Z950⟩,Z2068,(R Z3259 u128 128),Z6210⟩,⟨Z1161,Z2454,Z3823,(R Z6614 u46 46)⟩⟩,⟨⟨⟨Z317,(R (R Z7081 u64 64) u128 128),Z317,Z317⟩,(R u15 Z1567 15),(R u117 Z2750 117),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u68 Z586 68),Z7439,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1937,(R u57 Z3010 57),Z5838⟩,⟨⟨(R u4 Z990 4),(R Z7813 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2210 u41 41) u47 47),Z3471,Z6322⟩,⟨Z1195,(R u121 (R u117 Z2544 117) 121),Z3877,(R (R Z6686 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z7184 u46 46),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u65 Z1700 65),(R u53 Z2822 53),Z5539⟩,⟨⟨(R u15 Z710 15),(R (R Z7511 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,(R Z1976 u118 118),(R (R Z3075 u58 58) u64 64),Z6006⟩,⟨(R u117 Z1069 117),Z2248,Z3671,Z6402⟩,⟨(R (R Z1282 u90 90) u91 91),Z2645,(R (R Z4823 u14 14) u78 78),(R Z6844 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6937,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R (R Z1470 u25 25) u61 61),Z2703,(R (R Z4852 u14 14) u78 78)⟩,⟨⟨Z440,(R Z7288 u46 46),Z440,Z440⟩,(R Z1817 u67 67),(R (R Z2907 u118 118) u128 128),(R (R Z5636 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z7663 u46 46),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2038,(R (R Z3205 u118 118) u128 128),Z6126⟩,⟨(R Z1128 u118 118),(R (R (R Z2397 u78 78) u106 106) u109 109),Z3758,(R Z6518 u46 46)⟩⟩,⟨⟨⟨Z228,(R Z7023 u46 46),Z228,Z228⟩,Z1499,(R u53 Z2729 53),(R (R Z4894 u14 14) u78 78)⟩,⟨⟨(R u4 Z555 4),(R (R Z7376 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1860 68),(R u121 Z2942 121),Z5687⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R (R Z7732 u64 64) u128 128),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z2076,Z3351,(R (R Z6232 u64 64) u128 128)⟩,⟨Z1165,(R u111 Z2481 111),Z3840,Z6634⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R (R Z7117 u64 64) u128 128),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,(R u27 (R u15 Z1572 15) 27),(R u53 Z2758 53),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R u68 Z592 68),(R (R Z7452 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1954,(R u57 (R u27 Z3014 27) 57),Z5954⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2219,Z3547,(R (R Z6346 u64 64) u128 128)⟩,⟨Z1211,Z2576,Z3882,(R (R (R Z6700 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z367 68),Z7196,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u42 Z1729 42),(R u117 Z2836 117),Z5584⟩,⟨⟨(R u15 Z717 15),(R Z7562 u46 46),(R u15 Z717 15),(R u15 Z717 15)⟩,(R Z2003 u47 47),Z3093,(R (R Z6026 u64 64) u128 128)⟩,⟨Z1090,Z2276,Z3690,Z6442⟩,⟨(R u26 Z1305 26),Z2661,(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96),(R (R Z6883 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15800 ok15800)
