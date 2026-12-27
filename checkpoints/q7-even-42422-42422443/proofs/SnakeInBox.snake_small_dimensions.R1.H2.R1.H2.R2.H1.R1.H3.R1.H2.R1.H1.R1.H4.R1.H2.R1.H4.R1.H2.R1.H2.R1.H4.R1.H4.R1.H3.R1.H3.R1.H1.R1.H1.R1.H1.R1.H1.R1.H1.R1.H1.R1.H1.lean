import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30742 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 10625756950164750401552) (lf 136347495825436) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 96766955749396) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403029131) (lf 86870478536732) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123428) (lf 9150620975343705309214) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 1117005965339295822) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 7674638252865355120666) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 1089620) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 138550143057966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 5903651734897633214476) (lf 6107603027) (lf 6107603027)) (node (lf 1711436585663037500) (lf 1343524) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 50029859676187) (lf 1035923578652311580) (lf 50029859676187) (lf 50029859676187)) (node (lf 1116994424494424216) (lf 7516880950) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558295504352788506) (lf 7305586271203111387150) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440941) (lf 1605700) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 86867056181278) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 15301640276) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 114359142055956) (lf 1663147) (lf 1663147))) (node (node (lf 112709673787531) (lf 1105964) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538393350157) (lf 102260621656108) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 136347495645268) (lf 15906480269) (lf 15906480269)) (node (lf 7852564533) (lf 114359544709146) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004497941) (lf 16644087928) (lf 29139004497941) (lf 29139004497941)) (node (lf 837768498751226002) (lf 963869282075590708) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106587207) (lf 8560009903114404757516) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227907) (lf 1359910) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 927843783054671900) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 112162668904506) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622460577) (lf 7674638246268285353998) (lf 123709622460577) (lf 123709622460577)) (lf 3473719))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 125354929586206) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 15435874394) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 6789149499130388987926) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 102263507337270) (lf 113810124955787) (lf 113810124955787)) (node (lf 91276186993368266130636814) (lf 113255738097708) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781587041621250719886) (lf 1135030259721961562) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7986798679) (lf 7305703374689027883040) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279848181766) (lf 1135032459349426276) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 918833287546896436) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270019068054) (lf 7969786150348663422988) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162383) (lf 118759067680816) (lf 3162383) (lf 3162383))) (node (node (lf 34636831121431) (lf 917532) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685099188) (lf 927843783457488954) (lf 12685099188) (lf 12685099188)) (node (lf 13208400242012188368966) (lf 7969669061156398088212) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 3342661))) (node (node (node (lf 1253509) (lf 3375485) (lf 1253509) (lf 1253509)) (node (lf 3288670245) (lf 1116979577060229150) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 15435956326) (lf 15638012101) (lf 15638012101)) (node (lf 16040714415) (lf 114359276273686) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288604689) (lf 12483338298) (lf 3288604689) (lf 3288604689)) (node (lf 131403384938639) (lf 95663551856686) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298454544) (lf 5682263784414951669772) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905775456441) (lf 107762877497376) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5972893717) (lf 1035914782559158300) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 688182) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 107761535320076) (lf 123709622509769) (lf 123709622509769)) (node (lf 3440925) (lf 118759872987196) (lf 3440925) (lf 3440925))) (node (node (lf 105014032031887) (lf 7516880924) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866543) (lf 9371909862027747311674) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642343) (lf 7674566191972782178324) (lf 66528037642343) (lf 66528037642343)) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 1008894837821472912) (lf 837756396002181150) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042086981) (lf 117661569302606) (lf 55531042086981) (lf 55531042086981)) (node (lf 909421) (lf 7674674278363839266836) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 102263507337244) (lf 11476787339) (lf 11476787339)) (node (lf 3959808043) (lf 9372062969021915398174) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386380) (lf 113257214591054) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023603) (lf 103364428267546) (lf 2023603) (lf 2023603))) (node (node (lf 3422773267) (lf 14362001415) (lf 3422773267) (lf 3422773267)) (node (lf 11879694480) (lf 927837188266770478) (lf 11879694480) (lf 11879694480)) (node (lf 14430134419) (lf 7010456379322219577356) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 96768163708966) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 98963563118620) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834534455803985946) (lf 117655261069366) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1835212) (lf 6493947546356924235790) (lf 1835212) (lf 1835212)) (node (lf 3359023) (lf 114362497499206) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597603) (lf 3506535) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1144001175226859550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393167559) (lf 16912449620) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389533805) (lf 5903651740395191353366) (lf 8389533805) (lf 8389533805))) (node (node (lf 112159850864772) (lf 11677319173) (lf 112159850864772) (lf 112159850864772)) (node (lf 90673421184014633310388236) (lf 688172) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12322920481182758551622) (lf 1117018059967332436) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16712114357) (lf 1261594) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980732527781374738436) (lf 17046741118) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638579221) (lf 112162266251316) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788950) (lf 7674584201973245181964) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3547567) (lf 103365904662576) (lf 3547567) (lf 3547567))) (node (node (lf 33537319477269) (lf 1026922976333217820) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 12482986042) (lf 1548349) (lf 1548349)) (node (lf 13134604257418583777348) (lf 104463134605326) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3277113))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 138549069316126) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 17046683738) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 6936768487716607623190) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600770206283894702214) (lf 112159112134710) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943849737030778894) (lf 6040485932) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 139646433362010) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 6936804522011184791584) (lf 16712130791) (lf 16712130791))) (node (node (lf 711652314142883974) (lf 1135033558861054054) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103915996881045) (lf 98963563429940) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 7674674273965792755724) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 103366441533496) (lf 3326223) (lf 3326223))) (node (node (lf 34636696870927) (lf 112156226453532) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 927843785336537146) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 6493947549655459119124) (lf 131407277777063) (lf 131407277777063)) (lf 3342663))) (node (node (node (lf 1384593) (lf 3473789) (lf 1384593) (lf 1384593)) (node (lf 7046832169) (lf 963857189192777758) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 16643981424) (lf 1663051) (lf 1663051)) (node (lf 62129722499121) (lf 1228822) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10805715087) (lf 963872583764852794) (lf 10805715087) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 837765195719196718) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573321) (lf 6789068428839538032652) (lf 123709085573321) (lf 123709085573321)) (node (lf 136904835801273) (lf 118757993938976) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10268893333) (lf 1144001175226662940) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 15301640246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043033) (lf 118756651761676) (lf 136903762043033) (lf 136903762043033)) (node (lf 3522847) (lf 114361960628286) (lf 3522847) (lf 3522847))) (node (node (lf 855771900802187414) (lf 117655261069340) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139650796044462) (lf 1144016568389943354) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227529) (lf 87970862596116) (lf 62129454227529) (lf 62129454227529)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3473761) (lf 548883) (lf 548883)) (node (lf 123156108083344) (lf 783713204097630238) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840311491) (lf 126457662455886) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 7969840197942238478356) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 1105948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 98963563118636) (lf 11745452171) (lf 11745452171)) (node (lf 13758980293) (lf 9371954909019137376334) (lf 13758980293) (lf 13758980293)) (node (lf 8389599349) (lf 104463939911706) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 15301640197) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 95665028497454) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 84671790792716) (lf 64327403610181) (lf 64327403610181)) (node (lf 210015244632126) (lf 7969849215037097885734) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 86871821664394) (lf 117653515976732) (lf 86871821664394) (lf 86871821664394)) (node (lf 105016045559979) (lf 136347495645238) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 6493974567954688507918) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 118761215164496) (lf 3506479) (lf 3506479)))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 9297996769550045495326) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 125358687682646) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 84672461881366) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370651179753903570950) (lf 95666572230702) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 15301640236) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 1144050653250650196) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 6494001599448057430048) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 117653516222471) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 12080332852) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 7674593209172499939340) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 104465416306736) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799962124) (lf 13690830876) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064438813) (lf 12483166266) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108474179749) (lf 114358739402766) (lf 128108474179749) (lf 128108474179749)) (lf 3440955))) (node (node (node (lf 598033) (lf 3375481) (lf 598033) (lf 598033)) (node (lf 1035920284480454790) (lf 8265069173412979130398) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 136354475212896) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 101165136543766) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 117656670355510) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 139646433181740) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192783) (lf 9150621013826612281444) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 7231970441589584003104) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191810515078) (lf 86865042718748) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002839869819446395028) (lf 1144013269855240244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 7969840193544191967244) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 114361557975096) (lf 3162391) (lf 3162391))) (node (node (lf 88521357615255) (lf 1144026463994478620) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576082975) (lf 102260621869114) (lf 34638576082975) (lf 34638576082975)) (node (lf 135805189808295) (lf 7674539170375017906196) (lf 135805189808295) (lf 135805189808295)) (lf 3490125))) (node (node (node (lf 1646761) (lf 3383707) (lf 1646761) (lf 1646761)) (node (lf 12416524455) (lf 86868935524382) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 139654620758136) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510795824) (lf 7010483408616565243930) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 1116994971095728186) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 11677630510) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 7674512144379207122956) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9187586568371679461560) (lf 96768029491236) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805780629) (lf 6040158236) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289750265880) (lf 16912449590) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1008925627905540248) (lf 6493920524759159963662) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3277089) (lf 127556100358206) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 136347495645212) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 113263388508236) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 6494001592850987663380) (lf 66528037642313) (lf 66528037642313)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 9371756724247253647390) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 139651802185806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941707) (lf 104463537258516) (lf 1941707) (lf 1941707))) (node (node (lf 80999653353768227677749252) (lf 10604306462) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 6040240172) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513101) (lf 117655261069396) (lf 15906513101) (lf 15906513101)) (node (lf 8389566565) (lf 8560172040397571784730) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 917509) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 1035923579323858990) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 7010483400919983849484) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140204243271870) (lf 114360350015526) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 837756402512576650) (lf 136347495350300) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 1144039658134208566) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556703776) (lf 87970459942926) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375413) (lf 1769560) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 1026919682161262724) (lf 10603888670) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 138552827412566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 7969714098252183502870) (lf 7315497005) (lf 7315497005))) (node (node (lf 113809185431691) (lf 98964972716084) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189316623) (lf 16912449580) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 1035945569556414550) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 91270202834976) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 136348368306260) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 12080513076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 7010555458514021908492) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 108863462883376) (lf 3178765) (lf 3178765))) (node (node (lf 18144022454295) (lf 737308) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810925) (lf 7600977394952135344186) (lf 68723570810925) (lf 68723570810925)) (node (lf 1062977070777794724) (lf 1163278) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3350935))) (node (node (node (lf 1253511) (lf 3473785) (lf 1253511) (lf 1253511)) (node (lf 2751782949) (lf 9298086841542593069086) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 15301738596) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 104463671476246) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957263) (lf 8926396470) (lf 5435957263) (lf 5435957263)) (node (lf 96218744414351) (lf 98967723868206) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 6493893502061884063756) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872496543863466164312) (lf 103364830920736) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410071) (lf 86867055984668) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796967) (lf 102262098051126) (lf 31339772796967) (lf 31339772796967)) (node (lf 103971162662587912732344344) (lf 104463000387596) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293463) (lf 107764756545596) (lf 3293463) (lf 3293463))) (node (node (lf 105014166282391) (lf 1035941170838618140) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216672815) (lf 963872580879171642) (lf 69823216672815) (lf 69823216672815)) (node (lf 1108016365720617126) (lf 6493974571253223391252) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440975))) (node (node (node (lf 1812045835) (lf 3506559) (lf 1812045835) (lf 1812045835)) (node (lf 15637749925) (lf 8486529181489698734110) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1144026463994544204) (lf 13758980235) (lf 13758980235)) (node (lf 974931) (lf 87971265249306) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 13825064965) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688745) (lf 125356003328046) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229322158224) (lf 81373255860236) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 208915598835820) (lf 103365099356196) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14563942553) (lf 95661135872028) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 113255738097718) (lf 101716906541208) (lf 101716906541208)) (node (lf 1117015867454455960) (lf 5903633721598635327502) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3260711) (lf 8560181070686570725444) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 125351842578460) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 123158993305676) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915945) (lf 6936768486617095995412) (lf 136904835915945) (lf 136904835915945)) (lf 3211609))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 90119) (lf 90119)) (node (lf 123705863954585) (lf 138546787516444) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042021443) (lf 138552156323916) (lf 55531042021443) (lf 55531042021443)) (node (lf 1049465172316979368) (lf 96766955749396) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 98964972404764) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 1134993975838375966) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1144027563506171982) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 96767358402586) (lf 2007251) (lf 2007251))) (node (node (lf 3422724115) (lf 688135) (lf 3422724115) (lf 3422724115)) (node (lf 97318457376912) (lf 139649654702126) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107619411) (lf 6493947545257412608012) (lf 6107619411) (lf 6107619411)) (node (lf 16980549821) (lf 6789194543922755797030) (lf 16980549821) (lf 16980549821))) (node (node (lf 50029725442067) (lf 95665028186140) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 136347495596086) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 82472901722126) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 127556503011396) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 801734203301724323) (lf 963857187447685150) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 98530627489893313900199942) (lf 15435874388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857723052202) (lf 118757188632596) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 79174300680324) (lf 5637505031) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538124849165) (lf 102262098051116) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 139646433181780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852433461) (lf 118757591285786) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 16912449541) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 1116991671687888948) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 87970325725196) (lf 65426915254343) (lf 65426915254343)) (node (lf 3416479) (lf 101166881374256) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 102260219002908) (lf 33537051025429) (lf 33537051025429)) (node (lf 855787295844155546) (lf 113262180548666) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709555343520) (lf 96766553096206) (lf 123709555343520) (lf 123709555343520)) (lf 3522871))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 126454441230366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 917594) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 7305658333195195957270) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198697611) (lf 442373) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 1008919572671741996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416656526) (lf 1144039658134208602) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7986798647) (lf 7674638256163890004000) (lf 7986798647) (lf 7986798647))) (node (node (lf 118207768879251) (lf 1144039658604183652) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447589) (lf 1026919677798547508) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270018969750) (lf 96766418878476) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211535) (lf 118759067680816) (lf 3211535) (lf 3211535))) (node (node (lf 34636831121423) (lf 16643981340) (lf 34636831121423) (lf 34636831121423)) (node (lf 138551150198964) (lf 7896134307331279798330) (lf 138551150198964) (lf 138551150198964)) (node (lf 13208400242012188368934) (lf 82473304375316) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3162439))) (node (node (node (lf 1384581) (lf 3391869) (lf 1384581) (lf 1384581)) (node (lf 3825541157) (lf 1134993975838146590) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 136354877866086) (lf 14564335817) (lf 14564335817)) (node (lf 1144045712428351662) (lf 114359276273686) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5436088337) (lf 918836587491065914) (lf 5436088337) (lf 5436088337)) (node (lf 131404458745999) (lf 95665028251694) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858317001) (lf 5903624713299868942348) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905775325369) (lf 108862389141536) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825475609) (lf 86868935032860) (lf 3825475609) (lf 3825475609)) (node (lf 34638307581975) (lf 14362001462) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 108861046964236) (lf 136904298930391) (lf 136904298930391)) (node (lf 3473693) (lf 1540156) (lf 3473693) (lf 3473693))) (node (node (lf 105014031999119) (lf 136347495596060) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 1026922976333479994) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243913) (lf 7969714097152671875092) (lf 62129454243913) (lf 62129454243913)) (lf 3260753)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 123156108132504) (lf 10603560990) (lf 123156108132504) (lf 123156108132504)) (node (lf 97926090784102505085681668) (lf 13825163342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 101165002326036) (lf 893003) (lf 893003))) (node (node (lf 13624270987) (lf 229381) (lf 13624270987) (lf 13624270987)) (node (lf 3959775243) (lf 9372080983420424912926) (lf 3959775243) (lf 3959775243)) (node (lf 12249124496039062568972) (lf 1144027563506221134) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 103364428267546) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 737285) (lf 10134659219) (lf 10134659219)) (node (lf 97318457376912) (lf 9150512897748741242926) (lf 97318457376912) (lf 97318457376912)) (node (lf 117661905731730) (lf 7674539165976971395084) (lf 117661905731730) (lf 117661905731730)) (node (lf 210015244697710) (lf 7674674288259443916838) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 102815008776339) (lf 442396) (lf 102815008776339) (lf 102815008776339)) (node (lf 11584825526706189451290) (lf 1117010363385823286) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 2064608) (lf 7010456380421731205134) (lf 2064608) (lf 2064608)) (node (lf 3408175) (lf 118760544075846) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 102265185058846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 17046683732) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194637) (lf 6493947550754970746902) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 11678031918) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 14362001452) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364581849158054887438) (lf 126451354222676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980549861) (lf 127553684439066) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840616371656237060) (lf 17046757502) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661834773) (lf 113261777895476) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511405016791359471638) (lf 90169349013516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 103365904662576) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477261) (lf 102262098051100) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 123157785346106) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134604257418583777316) (lf 104463134605326) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3309881))) (node (node (node (lf 1368199) (lf 3473779) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 139648580960286) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 125359358771296) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 96767089967126) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842263877932630150) (lf 113258623778870) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155307) (lf 7516880940) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 1144050653250650202) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 101165807632416) (lf 16712130775) (lf 16712130775))) (node (node (lf 7895918115861830975622) (lf 138547391594608) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 9298167918430513791028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882133) (lf 101164465455116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 104465953177656) (lf 3195157) (lf 3195157))) (node (node (lf 34636696838159) (lf 1026932871938015260) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148527) (lf 9150512904345811009594) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288199) (lf 6789095454835348815892) (lf 135805324288199) (lf 135805324288199)) (lf 3375437))) (node (node (node (lf 1646737) (lf 3506557) (lf 1646737) (lf 1646737)) (node (lf 7046897705) (lf 9371909846634584522782) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 16912449648) (lf 5302231115) (lf 5302231115)) (node (lf 62129454063665) (lf 127553416003606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 102263507599418) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 9150422825756193669166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085573265) (lf 6936642381429482881036) (lf 123709085573265) (lf 123709085573265)) (node (lf 1121531563521933528) (lf 1310752) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805780631) (lf 3624239132) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 15435874358) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 118756651761676) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178785) (lf 114361960628286) (lf 3178785) (lf 3178785))) (node (node (lf 855771900802187406) (lf 1117010363385823260) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139650796044446) (lf 9371954898024021098554) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454227497) (lf 7231862348601457147924) (lf 62129454227497) (lf 62129454227497)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 98966650126366) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 13825343566) (lf 125907840344261) (lf 125907840344261)) (node (lf 614443) (lf 103364025614356) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 10603446277) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 442412) (lf 12550758563) (lf 12550758563)) (node (lf 13758980237) (lf 9371981930616901648462) (lf 13758980237) (lf 13758980237)) (node (lf 8121131109) (lf 104463939911706) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 15301910628) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 963865985285799982) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 6493974566855176880140) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640382) (lf 104464745218086) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 102265185853586) (lf 6040240156) (lf 102265185853586) (lf 102265185853586)) (node (lf 105016045559963) (lf 139646433181750) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 7010483402019495477262) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522863) (lf 118761215164496) (lf 3522863) (lf 3522863)))) (node (node (node (lf 303109) (lf 3506539) (lf 303109) (lf 303109)) (node (lf 810740302977712260) (lf 9371783745845017919518) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023109831) (lf 126458199326806) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693613) (lf 6493974572352735019030) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723237347941498886) (lf 12080021509) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 15435874348) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967751) (lf 117655261102166) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523817079) (lf 6789149504627947126816) (lf 8523817079) (lf 8523817079))) (node (node (lf 98966046916740) (lf 125353251864660) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568025198314593337380) (lf 123157382692916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 91268860657676) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 7674728336952530599984) (lf 3260681) (lf 3260681))) (node (node (lf 10478020865789331144716) (lf 13825064988) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860077) (lf 136351925076026) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497435301) (lf 114358739402766) (lf 130307497435301) (lf 130307497435301)) (lf 3473723))) (node (node (node (lf 598041) (lf 3408249) (lf 598041) (lf 598041)) (node (lf 1035923583082487942) (lf 8486430102297896402974) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 138553498501216) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 8560117995003019984918) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 8926216246) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 123152819290156) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434513) (lf 1144040757645934694) (lf 62127843434513) (lf 62127843434513)) (node (lf 2039929) (lf 7969840204539308245024) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 10603446300) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 12482723894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865689) (lf 103363488743436) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 118759604551736) (lf 3211543) (lf 3211543))) (node (node (lf 88521357615247) (lf 113255335444508) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 102262098264122) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365787996358) (lf 7969687075554907602964) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3539277))) (node (node (node (lf 7379454317793767374980) (lf 3408255) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 1116979577060278302) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 139654889193596) (lf 6107521035) (lf 6107521035)) (node (lf 974965) (lf 7674566195271317061658) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 13690830853) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 117659421818926) (lf 26941189365801) (lf 26941189365801)) (node (lf 8265082710607389065360) (lf 7969660049559096819724) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1121531562716496056) (lf 7010591500505180471332) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416393365) (lf 7516553244) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 17046683702) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570648) (lf 81373390077966) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3195173) (lf 1556542) (lf 3195173) (lf 3195173))) (node (node (lf 18144022470681) (lf 138546787336220) (lf 18144022470681) (lf 18144022470681)) (node (lf 13356277955) (lf 13690896460) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 6936723450620822208532) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 10603642910) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 14362001492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941675) (lf 104463537258516) (lf 1941675) (lf 1941675))) (node (node (lf 81000833945388945089052676) (lf 102263507337260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 126450682740780) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432077) (lf 1117010363385823316) (lf 14027432077) (lf 14027432077)) (node (lf 8389566549) (lf 107762474844186) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 1089648) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 9298194936729743179822) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 7674566187574735667212) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114775742) (lf 114360350015526) (lf 17114775742) (lf 17114775742))) (node (node (lf 18143888236565) (lf 139646432886812) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 136347495825462) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272273) (lf 7305658328797149446158) (lf 15101272273) (lf 15101272273)) (node (lf 3424565) (lf 127557845188696) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1351813) (lf 3408241) (lf 1351813) (lf 1351813)) (node (lf 1026919682362613892) (lf 117658348077086) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489772093574) (lf 139652339056726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980484325) (lf 87970996813846) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938927759) (lf 1026919680013271092) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 17046683692) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 1135024762163953750) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523800679) (lf 6936768493214165762080) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447049751) (lf 136348368306266) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447603) (lf 136351522422836) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 7231916387398939181068) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 114361021104176) (lf 3195149) (lf 3195149))) (node (node (lf 18144022454287) (lf 15033171996) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 7896125300132025040954) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099005867796758692) (lf 127552879132686) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3547567))) (node (node (node (lf 1384583) (lf 3506553) (lf 1384583) (lf 1384583)) (node (lf 3288670247) (lf 963857187447930910) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 136354743648356) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 104463671476246) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 136348368306230) (lf 2214731789) (lf 2214731789)) (node (lf 105015105904783) (lf 11677384750) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192721) (lf 7674485122781442850828) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872496543863466164280) (lf 104464342564896) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893719) (lf 963857187447488540) (lf 5972893719) (lf 5972893719)) (node (lf 31339772796951) (lf 1116994970222805046) (lf 31339772796951) (lf 31339772796951)) (node (lf 103972048106303450790821912) (lf 104463000387596) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326231) (lf 108864268189756) (lf 3326231) (lf 3326231))) (node (node (lf 105014166282383) (lf 113257214492700) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672799) (lf 8412679170193105797178) (lf 69823216672799) (lf 69823216672799)) (node (lf 1908841) (lf 6789122476433113088020) (lf 1908841) (lf 1908841)) (lf 3457359))) (node (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 12416589993) (lf 9150611968144450551838) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 963883575726997582) (lf 13893198019) (lf 13893198019)) (node (lf 974899) (lf 90170288537626) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252850316) (lf 13825515598) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695688721) (lf 126455514972206) (lf 62125695688721) (lf 62125695688721)) (node (lf 1008921229187940496) (lf 5903633720499123699724) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1711436585663037500) (lf 108862657576996) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14564139161) (lf 11677319196) (lf 14564139161) (lf 14564139161)) (node (lf 136351858458792) (lf 1008919572671742006) (lf 136351858458792) (lf 136351858458792)) (node (lf 190221619183690) (lf 6124994650483552600078) (lf 190221619183690) (lf 190221619183690)) (node (lf 3309863) (lf 108864805060676) (lf 3309863) (lf 3309863))) (node (node (lf 10625473221738958618640) (lf 1117018059967332380) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 125358016593996) (lf 14161600707) (lf 14161600707)) (node (lf 136904835899593) (lf 7010555462912068419604) (lf 136904835899593) (lf 136904835899593)) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 123705863954577) (lf 139646433361948) (lf 123705863954577) (lf 123705863954577)) (node (lf 55530505183301) (lf 139651667968076) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117020816129196200) (lf 6936804515414115024916) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624254603) (lf 98965106622492) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 1144001175227334686) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 963883575995449422) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007219) (lf 101165404979226) (lf 2007219) (lf 2007219))) (node (node (lf 5570207763) (lf 1106004) (lf 5570207763) (lf 5570207763)) (node (lf 11879694504) (lf 927837186387722286) (lf 11879694504) (lf 11879694504)) (node (lf 6107586627) (lf 6789095450437302304780) (lf 6107586627) (lf 6107586627)) (node (lf 16980484285) (lf 6936768496512700645414) (lf 16980484285) (lf 16980484285))) (node (node (lf 50031738724379) (lf 1135002771930857500) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455804051498) (lf 117653784674358) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16980385997) (lf 82472901722126) (lf 16980385997) (lf 16980385997)) (node (lf 3506477) (lf 114362497499206) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 86867458834462) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 917588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1212436) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 125353251864620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90671650296583557193433100) (lf 13690830892) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1695823) (lf 123152819290196) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 118757591285786) (lf 16980582645) (lf 16980582645))) (node (node (lf 46732801187861) (lf 16912523388) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286643) (lf 102266661453876) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 6493992581253686394892) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 8560118009296671146032) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025421) (lf 963872580610506780) (lf 33537051025421) (lf 33537051025421)) (node (lf 846779546229620890) (lf 12482936890) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876069) (lf 101164599672846) (lf 1876069) (lf 1876069)) (lf 3211577))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 10604118046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 16643981402) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 91269531746326) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198828687) (lf 1089590) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 1135020364117164076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416623758) (lf 126451354222682) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7986667575) (lf 96767761055776) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171548823) (lf 1144039658738401380) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447573) (lf 98963563380788) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 96766418878476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244303) (lf 1441840) (lf 3244303) (lf 3244303))) (node (node (lf 17044242358287) (lf 16912449564) (lf 17044242358287) (lf 17044242358287)) (node (lf 16912982202) (lf 927843783860142138) (lf 16912982202) (lf 16912982202)) (node (lf 13208400242012120989734) (lf 82473304375316) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3211591))) (node (node (node (lf 1646725) (lf 3416479) (lf 1646725) (lf 1646725)) (node (lf 7046766629) (lf 1144001175227105310) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 138553901154406) (lf 15638077641) (lf 15638077641)) (node (lf 62129856716849) (lf 118757322850326) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 927843786745823290) (lf 5436219409) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 102266258800686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573325) (lf 6051198665889813790732) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905641238745) (lf 114359947362336) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5972959257) (lf 1116979577059786780) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 737334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509721) (lf 114358605185036) (lf 123709622509721) (lf 123709622509721)) (node (lf 3490077) (lf 127555966140476) (lf 3490077) (lf 3490077))) (node (node (lf 7010483411371519295630) (lf 117653784674332) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551768223) (lf 102262098313274) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243881) (lf 87970862596116) (lf 62129454243881) (lf 62129454243881)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 123156108132496) (lf 86867458752542) (lf 123156108132496) (lf 123156108132496)) (node (lf 97926681079912863791333380) (lf 123159127523406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 7010609506107596963860) (lf 892971) (lf 892971))) (node (node (lf 11476885643) (lf 1089564) (lf 11476885643) (lf 11476885643)) (node (lf 11745452195) (lf 11677319212) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531337228) (lf 1008919573745631310) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 135256306499762) (lf 7231979445490303877146) (lf 135256306499762) (lf 135256306499762))) (node (node (lf 10403094675) (lf 1089626) (lf 10403094675) (lf 10403094675)) (node (lf 11879645328) (lf 9298086850338686091310) (lf 11879645328) (lf 11879645328)) (node (lf 48933972369477) (lf 7969687071156861091852) (lf 48933972369477) (lf 48933972369477)) (node (lf 1720444884563640382) (lf 8560118003799113007142) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 102815008776331) (lf 113254932594716) (lf 102815008776331) (lf 102815008776331)) (node (lf 11584834533905444192282) (lf 1144031961552699446) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2064588) (lf 84671925010446) (lf 2064588) (lf 2064588)) (node (lf 3440943) (lf 1622086) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608580) (lf 8264979101420431556638) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118211393151171) (lf 14362034262) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194605) (lf 7010456384819777716246) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863667727) (lf 11678048302) (lf 43433863667727) (lf 43433863667727)) (node (lf 90673421238057828838834188) (lf 737324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551566) (lf 136347495825492) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980549813) (lf 7674584212968361459744) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 1135019265209892940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286613) (lf 12080283700) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419007622332438) (lf 6494001588452941152268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 7969849220534656024624) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 1135009369000722460) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 125356808634426) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134568226422339960868) (lf 107761669537806) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3506547) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 918821191442595870) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 126458870415456) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 96767089967126) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574581174406) (lf 8926167094) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 139646433132588) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 9298194964217533874272) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783975) (lf 101165807632416) (lf 17114783975) (lf 17114783975))) (node (node (lf 963853893275631750) (lf 1144050653720461432) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 1026919678603984948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 7010609501709550452748) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 107764488110136) (lf 3227925) (lf 3227925))) (node (node (lf 10551816850933027127318) (lf 112157702848540) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 34638576148511) (lf 9371873833230728282170) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805324288167) (lf 6936669407425293664276) (lf 135805324288167) (lf 135805324288167)) (lf 3440973))) (node (node (node (lf 1384601) (lf 3539325) (lf 1384601) (lf 1384601)) (node (lf 11342766245) (lf 1026907583170691102) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 17046683760) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992464) (lf 6493974574551758274586) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 1026922978548154426) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 112161863598126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085556937) (lf 7010429357724455305228) (lf 123709085556937) (lf 123709085556937)) (node (lf 1121531563521933496) (lf 127554087092256) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416393367) (lf 102258474057756) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 917558) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930329) (lf 1146892) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211553) (lf 118760007204926) (lf 3211553) (lf 3211553))) (node (node (lf 855771900802154638) (lf 1135024762163740700) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139650795946142) (lf 9371972912422530613306) (lf 139650795946142) (lf 139650795946142)) (node (lf 66527500738633) (lf 7674584206371291693076) (lf 66527500738633) (lf 66527500738633)) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 810734800385507358) (lf 2885984291) (lf 2885984291)) (node (lf 918844288368394372) (lf 136353267253326) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1630363545496010794) (lf 8560136008302017871892) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 24740957921293) (lf 10604290078) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550758539) (lf 5637586988) (lf 12550758539) (lf 12550758539)) (node (lf 14027432133) (lf 1135020364117442638) (lf 14027432133) (lf 14027432133)) (node (lf 8121131093) (lf 7674728324857902694426) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013723795) (lf 15435874309) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 95665028546606) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623812) (lf 6789122472035066576908) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204310388927) (lf 104464745218086) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102265185853578) (lf 125351036895260) (lf 102265185853578) (lf 102265185853578)) (node (lf 103916399648923) (lf 1135030259721961526) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520556769360) (lf 7674566188674247294990) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211569) (lf 1704016) (lf 3211569) (lf 3211569)))) (node (node (node (lf 565253) (lf 3539307) (lf 565253) (lf 565253)) (node (lf 1026913085091496068) (lf 112160789856286) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7896134315035445444742) (lf 14362214486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 6789122477532624715798) (lf 8389501005) (lf 8389501005))) (node (node (lf 87420906365067) (lf 12080685108) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189349391) (lf 917548) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 1008923971792142422) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147495) (lf 6936723457217891975200) (lf 8121147495) (lf 8121147495))) (node (node (lf 98966248267908) (lf 126450682986503) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025198314593337364) (lf 125356405981236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 6789194529629104635916) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 8560172052492199690288) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799912972) (lf 688156) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008067021611204) (lf 118756785979406) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3506491))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1035923583015338118) (lf 927828392173748254) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 139653010145376) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 101165136543766) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 125353251864630) (lf 2214731791) (lf 2214731791)) (node (lf 131404458762415) (lf 1135030259721961516) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 5460875833932270125068) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528440164409) (lf 103364830920736) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1677910037) (lf 918821190502694940) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 102260219002934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769417) (lf 8560136003903971360780) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 1507384) (lf 3227927) (lf 3227927))) (node (node (lf 105014166282395) (lf 963883575726948380) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705567) (lf 1116994970223018042) (lf 69823216705567) (lf 69823216705567)) (node (lf 1108016365787996326) (lf 84672327663636) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3359055))) (node (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 11879653541) (lf 1144001175227154462) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 927853680941187148) (lf 13893214411) (lf 13893214411)) (node (lf 958547) (lf 7969714100451206758426) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 13691297868) (lf 11879587985) (lf 11879587985)) (node (lf 26941189365777) (lf 11677679662) (lf 26941189365777) (lf 26941189365777)) (node (lf 941365585509941392) (lf 81373255860236) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1121530463204868280) (lf 101166076067876) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563877013) (lf 136347495268380) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280873) (lf 113255335444534) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117012018962432152) (lf 81373390077966) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227941) (lf 127556100358206) (lf 3227941) (lf 3227941))) (node (node (lf 53328528793629) (lf 139646433181724) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 117661435084876) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 91269397528596) (lf 136904835916005) (lf 136904835916005)) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 918821190502891550) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649892996) (lf 737364) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958091) (lf 107762072190996) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 360453) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 12482723884) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480325) (lf 1144031961552699476) (lf 15906480325) (lf 15906480325)) (node (lf 8389566517) (lf 108861986488346) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 917511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1135002771931398190) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486509076) (lf 7969714092754625363980) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114710206) (lf 118758396592166) (lf 17114710206) (lf 17114710206))) (node (node (lf 18143888236557) (lf 12482723868) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 138546787516470) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 7674593210272011567118) (lf 15101272225) (lf 15101272225)) (node (lf 3473717) (lf 1900648) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 10603937822) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 15033172058) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 87970996813846) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124972175) (lf 98964972896308) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123601455) (lf 112156226453548) (lf 61027123601455) (lf 61027123601455)) (node (lf 1071971074416656582) (lf 1144031961552912470) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523800663) (lf 7010555469509138186272) (lf 8523800663) (lf 8523800663))) (node (node (lf 84022336846697872777953286) (lf 1035953267547095140) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068102) (lf 7305703363693911605260) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244301) (lf 8560226095687728234544) (lf 3244301) (lf 3244301))) (node (node (lf 34636831121435) (lf 15301640220) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570745373) (lf 918836584605384762) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008066820014244) (lf 5903633724897170210836) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195205))) (node (node (node (lf 1646727) (lf 3187075) (lf 1646727) (lf 1646727)) (node (lf 3825541159) (lf 1035914782559600670) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 138553766936676) (lf 14027399365) (lf 14027399365)) (node (lf 17114718415) (lf 107762206408726) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 139646903238710) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 927837185984872494) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553310987325458780586000) (lf 78074720927756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13872496543863466033208) (lf 104464342564896) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214797333) (lf 86867458637852) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930791) (lf 13690830902) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 7674728317161321299980) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3162395) (lf 114361826410556) (lf 3162395) (lf 3162395))) (node (node (lf 87421577519247) (lf 117653516222492) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216607263) (lf 963872582355566650) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243941) (lf 6936696429023057936404) (lf 62129454243941) (lf 62129454243941)) (lf 3490127))) (node (node (node (lf 5033385995) (lf 8925921287) (lf 5033385995) (lf 5033385995)) (node (lf 15637815465) (lf 9371972897029367824414) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 113255738146894) (lf 13893197963) (lf 13893197963)) (node (lf 679987) (lf 91269800181786) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 13825531982) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 11677859886) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 82472767504396) (lf 1728595) (lf 1728595)) (node (lf 208915598835772) (lf 114360215797796) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1269787) (lf 927837185984806940) (lf 1269787) (lf 1269787)) (node (lf 136351858458776) (lf 1135020364117164086) (lf 136351858458776) (lf 136351858458776)) (node (lf 190221619183642) (lf 6936651389728249266190) (lf 190221619183642) (lf 190221619183642)) (node (lf 3375405) (lf 8560226106682844512324) (lf 3375405) (lf 3375405))) (node (node (lf 87046200935750735069642768) (lf 126451354222620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 126457528238156) (lf 14161633475) (lf 14161633475)) (node (lf 136904835899561) (lf 7674638249566820237332) (lf 136904835899561) (lf 136904835899561)) (lf 3277145))))) (node (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 88521290481808) (lf 1144050653250650140) (lf 88521290481808) (lf 88521290481808)) (node (lf 55531042054213) (lf 13825114190) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117020815994978472) (lf 7231952420594004721684) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10403045515) (lf 8925921308) (lf 10403045515) (lf 10403045515)) (node (lf 3959791659) (lf 9298275992726942973982) (lf 3959791659) (lf 3959791659)) (node (lf 12248998395249496195084) (lf 963883577471844430) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023635) (lf 101165404979226) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 14362001413) (lf 1812127763) (lf 1812127763)) (node (lf 97318457376912) (lf 8486430111093989425198) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 6936669403027247153164) (lf 14430134467) (lf 14430134467)) (node (lf 139104597409980) (lf 8560081975002093977638) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 50031738740763) (lf 12080021532) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 1035945568885194806) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16913268940) (lf 5903651735997144842254) (lf 16913268940) (lf 16913268940)) (node (lf 3522861) (lf 8560226107782356140102) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1008893184392478750) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 16643981396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 127553281785876) (lf 7584194661) (lf 7584194661))) (node (node (lf 112159649513604) (lf 837765197128482862) (lf 112159649513604) (lf 112159649513604)) (node (lf 90673421238059478307651620) (lf 13825065004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 125351842578516) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712114405) (lf 127553684439066) (lf 16712114405) (lf 16712114405))) (node (node (lf 83417800140907063963435012) (lf 16912449543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638579237) (lf 837768494254080052) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419557713788998) (lf 7231862344203410636812) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3514795) (lf 101166881374256) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 102260621656092) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 117660227125306) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 103363622961166) (lf 57731139018789) (lf 57731139018789)) (lf 3227961))) (node (node (node (lf 1171591) (lf 3391859) (lf 1171591) (lf 1171591)) (node (lf 96218610196643) (lf 136350046027806) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028807) (lf 16912449626) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 6789194535126662774806) (lf 7584211023) (lf 7584211023))) (node (node (lf 6420178585566483398790) (lf 442375) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 1144027563506122796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071970524325265550) (lf 138546787516506) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114800375) (lf 96767761055776) (lf 17114800375) (lf 17114800375))) (node (node (lf 118208171532435) (lf 126452763590758) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025301) (lf 1116991671688134708) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 6936804511016068513804) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 127555160834096) (lf 3260687) (lf 3260687))) (node (node (lf 34636696870935) (lf 17046683676) (lf 34636696870935) (lf 34636696870935)) (node (lf 16912982196) (lf 8265069188806141919290) (lf 16912982196) (lf 16912982196)) (node (lf 131407277777095) (lf 5903651739295679725588) (lf 131407277777095) (lf 131407277777095)) (lf 3260743))) (node (node (node (lf 1253521) (lf 3441021) (lf 1253521) (lf 1253521)) (node (lf 3825606697) (lf 963857187716382750) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 139653412798566) (lf 15638143177) (lf 15638143177)) (node (lf 62129722695761) (lf 127553416003606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956877) (lf 102263507550266) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 7600896323561772761134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858316945) (lf 6493920523659648335884) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905641107641) (lf 118757993938976) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5973155865) (lf 1134993975837704220) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855638) (lf 15033172022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 114358605185036) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522845) (lf 108864402407486) (lf 3522845) (lf 3522845))) (node (node (lf 720663361889681550) (lf 1026938369496236060) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015844126878) (lf 1116994970223067194) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642341) (lf 8560009907512451268628) (lf 66528037642341) (lf 66528037642341)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 95668115193886) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681115941660810297348) (lf 125358150811726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909387) (lf 7231970434992514236436) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 229383) (lf 13624369291) (lf 13624369291)) (node (lf 12550791339) (lf 12080021548) (lf 12550791339) (lf 12550791339)) (node (lf 14027432139) (lf 9298167932724164952142) (lf 14027432139) (lf 14027432139)) (node (lf 2007157) (lf 7674701303260138422298) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 15033171973) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 963865983540953134) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 84671790792716) (lf 48933972369429) (lf 48933972369429)) (node (lf 210015244697662) (lf 101166210285606) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 837756402512576650) (lf 5637586972) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559987) (lf 126450683035702) (lf 105016045559987) (lf 105016045559987)) (node (lf 16913268940) (lf 84671925010446) (lf 16913268940) (lf 16913268940)) (node (lf 3457327) (lf 127556637229126) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3391851) (lf 106501) (lf 106501)) (node (lf 125906229436579) (lf 837756399626174494) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486173379) (lf 123159664394326) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501029) (lf 84672461881366) (lf 8389501029) (lf 8389501029))) (node (node (lf 81604190059559036492267526) (lf 95663149137925) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238059478307602444) (lf 15033172012) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920480632667160590) (lf 139646433362004) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16443547829) (lf 90170691190816) (lf 16443547829) (lf 16443547829))) (node (node (lf 83572884127876) (lf 113255335444487) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 6936723446222775697420) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 104465416306736) (lf 3211529) (lf 3211529))) (node (node (lf 10478020867438799962132) (lf 1144016568389681180) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860085) (lf 126456320278586) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604257418382180388) (lf 108861181181966) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391803))) (node (node (node (lf 204817) (lf 3252619) (lf 204817) (lf 204817)) (node (lf 8486285992611741450374) (lf 7896134291938117009438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 15033303136) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 7674674279463350894614) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574514024582) (lf 117653515976709) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155303) (lf 7516930092) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434569) (lf 1135030259722092640) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783959) (lf 7010609512704666730528) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191877664902) (lf 783713199668314140) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424759956) (lf 9150611980239078457396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769429) (lf 7231970430594467725324) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077))) (node (node (lf 10551816850382935736334) (lf 1117004865827602460) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 69823216705591) (lf 963872580610719802) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 7010456383720266088468) (lf 128108608413863) (lf 128108608413863)) (lf 3457357))) (node (node (node (lf 1646745) (lf 3359103) (lf 1646745) (lf 1646745)) (node (lf 11879653543) (lf 1035914782559649822) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 138555109113976) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992432) (lf 6936696432321592819738) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 102263507779642) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 113261375242286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 7231790286609372577804) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531563521802424) (lf 7010555471708161441828) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563877015) (lf 360476) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 16643981366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454570696) (lf 127552744914956) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244321) (lf 118760007204926) (lf 3244321) (lf 3244321))) (node (node (lf 855771350710796430) (lf 7516930076) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1597507) (lf 1144016568390123578) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 90169885884436) (lf 66527500738601) (lf 66527500738601)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 810734801861902366) (lf 3422855203) (lf 3422855203)) (node (lf 8412634141899923931268) (lf 138552290541646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958125) (lf 103364025614356) (lf 1958125) (lf 1958125))) (node (node (lf 42334217805837) (lf 10603446279) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 117653515976748) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 117653784674388) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121131061) (lf 107762474844186) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 15436128358) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 1008901981559586862) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 6936696424625011425292) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114775790) (lf 108862791794726) (lf 17114775790) (lf 17114775790))) (node (node (lf 102264984453258) (lf 7516635164) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 1144037459110920246) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556769312) (lf 87970459942926) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260721) (lf 127557308317776) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 8412526037914533249156) (lf 113260301500446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 136353804124246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 7010483406417541988374) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387275) (lf 98964972666932) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637904994343) (lf 16643981356) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 9298167937122211463254) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147479) (lf 7305658338692754096160) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 8926396500) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 126455917625396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 6936768482219049484300) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 107763951239216) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 14362001436) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 139650460008506) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008067021611172) (lf 118756785979406) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3522875))) (node (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 1384489) (lf 9150512888952648220702) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 126459138850916) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 103364159832086) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 126452763508790) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 126451354222636) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 5903597691702104670220) (lf 62128917192781) (lf 62128917192781)) (node (lf 66527500640313) (lf 8560136014899087638560) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797335) (lf 927828389891653660) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930803) (lf 1008908577555300406) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526963769369) (lf 103363488743436) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 127555697705016) (lf 3277079) (lf 3277079))) (node (node (lf 88521357582479) (lf 113255738097692) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638307647519) (lf 1144016568389894202) (lf 34638307647519) (lf 34638307647519)) (node (lf 1108013067185733798) (lf 84672327663636) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3408207))) (node (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 12416524453) (lf 9371954882630858309662) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 9371873843126332932172) (lf 13758980291) (lf 13758980291)) (node (lf 958515) (lf 87971265249306) (lf 958515) (lf 958515))) (node (node (lf 14027071633) (lf 13690830855) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688749) (lf 123156980039726) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322190992) (lf 8559955859918876213260) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2072701) (lf 103365099356196) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 139646432804892) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280857) (lf 963883575726948406) (lf 136901614280857) (lf 136901614280857)) (node (lf 9150593986187843141784) (lf 5682272792713718054926) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3227943) (lf 7674737355146901635140) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777241) (lf 1035953265466703900) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 13690945612) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915977) (lf 6789194534027151147028) (lf 136904835915977) (lf 136904835915977)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3506533) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 927828389891850270) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 15033172052) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 108861583835156) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017453136398098436) (lf 1089580) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 102260219002924) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 7516930132) (lf 13758931085) (lf 13758931085)) (node (lf 7852564565) (lf 108861986488346) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 16643981317) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 12080037940) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 87970325725196) (lf 1761367) (lf 1761367)) (node (lf 140204243271870) (lf 118758396592166) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 33537319477275) (lf 918836583665713180) (lf 33537319477275) (lf 33537319477275)) (node (lf 855787295844221098) (lf 139646433361974) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101206689) (lf 91268994875406) (lf 15101206689) (lf 15101206689)) (lf 3424567))) (node (node (node (lf 122887) (lf 3457393) (lf 122887) (lf 122887)) (node (lf 56628003282983) (lf 123155906297886) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 15301640282) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 90170020102166) (lf 16980484301) (lf 16980484301))) (node (node (lf 113811198713999) (lf 1116991672560844852) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770711055) (lf 1135019264605519916) (lf 34637770711055) (lf 34637770711055)) (node (lf 936862535504150670) (lf 123152819290202) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523800631) (lf 7231916398394055458848) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517438318590189256710) (lf 1117018060839911524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 139650057355316) (lf 103915996995749) (lf 103915996995749)) (node (lf 972895731106496662) (lf 7674638245168773726220) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260685) (lf 114361021104176) (lf 3260685) (lf 3260685))) (node (node (lf 18144022421519) (lf 15435874332) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 9371864826031473524794) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 6789077440436839301140) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 1187973) (lf 3219847) (lf 1187973) (lf 1187973)) (node (lf 7046766631) (lf 86868935475230) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 139653278580836) (lf 14564270277) (lf 14564270277)) (node (lf 17114718383) (lf 108861718052886) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 12482723845) (lf 5435957261) (lf 5435957261)) (node (lf 131404458746023) (lf 95663149203502) (lf 131404458746023) (lf 131404458746023)) (node (lf 101553901283135817486237712) (lf 78074720927756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905775456473) (lf 107762877497376) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825410069) (lf 1008893184392282140) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 13825065014) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297449857048) (lf 8560172032700990390284) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3375389) (lf 118759872987196) (lf 3375389) (lf 3375389))) (node (node (lf 105014032031895) (lf 6040485916) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911243935) (lf 9150548933142830039098) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500755045) (lf 7010483405318030360596) (lf 66527500755045) (lf 66527500755045)) (lf 3211601))) (node (node (node (lf 9597722763) (lf 86863432089607) (lf 9597722763) (lf 9597722763)) (node (lf 15637881001) (lf 1035914783230836766) (lf 15637881001) (lf 15637881001)) (node (lf 927853687049044106) (lf 1035941170838667342) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1666396741098422322) (lf 6789194537325686030362) (lf 1666396741098422322) (lf 1666396741098422322))) (node (node (lf 1543675923) (lf 688133) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 136351119769646) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 82472767504396) (lf 5839167571) (lf 5839167571)) (node (lf 208915598770236) (lf 118758262374436) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 32437673631771) (lf 963865983540641820) (lf 32437673631771) (lf 32437673631771)) (node (lf 136351858360472) (lf 6040485942) (lf 136351858360472) (lf 136351858360472)) (node (lf 190221619118106) (lf 7010438366023221690382) (lf 190221619118106) (lf 190221619118106)) (node (lf 3391789) (lf 118760409858116) (lf 3391789) (lf 3391789))) (node (node (lf 10625756950164884619280) (lf 1117019159478976540) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 945866985711370435) (lf 13691125836) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1117020816129425608) (lf 7969786154746709934100) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p30742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fa884c1fd0ff344243aa455f8abe04a43fc874b90be1d2a2afc44b0abd4446882872e84031dbc100510f81fe04fa816c16f02911cee816873a8f3f215c3cf510d8d42212642b88490cfd442e3b5874190ba1d023fdc7fb2213213c3b75101a2022ed2883c8270f651f7e3ef910590be1cea881c17901ea01ca880c3cf16e143fe07b8072a1fb1cec42f8752a1f71f9c28c50f98ee61cba399c0550e661ff24a2c731109e1f823bac84f0ee9250e4a1894500e543de0768072a1eb05ec03941958c221c4a0c9c195003e064a879c15902ce14a2878cfa50d3643be30586f8a1db0e24875c7b70b0543a618f831d20e5421632f9084a1cf0c540c38fbd0afa1ede3db87bb10111c6636686570e3143961e7909ca1c716647ebcfd70ffd431636290c48fe7215c3f9482f8c8e133430a882f09511f7640a87dc9ff306147fc50e18f761eda86fc7a1104f210441350dd879e412286dc4330ba5436643787ad21af1c3433d8384a1ab203c2cb50d39fbe2182868c5030af5433e07c84fb219b01c418650cb90ca203a3eac8710fa943261518d38a18f1aec325870aa18b04ec1b450c388421702834c81320d13f5631c80971fa9430604b8409091542fe2308072a17b06243b5875d90ba1d7285dc77121731ccc02a50b78ede1e9e42787a6905f20bc43287d68f57202c3d550b58a0614a2859c3e10e391cae395877ca1631914850504ba0961c2a857c6450e1520c64188614a15b1b3c38b47238e46218a825c86f10e61cac39188611002412c855c60b0dfd416e236863520b542a61478622a14f0a3c1f0865f0e3e1a241d350a5818a130a850c813214241a2848d0910fe5428e14783e10cbe0e7c344871ea1431ffc385872b0ce6218437c509f90e21ffa834c57f0afa183c834509d8d7e1c3a409c86f10e61cac391886110024272393c727102542762bf857d0c16426e33a86f8a133044c0a850978c8a1afc38550958a9214a22b9c637210e1c2a2b7c56f00de15ca184c3e30e3d0c1618480690609150e1ec908c848f091c177453f8a861a1c29f50938ca61afc1ec870ca123215c43a508f88fa11ec015508d8df21e4c845c6bb0c961c32844c65908661b442ec50878f261bfa842c3e10e31420e139826d0b6d20b6395882d0c29420630a82c3105e21943c5507f8e021854430887110591e163e888150f09201e3938806a0fb41e437c907b90c21cac3ff886f1f8941e623786510ce619d4385907789ee15ea83ac865100141ce23c8477005541c638584f789ee2002837c02703210ff604783fd023600aa836c5dd0b8541ae4128874a0d319e438550678d7a1c2a3e7c8410f9d419631684cd08d6418e04b8488a0c319bc82fc86310ca20ea82ec20d10711e2631690510cde1e244388838a0b721cc391880110de1cac43086f90cea15ea82cc6450e19415e355863b0b6d415676e8e1b034e356a829c0c5051e0f7c1754793a07221ba394c7290f251e363c6882590ae2092828c28505ee0b0a1bec37d0c29413e21085c4a09b185440288411061412e2bd86750df9412618a8384a08f13441648613095941161449043862a0e32820c4ff0a4d40fe2bd8489207b1ffc43887caa0771ffc81cc87110c11e3e420878ea06f093432d8250a06b0dc402a87a90e6720dc399503387e610da1aac03b04da086411b434b86961a141aa503181ea0842817c74b205b217c3b6411181b607ea087c111021e1a32815c317073d40a601c86a90269409e2e7845b2025409610c8234a04701341fc84750869408631e8602a03f196480ec4750c45404e0259012a037012c1388072825b0434096501987ce197c1f5501784ce0dba80ac10d02e604b23cac7950601404e1288029087140460bb8206a01f013422d8072a01b3bb43358ee4a0170d0c1bc40a3806e028a804c67b0c2a170c417886510451e563ca877390be1dca801c04b200540161369004a00f05dc107500580960864128500384a200640394001801a000c000805508461cb43e1c85d0f85400627680729fff3fec2bf83870ffe19dc7fec72b10c21c027fdc7ad0f6a1cac3938861100e15f42bf86750c161c027fcc38b0cfa16027fbc227076e1c927fac63b0d561c1a7f9c6bf07b61c4a7f8c46500e53fb67f687011fdf2184422c72b108a19fa7f6c60d0cfe0e147f5c84910ae1ec27f4c10b02651c96204869f012e16bc40d87250f021f34156861309153f9e03385709fcb1f4430a872710653f8e27f85490a4d3f8633084c69fbf21c43d64fdd871a3f6e7db870c9fb33eec2ca4fd790e2203227bc72310e513c6278806b09ed3f56265846b09113f4e216802a855b18e41564fb38d4218cc7d94fd18c7e16227e7c31706a53f363ff850108121cac3f385149f9707a416981e69f9315242ca4fc78eaa213c3a24fc58ca211bc38586790af53f0e1ea817f1f830ec414383889f7f117c3754fbd830e0e327ddc20d10193ee634e863707721bea7dbc8730f5f21943d742ad812e0ab27dac31307093ece11385ae9f6311843024faf8ffe2004395872310c221cc7d6c6f90c121c2a7d5c54f0db90df6432882e86f70df4036837a9f531a4431a86fa9f4f0c741284fa58a0215ea7d1c3f308aa1a9c20c4fa1830e0e22106c87110dd082e105806704193e7e235842109511806033806d061917fe2ff80710c01) (ReplayFast.packedGroup 6 0x21ca8eac28f05dd474e1b5834ca3a3201c33f51a18c7646828d6c4092359473e04380c6a39b1a948bd84670ddd472e3918852a393044c8e3c16d0291471627585a2a38744dc0138436a38309fc30151bf8d26177c36d51bd84fe181286ac54921e243528ddc27b06f146e62378503104620a483a87dd0fee160c25781c50a5946de281854b1f4a46d629391b38fe6200a8d8c28f073d217e113885ea35f021c06750e78c62439a8d6d17510c946ae439907510c946a67fc8f9ca34f18dc37d50f1a0ea1c8c87851a58c7616d28d1c7510e41468635585b4a21f1b2c03685690de6443c377519f810e03228cec4e508ea12f28cdc65f23331b1c38b51978cbe42b28cac65f0e39464e2d485150fde207a8c8c6350df1463e34886352302463681d86f8a31703b406651898fb620128c3c63f0e0d461632e90aca307153c2ca51818a0645fe236857aa0ff0a241da907ea2fb36640e08d84a2f71a94376517984fa180a8bbc46f0af545d628a91738fd6200a8b8c437004e05228b7c113029144e634a854f0db144de29f853d0a120522887c6a70c05439e20485a8a1871b1c828c65d0e2d41163ec90358fe6149a805c285106112fe30e84be9ff33d5436b8f989f3f0fcc21c4d0782c640d2438c54b0db121962368fa490bf1a8489b482f88d620ba045c0470115215e2368ff890ab0f34873478985ee1e22427c6c121851c9631c8724909b19347cf484b8d0e44e2420c1a91a0d20fe020910e906f05b41bc48358c924142123c28d048d20ce1e59044904309dc805481981e20c32093c031024d08ae019822a845300cc114440d806a1032205c0350815103e01a840e813b00bc04e4099805e026204dc02f0135027e017809e827f010409f41418082050209ec041027902be01f80ae816700fc05940b1807e02c2122c0430489090e0218242825700c4095422d806608b2094c031025110960228424884f01142134423808a108a3bfc8650efd1fa643287e8902b219440c47e390e220823bcc8370ef11cfe41b873e8f2f20dc3cb4747906e1d1a3e3c8370fc51efe41b87c68027213c00947bb909e1efa3bbc84f0eed1d5642787548e9b213c3a647a38f761e8a3c3c7bb0f0d1da63dd87688ecf1eec3b347f7902a1fda3f7c8150fdd1f4640a87d08ecb20543b24831908220c240dc841107d202e42b88548f37215c3cd47eb90ae1faa3e0c85710351ee63dc87c08fcb1ee43f247c98f721f223bdc80b0ef51ef642f87bc8cff213433f4737909619fa30ac8350c291cd6419861480ab1cdc02a472f8e6a0152396c72f00a91c86396805480271c84009506d8c8641b2400c3d5030e0e1c33e83890c2619ec308871310e6219440085829fef18e47fb515b809a456a8acc04722b140b6024902ca167197c8595037809640da8b6c0f1014540ce0269032a0a719848295099809242628b5c65120cd40961369024a02b00e480a502784e6409a096c0390259457604080a2849b012c126424f8096093a128c04b04a1095602582548873013421c443d809a10f221bc04d086d10d602684348877013421d42538096094a11ac03b04693e9e0258fa6814f00dc05340a5806e0292099c039026504be01c812e8197011c06540cf808e033a7f4c0391fd1052e024814a829b01240a64151809205420a7c049029d033602380cc818f011c06340c9808e0322054c037015104c601c8130829301240a44135807204d2119c03b046508ee01d823a846f00ec11b4239807608e220bc03d082d105601e8414883700f420d4419807a106220ec03d08393e8e023915c9a5700f47d1429d85420a74695408b818e02240458622a2d30154093874b0e5d459e6dd81bb1d5545966358b0105ee2ae267dccfb1b7a06847145163852a0a4c34691618a0e1424015455f82c200d42af515f8c96170a8aec0ed096245628adc3f9086d456604580c8a2af1a9c2db86ed04ee450a8aac39d0c45454e3198227054d0fee1fd9151809a14fa8a7cdab05723c528a6c6a71f7e16d28a5ce83229306746a24b1b8d96150434186ee8deb194c3258b1a87f71b2c29f854107f610da379c6f30d021bd2060c47d018202428a3c179042145160b7816d0ddd450e37586ed02f60de28a0c56d0b4544fe2b4853ea27b31942108c389ae736a47b484a71ecd33766c68d730342337289dc01b003a0642865c20d102d400e80182e68f5b193c36187ac90c7432c43147ad8482170a395c72b0f5944e634185310ddd1e363c682c2a26f205c3cc85ab0666176c1b586eca26b1a6431786fa9ffb1b1c842486f9ffa21ba3c1c8410f0544ce2378fa4a26300e401d86a91f9d44be7368dd90342344a380c70110c221c443787129f6b0a247da512d9bd20684691512b9bd2436669181a11cf140e6281857c9cdf1bec81c90d88fb721043ed4d179a0e345c0d08e6e9a0f066c0d38d06a2530e147fe87ac8abf144c2af51278a5e1a32892c3210d19207614483cb07091e76199881d10821e72891c81b10ae1e02890c78f0f653fae7f5867ea223444402a47ff8ffe21c44068594a23f1b2c2b186eaa23b210440e511b87b62d4a88cc64b0b811cc6427873100a913862708945928a015287cc05521f208a288bc81b10ae219a88ac16d00e5217629a81ec8ff707fc3fd855c8ea321743a85113904e2012423c865108e)) (q (ReplayFast.packedGroup 6 0x20ac3d18368a3d717e48f585d8a6fb13c427d80ed098d4dee08a811726f31b9436f868c8287009400f814326054b6e0879364a04710e421a902325b54dde0a69375822e0454346537380fe039c05147498f921d229b8c24b0cb60b9a9b7c02503ae48b29b6c0e903a6081a9b5c6170c3a128a93ac60324ea181a9b4c4a10926188a9b3c31d05260e929b2c171025d4d8e2e384bb086d172e2e58533087142fe0128021032d40860bb80e9217d027e0d3809ea03b1abc2de475b88b6173c810901d086d13163e4875a897f12fc26245938b263e629b0c46508c601c4037837f06f21aa4375535f81f213ea9aec49b09f54b2e03692caa6b704f40078242a6b30c2c13d827d0de54d5e0bb8210a6ab116c21d535383aa1c6a9a8c17926964d3e0358210a69b197c1f2871ca69705e42bb53498cd63e729a3c07100d213e29a2c5dd08194d0e089902ca68303d4185806d04214cfe0779146a67b4ba409785790d52043a98ec62926394cee038830aa6731b243465337904e1cda08cc1190d194cd6136824ca66714d40a653318a3e15c2997c10d025d4cb62d88418a657020405253298da21502993c0770162026c3a1d1050e854b7609392dd027d4c962198604816701dc059532380fe039c06450d790621ecc43b90d6a6431c3498fcfb707093f4e8b093030a7a051c7e9531da0c21be298dc27704694c660df81572616041c3a28755027d42fe01e90bea62f0fa406283eaa62b202c36d53138a161a325a3c69f0d421a4c5a353118a9a3d02987c84510a14c3606b80d51d854c2e03d80b0a613038c06c8d90a60f01bc038837ea5fb01a497e53058a0613fc6515303a2c21502980c6bb211641ac88c52ff8d121a2c2a052fd80ce0dfa7cfc4551f3d4bee4058874a5f30ec44c352f7a5ee0eac1d6896ea5ef2a741db899ca3b316d48ec8f9ea5eb0b4c0758302a5e70eec4b752f197fe132c60943ed874a0fb41d052efa5120f6c5b652ed877a4bae31b86fea5d305d409a41b5812e06d2973c549024a4b9627f8518a5c703bc05452e182d6053a96fc0e901994b763a58752a5b7196431152d98102064296bc0e701514b5632987129b2707146c952d38f360cd2968c6ad077e0c5c383861b07493f560928334909b0c4493047d589963f5442687d50f95099613290b8a59f1a4437e51a7877a1a6c8d352958c624a52966c73f0e9d4b2e033830aa59311b424552c7824a146a2add0b90ab52c5e3298b16a58b427c3af52c38236142c01181908ab71ff42ad52c18d4a1baa95fc6350dfd4af6089814aa577187c1d352b387aa2ec2901c5472405204e0c0881325654ae635f8b6ca54b202440390e110f24a9295bc097024a06ca95ac067025d4ace9568b6ca1b7196436890daa563119c30352af844e1a842d552ad87b64272955c31110914aa6309838ca54f06042be52a587aa1c4438786110cf60e32951c3af1f694a8634d86fca53f1ab4383529d8d4a1bba94dc6b510914a660c092978a0215f294ac4090b5d4a4e18b916320554a462378655095d4a3e1ca868ca51b3b741c98e78a51707d44e05267862a0f3493352898df21e4c38752878fd221ca7fdc3b5030a3fea942d163074948f638d871d0d1248f2941c4e5250311d490bc659242d49fe31e927d8d5e16d28ffc6a723fd49ee0c98ea8a4f31b1c38d52778c6e1be293ac6c90bb149ce34e869b16892c663298b18a3cb1a748f24a038302280a938c13b24df152c294526d8a96145265cc6c30d8a32e2935cfaf20d149a60b48148a4cf202440390e110f23ef43088ff2a4cb1b0c12087ad21bf437c1b252638d7e481a930c6c31091497e18b83a0a4bb0f345f7525b90261c3a805c6552015496614a83a2a4af176c2ea4c7588de11b463a449d893a188a92ac3bb0d3a1bf2929c80b0db94946348869b195942ee85d81faa49f1cc43a2524d82761b1484ac4ff2129492e28185011931492623780ad0caa12b2923c315070d49160fa8e789ff73fec1c3524382de053a920c0ef094548fe1388252a47b187c1cf523ba07615fa91cc17706fd48de03384faa46b05fc1c35233862e0d3a918c393032548be367871ea45b05ac0a451e189fe4782915c6610c453eee35e85490e1e3eec2cb5229862e1a321f6c28f07d9489e3f5880b1092146419486dc928b1144135894509bd489635986912419488e43992218e461be290fc62f0d321be290ec089019d486e04180a2a40f1404903521982ee01ca8ffc6c923fd1d963b281b0a42f10cc25e52159f5a165a909c3f708294846366920f8cae1c5a906cfaf0af6182c30786f90f261c2a905c6a31091481e34d90f11f5e15ec4399206a12342442944fad901e2034391820d1f594826106857b240f183c38552058dd6174c2a3841f0a4d480e2ed86eaa403008419051ff8bea175a8edc8070af9175e2e985d70c2e196c84191db049947f632d85d2a3f7087411951f98df61fbc43551db843216da8dbc6910d6e46dc2a58fa5083e200c8ed85d2a3ef1a4c281854b235947d6317907c816f0a4405b82eaa3e71edc40051f184e609328f7c86b0df147b60b98378a3d7088412651e98a2638928f3c41f097947961dd86faa3c707d477547b988161ee402a51e18a96149a8efc84f0db247763f18850a3b7202c2ed86d8a29b17ec8a651d98c7a104c2da51d7908e) (ReplayFast.packedGroup 6 0x536e03f93230cc2031aa6cc04102b61cc293ec23324fa08d2a6bc6a70b6d535630c84c2a9a7158c29f54d181e24572a67c61f0c42131a095c32f0255533607b8210a99703cc24d932aa9931db40fd401782ea005c09754c787ea10523cbc7970ee1531607b9146a98703b40654ff184fa3fc2a60c08f011a188a2d9c4812901125e2e384b3086d0c6618c802a882f125c2d98416a97f00a411a533584324cd2279c0ed09e543fe0b590fea853197ca1454bd86320c6c84754bb88d61212a5cd05f0ce147968f283111fdd52de34186870ddd212e29f86cb109614f2a5ac457086d52ce32f8622a92305c410342eda8a2041ca4842e585da187c17242c58c920b12a58c65d0cbe195c58354af8c8620b2a56c8730f5e491aa55c3ad070d52a6077915ca94f1b042a591dea94b08348b547fda1721ff42ae411b882a52041fa84bc8233046c08c54a380ee528a9f9c06d27e5528e069809aa94318f42db549f80da01a4103549d889a42e200bc01d002e05d423180728e771cec04d545b833a00bc071815728b5514e0e49452a93706dc103547da1721dc40fe5111834201e406f911128f952661978372a92f1674a4ac1790af1524e369837aa9233f1c09e548f82f25132a46c01f0145522e2e78250a7bf4f7c0fe548982f60dfaa43c1a128f552162308418a81f116c21c53dda81e07ea3e2d3dd0f8940be093902f03f5520e07780a2a9030fcc22a8414a8ff117c2b8547d81be120c04d547b80f2026aa3cc6cf27f144260ab81b9221204fa3d5c27f00e5083e074820e8eb31eac3ac54778c32131a95ec1d1257951d603b80d3016151ce9ba814aa8e307ec85b8370a8df044c0a6546d84f2403aa35c65d0e3951a60869442a8cf005c00e8072864308741905465802a006c0395029a05204baa31c10f025d5186033945f80d615e2a2ec06700d20cec1bc545b808206e485d5459908e208c2e254578012026a098c131205340a40875455893e105219ec6cb0d9210e211bc33d046d40561a290148107020c0428622a65b118499653d784da4f5aa29c4a7016151460e2930a825300c40b0844f0251513e0b792bca89b00dc0778072896312c425b8622881711041f8842308161ef43e253f98cba1c7a25dc3e5049912e632e93f90e390b5e25c84bb0c450b3616682d70c45512e080832f024d0abe14f809c854b0a9430682aea2b7116c2e7915aa8931cbc3d5836ea88f00a411b54458046032aa21c175025d3f9e0358fe6a8830084063421384b2084c115543f84fe09dc2db53db81c24f6aa1ec49909e93fc607c8ff0a87701ec0574841908233840cf8cea813f036c04f531981aa4c628c1c50123050cb6196815f024d50e60aa80ff02791d3e2f08c56825342e43a78128a86f039c03f80c6a86b42e436b87a906e550ce0ba8578a86304bc1a7534f80de4d3aa17c45f083150b60b4810b025d50ae0b88210a8530f9438f50f9842643e2a13c173265d509600d80570149508e13d837ea8435024097541f80fe032a2afc19b0202157aa0ec8310f660e2a1c0c06900ce0e02a0dc06f00e20e0282ec62720b950660b581d9040d505e0b88134a82b043409954138bba318a4fbc5e10bce27daa08cb2d166a1024594473b8e7607f2a07c76b0ea204f2a06c36d1315502e1b68b66a813007c052540782ae04faa02c9fd0bbe27e2a01c0bd09854a2e9458a44a8030e2c9ffc6130b01464e8b98518940318c42049192910b441404c48839106221403949ff93f628042ee89fea7fb05cc09a53fb8f5e0e1a9aec0f326b94f6e39893daa7f3078426353f784fe0de29fac06f00da180a9f9c06904214fc640490e1070d4fbe237857ea7db03e427c47338c8a1acc38645598e66156280bc72f0f56405a9f5c6170c360baa9f4c7bf0ff94f9e1108320a66705bc99953e588b215d29f1c3f308314f8629c853b0d194f7e3b693dd8e96049a9edc76f03fd4f660858169029917462e785d10dd54f5e10c8232873f0c74149839ea3e317648f885d2a7ab16f413c85b4a70b1a4c9c2524181ee49029e9c0e9239d4f46024804703dd4f3e07a9146a4a7494c43a53cd8d7e1c329e5c3bf253d4f2642886dca78f1af4281920ca783140c9e053c582d6052a9e1d03b0b014f0637c903b22ed4efe32e8308a3071ffc8bb4fd79fae460a9dec6f92777472c36c51ef900e18a48f7502d8866436c9d985450bb240b4139802504994e8e9d1866ca3bf191c2f091dea77305b40a753b78fc621829dac869103619b29d9c4330da214f2100c73104014ec62f386d8a75f3e048f48f98a18f083486353ada70616aa9d5c6d923ba17029d4c70d0c220e129d3c79b1016212419a850f0db94e9636d93a3901620f29d0c2030aca168a9cfc82d0ef94e764188736a38b08148e2539ba42610541f9853ca733447440247d18fa2207a7dfc41d08c23efa9cbc27904754e56230841ca7270c4442245298fb612a21b3c6770ce619d4347879f0fe60d9c294939186d6151c377538f8c8a18ac26b866ca71b0a1c1c2538b8bb60bc4337505d8c8a1acc2f3905d0e19474e43b8875223a202c2d586db044a474a9c4c3171f9e0d340b9812e902b205441d5315a62a21d29c3c5e70b564e0c36d53858bce16a29c1c81510a54e061da86fea6ff1a741d786faa0bb417433647a38d361be21b4c7ad0482))) (q (q (ReplayFast.packedGroup 6 0x55d601e803b0b79551eaa39574abdf0f84a8555ed8d9e14f2af5c5db21b546b628091acabd34aac401557d89fe55f29efc19b27bd579e326846f106157962a595e390e25746ae88514abc301348b093e102393fb618a869b1fd9577e0c285809fdb13fc7f655dd830e05fc4fa538b84964e2aaedc3a707460c5c1e355d98c7a128a2d3c5a70819575e3539512abab1024a5d55d38cc2130aae8c5db080216d23fec44b0ff9554e2729552ab9f0a3c1ef83a2ab9b0c5c42b55cb8d92174aae4c63d29ad571e32a88309fdb1b147f655c5830a55aaae1c6d90a1a4e12ae0c19b0a311de6025804d0bb1090e12187790ead559e3219566ab7f090441a47df8fbe1372adec17d05060e9a2e1c6430bc21ad42e155bba21607f239dc07901b6067439d55b98c7a16d29efc10102ba4f7aadbc031006a146aadac5e10d6a1b6aad9c4012b6318f42dc540980ce5022ad7c10f026544960138029224956b626694baab5704640c755a9823e146205dc0bb01f5569e3e892c8ab4b1fbc33f55a38c9a20c2ad0c7b70711567e01484112a2521c634a8870aa831a54aa0526d89fe49b2acec4092709566e04081969da30614ab04e0f9da2069c7075401a13e3f7ca0055998ece06baacbc1d5040d565633084bc90e31adc43855938232065aac8c06f2b1f01b430352c5aac24b140d9558d8c4e179c336558b8c8e179c3138409099a4e1440ac8150cd95626300942294eb061453a5587a3a25582ac2d415285a07a2ac1c6c1109156063c7881b058619bc92bc23d24ad55fe32b86cd0ba955f62a58518aac71974ab153a78d2a4e9aabdc45f082946e621091b9109d558e23a9562a1d70a34125822293e705fc0c389f29f4314040c3846d21d63e82abcc23d0ba955d680e95750b6d06660118198aaef0fdcaba526f8d6e49baabac461082906660138198a5571ae4955438187024042ab9d37303d555c604b8639055555be6ef81a11a3111fe31c883087eb0fd423f4da79cae06fc6d34eb186c23ac2ab6cd1f035a3792ab5c5012ad311bc2c1552184825482ab3c5e10cdd5596316900aaac7139426155558d3e1024aaa95618a02556aaafc6cb0a8155769659536a70f189c9c34cf7835206ac67b555b88da1602052c083014955660d481ab19d1555e4228816aaab4e642d7555388ea4292aa8c0f10151553e34f86270bce1404204846d0b524e642c0554d8c9219baaa5c5f52a931b242ea5547845e00aaa91d5132a461052837c02320dd55161ef950a8fcb01543f284dc88ab1a9c2fa91ff07e716dc2dd845507e618f420a554380d601bc10355418d6e152c36e553f8bb608942db4431809a10c401542efa04a0b9c177953d84ea54523f1c7e3107154ee17382e50cc2467aa9cc6012a6f03d4103553582320642a99c06b219954c62808580aa5f012402381ecaa5b116ca92552b81f20c325cfc311173d54a618e94fb074d549e20a9525a7aa18142da5523aa2601c423082330b6d548635a86430bc2170c8ee86daaa3f18b4155551d8046142aa8dc501108d54662db8fb10b79545e1bf8350aa2b03ac18654a78d2a529aa2cc6c50842516433f83630fee14b2a89c5bd27aa08caa88c8270b89429633090a490af0a3c1ef83a68c2b11b430a883121c2201442b5077a0ce140c83b5431900e15fa98dc081014d3f3e18b9431021a3f3c98d834ea8630c5c9c4823500da09dca18550f8f1e1e829c5c65b05ce4e2c2ea550d8bb619baa85c28f2055052e05e84be8217042c0a55509a772053c0b4834e97071acc35f8b82aa0f18bc34c85aaa47711b491d921ea00313bc8005069830241a29b3d4fb26cd54162f393150e651e36120878d29f15076144864f2839327e5e989e1030a327aa81c28522a554063188227050a0edc416877d055953fe363871ea9fb177c3d650ed830e1c4438786110c1e19e487654fb804200940c8539f85ee0a149cf82aaa74b4e9433753838c661a842f394f727064aba9bfc3b9050a0bdc7dc91530f0e21b286fc6c30482437ca7c52a3a6fe434c95154f98bba1eb29c6c31307564e32a7bc36d0d721b6a3adc2730eb5539e31494e690df18a443751eb8d1247aa8efc6c123bd4c9622d9324a4e31b14938482f8c5620ba81fc46d207d53ae35f94ea85db07141765109820e4422a29c0d928a5050e0308142a4d3042c93443698d860da28ecc63d23b146b634f91aca21f01bc88747898c921e22a74c31529d14f3632293cc8257057c09550ff809243faa25c15f28950abe06e82aea87b1194a1e532781a64c9a810c27f20414be61d592f8a5e70ee497951bf8d6a46faa50c45f0ae9125e07894a088bb116c24b441788ba105a11bc277046d522e139948aa8ab117ca2a54f58d9e42129c2c62727094d8e22d9362909f193442745cb88ce172a059c0d301654c3606c930ca6130394984515f8d76457a41fc155107d446635d9118a9e709ec40c54db81ce536aa78c171265d53be01f8db8a7c711549f1541f81ce507a819c4552065409601d9024a9db198406282eea9d70f3c7ed90dca9d30a1c1e78384a9cf488c9e6431986360c62437c86f279938160d38e04a9cb06142bf54e38f6e0e2a990c4f70e251826304860d264153862338578a1eb09ec87a54a184ea0c321a3c173026a0d1ca314419882a528420c54df81e602a2a6ec4630ae9) (ReplayFast.packedGroup 6 0x3fbcb1a4169ad42271c35c86d5167e1a5418a81852a36214c28086ad2b0e18fc2c2816922721c1cb548abb0752574414387b10715561e4e381850a021a54ac38c04ad67487c9db94fca3bb1ae42f0965923ba44e2b58c16f26ea0522ae8c63b0d56153c34a87eb10165742b57c4010bb646829d1d3a322715ab659c8ad905ee2a3ab55c5e1266d207618a881caba3574489c530fa61e4ec2b54cc5f0bce31b296ec0ff25b95a9e1448384ab1b191c268958cad47168c367853f08ae583ab41c6d12d055a8687288730f5e5a8c34a96a0ad470c5435c83cf10e61ebcb5196a52cce546c4dc56a592de4aa455656a390e61ebcb50c9b52cce2aa2937c7af20ea49bab4fc0bd01f55a762688670ad37135c3158670ad3319143364abf8c562afa3cbc79703f55a5e26984a8a9570614a5554f78d2e53dab4ac17f14e14ec634993b0ad27038485d52a98d2a4aa2b0cc3e903d546ae8d5871293135864b3f4973a0ea15fa1d5c3ab15220eb44b943ab87560ec44c44ca582d23292b44c6612d115a46b4889c4a1db15342ca4fb790023edc8765691830a311ab47d0e110f61ed440385030e26183c2c1568d812e18e4244568b8bc2213ab44c0c505d15a1e0c2955aacf326dcb3c8b2ead0710cc2a25681850e5a0ab3fc6510e2559e634a83152cf1182618a83cf0c121becb3f9680ad071914a7547658eca1ed2b1dc1a51a454cde99b87acabd3107c25455e3a2c241ccb1d802aab1705a45b352d58d2a578a7e8c3b70e1f0a1417b957082d305a4b41870f07c628fc2c586d3187a3f44625863b1fea4f2c1c98b3306f626ec1b681811d0d3f4661e81692d061c3c1f18a3f1fa230bcb4289ba9fa330f43879185181a3f445fc958b189d3f4628096830b161a5431f93cb166657a4899470f987a140462a858b2d061ae40b486950e1e28fc1ef8af725aa21d49558b331fa24f2ab42c5010d72152c7b6470f8a021ae40b483c90e1e21cc83a92a71375551e3579546ad072eac18a86b902d20f2434a89bb187a4aa628092a8a367202c34a91b2ad031824380567f90c218447ef90dc8f1317841208788acd71a54b355129851244a28d9d1b3109159f614282f7055159ee1d48ff48f271e4c90f567986da59de09283ad06691f1e14483150d721a5427f88490f6220cc1c281a30f8d59d608a815090df191443755798cae1b34abc43338f360ccab39c6af21f559c68d381812c6555f634a957cacdf18a437c5389862e0d4c0869388acdb3fbc90f566b86da0c441dd8fd4acd310b41ff52d3a5a6219a96ac3d925a943ee2a5869521f5175e2da94810bad599e1d894e8accb0a1ca75566384821ec43cf8364acc321d4389565f804a063a7b8c125108a3dc2b2ec16f29c151663269458aa234dd40a847f5aa221fd29c5c28d2715570e2f08833220e1eb27f6c3b51fd948869108852a7ff1914a7352a9830a4aa2937d3ff071946ce34a85e72b8505a60b4858b16ce1a5461e850120562ccc1b68311137604949c98799066a0edc557502b877e40ac30d93ca9ee31e6419a4f6d8276060485a91b30af911fe143846b08fd05a661e8bab02d214045b38c55079e0c5435c869524de4aa2789c6510e2621cc83a913282d32eac5b38f6d02d21c6457b8c4d189e0f2c12085e11ee23c4cb2dc27304a5596612085c2a4df06144dd4f6d8da615bc7b68c2e9f7b0f3418a8501030e59642c186131fd63ef27b6cb67062a152c27f86b90d2a3db433f88450fee2144937835f0db9596618a91d0acaf17842e056558d6642bab29d03909ee419ab28c5190dae0ce2b27c6ad077e4a4ab26c64520cd1cd63198734ac9753040cb51d7a3ae1c2aaf2c2870c5a20c28a9c3c90e65448e31382f7255e448c8a955e389fe579287dc8450fce2144af147c78d2a13fc2a5884521f50c9e2f386270d661a5443b88752c86447440585ab064e1b6a3d4c7c70f5159264249647900615eab22c51922e615eab21c5e70d661a5443b8875223a202cae18848ac83031433090a50c420baa954d1d11092160c3d892a8ac7f4134ab5482d8caa11ac41655c788de571a36ac501024a1a541898185075a1b542c086131fd60e2a81ad03510e958f6a0f81eaac7710c4b1cc41107fd54c6328870aa1df41d439190ef2a6158de4359254a02f099c80b46d586261a5440188070fd61e6c28c83350daa19fab1ac3b50df958ce81d9296ac63189c418562f81d20322b16c6cf285258a2b15c0971a8958a6b0590192159551eaba9546ac4f0cfc3465625807600e41a9522f86460dea0b4c65f245d042e0b4810aa3e310cc368865923e1588e3919190a50b1b4494250818c9e09048405621a0e22192b0fc73321965672b0ec0c505c9586e0779356ac3313dc8bb45c5a0d61712055c0ab0591585e0f681e9010e032ab0acf611eb2144c70b561380ee034c04e561188b614fab07c5410a7e141c21b560da83e079aad5d4c12b55582e367871aa67701ac99d56098a263d32b03d3a710cd46368c69132ac0b1b3c184560388ea128ab00c1872ac157fe2488622abfb0f949fc55ef877e57baafdd4c12b2534060d68d00abf34bf49ab545fa28e05e4a2f55f78f0e20227ebc4d11fae44caac7d4e108ce563a9c9c6b92725174e32b85d2a977117c20e4fe59fca52eaafac6cf2851204640d8810abe71aacaf8c63b0b79)) (q (ReplayFast.packedGroup 6 0x1404204851aa52b1a0c3408544a1af194423590d6a1bb1024ad392948ec71f3c3b147f58fea14b27f5c3151fd643725cdcb9b0d523112540c5dd150132b62ff8f9c97375be435496fd2e1232b490386bf17355c26b8496f90d525bf45cc921f10c208345c1cb83215d5c26b7e96f90d52481cb83c6bf16dd5c1635e9206acc3140432286bf079e0c544249660ae03191438842c585ee0b12b7cd7010d523054b7c97038d024142b80d6fd173218bc354868f184e46346224fc989a21e8c4318fc8adfb1aa43568c6ea3731b048dc56f98d5231c2b19d6330f4540be080815d205d2e6635486af1732316a304c6bf0c112e665cc86af18412e66b7c8b990d665c0a62bc6290f452e665cc921118ad2e663578b98a05b19648164c57ae0a315c3578c5e98af5c04b7c86af0d1e1a0c62b86b50c9e5c1c32e8c59181e1784a538c312dfa57b42a393bcadfb18a420f96fd0b815c1e3408716a397472cb5d57018d5e2be4b8097050d5e2e64340865f0e3d5c0635797052e020f8462f5701ae022eb2b82c6af187e1acc90396f8973321645cc5703a40e1abc61f570182d22da29dec6b50c5217849de56ff8c52170cb7ed3b70df15bee2689248adf31abc3568c5ca6434c8481c56f788de5b8ab7ac3e30e354c062f09300a62b1acc98a9654ade731142f38c3eade32eb45d291ad17415bbe037806d0917180c379429b8536122a193c3272ca95bb643293992529485634d854f0d664852b75c65d09795ba622c8438adcf03d418647ab88ca1eaab72cdb9037e39a2b71c65120ed5b863229076adbf18e404b903eadbb1344314859510c61be2b6dc6b30e15464e89981250a02464a423c3110d46211ab6cc71121e221cab6bc463097d5b5639186fead4710a425f535b8d9e158c82896a2a1f31a54314922110e11dde3ed84ae84b3096487c47558eaa1ddc9ad56d380ee02bab68c3cf152505260a781490d964dd2b67c6e70a621a32b66cf431c06144c79b56cb9dc23ba42898de8ad5311b431c809709121124964412d82e204b2af5c31f074d4aa629984bea0db008c01095229fab439c20495a69f57152c429885b20ea1fa439392972afa066c2cb48599faa30ac4e3906d18e65b0c5db86b92552047c0928b3f062e1ab41a9834f044a0dac7fa8c5f10b24a54b654859902e447442c8faaa55330ac62485010d2a41b463996c3176e1ae4b5487e70fde216c9548fab27262cfa7d5d09f189230ac7d58c052ac205f49684fab8d2a16147d58c54a5533f548368c732d862edc1b592a9062e1ab41a682252bd65b2e60296c58c7e4f2aaf5c7ed223a30ac94a95eaad5330ac2808fd50d2a41b463985190a36153c62a8585180a1024af5cff518bd3f566158695138e41b463996c3176e1ae41d483bf25522cfc1888fd50f3231242808844a3671b44ad74295814e4c6c14a83a48f3b0edc3ce506da0da271a199c33310cd41b655d8c6d0c521a441de86fb10c2427c615906d2d8a3062836cc6d0c521a441de86fb10ce202c3f596cb20da18f4615879b2cd62cfc35792d5187621a441396c3176e11d48d98b0324570a3c91551b38d221924b2c82f718ce57ac98e506d98da18a434883bd0df6219c6158861213e202c4348827223a5b2c35c8c5f2d5246cc36d887122720d6461d8c5520da319c624928322663062b65c6f70b195b262819176ad8f469c61556c5a2663122042c0a726e6537c04284c2ad875a840b48c2aab0f561c37d56c188da20c2b5fd05727ae17527dbc3d51f6d58d634d96348b4f11342d3559f8c7a567aa94c2932a51514e03d9452828701640a1567f8d7a59fa94ac69f25295aee34d9190a1cf1a7c87352af8c664aba810c047204108de10e8236acf3403c0398047097d474e34991d2a44f1a5c91351e58d3a4792b39c0690c0d598e23684888f3b18cc95782270f39441e40e91072cb1574618a9663103929b61d88aba949b29345368ff714194aa61b68b3ea4e3185c38345d38d9a174a8d2c71720321c6a87dc06f2ba10fce99a83f28f8f087c12a4169a55205a427f8501185905a63e381690d2a1ae418a8fef2c6a1bf41d789868f8f05a495486b9062a1a54b36884910ce58d437c8625136e59cc4de47b1834e4c9a0b4c1690d2a1ae418a8849108e1ec442996c10dba1b641b685db2cf249c4b5d87c70bc243ea3e3c6b9062a1a5442287e70a2a10048d287c6ad772cf4b5d8b34a34b1ab48d2921118ad43ee6358c590d5a43ea938c169062a1a5435c88490f62200cb60930f2d7d1f1e35c83150d2a211c3f89271138a319452486cd0ba6107c295871906be0f943e38b00ad7f2704b5f8c42acf30c5434a86b9108a1f9c0b488490f621e64b6085150802211c42986d90bb64aa461c96790d5a4694618930f18695b06954854b136e2aac1d89235103a28ec9a68af2ad7f061494b56bda0ea4342b5dc6ab21f718ec87d56b98d5618ec96a56b78c7655d2b5ac063007600e4030837f06955aae2f093b4ad4b03147f04fe588d63f92ae8c06709e94e8e32185e12745561e869881ca5534aa462192a902d2561c8cb8af4ab0f0f2c35c8315242231043c496a4a55305a428086cf0d2a1ae418a919724221c6c1e492a9138225ecb5589bea46b0c541e692348dab191c268866c82d35a8462486952d421ae418a89c70daa05a463946d58a02) (ReplayFast.packedGroup 6 0x541e27284bea77b1a449de54ff9f2a3e342538db8a9fb1974a58c475098d52ae2fa8baea8db559440254039ace3a840d08e20a7cf1944b6d5167a2ce3bb29ddc46f20ed4eae22c8463097941fe852907f2d494ea61dd8caca74f00eca36531f86220db49d34ca58d4e17d41f94c8d991a1974a7f8b6d194a31a2482c5251cd12406480890500e51d961d880970eca3f02164d0c52a1e0b22944c313295549be23790d124af444c589484d8d46213291dc3ad1f6d0b1e236857e85830b1c30882c09733193c5cc52218ca619ca90ac6bd2d1d3dc628086a31ee1482e31b83bd0df5431e8638860a41311bcb649189095d35360d38d4ca3ef06ec6d451bf8a065a3c937838d10e60652890c5032ad1445e23a95d2a0ff115c21c4b138d822c4a827c6c32ba139be280920a8e1b1b4421986592d061a342ec937527cd1236b7c8868890f123430584868ce739bc3398677263d19ce38686731cdd3ffe1e793cc995b18a437d4b9b8d7e4ea239ac2870e692e661e5881d048244841614b8980260d4c1a7827724712de684283049627193482747c58d46049419b4793841a4162356c1e9010e07b2354c013007600e41a845d589ce500a262c01300c600ec01c80612a2d100e009834d068e0d4a1f9c6cd0cae174c1f985d4842b192431486f910d21e3c17b883524ae4c72009c3230d1e2e645cd82151ffe004c35b84ff0a961ab4354862f243e59b4434886710c244743f587f31016427c20385150a321b7436c93b10806040c0af85df0f2629121adc527216a10941ad84c502791e4e89984ff0a4e4a5c21281810f891ab65cc8b9b1ffe08542a597110c5e1adc34792212762310a009cb9917363ffc10a86ad00261e4c1f1865f0bce43e23c9cb9b042a1adc7ff854b00262e6434787190d5e4eec90f46ad8d021ab45cd80131ffe2c4c10a854b17321a3c3c984d30cae0c22589d3bf09a51e4e6328793182d1e565d7816916d5154e0b48ba2842b1aa43478b9917363ffc317921f10d244742038013042a0c8c34087172422190435795070f2a2de498e82fb156600ccb7f93bd0aa609623cacb6d2d663182357c5e70bbe3182354c7951736004c35786a91732179c656465f8cbe2db23cac6ad18d517b62f68ba6842b08547ff801317361a043ca8b13171242140b48bdc8f2b2bf40098681210a58b232fc169176117b60b48b628b5307d44dc42159ffe004c5cd86ad042a2c0426994f51871134e5da816916e1085610a8b9b1ffe004c3408b6515ea05a48428ba8842b1a3c5cc86271736179c90f8869223a16ac40d83230b52191c237931d0cda20c414b826109a61e5410a45a980261a045cd8fff20a22e6490f88670a021a3c38b880b0cbe52c456e929b2dfe0d648df425980860962203c4070bda16a27ffd1f717325c2431791170d1e2e9460e8fff15e241fc4da4fffa22e2e9460e8681002650a451c818717325c248fb865f08de18bc38f83c91ffe26d28fbcc072e06004a0e7c1cf0b0547868699134995b484465647938d6e10843268792a22f445c61241cf90121da40e751178d5a30a488b8b9b17321a3c5bc8aa8a22f2bc40098681210941fe32a846f20fd08561308297042a08a2838c3b5138d41ae237963ea0b71adc8f0401380262e6c7d6c85916e5383e0b48b5c9a9f02b46c24b798bce192417b931c8f53383c6a744dd87a613723c9c5df275517beace91172d75137e8498b6489bb0f645a942178c6e0f641de87008027004c5cd84dd1732487c430820d2caa3092009cb9b09ba2e64317821709021acc191868f20b61e4cb2a870b0ca2004cac581090f4648544338fad0b2a202c07186dd0db2058c2f685ef06de1ea426f401397361acc26e87930e16194c328905b240e085c0098b792aa62b823c9cb990f26137282dcb9b09ba2e64347905b2caa19142f3964329ce0d5c98a505b89ba2e6c35992071885280e84f920889bb1ab45cd8c2909ba30e45cc854b14051bd62b78f9889bb1ab4614821700262e6c3598b990d0a311c5b896a1176a416c37a8c170ca2137442b817d20e255aa26ecc1716e2311c28086b309ba262237ac6b32aa64a0c26e8b0118ca1bd4389906b29f9416e3568b9b18522e640848a03a5f631aa493d1330fc313dca9842178d5a085c5b88b9b042e1acc3f0920716c91f865b0821797365a8410b8ba50fc2085c0098b990d0a2fcc60e923b20b605f4849885715e11f86b84821797361acc5cc86ad0d061a0410b8c03188e46b48fb96210a8e30e432586510a7a31942198c1689bb0f64580421797362e6435992070c5e2fdcb5d886910c21f3c106870b0c1e2ab486089b88213153cac5407d8c66402a009d71525125c4cb868b9b2dfa2e64356868f10e641d494b85010af611c4307860b0d6621d4424810900fa44cc43287eb2b6e21dc40d911d0026280c54140138bce4bec336866f0b56154407284dd042e1f844938012ae2b5c343568a49255a2dc2b89d70d2e231ab4623570d97321e4cb86570f87b62d92b86d28917361acc9038b65255a28f2b85c3eb1ee54a263568c29251228e2588c6450ca62c42b84c6ad18514a265cd86b317321a3c317928907b62d8297dc6b32caa4bec9d856fd8b221ab42c552e58a924b9214dc61305353f962048fe4adf30a24ae34fff876a3ffaad3c7e9101d3ef63628fbc8a37)))) (q (q (q (ReplayFast.packedGroup 6 0x17c031830b0ca61c2401b803b113e0bdc4648dcd11c223141f4966521923bba464c7c9122600b402f8063061600ec46488b4910f24844438877103614343e4886f0ca6246c48986270bce19bc468c2f7113d221e443886e919b068474148cb807600f4aba85bb0c4a5432464c2271de122fe35287068a1b143449248bd865e380a45dc03b007a56c245cc69b27fd22de092957c90fb0f4c43e4887a1262312441c3d9118921f614492208ce70ecc339450d929a1434462486f805a22aa354c311221916e632283db29cd00b646e88c5129a00b4492850d8d7e481c486402d913e14340168dcd11c216e41d8888c8b7300b428688c51b9a238446e889f2cca191448d4551807600f431e85bc8a1f1914337450d929a00b446e806100be00ec01e806300ca22d4351850d12261f2435385bb0b7a17d4492891b061a185c30d891726620f24801450d9202227a199c639218100b646e88bf12421a4444f802d0a1a2334b5088e72daa22dc7dc83b9044e0db418883328a1b143446e88bf12421acc90388d28a1b227c45f806100be018c032850d11061434b6a88bf113e0ef449088dd2d422222286c8dd117e2484359802d2d421a4489a88670a1a143c42485010aa25b544754551917e248446e86b3113e154445a450f92420dac45f88dd0d66227c2a88691061e0d5c354886f11791436490802d117e237489a886710161acc44f85510d221b742868849061e143c35492071171143e030806306fd14360308039007a018c287850d06fe381a2a8cfb907720db41889606805b227c46e88bf12421acc7f58867005a154449988d5127222ea2a8c02d1fd6218410688dd124200ec01e85510b7218f443e88b51fd6219c40588dd117e248434886b3110e5cdc36e4887917e227c1dc8feb10d21f3c433893b11ba2484359854b263e235c46888d91192436c4659065110d21f6b2a89368aa33fac433880b117e248434888dd0d66176c36d9737116a00b67f58867101621a440d88bf113e18dc46e89210d221acc01d803d00c6019419180132daa457c80e85bb0c7a176c30286db0db20dac2a386a90d1600b447388ef11c6152c322866d11d213349d988e4805b059c01696a1119a21f446c85510c8a19bc17f9016a2bf24cc46a816911d93fae45f889f0c6e24843488fea927722fc44f863712421a4491188bf113e18dc490869112763fae37d83a92d6a22fc4908691113e18dc37d806100be018c03288829277237445f8921113e1acc4338feb1276244a7f5c867101621a441388dd117e248484586910d661b6c8af835d118924ee01d803d0bb617842dd801311b224dc45e893987724c7a45fc89f124a5ce445f8901844e018402f80390076018c0328901111a04946f748bf91ba5cec49c88bf0d3e5ad41df83a911e20a1c49d850111b61afc7f5573bae765ad445a573bae7622d41df88e0ae772374b5088c4ae731f24489573786da2312b6ac317098924f62f0893c9ceb18d4b6a4d1d9bc634740d08e74a7e318a437f4e37838a38ea6c9ce711b2638da46ec8dd233624a2898d3f10af93f2636394289bbb18a47e44dcd877e44c2675cceb1bba06746e65735818a533ca7648dd91ba2482820c4212081237646e894d11c205a446257338d6a178489c494d80c2017c03180651201237685988dc914b18bc31b88a491bb237442c894c845301dc06982292da5280634f8a00ad6f10dc2a251cba39621c27d9c4091f654cc6314908c8f931aacb5b405587e201543e4933108455cbe076972e8b9f09cc22d85cf0c055cc60c5831f10ad5cbe22b972d896a13d2a22c0ed08ae12d4a228436a98b4144908843aa7bb4ba40099462a66f06e40ab93dc8ff31fe40fd42098d864cda028c1710411013e0278051298946fe35f8315237d5316a62813e84870fc4211413d848604f2a62c7570f7e108aa3dc44321714b7622390b8a57b1cb4882874b833a51ea3a1c15525b9168602c8210880f1684a62422b82d64af2114c7430131083e24d94de825705c4a66412783ae083a082c35d15b5040e03c80dd013100163b787a70eda1dcc3a5815f0062098c197812b024e0dcc1b78005001e041408186b90d2a1cc4114822b108a18cc40b8406ae5703bc0bb9596a2d303a480840ff81fe45a2b94c3cf15c91e5e61f822715590c06070879706012b5e322864b15ad417e337905f195952460749490abbb0e4c1e14a75abba29d44b4572784e60942b92c76b03f55c8e037807106f15c0eb818c6cae4305dc1bc806926ad5c7e13d952aae3b0d149fe4c719f5a31c2838cbb720e231ca803c1db200d5c6e5db83cb16e55c660789717a8ca028a04fd105013d5c56139824eae27018c02f8302ae2305ac1034c938c86191c649570d80d601a4301570984de0c32b81cb0305ee2aeab7ec59d04155aeea3096b388c613e2891c285224558962b192c0a527004cb129292ad4b036c0ae81a703f55a3e2369500acdb11b42378bf0a0d7193483550f788c643dab21cf011e8a0a7c6b6563f8c5241f2b16ceaf1a460a7c76352a1a0764a823bfc77f0f15574e57a82f7155957461e383a0a9ab185ca6a488387720ef444151a3889a468aacec46102354f2635986950212280c9e452d3a5a61beaab4c5032449559631a86910bc24ed48c85517953a025c4ce550f8b3612faa3bc61728ed) (ReplayFast.packedGroup 6 0x1af44c4505f8dfe40ecb64504f8fd61e6cadb867d066d411601780332cf940b636084210c9a11bc28190450951005600a90f6a0370054b3c5017802a578a807c0152509401e00a964ea0070054af04431802a10c2800c01520013fc600a90fe9fd70054a5e4319802a0c627e9c0151fa53f5600a93029f9f00548b04fb9802a458a1fec01507f93ea600a91029ef300548474f6d802a41ca785c01520353be600a900e805700540154073802a01ca777c65312953af612d82671e15096614f82589c0f355c14f8ef891c353dc47088509b9b094c91f82730de5367634386832a2134e610191409a5b45f40e581c31c7932862c893c897331b2cb6748f58c9223d2462c045118929de0839336944f0c5c9494259806609624a6c6312ba90a6e306829a92971af499049498d364632478c6c511e10dc62668370928f03a480349438d3a4ea24a0c69524d9175623a85d48a371a7c28d493f8c9a46e249ec6311fa924ee31890dc92731a44b7f49378796413a471c6a311c524ce34d90ee925b18c4aaa48d78d26235a196c101065920d607688348487110412140c388fa030a01bc459006d24a636396f4924b141cb34492181a65b4a48dc0132465245e0099228869b004c1a6435380260d4a1a7c013069d244e0208e68921b074c9e9417382e605d437949018026474a47dc0131f9d23d6316939e8d6b1ad49d148f18a063db23c6c6430f1923be009950891db1b4481648eb8c8e5a5a474c0132711238e189967691c31a5c9c948db8d2e4aaa46cc693270d235e359950491ab18acad648d384ce4f6a468c5b111970fdca4248c581c651ea460c8c1149122ee45d8eea918328ac1d98a0a91773dcc0e18db88847108c1de83bb151d22d631f901e9157184c2808e6f2c8d229e35192e6914b59548659384913f05940b186dc913721949cc90e6912b05d4a1988950d9615c244ac17526790cb60d1832c86a30f141e383950543004c1a841038542069408147ab802a1eaa446c02f257922260af80db034e00140884423a5e6261a006c7470f7e02c40068422881f0fc4220840e90df00bc0698720906b12d4064477f850a0bdc41a877f2ae120ee03580690c0920b600a86870dd652dc13f92188f9300543008ff08f3b031433083df23a91d2e348869b19411cae06d874a8df711242288f788bbf00c40178ce28b7705d49ee4551943628ac0b48a388a3b202c3cf86b906da53dc1b285db2af10dc623586470951050612e836106e21d640a0451789ae460484f880d21d90a9e316828505ee0a9a04ac09505fe0a92286c01521d242a2262c023004e065a183ca77144e0f3c51642658066099215ac88b2175030e14880c30121018e28e86750a2d01863da90e1100e21b4855858080bf005403990f504fa1bb201ec01501f23fc487a86ec8077196caa593d708a900e600a8049222900de29a9333004e10e2016c1a1289500661af9438802b0064286802d002a246c49488ab118a0c541e5803706d6437c9088916806f005401688ab056a23143e48019007200ec1a583a923c2207200ac01511c1006600a82b5002600b402f8037003200ec01e806300c2229c47685510b76093446088e311360c1c47782f7098a23c42fa8889175e025c1208d2c898b00540168061114e00f415a88ed113600ec47782f70c92004c2dd85db0f9212ae348931c80c3018444f4065903a434c7d44061898a1f241d985df0f920ecc437802d0032018c126872b1076018446c83cb103a438443686fb0d2212ac49f4061856a004c286806100be018c032864905ee19bc46585db128624fcabf879c8e571f243d78723103a1bec34888da8bbf0ad400a8013007600f448985bb0bea235448d44c58f920ad401d803d0c4a407445244ab807600f415a80130b76176c3e486770d225a9c63487b30bea209c46c87ad128d00562868929002a00b445584ab113d005615a8317098a00b4b89806100be00542ef80c7040e430c455888d112a23ec0568d91007200dc66c81a71ae1177eb7a82b5062e1b1c26243b9850a0ec4ab8872b10390ad62ef802d0032018c46982b50772176c416894b125a22ec4a085dd11ae2522416c2b511ea227c01688ab116a0ee42ed88bb12364dfc48943b9923621bc45a85df0c92249434e8629113e0ee417b905e856b234447d82b510dd12ae17b891a856b246c3e4862b116a1a7437c84cd0c561954235805f00ca234424084f511a6005401680cb0032018c43488610fb6206c338866d0bb60ad4255841f105a174c159824f1b390ad631582b51059239e31084a291bb0bdca8148d18a1a24a401688ab1236234448d90c30f9222d40168921115618a434e802d0032018c324824d118a0db435c9521274a245c2ed957e8f9324942efc02d00be018c18388ab113e246c17b85df006e00ec151cf2b1a8a0a8c77845df91a648442ef87c900c6019430145df9236177c46988dd077e0ea446ac02d1156227c17b88d491cb069c0cd8d0291bb00b400c806311af0934abf48d5805a22ac48b88e1118a221e1448b988f3b221c49e45df91ae1f2446a89211226245c44688b5118a227c34b85df06220db43ce48d791a61b1c352806322861f24032860311ab4844469c50d125123261208b12910f179c2ef8946910737ec69c81a71d791436437888310de1434443891b005a)) (q (ReplayFast.packedGroup 6 0x16947c98f431f1635ac6db8443005e51d43a287410eea1eec2078f7f0b623bfc130829f0e4208b4191812123da388a99ed6a114091ffe2a687ff2d914cde0b489d2a66743d48eb42c98482108416453218c6e0a1423786551062201443491770cea49da98fc241127149c6938871ea63b11a4254531793160f2c4bd5313829a0792981c3cd13354bce4a983cd13154b1e18b899ca36b140c8da96c8a18b158c2d144858c56206c3e784852d5e19b25cdc6a3258d1f7e5da883316e11e860bb80f70f5519ce14386728eef3f7c1068315079e2e6a39dc0132c4d0b260568655218a0b243d086130eed15760ad85250ab9005602380148467086c1194425894e514c3a4842480a7036c39d872b00a61f7a973c1790ae138de0dd8e36a5cb16f4aeb8025043a4c4a943c4cd2dbd480eb26928725c93f662a48fd92c9919fe9749202890f121c33f438b830a0e2c6e7c7b72071217e6e78e71034e3422243c7ef114d0a6e20488170efa1f2c8738487053619aca8f4845908a217a962c22104a13a3e0c291309d1b066c712419588da06525c3c185145d28ce53a8a3293b339a41af8f548eff09043bf48df8512237a4bec6bf0d761af45c3493793b225f449b898c89073a3474784831a114af617b8886a56b052c80d52ab9c1637a46eb8cf91bea37140ce88a8a53704648f052998d5a065a260c4750cb21302949d3d103de07a40748072a50b20342cb526d99f2537c7105237812e18b4143846d1da2199640287cf0f061224ab886652bc948ce18886bf23ad48a6025827300e54886712819b1dd548660fa929903025664404520986220822902c6c90ddd234e0b188d29a33194ca804b1b9a322c6a0cac185075a50c40ca50ff8f9e41d439390fea40756bc9fe81350d925bba7e6c69f1f9a5582900cfd92e0108e610e8238a3f3046434691e1a402065a821c6a51d9f461c2c44e13850e410a583c6490c8e190c5834ddf835a06ac6f244eb89d613a40394d4d8c32185c023804d098d3466365853f23a61bac21991c087730bdc1dc4ced99da346476781ad1bbd33b66a681a919d9164e2c98f949aa70f644bd4b979aa6384c0d38ed4860f0c1c1ea8b9694132824550818112d9476e7418ea10cd63aaa8b1c3b122c547562109208972f2e5c1e68beaa3a71b2cb0886ea9a4f00d4019802f1a4d46e60c29652a3271b248c940638802018a8c9c5f52d7d46460c290c0a31b5194a338196a2fb01c40368570a2c70a1c31c8614a2c306049624fa385b63e8c31150ab8d52200a3d7c7af20ea0614a72857d0c2642aa706c6a3232535366a68e0ca1ff11b431584d721fe15fa8afc0cf019a0084034824c90c70a241e983888b33166443186fe839f04ec0e74529884214a440246db8d4a461a36cd4ad1ffd09de201801300da09dca31834e8a43019c1bc43a18d6e2094405929b0b82148436c431f863e062c1d0434d8d261f0440585ab0db608941b5834ca1c706040fa90e30afd33b66ef81ab19d91ae61b686b90db934560d68d14a283049404b92c4a22b01bc91b4ca984f209fc1504b4f940621825a3cb47169e1a8c6544b198c96191458c50bda17a07ea886c02f01ba42e2881c0df290d43fe2cc819d2cc520be210882e903f207c57a494583ae14fa40fc5e70c4e1a4c578881f15ee042497d8b03128a43dc5774945a30a25144388af2903f169440f858515d9207e57c8af10bce553c873893d103e1fbc28d81a112f52516280885310b641d43f48727252e165cae0897a913f038c36e86d9113e251287bc64709a2204287ac60f2c91137626e972915b543be5ff82f715d943a6353868ca183476c47147559136480c8d6413dabca2012005c25b0eaa1d140578009001604f284ec3e32479423e06995bb1241413e0f4931703cd411613a834c9f8f1afc47188070a0215ec3078713108e21ca7e0c6c90bea1a9c37644f388ae12d4279438d862a06141c64195830a06526f5c1851f81065643c87b5070e19f40ca491f8d924812471c8792e0242745b6467b8cf60cda0cad131071219ec0ca47998fce1e64351812511c64e4428c45af86620cacaab85ae922b5684ab549118c9221a4433881b2b02202c33682f905f61b6c36c844f121f059ca24490b88da4f0c8c848f99f8e51d22e6c5cd200920462ca88110cd9237e8c0818529c522ce17b954c91530d8453b489d814e02a400f92b4911700bc01980350062339424f8dea8ebf229c351875e8fa318a4843964c8ebf13fcad245ad9276245448f89191216423c491890f0b5a0ea40178033111623fc3af88df077e2274459862d0d46413c3c08803208a0a94899929911520bc447c9053112516b63528ff50e0e244431f88f30b5a1f4401780352181437e2369076927724ec847c90b21be43a447f869b23f2423a874c6371139437e44583bd1139437636386eea15309dc1bc504f806600c482747638ec606ca49dc915124624ec44e475f805e00c40c2875f215206ca49dc8ff0b0a2464479890b0c5a00bc0198035127611b496489110f9a1f2c7fa87eb295e423c14386a311be0efc45950d38c724b222d6c6270b59432e101820500e5424609d90911fe543262d88eae8b5b00cc01a85dd0b59430626b8486a15719f41c550a98ec214043f595b68ebf19dc33a802f006206140d994010ebd423e28095b6a0e7) (ReplayFast.packedGroup 6 0x3c3426b923e9d3318a43138c5c9d2b2bbc729c2f7154d393e17b8a931566441c54e4e47889a111c7bb4e3582de51ba55fc6290c5a2afa714c629276a1a746564da182c651c26cdc045008600fc6cd4cefa342119c2ff4ce58c76544a37dc031006a00bc67740df81be33922f1c5e30df636067c384411ef933460228d808e9f38d46de81591bb51146714874f18b511267238e4e80a711442f18449099e13546688d5d00a63682723c15702c6391c3358e529abb357469d40df81c2037a672c0df01ca037468d4033806200cc0178ce49ccf070470c4d79941e0bdc5054cd19d4e06e473348c5897e11644624a81810e130a53dc4d109ae2fc253cca8114f6178453c46fb88861bea2f1c5e90be2178c6684d779aee35e2540c5e71501393e0ab81631c9d01ee03d8f429c87099c12d8eb29c53179ca09407f81ce01fc80893229af701046bd4da19d3219ac74a45ff8c0a17fc13c95f0918b19743b7c4c3097e11ec21c41fd81c607f43b787710e62231437d486f806a038c4374d938082390a6c3c0e11b4135e66c98d791b0e072c7144f33859a0c12442c8851b4136fe0dc81c11d21357e0ae8dbe910b0394848436f80ee06fc088836f0eda0bdc4424d5d9abe19ac6ae409980ee00bc39880b30e7a0bdc04c445188a23cca79ac0d109f6037a11cc2390d19114622484511e6921be2248200816721bc3a080b29c8701140218e429af7010c01f8d7aa61b3b1c6d181bf1c9949f676381b91c9934b669690b79b563b740df8e5aa11f186c146927c9e0f09ac7834df781c637da71ac15f02ba055471a4f3d81a2335c02380729e673cf42268f329aff423c26884d7264d35de6bc8d7f038607046bb4e3f9d9a3b8471f8e791dca057c7204f97a16e0dca7c4d30d1f2e111c7c4530d88a2110c7c753099b464c9c6a24d9584ea09ec1a540df81be036c0718d3e81bf344c06f8ec299b73de47f04cd999b236440698d1299af336c6ca80df01b2335a6cacd1b01a6365266dc0db01c6035466d52dd9b6606fc7314dbf82c6055c6df4dfb808e039c0394df781aa36ca6d0d30d261236826f8ca2b079e292a6b8c27504f60a8266cc0db01aa3362082cdf11bee37ec6b88104a4b3291c2f38a409ae337c415f8d70a49f25f43894855850e215291fd0ef154947b617b8afe915b02fc07d48a1915a0bdc45051cd8cb61de2888cea11dca06e47314e3982ba38e2885c4cd1819424606b8d94a0af415c55284cd154d415e17b90ef099a2bba810c15d03f5360601f8d80a033035c06e8cd6a02350a40654f9385f242ea7c5ce6b037e36ea7bfc1bf1b8538e60b081551c713d0e05887412e4937060ab81651b813c9602292dc9e1b2abc17b8af69e0f114ca1a4f0387920d741728ada9dff13745814eb78d4e16d273fc04100621c843a885710a3e20fa3dcc0350f7139c60bc947e9c8311248884e3f808a010c75b4e379c6e38fc134825b1e1938fe71b8f0304be3c9271bc25d04d6099c78347599e1e096c793436f83f6442c057426384c65262027c3f1009d00660aa835f00321d641b74e2da4b200aa703c6ab0c7654b48d04dcd8cc6188a6dbc6bd212132862808ca09b2f1404860484199d606ac42042b38566559a6c5c0292a25345e97b898699c7068c0d28ce299d7345c6754d899a6a55ba6bfce2d1ce206fc6c54d799afe07240de81c71af135fe6c981bb037235fa005c2b9001534d60ce819b19f1251e0dc8d82926f26744a9818713711dd61df90188abb39dc71b8d9688c3284c59981f5130d05060ac814085473f9c8a3426199b235c40d08d8884b334d46fb81a11cfd08b612d82671c810486abb868c81eb1b1c35286d301ea16442c2812128521c5c10282030c2e195c38d87070b3e4b6c0ed81d90b3a1bbc3758dcd26b2208413f93f71df20c8c19d92e30d1a55dc7ca94ff0b7a180c21f8f991f0208b47268dc51c7e33fc72280e502c20962116c15b045a14942ae93e9048508b679c8d631df63c5c0728258824303d42c286c70d4a16748cc92110dde1bac30b817720221c1c035945d2e1a1a3490988210b7903d613081770d8e03d438b86170c3a1dd410840f58416098436386a505464b6c38d826102ee084407b86c70d4a1bac81090c3242240cca7f826102ee08448cc80ef0d8e1a943759429242211848e086170e0e0ea4861903307c603d407b80d106d6048449b89a08243098481086c70d4a08b409042a3a1861b1ca14817705461a9422f92e72c16451c8cc9211128e0764034805701de185c30f861d20660de491f87070122151419d8343119b088c7e742618d8e1a9437791cd119a4b9c105914725b6582c8c286a50d8e1bb40ec83e32332484430b970d20661c1c2d8826085471b1c9a9820a853b0a8c14e8e06919b1a9436386ef2332185c30e91470eeb49042c4440f919a3512090cff50c761b1c35281210b6245eca1f8343228504863638ff5041650a431d914d0d4a415c9a081210dde4b9cb0583e303b209862a2868b02470a841e041218bfa53bc10581b726ae1ba407b8f931e863e2c6b58e231b6e3bfc0908443005e048ca3a8261249d08b6a7781b70b624b6c1168f3f1ace3bf47108f891b6600bc1308161088a103a116cf451e020984019822c881f1cc43a29474845b113ca7781b71c4a058439887451b7251d46b64121a9de))) (q (q (ReplayFast.packedGroup 6 0x4548cc811700be1b6c8618ce3233649e41f18f29235e210266ad211233609864b7899d12f626fc95e898a822b335402f9199022e1b6c8618ec3022a1004671919b0a8e39cc1308193225d39ce08a86c703ce1314a1786a7253639ca66ac05f2332045c36d927921863b0c08a8ce323360f8c794826199ce33546bc4117a186466402f8ec3022e49e4861919b07821b1c1c783e3019e008c00f8261285d3b0e30e86170946166c738411780be125408a90c32332017c67181171d8606fa66cd01919b13b563a7800a9ce33f9cb594117822a3b0c73841158d8e05bc0a68027022e04549cf4ec3a4f21b1c1c983c30d4a3b0c2628e73285d39c6861919900be338c12c8585078d09660f3845f2422430c22c919b22fa254c2b8825302f60962671c61d0c2e16747f38e7119c5335666a956d1da93b5e22f9213297655ec353912499ab2e5c0d581a91efe335202fc05f1d37466c1824abf835233e2075c59b09e1017e93c805f2332185c07586e5157e1632739c11921d25474ac94de182ba055c6e24dd1889a111c7bd40eb80be466430b927901d61a9455fc707128f0e4c1e040eb928e49e48cd8abf0b1e166c75d93c901d63ca41f340eb925203aa68dc59d25cd251e02f927903aa5bf20b1c15d02c6382a02fc05f0d4a1632437cd9303f9017e8cc861700be129e383858c845b06fc4a940eba4f20f248cd8ed680bf16242ce856d2336430c36392110a8e129c116805f01d621bc92181bf128d341626689b2845b466c2c484a70b361674908893b0b22430c2a380df1a0a490c4a39111037e49f437480cf0046008444793852af65c541164d0592520f02253d19b060a129a674cd05033a066c674486f8d8e4ddc0f344a78b12166c2ce92110ada15ac8cc8617218611648cd92791bfa1ba41e08dfd0d8e0e3c1f193770242129c0669229037e09666bc8258894f03ecb8680cf0042575a116c74f2556129c1168e871d36099c437405f8ada15ac02f4cf199e237449c38e7299e3346c9c3819d19e1346e68d8de09d870e6c94d4d3f9a7e3b0a985c3b1076a2ae21b0ce631e360d847a84da79b4e3b62704c95503523824985866b1e554f466b78eed034e389a9e4d3a5034e25527c5cebb1f164c3433592dca73f43a4a1751fb81aa036c66f4ceba4623fd2082cceb0209002e7638d9923f638f40058eb885930f5c16452dda5ba3b92985cf5d03523882704cf650352389a6c0cd67034e38820fec1fd28fa38246c051fb9d9a38f41b08eb8a2eb0fdc285512f837e259c4ae895912ae1a6c899850122e9087e10f824ca1b31dac3b68741220a4c2c3958cde9cab066c0d48e8a9c8705540af8e5491cb23948974dfd9d76476c8fd819b273d129e7708d231d8e39e47218e4084c3142c874425981be37f4130825911ca129c7604e3f9c7e348a80cc0e120313cfe9558f3f21b14f0e0d081a31aad3cfe955819b1b0f069c68848859b0e22126d9d37f2709056679f8f1b1ea2398c6d980d702b2002a9d8c36306c23d2a9d6ce5b1c8a0d7472a510ba2162fe202fc05f00b60c2a9d4cdb31d42071473151119d76476c0dc911124fa19ac73553a59a8a35bc3358d6692ab25547014577a22a15da4aace270cd638824a3c95712aa25744ad902d12c1157600983450dd906fe2ae89471b1e06fc71853a388c613ea116c6fb037208b46e28cff1c8239728a1c68d0dda0cec8a14eb19b1e34441b78e30928f06ec4a342ed81d6017a12cc74f05da239412c8eb119f54e7e701866b1c4d22a67318ea11e3622a47a8527da4fa3a0a9cccee51c42066c75042ed91ca098471982ed1cd947ee8ed8ebb03363882740c5f900e537f67408dfd03363b0a806ce0303363a0a75dd00d1d8d0cfe19f91fa9bf30b640454d37884645949864a81a9f644ec0c88f791501339e75d8d3719ce06ac6fc4ebb9d76344c0d68dd8a72711246c98e3728f94e464b0895b12b2255ca538964a71305647234d37834e06a469b50a383be513a473cd7911c90bae17593eb11cd024623c80909aab0c5c14a4d21a00a4b141504cf799ee3482472cd5511ca06746734f29878e428c4bd83c7138a25bc21182f71e5125564ab84cd12a9477e4e289c3136626dc8ef89bea70f066c0d38d0aa70b26fc4dc89b3205a26da9bfc9bb09a226ca716c39f063e38b29a9c39307894d064b782f712f5134e2698c288f2b1e54611533ba7b207a2965c05d00b215c28efc69123bd47b64e189c5277a26fa723c36100150ad644782b49c2b13642678c0c99a301046684e0983fa391ca3e4e0188be531a6e3c0711b8d372e03580670ae9357601a802f1ab9372623386051b8f01b42ba4d49a6764b2c2ba441988be0fdc20c4d439c12069c6a44d3f9a7e069c6fe4d019c0233ae0d38d4299c75acc2514a51899e13645284841908233ac6718d011b8d35564728dc89a0b34140d38dca99ef33dc6aa81a71c293a6674c8ed6a237270ca0689869daf27144ce8987254625ea756ca430bba29026f6c3ad07762ed26f3c1190726592a694cded1d5a069c6944d5f87c607b2690ced71bce06b4690474f9abe1d3a4ffc16f26ed27de4fb89fe88b3116421d4d1b8342346a848c0fb28c94046a3781ec9e873d0c55b4f878c4e1a4c9d693b09efb207c57c4f7787aa446a7a1ca932d862a72759d1ed156d324e3228c929d4f) (ReplayFast.packedGroup 6 0x48446e48dfc8503017c921805300be05bc0a6801f22da017c10e8053283e484422c816f019a01fc0a6802504aa366c0db86c713fe1b9c9bd802728aa428c25c8955110a3aec6fe8e37006205740fe85910ae210fc85d421da69a490a03fd195248638d4b1e405f894e014c03f82db0942124c10e92110936017ca1b88c508b212040788281092e0c2c445825704fa09ec3a7917d0b22334496e8f8906c1129e02982db094201fc249821d2422126c02f9437118a129a16dc0532aa201fa10ed195059652ca03fc28100be014c03f856d043a48442bb932329b6039ca1b946b05b64da49958dc9222115de9088dc91f1515b603f8053242215b49b988c5043b126c10e456d80a612e402f93232422129e22c841887ef53fc1fb407fa186014c363807f0502017c25c84a70aee3e2c2b6457781021b94a9a456d80a6017c86184b92422430c22c86c700fe106225cc49b01d5129e86180530d8e01fc140921108b2017c0df8419a9fe28da208d00d1d8d0a0602980ef02f2017c1034201a752056202fd34d0402352425384110502080420c8053019a017c2b6921108ea12e426296e88adb0a0490882011b920334029854723be126c7048eba894f014c1408201019a017c1e284198b0a15ba02fd34d07c6017c6af4411819a014c1ffd37303cd0806066934d00a6430ca0f81e729a208021b0d4ff0fca038c06c8d988403014c140849b0d8e03349a680532186507c0f382010dca046493c83e32b35080602980cd269a430ca0f81e7010249e41f186c70402466430b828100a6127c75b80cd269a430ca0f81e7010249e41f183c90d8e065c08c80132bba3aec7048e988503014c96b80cd00a6357c0f380812656372c363858d04031a94ac9415986c20562066c0530b3a4cfa02fd46b283d014e02984192485014e20c805f242203342a3828100a615bc6a4859b0b0a42cc8ca841103260f1410040538502106402f9211019a37242b78dc71b961644253859b01be3aec9d283ff0ada414432e8475233a1a049d596e920263e7c8ec948920de38dc4fb88a923b639ac029945a8adb4e448cf911087ff017c2b7859b083248440668dc92ac60ffa20cd34d00be35242b6841900be484406685470b0a47b22b6c28100be48446e4856f094f166c1094411918a0b4c18240cd80be03341a5cdc71b960c32100c84123bd033602f821d0199063e9de8794819b0d2c921805f242237241a5828108221064066805f2422371c6e582012dd2008c01380c72166084c0c7911112a50806a448ebb12aa05749d2802f04264144340865d28d6164406f9211097a1864700808b0b6a0b742f18e371b260802066c05f24223724908845906960a0420884190b22037c02f8ebb274a2554109802f02ba371c6e5919f019203348888023232a0b74abd94891c6e21ba20cc05f0add10461a592432422017c6e49211118a0a041a5805f07ff084c7c5939087ef296452b93bd14a50f9e03a871a8697017c2b7859b069648449a6805f1b8e094c6e48d49291238dc14081b70a8e4e944aa80df1d76084c017815d23da3fd4a5d89f71f06223c4d889bd080a42ea1a5c05f0ade166c908934d00be371c1298dc91a92522471b82810ade16446e593a512aa037c75d8213005e05741a58e3507ce51ac0f088c487cf06dc22c96171b260f8c0fe84c52af50d2e0db80b523b640bc19183c08503017c0ff4259918a0876231859b0aed084e9e48eba83ff16749a840b587c65bd403ac71d0d124aea02fc6c72186466430f805f002601d405a91a5122e0c5c1d2811903fe45d476140b580be02d41ba86e902f6466400983232336430c93c86c7036e0f8c0ff8ce31d86117c2b88305092a164479e8ebb12aa4f7c8ed8115023242440cb41ffa332017c00980750c2e129a05ad0c300ea466430b805f00261c1c1a5834f043a0c6c36386ed2422119c13c86030b623b0c30e84590d160ffc93c891b23360f9c1828d1b0b1e15b40ff8073005602d407580fa83ff0c144508ce71121033e00986e906ea0d0c20c914280eb430c8cc86c700be07fc761845f19c6466c908830500ea084c2b68585078a245c18b83f70a1650bc012801d003e09540678259200203eca33425999520dd41188280842701d48cd830521864664363927900be004c4ff81ff1d86338c7f396b3019a1dd49a981bf04b101d68cd830521864664363927900be004c4ff81ff1d86117c671848107520c8c908854707c60f142c292cb22fa3f9cb59857104a6037c0a9817b0dda180c2d284110b620a8418c807519aa3b946d986d31a7e34a46a18ebd06e61e948828773055e084c6984cd585420c3c93c83e3036e466c18283c92186335479f817d022a002c6c384d11e1a34026c3cc0b180e2e8c69ac5012261335686192111b6515ae0d38d6c84c333fc0d38dc483ff466c18283a900be004c93c919b21861b1c9088d350b1216442b5856d078a03d4075937719aa48c42628115023206dc07d850b032e1a3401094650676095412b82610e9e037c02f83232186466c3698f451daa415c6a18f9703fd335669a83c5218603ac1d480f52336430c66a8cf120ae239269ac05f077e163202fce9b00bd345e89581179a6a361c6eb411583c246ba02fc6c71ce64694739805f2332045408b90c319c6466c93c921103c2210468b82609ce7)) (q (ReplayFast.packedGroup 6 0xc29a86cb0aba147c2408495000e06dc7c6809b1f3a3d146e88044813723340b1404584d2038402286fb0e421cb43e187bd01363e02003c56704b24d740018f450d96157424a86fb0a6a15a40038d6f1c4e3e3c7c1815d034e0114220969304ae0be417e8015045236ea027c72b001f44143b696a4800f038424c84951d6e1b2c2ae86fb090214d428f8dd104d2001c027800f00be0114390872d0f861ef404d809d9ac2069c70e409b87e24d14213405f9c3e069c6b1404f822614c4365804f02c5003e134800e809f1b9c5cc928f06764782007c0e10569001e37d8535022e001c0ae81631bae33e470e8e1f17321cac1f882370e7a37bc3dd85a6800f09a429a8dd101c215a40078dd11d3e358c7bd872b111a1cf4021800729de1eec78b80150b4e09b477d400f808a42ea001c6cb0aba159c28f804f00063aec71e935d0b12125400780118bbe01046918de91dda3b1c7708155107e09a406e91a28007013c36582590b12000c007c1b71a56002624c8493096e021c2588835072e151434195aa800709642c48499092a3adc2b3935d0d9615742b4851f000600240ab80411c0635147a38f37107e036c0d3844d0eae129c1328e7f06463bc412f83551e11002624c84951d6e159c365855d0ad2147c070815709024d740048d6f1c4e069c6d0400981c2055c020935d092a1bec240826900be026c67c8e1d089a1cbc39687210ef644143de8751027e00240078011013a0abc20682f71bde177481282451be9026e0ab8041107e069c3ab949d1ac1017e070815726ba120424a805f1b4233e202fc26901c2055c41f8e7f0ea211343b581111ac1000e2ae8de119fe393406d855d1cd6098413480030ee20442001c02f0e8e3c9472f800309e213cc25294751b09000e39f802f0902125404d8e5d00065272027c6cb0aba15a42b3851f009e38f40668ebb26ba017c6898e6d1bb220fc3a98757220a1d1c3df85b301a2336479a96b3092a129425a8ebf04863b022d9d48709024e8c27880ed094a51446c8405f9cf2348c06e85df1a4637a4776883f02aa09a43a987571cfe3c94882844d1dc6521c2d98ee0809f017c2b3825926ba147c6a480d101b6038466c96b309f633fc68184a5096a12540838d3d009e34ea6a4c6cb0aba159c12c935d022e147c6bf8d490902361a6a4cd5d1a92055c6d0c1fb1b271dac3b68751220a515c09f4d87a74603b40f3455d8aba4ba26bfc11712a535267188de11a91357667f87f91a213526395910529911fe60ab81070ff204fa6a1c83f21fa521a69fc4752dd534c626a90ba9a575b947754d2982264b6268dcc512b16307a131c15f04c5342e13e830c99c7023c0cb45ad8da616b2459c62d116533560ae8dc099a311dcb1c4a7b8d0e16ea500c6cb2c49249623d892486b719f41ad49ff8c9256024bac025200500f6231803c92db1a4c987488d81b622324b5c69d25a524863219564853f344414f8e7a91f335b414f8f00919b1b9c45448cba51e064a45ecef1094e22f479348c58106028a454c5690291223e0f6952f022600aa40ac1eb03ce14c429a8147102921be26790ba8bc7178c0f340059c423d4477e80052041205602481e302eb1a341c781752c311f964ba896d2d4225aa2dac501140112e636584b90dda17f446585b48f4b3fac85283e88eeb50bc9f185070a891dce07b84f88e8712c41c883e8850338941408f548bc7051429a96d70af116d69f185448aef06341cb8395119a4de22b6c8f9107d12e636586831a561512180c1fb06021dac13387411a9624846d244a79c9a1d0c70144978bea567c21b449381da5aca170c2e10cc5117e89384be889314dc0f643f787ee20fa21fc83f0ea21dac81043f78ea61d5c882874706ff584c17b892086c3379c32d83e886973b1c6cc80d700150cbe1338da085b73ac486c81fa85a736649938d2285030cbc78042599f2a4d247a242219eaa36e47a28f731e420aec781421d9b724c9c6b641ff902a16aa0fec15d1afd05d633094cf19b60884174412f94f6442a085d43b1242342a052cc55155e2eacb408b6680a7189c3168ab0806f484401b817527b2014c861946b0cba15bc6e58dc929ba15d446293ab08fa02940db80c705a651a42ce9110814b014c32e90c3006e05d42ba93ab0c3215bc9f2919d08be10fc2c894dd242237246e58dc720a21a049ec94690b3a042c383812f014a5c74186802523b64e946ae8ebb01be09440ce93928217014c861856f006e05d432e93e5233a1632066c05f1dd501fe07691ce80bf3aa40dc8e6880a7014c1a580532422116401b81750a8e15bc6e494dd019a01fc997805f0b0a50b4888810b26460fda085d34d2c1903360298dcb006e05d4a10807f80a600dc0ba857508be15bc2c894dd242237246e38459274a357402f8ebb01be51a48ed819d00fe042c888939080ff3aec90881b7269a094c9ec8d9306fe112471b81fc80bf07fc029c0370d8e16ea01bd21100be014c861946b248600dc0f194fd04b1014e02f821d0502352402f924324220a046e4805300be033403f81b705b612e410e941f110a0a0485191db12aa3aec1b0922f205d0d8602f821d00a6507c908845902de03340a6802504aa366c0db82db09722214140802728aa255475d8e37006205740fe85910add0b6e140805f00a6033403f90a30972) (q (ReplayFast.packedGroup 6 0x37a47668e3d107e099c02087571c2a42e2003c00308ce15a4374800901b61b94365800703da03ec1c9858b0e0a0464afd819726d612e4a3241079c1605046fa40078006036ca3481071a02360423385690dd200240828481036e1b9436580870232065c94781170a5e1bec00341178dca1b2c023928f072e0784b0584910eea234424e85f505c215da083c0db0012000c2c486e928d215a4233810526fe3e52082c4752d3e406c13c84b909461c141a840db81b60ffc00440db8b121b2c00185bb01b600242c58705020a07a40f38493230a03143a14105890223940db86e90a3e33c406f80b91e7e119c2b4922901765a7c24081b70dd2041437d84a322b6001e02f8443000d041613986cb0eea17d412940db8b121b2c00185bb00121ba41ff80da81fb09e419f40db8902003e3a781b70a3e003c7638d2301ba02e2007c00f1c9a351474180db0ff1003e070800f01fa07ea007c0e11b8a38c467f800f290d03f63b58751107e04fc6c9810719c102c63b5876d0ea2441405894a31b263612058ccf9107e33fa027c0df001602e40fd876b0eda1d44882804f1b8a364c67c404f907e38c48818cfe808b3de4aca400980121622005c0df1cc63b943fc8ea08013000c37286e90ad21b2c233804500164d7424c85bb0012180c00a804f2a6a53042e4865b268602c2027c0030dca22a4066800b0006002436585bb0a3e1204233935d0ad2005466c80b9009e239466e82611ada0fdc71240098d96000c37285bb00161264233935d0dd24d1c0049535010e5304330934304e602c691880a18e9e34ac4a9834b1af20412004c00b268e000c252827300d2016c36586e50b76119c9ae84810dd222a408e8cd90e9e3cfc004404f8ad2005406686e90e9e336428f804f0171002e00186e50ad21b2c23380b10142000c372856902920334022800308ce02c430186cb0b761ba42b4854701fa37ec2ed92810016173c20c40fd8d9616ec28f848101be00b405c40b180061b9445480030d961b94058811726e606fc07e4117810254d207ec0b10d96000c2dd86e904e6176c2a39373001705643a788850016254c806866901fa28fc87b8a3681fb445c6bc40b18d96000c37285bb0dd209e4445827304ae011424080fd016254d43ba808f09461c142c540b181be1d3c79f80b081fb011403480fd02231b2c2c587750e0a128a07ec47522b102e66f48d231cf2350c71e40b19af606fc06f8201001621bc00440a1aa6a020407e4077830e34d2022c0030dca22a436580030dca01142fe84670ad218f424f85bd2e2e0284a9a849b1bf606fc0588077083102c636585bb12a6445c6bc8410808b000c37288a9000617f42b48045002a34ac00185fd0ad2011400a8cd90c7a1b9424a85bd0992119c2fa80b101721ba436585470222045ca9a80210b1633acb938220822f401479f411192b2257c4ab918312b9011600184670bea02c405c85fd09021b9437485690d96147c07e80cd008902e6365944314f6009cb5b4045808a02e400840fdaa6a021c84840b984c201042fa939911ca33a452885ad11a6134451b40458e9e037c4af895709a23b947108d67008a398a058c0030bfa15a423380b1002a139c0398d2b113102c600185fd0dd215a43658467017216ec0668481002211d431e84a30b62222c2fe851f01fa02c205cc6e50ad21b2c233901b023203ec05c819081fb037c79f9229115a239a058c74f01be21fc440895f117a001403984d9115a3e4c4a7409b9d8e37a46918e3d07ee366203bc6e50d96119c297873b092d013e66c8f451ada39a41b78db8805b38946b6804f1d5100463a785df1dca3b1c6f48ecd1a4639e471e910304ce010439e8e410e9a3b8401690c8800f1d3c7128913000e35b2004c1bf0221000e001825908c650cc9ae851f28c25aeca4b857909f612940b78499092a00240db809b0bc633640f683930022162c38180770a6612ccafd409b8006096400496bb036e118ca3084fb092a12642bc816f21b61294a4b943326ba147c25b84b5252a56e404d80b109620e5cb2580fd0022098402f94070eae1efc7128243034e3582008c0111c7902c608b801119f5026e4fb80b080130964231800328c213ec24a84810af205bc0bd805900da5aec86d84a5292e50cc9ae80090246162c8d092311a5a026a091c25908c64d74001949728665184b5d857900da01640bd816f001213ec24a848121b612942c591a1037e026e53c809b1dd9002623184fb092a126423a811d0012473c34484b12456423c091411d896e1254492849908ea12c4045808924560a347e7802b07820c6c08e411199b24c2416d82d281633d1c7358eed1c4e038421f409f8342476a04cd37322ba07ba022cd932d49000e001840704b1003641f800d0ead000e0018eea800f069cb5296930eda0bf404f40038ace09649ae80030a6a1b2c2ae851f000e4e8c27880d101da12940228077036e23348bd858e80ef02c404c8d451e723cdc03b8da2816335bc7c78f8300ee36ea04cc6fb1ba209a404c800102ba33e470e8d7500ef090c03b874901610006a77873100021c843a287c30162090c6d64099a9de387c6b1805f1b5e057404c409b9ade389c3d88dba80ab53bc39880550e8a3584a3a8dac808b461429886cb29761a9c87486ed0676233440a928f1dad001e2b3825926ba) (ReplayFast.packedGroup 6 0x36e498c8df703361344884400b801614c429a868d01760e3c1f4400b8016079a07dc04705d9039e216802a81c314dcb5840cb88f2032a06fceeb1f2a36e46b681fd1c49036e3009461219a15e205dc2d5059e1762058c56b1c490296314906127e1028631490b0809f22eca7f821c807b0004231935f27da11d42c5863f1e66000423193ed26be11d42c5860101f20284231804f007a15e2050c05b009a3f84185407985960b54311403d8d9615a401e40558c5252e49f8404f8d4a15e2001d14f056e0aec6cf40018b12013c001800102f2538436586e50422046410581d501d2015c99f84070dd2162c38280550d1a117c297807911a249047b68219044101e67a294ff0149015610581d503a203a403486cb0d160e542a2964b0b8e01e2027c00104161624000800302f2538410880e900aa013c03486e908ce4a4c298937900f34b1411040558002162c001817929c2013c108970d080e03d438286cb0b76076405d8545267e05e410880e9036e1204233840700d24ad4a7f821d00f2500c0ec970d01a2538437286e90142188430e84910df616f48028e2505d202c47218f0d1f1a136402a40bb80ae01a407a86e50a5e4de41c7833f078216f43d2903281431a2c92088d105420f041ef83910cc61272027c5890002000c0bc94e1041617e4233804f2526013c001800102f25384240820b036e08440748057267e101c2fc86e91f821b2c2dd84672502044430e847708f202842978fcf29fe49d410e821900f2029647c8aa681434de41c783190781013e001800102f25384240820b036e0844074933f080e1ba47e085bf0d9616ec298853503b24de494080fd009e50bc1f794ff043a500c03c809b017602946ba80a11c3d02ee14f8aa6814b06846b18cdf0143110c212409b9c36356c0d08e9280f3103c701404fa6d60bac8f54011800e00440e381c91b0900466c781cb1c61001e6d58e5b038a3a4a000c00700020044016d46122b900462c480070022000c000846729c201b430286d102de05ecac794330c7a162c38195352462021ca60865b0b920282008c5890002000c23394e100da181490886d102de0164ac79461000e18f42c587030232002c31e86ad032e405c1cb901f26e2585a005c6d107260d82003c5890006000423394e100da1814005800702de4dcc9ae81bf28c2128446285c70cb21062007c4330981002e00180010016162423394e102de05ec0a9958f2866120400880cd0a3e017c027400b8006000423394e100da1814ac79461000e5aec9d190890cb218f40058df9203d002e00096bb28c24e8c001846729c201b43028659264a52c2003c0030002001c233946129c21624036816f09421814462865b0cb25832004c27f2911001e003800308ce0004a1994e1001205ec0a981b70a3e39e47638de91d9a348c71e912d107e099c020800f0eae1204886911509aa002a004c5890002000c23381b7286600b2003c0032cba000600186cb0dca001c298800100124a3c040403389ba5c6c77f40098006000400480070a621b94365868d08ce4d749b9803280bf3a347544033861e14d41d481eb097e0f241c794ff1366301c5d18c0b0a023a3a002c1851b2d00062c480030dd20024003800103be582c0ee81470a621b942b486cb08ce176c2a3800501f648a41104005a51e0ea42648499092a57ec34686412536029406d901d00a62042000c00900f2000400280331d8e017c7724005800e50b400085df00f200240a385350a62012400186e50dd215a423381eb01c203ac07d922900e6095c2fe93951c7e37a2000c0790012001c29a942d009206dc00186e90ad21b4c233800103c600cc7a280df000a09e403992b50176041409793351ea23dac78d835d065d001606f81b700be33c4002405f825e0314753403381da4e8a000c0790012001c0a38535285a14c402481b700061b94374856908ce147c66c81eb01c203ac07d922900e6366c12b85fd04f24e54019816329fe026c6c0805f0886000204dc163006633640028d3101350386365918502e9026e0b18f4501360bf417c830081371beca7781fb21761db488280e1088236b404d8d6080f312040048007028e50b429881b700061b9437486cb0da6039c73c8ec71bd23b34691912d00f204040af826701ba521c346873d0e721e9c3ae837304c606241918eaf07060c82073c009000e50b40db802d890200b2070ce9f1c3e521c6b140db8e760c82058c2670eb1001e00380db0006002437286cb016207b41c980818102564a058c00701b6039c8ae4007800e162204dc76b0eda1d04882837e800f000c00480db000e03842409469036e147c058809a81c3047424940b1800e000c37480db28d21d3c00486e50d961b4c28f80b104c2048c24981ed07264d1c24994691a0212640db81191bce065c01080e109760b7c2e4866281c30384083412389321b943659185023a07b41c98de70cc20fa2083c107034e352c6998e4719bd02c6240800700061ba406d94690e9e00240db851f0246124c66c80b082471204a3481b70a3e129408e930901c202c208ec4670ad2139c91484990dca1b2c0238015096e09e42bb95fa816302c40fd4007800e162208bc1a71a950416082812f1dc904160978d80800f000c23385690dd2002406d9469020a037c3a781b70a3e001c2ef8ee51d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8418b8ad50c5a51ac1be4395acb21f8c459437d8c86330465b8c8f08de5a2c411907506fa56f41ca43a198a217846608cb70a062d2c4708b9481ab0dcc1b083e328d603521acd5b506b20e8206ac62901a911461b9836107c61c6206ac0d508a1117e6278c5301aa0d8431483730d8e4efc22843619a360dcc1b08c5317563f2457b8b67103a43844369635183d11466178c3d20be3032226c6592a91110634486ee86e70dcc4dd4423900e58da1b9c37318a90e5665b8cc12242323a1b9c3950b16108c1df8013230e0dca21fd5bf18990dce1ca84230b160efcaa28372884f39bc43a4423985e108c627442588ea48aa211cb330c8a30f42818c1f16ce1a8c919441b8bce4aba20cc26f2a55104634e93c6872b0e5462a440f903a2d9a206c18507161844b2943ff830a44821fbc5032d0d0fbe3c9886087a71a6c27f8fef2c69005e00b856e8767385c76c819b1d150eae7868c4e872b313c3228c3d185e46e45d5437fa2963b1a1b9c373187a30bc86f8bf886e7191458b436f88da34621b0cc53076a2eaa00bc01706bb3f9c8be830c86ab51a40fd434b9b12217a196c83703cd005e4dd834b002e1b7c151801708ce15c40b781e70b764dcc68b4017a2fa3f9c1518351002e0cb21a8d2211d510d2e4dd946905463f9c8ae81fa867f2e5c6ef8abf1a3d0cbe80881ea8597356c79880dd0595035e06b9388816f40dc05b432d84b2313a165cf311cb636ac7a593891e2900661358018813f255404f93a483730b2c0dc8eda8643466c9ac431b99aa38e46f140d3a3f6034c6cc412f825e4bc2183c45118b21abc63442ed860e1344176430b80de019c27c427daa565c7c13e86f0860f30942a48c3485230a4400381c71b050c066c592e485f3164c77542ed980e1524604410382063d12148c1c9000d040e6b68e251ec63d5419692cd020502461488090859706e416542eb85d606f48fb42eb9d22070c6c641b9837236fc71741bb9cf236640e48edc837306f40dc8e5880f706ec03d42e19ee6070473442df8bce240216dc5f70d9210ac8fe42d5860e2fac51683db16ad01c620e841b00e2511a169c54913d50b3e4f1854d13b90b2e73b81c71c75038e0718a7684674f5c11994ec85770eac55183b7164d0ad635e86bf1321090e12182b4857301acb3942b596da497454242af82ce3c1a136c24b05d1099623696e084c7140c860426195621024552425f8c8a594a12ec2291836153c61b4257a5ee4be45474245ab4e1652121cbb107aa291211bcc370bda306a114c54d0a92309a110c3cf131504461bb8110843b108c4e28ab9076e2cf210cc21926162a741de8bb4843326744b783b3138903566298aaf077a26ea03dc0d500f5080688091bf16e107f6b508169195d078e0f18c6882b3056463441fb9c4a35b40d38eea83c726ac99e899683132ec40c28c4282f731a45b6836d167105d67548d6d034238920b1cc7117522d94b508c4482bf4aa422f41598cbe30920abc5012665054e6c282b91c8904fe7338dc2820b1acc34b92ad06da494a07ecb5f06da2caa07dc047009a12fa059c5012c890016059858b077e000408280050166162c9e783bf0d4a03ec1ef830481f715a4365856701f603f2091c185122902ce0598e9b0009033e0c28ea88167033c0594005800a04fc0918141077e0004082c3a9020905061f1960a827f04fc0008c24827f0014000813f0d96469209fd185075257d45d88c4318262bf45b691330f6e2072091c001184a001400083a918d6310c9509133230a304a08ece7510e504660f6839303cd045e89a862f091904461ba8072820f0494a0840e1a0f241ec37e40058166162c00083a901c200141df8105984a310c4e08c4f148a00f459c4005800230945d88c43138229141ea800481c302cc2c580010a8e033c1df8c251886270459c8b6d1c1a3f1c60983d920a62bf2067c001019d037e501880c819f30945d88c4313822db41e7800481774a2c77540b98d361822059c00118d902c634d850125724832047cbb107a62bf201ec1252431002e010965e8003162c000803d00161c14182858908ea0b3488b405f85121852027c1171c15002e00580db0001002e2c48001279e15a42b3858b0e061b2c07d803d001645eca79827b0b76013c466805f077e064c18281bf0562345c06f405f8b1600042b486cb001646ec8bd404f8e061b2c8bd8705009e0efc19d9143019e2e6428484a319c6079a027c56906f1002e2c4800104fa15a42b3858b0e061b2c07d85bb279e00f428f8481009e0efc18297190562335c00580bb032622a46bb80df00be02e2005c58b0002013c1829197056215a42b3827d2e320efc38184810dd21b2c07d85bb0e0a4f3c01e83a9036e002c0f681eb10ba14c4afd873b0c820b446cd808f29fe08740588bc715862decb328c90816313640588d231bd23ae47668d9904ba057c059408f9ace3b947108f5111123bf2005c2d500f2002c6f3849122f2079c2de85310e75013e2c587030902000413e85690ace1b2c07d85bb0e0a4f3c01e80e101fa041404791792e32125c77580b1009d023e32d91cd07820a3c2868623074e023ca9a4105860a000207ec1ed03d614c494791f881c3000405d830507be0f0205dc0010ad2159c2c587030d9603ec2dd93cf007a147c91880e11d523e547348e251dd6) (ReplayFast.packedGroup 6 0x185c45f83a90246491c1448ae287ff304c057d211269a06dc01b8b0707160ffc0578479030a57142378809027a4384248816910662bfa248d5c5100a209c5b78a9b2d162a5a23cc47908ff05a4622447997222e3ca538b84815f30740c28b61184611e4ae18b0f115e02ba23cc93b015e326a1ffc38b24224d341ff8b5f02d230521ffcb0518fa32045ba84b118fd0e2e90886a50d8e03d48cc858521ba1bac2d1861726c213d445f91c100ce517441081210b79023e00c8373071616146368a6d07fe191c23c8c492b8a11bc0474479994632745668c790a064a1a1ffcc8b190631dc91b8ac687170e2c60983ff08f230b4ae2880921c22aacb338b6288f319442c28479030a57144a58805079e2d7423f8a9288f316145fb8aad0c720ec4143849121ad0ffe23c8c1b2cfe124c60e438b8b0a0ffc25d84c107620e2c616923717e90e2e14383b1071648dc8328b650f963f7ca74438b97ee2d7418a838a898319145568aab030a5b444a544bb98162a9c2508bf087ff19146038c1b183a59b41ff8aa8896f179c7c344af850e3f92253c11d180112861d89236892f1b242fa85d688f30f3c5b04477980e2cac5538bf11fee303a1ffc13d07fd1146266848488571acc35f8b8a87433f443c2906485172fc43878aa6811f2014af28aba803300640478bb484031af48d5408f811e0a2c8618200870f3b646ab819d1d1509b6146826c80c31984364877900c10b6e00983a0849350b468b40618cc20b6c03090ca84030064246408f8032023a0c7c659085617dcae5408fad2231cc1008c3880cb04441504061849217e4aa4401986e60a2c03090c300320194aa9847717622e9c5d98ba5095e59bc87c8baf10ce176c2f387eb2afe2eb44a093352b65019600c90c300ca0064861847717622e9c5a984af17662e845d2966f175e17bc8e58867175a176c3cd83f32cd6004c592406587ca50a438c86b1175e2ec45d98ba1070e1a442534019a18608dc032865d233a107caa990c3011e0ed40db815908a22d845b28adb09fe0062032d34d076a430c03290c3011e0ed40ac845102b22d84250854b031d04767078bf2811f309c57f8b6f07963fb2032cc3716c62bcc0328bf480330a242a5811d030a1adc1da84b7259e24cc43387f110a61fac295954110e20064abe406180c22edc030828b06e6023c61d43a182221bba047d07116e6023c5819553180a4afc430909f18563b44624408f87963fb4615406180c22ec423c8c3480c30a2c1b98061174e18a4b2688730e460e82030c64500c20ed424b86292701018635e808f2372554c2488060895f2e9c5d984af174912e635986bd17bd11de34d869117a90e8637c869b17490e1e32185e10b86170411e841f2e69047634886b706260e8492a408f876a047457e81891886023c90a8862823b0ed4314864510fa46e457a4061876a04746248c050a06061448580610cee0e1a08ec3b508ee310c5fb811d20b112de1da8503030a01841c444a7ac46208a248c3cf16c9118e58982bf25210a2e231828b176a124464a8cbb198e0ffc40490e1094e4d3458e44a7830a20cc5ce449189220f9438c8c39036e248c25344b1830a570a248cc3909225a44580880921c21f7a253cc4718ca02bc60b448d89a631ba145c46305162e9c9a69211186a0ed43148c2d186630245798b63030a11bc18a941c8517118c145934d24222ebc5a98ba315ca1234120925687a75a2c620428b86e6118c14581590516129c25b84a7062a1b141da83d302d212e425843d387a6309a228c16908a112de1da8b5f16d612dc5b744b99846309c25bc6912d164edc65644b19822305460384af8a964ef2253c3b50d9a1c64a1483c909423fb4228cc2708a22bc2250c71907921b34a1486570c522dbc4638adb11861adc3488289254632b458f89110026176c2f383f316d10a2e0db927907920a2c5b683151ff6310a145d2790792484449d828b094202bc5b28fed183912866118fed16d50a2e6038fed16bd02be210864d0d82140c23783ff100a200c3ed88270fe612bc25488eb109e149c2968667099e1794a6c96f92bce1d1414580ae893b13dcb2a447996da30941e78fec88c7118c61d8c3908f232cc5ee8c87076a038223cc62908f22f6483e8bc288f30ed423c80e1192e2e141e788b888f30ed45bb8c85079e1afc0c28478892f21843bb8b6288c7118c639907118da3064314905f1891118e2318bb52d2208061008c46892713dc1ff4491982e0ffc623446388c62ec4322906710e641d4246cba32d922ea223cc6290c8a416438088730cee4fea231c3b50d7a118c23b8c430c52191438086730d362b22231c3b5079e2d7c8b588730e46118c34d8b6088ef1af40c2925a88c758d46568c2488bf1a6c34e8b2c88a318a434895868743219c281884886e726ec00bcd1b06e6005c1f18ffd21861c641d08c3c88471624180959f093e23940c5850b251d0e866278c0d189a2bdc55783a108de18b414295a3100903562378450802f346c1b9842301aa005c35286c71f921bac86e85db17560dac93c83c916ce2bdc626831524c911462c191132d15108e9088372874330bcb648c0c86c30c4428e40d586e60d841f1845f18a2035465a8ccf197e1a44569920b10c2427cb648c8c86fb140c211917681ab117c628837306c20f8c22880d5199a)) (q (ReplayFast.packedGroup 6 0xa9c06c8c05044a19640c786c909ca175469c902900c9085e10b8aff2ad22bca10bc42b0ca6104461b8aab16c61a4410b4411aad2412c1de8ab6866b0cd4329864515f90cd619a8c35156a1af41de904a866b18a419a88730e461bfc37c83bd0d362aa219ad64d0a190bc65b28af518860f6445c8c1c82c30f7c06290530f3a180413796e7065d03665b98c6729f2317a030c06101b20dec59e8c6f16e20db47aa40d980c231ac1b9801905660184639864518722cf417880d92aa6300c623846d02c1036663286bd16e2133c623850301b2422a178cb3d16e21af432c83e7099e311c281871310ea1fcc3548c5d0d4e17d448f4161a0ee311a06cc873108e30a2030c0610822130422f84d50982117c59780190566130492a886710161e6c434881b0d3a4f1c1bd855d186a2d8c61b89071212031482986290c8a0c44a7b86b906da59ac6d282f10ce20cd42f985f102c203642ac44c189820dec26f83c71e91137e5988b6506da3112215c6bd085512ee1e3839e882331c4030c41100c214ac26f82b3003215dc25d44df856600641b983e7097614aa1f3c6590d921de41f344bb88be147427b8b2080c31044030854f166230b44a18861041a1a7432286290032130415984bb079215ac296406198860dcc00c82b308222cc4260869d128621a4430881b041a30b4322862909760f2426f8af5018a414c03082f1065e15a4338441180320acc2b384110a662d4465e8cd30d3a495428185448a6714cc61d4411882215de1ef856ba0a61e741378fa7078e46c22b4c4c91a71159e1b982b300321964364877907ce10bc1e383052e063caa208cb3f160631b44a18861041a10422aec51d167655a4597451d8d3a49549e3851c8a9f310c295c52b186915164338b9f2b0513de27b88730e46250c597445f88be4f1a299cb730a0618a436291e5167d14b6296909315e914b626f8ae08a5749cc9e343e7ae620f7c062879d00c2092c1f381ea8a3b2184106850d96c613de8498af289a71b14354442f87762cfa208c4df18910f9e0c6888f085e336a159c019082224a41f1871905664d341f3817d187203566358c6f18ca311c28180d50bc22c3456288b3107a2094b2c8b7c87a7178490442b388224d34208801907c61c6449483d30566134c55a8c1326422bf2269c62909a618a460a8ab7077a417a159cc35186e3024348966f10d2206c3148af3186624e415995e689a71a449e086290d221be4434882715de3044b2c8b5e87a730b41f187191252302c84e83a9188631143488cad10d2209c1e94411882231cc2088c3909a61044b7b8c1689e72dc43548c5c89bb1a5c092849c899f2c041ec8b708823134c20884ce89b31f849f743018d4e0c0226ac3bb165d118e210846289a7311c6248c0b185a30748b5869b10e61c8c93b8aac899f306461d96c9100e21ac9768aba8823133c5538c09077a1042267c46f01c219441de90771555104697585030d7a2d3a1bec41118322cfc1be8c3a882303845958411181113061dd8b3089771af4380449d8a9602ca11bc0a701524dcc00f8067262500661b98019011e08dc23c8ba7269a16149088baf21862ecc5d88ba916a62a745d08ae5174a1a542f0862b0c86140c120846d04130a14804820888f308dc5db8237174e0dcc00c808f046e11e40629553153a2e845d284ff175211b443296df100a200c26487cf0fe6429425f833308f6107ca408bad20b646845d985f5281d11e61b98019046e16145d28a9d15ca0a143298ba10c722ea4236904d10c90fde09280b284031914100423786e6023c00c8479218608dc32e85850e3a0f24908934d218612740c283f707622ad455b8a8d1526570c55943f7830a12ec26083f7101243846f59247152513065ff8b5d15da441c5fe44bb956e300425c8c68893b430c23fcb6508fe307223cc49d187612741b9801908f229b42c28c6d1576301425cc62d050e0fdc23680970cc912761b9801908f2127423c81852072201c43c965321ca19145b644b1ad862d8224ec585186a2fd455584938c8a458a248c2ab15f911e66218447888e3122228c3b12cc9111e3228aad07620ffeb328b6487170bdc57942ab9efa2bfa0c1cff7187d023e00c8373011e060c9a69211175e0aac5d48bc917ba2ba45ac824124dd0aae9088baf269a00dc1c582ab07fe2e8c5d386c108425b248da88050a96209c57588c916b50ffe5e78bc117aa5a2c41183f1a0ea5b22155d211175e2f145ec8be7294e2f420c1c08f03060aac5f74371a2660d6e403887927cd0aae1b98019011e2ea45d3858507fe5b8c5d14183811e2edc1b98019011e0aac0db837103062f0c5e78bdf093a44ca0c1c4b90c8a419c4399075030644cc5d241838c8a419c439907510ea202c3f987eb0a062f045e586950a96550482d8871207225048eb90f3088e0fc42f0818306b50ffe237846d17710dc60478ba8855716141558bcd177e2f845eb84cd17d244cc40287cf0fb623544a68371080211445f642ab87fe0aaa228c421295646821ffc6450b0a1a941ff846f20ee2f3c5dd91332c42201435884510eaa2f6a1ffcbd90c8a16148b588770f9e2f445de846b099a11444a68be2855719142c28bc31772437c5e240af8c5a0bdc14282aa811f00641b9808f269a02bc1ff8c2518860564ae2880921c2061493c91990792) (ReplayFast.packedGroup 6 0x60a057c05503623fd41b9858500a611da02ac055165e01540578b3c83ef13443ff40af80a60acc0fb8055015e2cdc3608421166214b48da40af80a60acc0fb8055015e2cc4b648805100e1f6c435846f0d9a195c90f8b3503f22cec8db8b2c83f317d459c85d30c8e1344af441f780a62cac02ac05306fa30241598055185a11bc286405586fa30e402982b31212241c60486d3185a30d41dd869d0c8e18a426896dd12920154714859908a609a40fc81f70ab509162a4824486fb10bc02982b306fa311cb6488051006427c3ed880d09aa31bc3ff84d118d51356623846f0a0631ac32384d10952165420f913d0a4647fc279442f86fa014c159925510ce1fac4538861213e5b2460e437d80a6305c02982b324aa219c3f588a7180d02be0578b2f015e2cf4057805305662cac59c8ddd1659091612288a6815f014c057842f185a30e426a837c885f10bc60b96f7188d10be34e9255278e2184a528c0a815f3124217837d18e5014e02980af165e2cc4295934d15b114ae58f82f1164a0f2c14481851b9e0e32057c05328d6014c295853307c64bdc1e080ae8a9f31841208afc8a8b0c443af453385e20062295d0c300a5143661b869704ba0fdc60d44c197e6025c5544257a5ee095c5924487a44e21d2206d5d3188502be2c8856f04ba3d82029c0af00a616442b782bb84ba3e6202fc64900bd02be0578487186a30b43228b2f18360cd4351923316c502be02984870982143431f8475015e48ac2958c4316722ec415d840c8a571914b26852b166246e4592452b90ea1fac43992f7114e2e943d78c1c815f1af40578c431672140c50187e7114e3092057d64d10ee21e43c187270a562a3c5988ad904be1514057819f0a6515160ce85338b2e14b62a48b2c8a57593443a87eb10ee206c3c1863f0d4a229c55483b70a3b2bc455488dd054e22cca9f8c208a1b08741e3850d188e31ac12f817d0a3a0614ae78bb48a3b0c148b28f2a8a1b1f442a7450b87b22d9227bcded164a0ed459e440d8626103226ecf451e423d546dc80d71cd1133e43b887321fe21e2260c053093b16442c441ff8c4e07fa243c053167e30ec5b986c5062231242818c2b0d46121a217c42f18e50a56237842b04720a5460d8b2d184e140cb64880311b62d8214ac0970c7211bc899880510061f3c3f592c906660a52248cb2917ea2fec5ae86bd0a0642acb64445588aa2a4a0c1c18317ed0cd62818501183506c60298335003206c41b9442b97e62ca45fa8bf718021a8c092966d0939104e5968c2706da2d8214acc5b282222dc6184239951e2adc5558aa909221a8c24e4183955a2cc40c18c1c83631c0c382858507ce0ea40d88413047205f42158295100a201c3e788792caa305455b9065180108e6209823925c6505c0ba4413967230d46218c2518ea137463442398472029c054889d29be554401180211bfa548c15c423984725cc411bc1331a2d06c638187050b0a0f9c1d48413046e05f498d845f08560a54404876703f607c40d881af0922025c5f981251651124654781251551117e59c8c43156a2ffc8a08c248857302c5568b3117ee30748328097024a1d8a208cc0b155a2cc45fb83a115e90e3e54983d9151908de209823725c605d211bc413071e0f7c11b8d16871f104c1828239046e029c05494df07920e3c0118021003e104428595231bfa4ce4b8644138266009c01295230cfd104661a8c431826492c8394239860a08e41bf43e7983230ec55d8585180a3124982928718d90e5617b8af086df0bdc1554295acda15fa11cc4110ca60e52029c33500320dcc02983bf062e1614aa28295047240ac96893cb1fea07840c594d528ee23ec27480290a1610e448b86c9060a0dbc2098490872b0f9cae982f707290f9e61a83e7188508e61df902b25a24f2c7fa81e1031623eca6a9477005213a42858439122e1b24638405386e60cd4029801882c3351c7028ec880a7014c2c28161060a104411c8413167e301455d8c6d076e019211ccb311892310c5568b6518822fdc1db83d90efd014e02986590b0a08e2209c6530826194c1ca82f71e890dbe1828c43155a2fdcae9962a847305842088305047231c43298085072a0dbc209cc3507cf437c5ff436f86f6104c17b8b5d165230041b68f2284730c141bd84df1886574c79140538cb21a942c291930d920f9c042805316062a3456c8afd15e62bd456d8af90d7e18b422f4053860a08e40298c6d16722ad45ff836f18b1014e324842b00a62a4c2098b5c80a7014c35f845508262ca45fa8bfb08bf0c441db85030d42211222ac6bf151e2aac5528ab10622140c35091d122fd10ae59f8c0515765a3c62f4239860a2cc46248c43155a2d945fb8c3f06221e5c7e886bf2ba6025c3508d250f02212427e823888270bdcb15441196062bf45798af504ca2bb21cacabb1556437c552433580320acc03082f187c651aa10bc5e10729018600c82b300c205840c7d16501b30c147a24065812e11b447a406180c2019400c82b302c2085c178406598e2018603082b30032058419a82f080c30184159801902c20dcc00c9703062e004c6368b0315760ef4624806501b21e0c43496c681b30a14a8f82a70e1e024c1128c0509ca18f469c84552c0616dc7cf84130bfa4ad2032c2850c9218a44958c5f226a21a43c188272d82))) (q (q (ReplayFast.packedGroup 6 0xc0c0be81d103aa074cb058f5506fa16142cf859d01f612fca6a84cb083e10a421994810e0e432c9ea83a90782062c0c680e702f61984123417b98e2104c18296cd06de05ec1d68e1a86fb31c42d38e691ee612a41af86b316450c0e096941702ea04b42bb80990b0a4b8a096c12d0aee0264a0a81fb0b0a4c6a096c3510132014c2bb85930b66148426c83a10a5656142c786b1018a0f242b740998606014c04c84a50a3e06dc1be81d1025a074ca548e251b7239a42b68d6c86fb0c0c114934f27e6014c04c8577036e505c0ba80ef26e6520c971921b289a0df4010901f1032051412884dc860715dc02985a101320c0ca0a83e703f65344a6585292c8210441d58f2687cf15dc02981df128e0cfc98d802d0996461a181c05301320d447f4852125d213642c7853f082212d417c40998aee014c2d085790132014c0ea960b282e0f9a04cc0530af2505c114934f27e60c0c0ba80ef289a051404c43038af215dc029941728be4fcc0db81d903b6132c76783c107be05d407794830606008412684dc8af315dc02985a100a61704b0585c30af207a22e0c57700a6168402985c1028217161e082571ec517061e485c10b8750541f345c18aee014c2c985a10b81164e02986cf02820e842c98d168b83014c1a885210742163c358856e8b6f00cc82a45b38d96158c94e43e78b4e0f9a2d6c6cb0d4a22fc00286ee8b4f3d541d68e2486c70d8c78745a18d961a9437780051d9d1666a0a833e833f067cb1d8e78833f067c0d58d108b270f0412b85210765163e7668e87033a352a2c1c5a309ca16322bccfe906a115de1e3821d1ec515be63884df01fa3c4c209456b98de2cf41b68b70809f013c766456985ca00ca2b3d4cb067d13ce262952f0d5a07b429f8197096a115c27941a39caa068c73c452b9fd204d426c92e907424e84295853e8abb069c711455b833e375a22ac4551a39151610782f88a5b126c2c6452b8da2511215fc0031e623c2415f8da28a534574a65946105f1148e752819d1ad5148609a813300ce523228ec6cb07411046628940b166505860b0955908223b22286cd2f1be6069c75a44f38da210da18dccd5063513667f4941503cd13567598c6881cf03ec07384be89a714fc0268fd489971a04341854088bf2c6484586bb0b8905ee59b817b26022cea1b7c45f06de0e3a258c6b32e0d12a626f8c7109b203f2248d51503d911de0a28378886304d4036806f2366181218dce390636056c6de43f9aa5e0b94111888f1fa610c41fc8dcc88ab1154679819d1ba511560d3819b1a19032eb0180cb0945114e5d18c152d862d7a217d7231e150f4e1e98ed2832f42fc7ea8147032d10ae2fa8eb6807f010401f8d7c884717dc74044119a2a376a0b2c1650ff50f9e59f8b2b16622c7c59686bf124d0e3e1c78aba87a738440d38d50875b049420943a3860e33da07ec0fd18290e8609a813325d2050a1bec63f036253521b2d4952c1d0c9e7af85251cad09161228e8a852b01a4290426982d64dda098c171026109169e18e168453015c2d041f98c7e10920d8d115299902be360904080ab280c9424053815e01540298c2d181230d40d880170b0a0cd45fa9287155506c602a80af036230dc3528c3500a63024597859103f21b1c07a803728521bac57985db15560c141db83a105ee448c5fa8c310c7e1b6cad78423078107e60578053181230b402a81b1186e1a945978c3b18360cd47069133124e151c40186b10fd62e6c20095af275d06c60578c2d186a2cbc029869703f2023c19a81b107c648448ca8b6318660f4c57941b1815e07e460d8c35165e01540d88c3b1fea0c9c61841f98da6014c0578c09185a11bc2868b2e834313c47ca412f83423a92057c0af03f20154134812f166211bcb6488051006427c3ed879f101a08a435286c728522b6432a8b3909a200dc25486ef083e10841b58b370cae1c642ec83c907c62c7c11e8b250d8a0c541b2422996760f9c59c412f84d202bc0fc805500a608a435286c7285204bc31f86db075256bc12296c9100a200c3c1881b0fd6229c28e8c24848b0c146218c1d081a00dc2a481251bfd04be3638591048a0f8c38f8719025e190414a850308de5b24294837c848b1b1ca1486a50b2204bc12285032d9220144018809104e43841d685470dd6176c42783a30e3217d41e4928916a6134c5d643ada05a48441d1cbaf17fa2bec1d6831311bd09163638ba918862fdc57a83ad0c8e00dc23582890dd620bc62085f50e3230fc1e496310f663ed2114c0af03f208a41d182452d92383484f8c25101a0f9e26890ec848b310c60e84d104890e8e6138e0d18890df65fe8ab309965b7a134c1f904d22cfc32893bb16610ace2688fd8852b2fdc55687d518810a2e61384b1174909a605781f904d25b2440188070fd621e4453916b185509a60578c49183a1a8c0929203188507e60298b2b015e301c5af86c50a8902be02a805306e607e40d880af0b0a3fd45958a8f16622cb45948b352cda44cc11cd03d066507e600c837300aa014c49483e3247a4d3405a83a902fa161422f84110a0659b42c088050f0607e42159287047107e61458aee815f02bc0fc850300aa06c47fa83730b0a006402983e70d7a0a5402a8ff5117e186c4c483c9092211541d19287076e05f422f41f980aa06c47fa83730b0a) (ReplayFast.packedGroup 6 0x5a642ed95b90bf2179c60743718bda16845238a3706e228e22f6c49b0bda19de339851d03f518562d1858d09da13bc2c88615007e018463886738d960b6a30acc2b0c2a292a338d10f22e119a6a5a853e8ccf2704b1f89b28ccb5c144c8466388fe2ea232fc2411e2118d637e93f124a118be30e869b0b9e44cc4028807104e21acb378a1116da29fc4648a688b9f173c52a461d94b6298452f8a2106b22972181c30316bd185634d81812ce24a5c403886b2cde2ad2306cae716162b740b48b048c1306dc84c91af1a590d6e543860906b62962304ca63226629622fccc270962481a285d66f24162b3a22fca3d183a310c5b2803f0d3618a432288b9062e245c285966f0792215c434818d10363f3c9c590c718810f665228c250bf2304c34d85bf0c96554c5b68afd0a9e0f64849845f211a21dc20f860d0f1e02aca8345f998264a0c630411980260c5c08c43ed862e0fb49b388fa8b4316842f18c688bef49fc66145f398d255a453445f18d221a6c658425f98d6018412f8a488bdf17b46218629185a3074b26869b244517b62f288131489178e0c080a08af306042bc85e284bf060412f8c388bcb02842ef9705030228e22f1c7a31855109e2138ff28bbf18a432290a10bbe060451145df8c52191485086bf240e060452d45d9936e26e44d8918f1385175e31486351399174e35986bf1331173e5298a57149e0d6450f45c994ce28945378a7106b229ca2e1cd712a29142e2858af48b83025c86945af99523ec220ac133026a009c0378414875b19f41d645ad865a068e0d18a2a88ef4c6c23b45a793862674b61898a81cf0e7c07345a18d661a447d7906889bb137451c425b84b61cc22c9d30723790d66348966f10ce202c32185e106b224e22bcd03b207115be439846d12e515b60c091ef27dd157e0c08a328ab7164403089290031154e842897a83fb2e040fe8bd28a7b190cb2b452d82d2262a1ddc85913350db650c8a6514522a2c1b683bb024a0c44314896a8a57309c0928b3a816f02a4aa88069016d14a634d89b4817328e451580b91435148eb37869b147113664ac896712d2254434d84d927fd0e561ca8aa887170e2c555437f860a45941bf43478dc20d1a290ca6916da2a0c52f8fed145d14361398d2086db2864544836d14510baeb37869b0d22278a05bd2d7014e02a41728021016d04fe09f8de4837706ec1758eda89f7270c4da84f3931605a44ce44dd948e152c51d44d992a60f6c4c544bb899a28da25ccff3131512d670b8f611db23a2c2af8f5889534c0c4d744918c8a19444ed44418d0a110223bd2d7037e053ca048150885f0ec425c429182fa0a420cdc19b205d011607d8044882359d447743f98b6616b2069c09301a509b632d826c87cf132c58d43d38d4216ba1d9c88f03d50eb636087f4874f1aac67743a1939e10244fd40058ac600121cbc03713810e1e7bb895286fb26e44df8953136e24fc4d940f3893603cca1287aa86df017402b84fa86c73b740d58d5a825f35ac0978e2286bf49a468b432d830205fc5d4431b948e042451c43038aa63052173cb5f09a22db216bd3ad06be0d8a149c5231dd106f618393d0837706ec0e181bd1b1d09161ec8a1a83bb284c523836d1435068e0c28a3c832f3c549d88e5a82630ecc0d1855b1bd100060008036813335bc776819d1d55014e0cf8386807f014c04c803f02ee091409881dd27ee2802098c053048a1b2c04c803f02ee065c0ee8563040a051c0ec81d127ee447c34295d10261077604c9721007d065e0298099048a1474365803f02ee03bc9ab8563028e07640e891bb27ee447c34186850d4e14f4ae893e309ee0f0c2cf8f2b1eba3d9474596150cd6327a0a3c6cb0a7e132c2a0804d23a620b208ccfb9074d039e716818d005500fe04c803f00a6039c2b1837a81cf014c04c803f01ce0dec00286e71d9d039e0298245007e158c2c5403f8132014c01f827b08ee14fc02680e70b4603e422b860100e5039e0298099007e09ec23b837d01ce078424840e7a5ea07a201fc09900a6091407385a3007e011c07681190b0a280413f84650f5611dcb96913e823300fc07385a300a60914365819703c2021c0ee84d3097613ca01fc0e70b4616440298099048a147436586d306de147c0a386a50b0a280413f846508ee0cb49cd853f0a82141c22e803f02320a547fa8707163650f201fc6fb06363364afd87050c76095c67385cf07a600fc28687a904b61ff20a3c0e70b46014c04c82450a3a1b2c1b781970526051c0a281df052a4fdc854842f2c16447c34186850a7a0c0c0c6858d09320fe41cb833e8527168c36584cb0a7e15040f6911f0b1a141c22e8499091e4554afd419780a6091428e836f078e2102073c05301320914365837d008e162c35286eb04fe11dc29f85410a0e3b3c07381e1010e134c0cb829505264d8c382858905ae1d6c173961681cf014c12286cb06de039a1bec053048a1b2c04c837d0b161a94375827f08ee07b44a38ece86fb014c365837d01310dbe1b78099052a45721b7c09900a60dec365836f26e60df21b7c5a309364b5c196827f06dd0df6196827f0dd61a942c5436f940214b2181c3c3067d09161bd809882630f0c27b81310489091e08c8ff482f7196c21b412d896231c2073c0530742345a04cc57700a602642d9812d282e)) (q (ReplayFast.packedGroup 6 0x1b601a806d0b0a30145fb8585037907761df936702a106f651a8bff17e606043229297100e21e47f98b5c831b179c49e40f9900e21e49568b6d2caa2dba036c03500da161407c8703077e1c145568c1d1662060c04b812502c3168c2c294df02c20094099c13319e90586a89841519e903e69b38ff502a2060a036c161006a16140368705077e1c0c07c818d147229145058a1302e6025c09282651476168c264926d082a10c48d0418d875211b40c0857f100a200c40488070f9e1fac3b38879031a14040cf840103ba544c010802529f6029c11b40f9806a0efc1d480f914722914509817304ca28ec50085b30bea0dac52186bb1ee20c4450d40f9877e1c141d4846d0b0a06042bf88051006202440387cf0f061fac3cd876710f203e4280819f08020774af9842b037a089430882ad15ad07760b692b7282106f620095d72be610ac01080252a5253ec11280a702660f2422a908b0e261444289867b166d067e28085c117362a3a07ccc250c8a3fcc5b0406d8b0a4d9c0a885a300da505407c418d970630920a8cff502a105ce5208a0b1fee284a0b6ca8f04c22e6a0b0cc490b4613246158a4b08da0604ab088050f9e5a3455d415191f64b42098c401044a57ca08bc181170d03e6a6f805280db159c098404fa54a4a5a01ac035009e4d34908816d01f2168c01a9211009e01b42c886d30d8e49e408b935b03be50b42c6849509de13b416d83c3043212d208bc5a3006a466430b9279009e4d3490886c70da605b403681510b22067c4bd818d092a13bc27682db078605cc10c8301022e05840ef84b4822f27b44ea89e5134a045c4f3418d8b4600d4027934d02da25ec8cc8641242201b40a8818c833f115ca62418d938a262c4d9899d137e26d44d889b70bae1b0c18a846b051213fc34d939c82db168c01a9211009e01b40a8859100321b3cb05858d09da126cb0781df049105469a685912186461429989c300fe0772044c087298501b69a6921112520f8c0a080b52dea51aca65818d0d02530c6af832f27b201bc03690fb0c0a1254adc808901f301fc4bd408980de01b430281bc809f03e402780890b4600d490884c9023e05444b3896112c6259432186290bc24ed41754151845a047c1ad9269242258a49dc814f02a2067c037806d21f6007c30284950192459c7fc816c86b713948c285d9135a27cc754422da422132411680cd12ce23044b0896312ca4b3c32186292d5508b6861919b231608b2193c98d266e2682190ce9d1c5e149475141dd930a260c4bf898106b225e207cc089006a42cc4bd921101f201fa0b6d3af13c503e62d180350112013c9088953019a1b1c86185a10b1a13b407c913702da212a07cc4370ce2009c8e3404f832600d404490b312f64844027807f938a262c4df89c1263e270a027c08912a6168c01a919924f20e4c04480f90c2e1b1c02790b300fe4844225806f00ce43ec16d849529f6575c9fa86f3239234dc6d3404fa16601fc90884c909ca430c8c290991a56259c4b0896312ca013c4ad4161864e3d6a08fc6c7234903e607c83208113160c01a85a3023e16640b0858d09de123c24c849b011229241af81be82c34844a65906f06b62924225806f21f610dc695849509324264367960b24620e8a08fc5a3023e064c2c6849b078a014a044d18b01920224a59411f8b32160c2d18035242242cc8c5858d092a123c2768499093605840ee8523242217242e7861d08de345c34d811f09ba02ca0eec249037d0586859921102c2582c304862f0b910586908906f086e48c41ce86230e2a0e8c96183ef122e0dec0ee941502c10e8e908960f226e57b4a16806d0d061814a9283a28b33168c01a92790d8e48442c684ef09da126c16d81730b3117b65218a1b0482283a2ccc5991a2d05cead781350d4e01b430181728b4336749dc814f2cea1bcc87493f48b3348c42cc45238d9e0924b07450b82762dc2027c92106b2287201ac035009e311a246d1cf1a55117e68b971d00a50fbe84c8d2a85c7462c1718fa2809f00d42d183ef0b1a139424d845f009e27bc4fa89d713e20bac3598861041a54c2027c5a3006a0fbc2c6849b08be1254246837b09be013ca0a858e891b1394264874b091a142c434881b188618a4b4c85db24fe5bca246ccc91916332c31486472cde21a440d866d0bb6179c2fb445f937213bc2768673007e147436584e51892345c19f835b032648c445d845e88970d6c8b78d2a87df00d42d185910b1a13941f789ef13ca277c4fa89d70c521a6c911916a87df01842f78c4886ff191415a870a86e30fbc291435b81da467a04ec09d1dbd00d601a89c5006a168c2c684e50cce271a12fc9d32e0a2752096c3cf131100d62d18591025a163427784ed006a097c01f80610ce6123212fc1930b423aa201ac5a30b1a126c27684ef09ca1254096859104be06dc1b88f811dd63e640fd835b006a112ca16932f122601b4469952b1e890dc601f831710ae0dfa1adceeb03f635b47aa819d284e3aa212fc49b04be31cc33b837106b5097e12f8c728b4306040c28a3087b31e74b84905286e306047548eeb03f6467c93496e4833f019c076814f1a5504b630a85a30b1a126c27684ef09ca1254264859106e206dc01f80610ce60f640cf812d0bf205f4348926a87b3038431a886910360f6407080130c52) (ReplayFast.packedGroup 6 0x2d61ed8a38808b14241258044811310cc90b9137097e1864033808a809f219440388792e0100e632296d8806b00d42c2804f007200a44dc85a324224d342c8803f0026048ca6f80190d9e582c8c2830521f60584a31840d11c900a601c89b9007200a40b18029009e00fc01c80350b0a0efc8158ff5079231245fb8c43183a30fcb0f8c448053013c01f8039006a16142c8802908f243142d986cb09920ddc1ba936109d64e6c5d48c1d007631245fb8c43187e302c556862b0c8a12ba01dcff5068657ca014c03f27960efc81592d11aaa185c30c81512a8a078401483050b4600ec87d932f081a339a01dd1c509d2131c19e82da8073013c01a81110072168c2c280890b4600ec27d4089a422161435286c7218643748cc86eb26c243ec30b91c127ee22fc1a181212be500ee9a683e3028202d4a35818b011243ec0a68d5e807300ec08885a702ca00ec088804f006a16144da8501036643142d986cb26c24e6c01c899d131626cc35f812c807316cc86286cb26c2280413f91c509d6249401c913f02860f9c827845d0c76592a0d9c9b1138226744c589b7079e08020b2c111138d00ee08880350b0a00ec4d88165045a26d44e0850108da168c26486450ba6262c4c389c312de4e0c3518311137a121439b4165877e40ac9688ff5079205f447485a3044a13240b289d1139a273c82e89ca8077044402780350b0a26c42c281b3138e168c0ef82b5138226d44c5803b0c8a46ac6a9905308321e7201dc491056a11b44e089b513160cd44db89b3130e21948d586a3062222ac4028d5328b258c44df803b1379077e2d98a012e460a549fb84f5028a44fc1f3972f048d06ce1df92d11fea05f44748225136205964da892d1379044602780350b0a164401f80130222168c90894df02460064367960b230a43eca318d1702c313140ef866882470efc84e411d894e2e82088c0350b0a013c08881610b2211e45f98c050b462e8455283b1050e00fc5ae811d079e300409185b314022fc41bb91c50f550586027803f006a0efcaa285851aaa044481592d11fea0f242d184c902fa0c146028bff154a2bb45fd8eef21de41745fa8ce71802509c2d94111822205940b085010b461324b6f8f42833f18ac31c8ab482db0bdc5724111809e05842c88479007e00d48628a010b661194088859108f2431407686cb0b0a2804232939b0b660d1c01f801304fa537c0cf816d0366117a0b6c70527d60f240b641b380261c1cafd83430cb657ccb86419f87d216da0c1c1fd18d105960b0816482db164423c90c5140211942d9803f002622fc7fa884119da185c30d91c103be0fa4a6985d105d105965d28c2b184a124c5544161806a013c0b08165007e0efc81592d11fea0f240be88e918e255841128807125a21e462d873318b1059601f83bf08da22fc9688ff50c4a05f447495610b46089440284c9125a1f3c8318ab082c3013c01a8161007e0efcaa2831708da004c6138c2b15e23094588907718362d84849887710e6209c83a965918461b44807891702fa13f4aad4161809e00fc01a83bf2a8a06dc2c285910da622fc81592d11fea05441828d55079207840be88e9005233642d18417060a30ac5788aa9098230946108eef05ee344c69d8d41080a0592027c035009e05840b68ba9023e11fa0b6c16d136a267408f852d1385048636386eb21ba0cec090416d8b0a05b45528bf30a022e8451a885516b905ce5d184cd176105b60b68a0b147229142508a2a82db05b40b9819f232e0604ab088050f9e11b40c181812ac2200c54e8aab02d20f347de813b156e1b1c1b3417382da05cc0cfc24916d905ce0c0816d2ac220143e7846d02e6060e31c8097046d05ce0c095611012438454e8833151905b60b6919715522e9460d842f184905b60b68a9516aa2e0456f864922c505b65548ba515e20ee46124161806a013c0b089b90b0a05844a989c1136225bc4c5816d216625ea0b6c46d0c560bdc14283d7210248444df41618b0a07740b68c1d155a2cc40c18bf7024a18ec355809702c105b62c2816d1472282c0ee8a45142628d41db81730c761aac03690a700ca283a0b6c261030216140b6819f03ba14040b68b29024a099460083b717fe15f44028803101244743f5876708362e6c45b81b317f610045fa80930c761aac03691a10862345a132cbff0c5a430c7fe966d17e22bb42c08647050a41320cfc18108da558404b8639100a1f3c11b416d8a0207745478aa52ac2201440187cf0fd61e6c0cf816d08023fd4af983a9044a2a4c18887c484c316140ee8c2515522fcc2608b2d076e11b413087d30f0e1c3c8598af084c318b411bc4890992168a0dec3a9253e095a05bc98712de3ecc4de406da0de53eca91404f806a01b40de804f006a16144a989c1137226c44da899d0c8a11b4b0088052bca25ba027c1bd0b0a013c5158a3d148a28e451a84a11415013e2c2804f18862ea41ea832d17522fdc0c98aad07d62d9404b83b91a1202dc57a404f865a161411b8bf3009e2e8211bc32d08da15fc11b8bb124ce2db211bc46d065a15fc11b880710f219147f9824996a612845494237974a499c5b041bd938e16146028a4b185631245db8a6d2c022024870923516e501b603680350b0a06f44d88953138226e44da864510ca201c43c84b8845b0eec50341bd938e)))) (q (q (q (ReplayFast.packedGroup 6 0x7e4940858883f344fc0dec68321b6422432c9591222a11d431e84c70c460b6410f40fb8d060ab205fd0db08ce422413986d10cb21de42b1919d0aca4ac427592b500e612f425f959d0c3202fc47693350d0616f2073c3052e063d12021c04305f502ae94c81e880874614021407f9362270c4db85171371010e02190c300fe19742c885330e3a26d41f1899d02d2270a021c5890086430c32e84750baa18fc31190510d021b3c366858501560e8c90d84a309c6549415584e308ea0f9406281f920fe13140f581ef27e63fc2055c07f0086039c82882b1060a1b3c01b85850d9a03ec05583cb037a092410b8ab318660bdc9884217842e477455441bd953a085c5d740fb85620c14366863f07c63d140de8e4e815701fc02190c30cba039c82882b10c7e11d431186cd0f8e1b3c01b858501f609245d580ab189903ee158830501f6097479640fb85620e2c17b854d0cbe2aca073d0c3156e010c86180fb2bfa13549fc83c90cba0c24073863f08ea188c141807f0c5a318c5d98aff13fe1ecc40e83b1138503ee07390c30d9a318a073c5bf0cba010c861858501f60c541d48319138600fc1d880e717650c668618ab681cf58149df83e3063e039c18c83a30d0e381c66843158086430c32e863f08ea188c2df807f062a0d6401f8bb3269a0efc18287c715fe13541208f0486b3430c4e14315a18601fc9a68aff09aa221a03fc31516da0d6402190c316de2d745b0862b00fe484409184d70d6a1e521accb6d008646142c283732422430c5b78b6316d62d844c597331f562d9218cc3e3073e23ec92f4315807e262a021c04305f70bc48618158842b004c18c868c81f7011c02680fb29fa0dba021d0c30085059621991fe8087010c32e8215138642b40b242158cba42b417d821502d2010c29989b485f7010c03fd1850a66262a021c21528d60f94908918500fe2dc456d8b6f00862daa03fd185006e4844a3583e500fe2c046378c3918ca09042f0854d1e3e596c7cd407fa30a51ac1f283c9042a0c5490882fb18c62bec1b8807e85f70bec61b931f15e50bee1ac82b789aa036210ac2f1042a48448c28bb516a62ecc5d78359174d0856a3583e507920bc43638bb515ca2a7410a8bad0c522b945a98ba5194a1e8c5d788690f1e56fa10ac2f7050a0bc45a98bb50cba1a643c68215175d08fe31e95248087178432486290d2224e4b3784ab277a010c15b823f10ce0bec2a685552546202c467890f2b6902ae18a83cb05121924ae185e12cb209040be8369105604dc39480ab03dd0ebe086964a85a7042416943a39f3e125469f439daa8610e21adc9c509ee0d6c27b8986872f11649aa86ea871b0dec765426b84ce09ac337437f938e26e47db899c8187020c06142478d9217d431d915683571a8c28086bf0622091a0d4ce771d1206a40d58dd51a1e49a49b981be86eb5ac429b924286e318a434883b522510db6371948886cf0b9c5b3412782d6049a1b1c11303a248b219ec02706790d7e3f2897686b70ebc4ce434784fe3be20b0c1611ea50cd614282f713fd087e32c90890c46420c10f432f830a464447186790cfa201ca7286130c1e3f72196c3cf0d7e238c40394e50c26183c7ed838c860300fc4e342eb9a2e48c419f42b59be20f6c1e68bb6855b14bc0028563097a186423a87070b0d053e185814e84eb158c01b4265a28a51ca130c04922a1097e8f3911884970f8c01f80170d9e401a124c65d2c0a0dca123d0f5084d090e7fa8ab081c71524071423384664f5c13a961c845b4f2c1df863b041355141f641fd84820822071c8070e4e1fdc81c85970b2a038c85a41df8d7a419c281903482cb14cc03041618a4a3d3a05cca75135e157c5f440a1806a028401b80b9148a00dc6e59243045a42cc0ac40a1817200d42a3924302ca1bdc2c681df0486058405041658a8e490c0668d2b28d24dcc0fd816503f9077e37b8a6503be29ac4b48a890be259bc87c836d10ce179c00987eb101629f431e92d4848717cc53841df83be2db211bc659107508b624680cc8367271c33389b8817300d42b180b9006e06cc37b855b0b1a271c11689b92c7e097caa98d530a524ffa116c98f0cca264a0d9c0350ac602e401b8547248605960b281611496080461d41618dee058426c85e5147905862dc81b30d3605820b2c6290142266c5148b8d0af22e4a0b0c9dd0bbe325a050c0a116fe28842f1898e81431a6c0b2966f019a21840be820d014205820d9c6450b7219d46db40b9817200d42b186f7036624a42ad81fd940a27a44f0970513dd06ce2b1924316da158c2a381fd2186484465c8c35040206cc5384201827639a20fec1df1886498c4f08a5f11e232620efccbd150a28144788cc8836729540968a7e82cb2894b828a2282c359345c240b9806a158c37b8161242202e42ad8142817300d40b092110dee02e4908970a82c300d42b186f702c2156c1cb81439382271c4da869b028659ba0b0c11f0dee0584b858243070e12a426c4161806a1bdc0b280b9817241c47bb88c081730fac2b1924302c23ddc05c4165806a158c0b283eb2486077c4be81b306e234b49b9836283bf00d41f58563248605860b08a4a836718a43229087249d05961f592430dee090c2908161832606e20a1c861041a0dfa096c4212369048696188ca8223308c5f9856f2115) (ReplayFast.packedGroup 6 0x35c7a942f5892a00d49af427984f216c4a5f932c85e71b24368857485bf35c418642c9a16e4dcc6ac4051837228fa003ca3f137601441058007069501461058a3f26e606ea003d269037201440748006857b31541ed8b668497092c8c282bd187a30346278aaf08de51b49f742bd83e628fc4dd81811879092e68d919b15ed07ce62795f515ee26ec01f86cf03e62eac12583e3277e314c08c8719181a30f43148c1f155e05f4626828520d507ce4dd81f307622aba0f9c40f0f661e3c5b383cb242210fc557419f858e067c1d88ab5151a0e0c10c83a90592090a0cfc2c700be458c0cf864909422bc20cfc2c700be458c143809708da067c0c2891d12322bf432982f305ea195415e970318260e243b280430f664a2c52287cf03e61224b5484e080bf067c55a805f15190b26144864908da0614b1887b310662a4a163d34113810b0e01f8b2d247628e2152c52d136909ae164813b08420eb20d0cd05090209ac7ca40eb834234142408f9501d60a662cf8034852f03d412341a1890234140d0422184422672135c4f101d600a2123c275006903ee26880fb0c1612b211ec3bf2a8900a62cf8028845b07c401a420d8a022e6a0ffc5012bbd044600a93b2816b3094007c0b5001e57bc0b3400f936a003c610803f0222161460f820b23c628e2088c63b0d5600fc05a806d214e059a05ac0b503fe0dec2098f54816b003c61081ff050626d460e81ff185604441058c2b183a07fc0888c1f1fea2d8451c80b5030207d494641118b0a091c4da803f16c228e405a8181022107fe10a8c21001f003c61590b302cf0c141ca8f4482a340ac1f181dc801f003c43b820c801f054460e800f02ce2aa40ff85dd18461b242ed86450c4e169440d823d17e618fc1358af1050a571c603844d204a08b4141c03f136909ae147973107be196c9c5804b0c4508f640d87cf0c4e08f20ffc5dd1846307432286271472083443b87cf0f1e206c0ff8bf3047b135c23696c12d360a64244420da12e2d820ffc63f0d92176c32287db103607fc17b866b15e20a3c32d91fd116a188c20f931d180d07fe31f864501f6301c23a88b5089a48ac141823d15e20f7416141678c4e07fc41e88390f82083485797012c9a1ac41e48166845b0efc18b840282cf059c0b28c1a83ff19149c7866f0daa2fcc31f8aa9180e0bdc23a922b15e1059e55492af1659003e3228c272db6179c43b881b271e2fcc31f800e82a3189c60f8151184e1acc34985e702ce143c41e87c10b5607fc5968227155107fe1df83170699059e61386b30c4e23fc4818aa905fa0bdc17f881f02ce2cb41df83172a160b7c8a941678bce1a4c3598645044e4abc46c84b703fe205c0b3844f041a59342ac41518c4e30742c28bf308da05441168aa9136a2cb404b803f14720b1c402911d0f9e4abc3358488845b2fcc55489b5165a025c01f83b7044e28e415295f7058d05462c286450e1230741df822d03ba054481592d11aaa0c1401283c903aa05f401a894b0ac6510c1c58ce713b9003e24086270c8a1accb6d86930bce4bec452887710e64c542a685570aaa100488e8827103641d413585ab0cda563428784c909b6102c29e829708d211c425187b926e624bc498800f12690a5e418857b052e141445187b8847300fc18f833516922d045488a17169a140423681810472556a19ac1251c490c7e5658b45194e0edc1138ef6863b38940d68d6c86331a5434b869316850c56974941700690b1e0c082c680b30e6402c4309a69a2ecc1848b53133a28ac5d2968517510c268cb8ba6837b060481c40898cae1b44219801511da44dc0de8088834728dc0d1956b14710b4e2e38622859f346c16982ce85f705ac02e42dba52e15fc2368bf285b319147ff94eb10ee184c24242ad8ac603d401a42318bfa08c4a6b41b3881a0362076c1b31389005621980148117187c30d80ed011508561df8ff48037006c10a424b8036092a014c01b0051028600d80a0806b006c01a411980360462155c01b05b5098600d87a084bb006c21142498036432a114c01b291d087e00d87c8842f006caa341658036401a047c01b1fd5017600d944c80b7006c513405980363ee202bc01b07f9013600d8fa88097006c7b6402b803600aa024c62d0669011e9f9934f0c09006e0248047009a006c25f88fc8093006c026804729fd006e02b801b0096011c02d830d05ca3d1400188a11161006e00d858b00ae016c00d805d09f2023c0248059112246346a693cb007d012689d808e803705942c8821f011e224402c805700b601748c6801b0726012427a858500c2166c1304049912200fc0098591009a01246a6859b0e0e085a10fc08f00b2015cacb408f811e167c114808e82cb22640b2805900ae526a10bc53f00c107e62dd834e82cb011c0248d2a811f011c024816503f100761f1808e8037016402b801d0036011c024805b00ba06446af918c83f306fc44c41658092011c0f340df81be16520a9cf99120a3e320a5c13b02a503ee323969c817f1b1c94e40738d8e4b0200ac0bf002a5a0c0b790db29c21b4432c877921b6119c8448273002a5a0c0b780730dca059407d84e71f7e4df4492847d26f64de410a802b063a1c3207dc14b0291005686d8467211209cc36886590ef207e4a7080730dd203ec273801528ee0fe42c341f98a62)) (q (ReplayFast.packedGroup 6 0xf7c9b682e4814b0f147b140418442271a018c041006203fa049c99b1332235c4ca4085807e015203ecc4918aa015459f83a9007a30aa02ac0550b1a008602a8a35147201f451f8093010a1f040108a4121ce176c50092591489008605282151472254c03e8a3f012602940708a470d2a021451e8501004220243b387eb00aa28d450981250a32151c01a81f11fea0ea40da8a0a81c316cc2b18215006a037e0bb8294814b008484f86ab0c76024c03e8a3f00aa28e44a98a2b147a14042a88a470b66158c365914d0f324e6c01d8a128043254c02a8a35147200845158ed11479008651e8055146a254c50580970d5602143f58a390a02556c0be92d114260494106840119ca008401280a7026502160528085148102963e6895300aa28d451c8409147a1704505408590061e04049895300aa28d451c8a3d0a025a1caad8a2b02fa4b445098085232e29145078fd11415021651c895300aa28d451e850110065a1c515807d147e556c0be92d11426049404988750f9a1d845258fc5146e0c540148ff50752282c04b85c1036a33e420081f1010a02a48d090c5046d024e51c8093148e137451d8055146a28f443291ad100629043f5880b2d71024e51c8a3b09fe015451a8a3d01261ac436486c71486292c50d864b2356219415a880303ba2134509409380fa28fc02a8a3512a628f43528a3b1472024c2a380350dde03d40bb8a4b148a0f7432286bd235607741dc40939f3201f451f8055146a254c51e86a5147228ec27f859d0b762914123862b14961af443291ad100629043f98ff50a4e048420f8d1701264b5c81f950f097501f624e805581c228e40ae8055014a01f48c28a3680fb28e451e9133100e21ac03e8a4918ae291203eca39147a44cc401879b0fd6201423780e102ba015405286a51ffa1b6c4a981dd1416283c1d4834b142601f41b586a3024a08345208131067102963658a3d1496029451b913308de200c40387eb11c60f2406f8a4902ca254c28e8a130d4608348f483f6814b292c28080a51492037e06f9206814b292c05280df8d7e286a052c63f084a291450789531496280c857877d107221cc83a857d0af6184c3058a0b1af222cc2ed90db1d5a572411282a7034a0aa202ac15d147228f428080a5147e038424088971126291c18d86950346292c91286b300aa037c5018a49124e1f9c4288515113e44e420085db234249620d1ca3f148e29147eb8a3708ea51e412694f50792290c5058a0f0f12286a0aeca39014a28fc0708a3b0a921bd45228a3f147a28ec2a48501034628dc23a815d149619140ef96530d7a015406f841f099212fcaca9373060a35e48a4895282bb068c51b8475147e28f451d85490a020e0c32e8a0b0c5a07f4524869b18ae4354878963310ce218440787eb213e165428c95c11f4a136c0ae810108e642f20fec63f0db649e41c88622834728fc51d8549147a1344159902d1496290c32b919881c329140708a3d149628ac4a9832d1435038651c80a501c2254c51e8a2b230a28dc0d1864708de2014af28a0a81c328fc51d8549006e0c640c98ea2814b03840528a4b0b0a28e450d81fd1456047c0b48a4683fb484452186c3146e1934524869b2166283c2f68a450c5208e43638275147a254c280846f23ca284c00986eb0bb607f45054239949224e452340e1814a292c51c90c3148e286c0b48a2b014a292c8598a45060a0f6a052ca390b0a292434d8a3d278e28ec052863d01c208e451b9283084a290c5078a45048a4cc211cd63f14890386524869b278e28ec11c8a371182038211cc70914921a6c9418a43148a0ee499840a5947216145248a3d14821a6c8fa8a37278e28ec9418a430c96139423a921f10d2209c11c83a9148a3ab4052825f0cc235e211ccf631416161452483bd12a506b600986f10d92348209ac03f2a6e550c105949f040e017407b83dd026a15dc2c283ed1fea08ec15c81ad04710fb62bb813507ba00fc10380f72a86527c02e820b052a54dcb7e85850e061c141e582b900db05d401f806c87cf07146dc43dd826a0f7401f8207052a0f9c3798f63043a1a947fa86ef0d925c321f3c29507ba00fcaa1820b293e081c02e83c70d4a1bbc36486f30b0a00fc382970d00da05d21eec03f2df90a5601f829487b735e47a241ad92aa4e940d68f62879f53fc9d7815318f50f364fb940518d10f2e12c91a918d10eee07589b0860f0c1c7ce43b9856a286a1dacc5f189230ac8d68c04875b421416a41df8a921af47f181df0fe2183cb5e43a38866005429f42e38d9e42b438d8f951b72185c171439f8ca246aa03cc07906090e667fb8c1e871328f45b2813b1859017e2508ed11576017c404934d21c22a4c91a8a0a85ab0c141638f44800f0b54003437183a6082a1afc17706bd0dbe1c58c34863f0f3c36c43198b5a24da16ec683063d0076299801c8187530406141f383e60dca014c59b00510a6618c8b4684e7166c14c424da1b642241398433002a196426382dd049a1b4489b806728810da600f897486bf05e4b7742d793b23dca0cbc2d7032d0d667a58f6f0dae3dd21a6c1172d2a2f920bfca09030a05fc506434b8d96001437743358ac6051a18fc68728c50c3607481d72e210a5614a820685ff3b3c2c542fda90212fa025c04b2bb10a7614e835e81af3c746da8e651e82) (ReplayFast.packedGroup 6 0x30c8ed860707d6017c0a4820701d20042061cc6d25662ad45ff8765176102760478585009e003c2a3859d013a030c0ee80c5832601542d681a907520214b78409d811e1614027800f180a317c61584090139030e2ce808f0052013c2c880c3018a0064862810702ba0d44a16904e82bb0d44a1685bb03d21ac41e4828b073e114a083c59d011e161498d8354818b16742c283bf25a23554a34833e8187023c0148585009e003c5528bf317f6140431980c32cda2fc42bd8651100a201c805873515da08f45d040c38b0a16440618019218a0472061d02b27960574968409d8a021a7c7e6851502fa06143f692d1153a1f3c2e0408f8b0a013c00789b1137a26d404785472359023e2c289b1001e26f44da8409006a023c0ee954303260c6420e8e96811f00d44da800f137a1a7c4e3804f044226744e096611315021640087b705b5013e042804f001e00d42c28c1d187e2fdca5d809d0812064c18c8e96810b16740428c45009e312402a804f001e023c61f8ba9013a16145fb409d955a26e460e81dd1fee2cc2047c9b9011e0f245568fc321c221ec3998c42811f0214027800f011e40ac6248055188a0dec26f8b312e1e1e5c779939706b1023e0b180858052013c0078585010a4b8caa1808f083a07740c983eb189201545fb8f77090616b44dc408f810a1a94007859d1372017c09a4085809e00d42b19243010a07741f58193037228f2042c0350ac626e40279243183a161400794bb062a021423b82eb013a041c09f4085942a29344a9406d8776270202fc177240a0d7a027cc4900be013c2c2902b077e4b446aa83df0316075401a82d5060a1034a218ce680bf003c2c28c1d137230fc5fb8aad17520ec4392809718860a6c7ef94e916c9013e01f89b8801f01b40278ff5001e18ec9e583a90b0a02140478c051892017c5db408f98da0216047806d009e003c31d93cb00520314042817f0052003c027806d011e0314042863b2796030c0ac417f83260d347544085810a19147fa863b27960ea41ff8ba8810b18ec9e5815f0186021425889270605057e0c985ad1d510316047806d009e003c31d93cb0b0a0c140d980c51e8a48fc17b84a115c903160d9800f060a18ec9e585851e8a48fc0cf8bb0818718ec9e582310b220a9400c408f811e06cc007808f15a22b3c7fa8585157a18ec9e58aa1075200a4061808515322b0426682d88187003c5688ff50c764f2c550804f075205fc18f8a98811f2aec55a800f0c764f2c54e804f030a3fd41d4831f152501b60278ff5001e18ec9e583a9183a01b45668acb153e061418f8a9480db18ec00793cb174a18ec027858517e63074355916300da30ac3258645092e32aa036c04f183a16145f991630c76003c9e58c2b0c8a060a027c9b5009e254c03689c0810b18ec9e585850d56031433090a5018612fc310847b2902085c8d093d5004a116ca4582492d1200d42e595fb26ea3f2a036cff5001e00a42c286ab0c76029c4d881a1018a198485280c3097e1884047847b2902085c8d093d5004a116c124948b006a0eccb44815f0b96379c30093771f95013e4e385851fea0ea4007863b2796013c036899f1f6e2722036cff5075226e4432880921c220044d5404f936208cc4e383d5009e0a1c7d089b8801f3fd404281950782003c0368987138e0a744dc404f809e25c2119c1b7134626bc4d3899f070e013a06fc0df0b65065604280290b0a3fd41e0806d12a6029c1ef89b1034208cc06282fd2be5029e18293411e8901b62c2863b0d5641b4053831500d9021613d82951fea0ea42c289c1010a06545a08b2716922d148f98ed0832b02149598bb117fe065462142a5a18a28042fd8248853b06ac4c542959fea02d42c289c11672310c5ff83a904d22ad213dcff5075216146158c05138e312459f8abb04d300fc04b812522c20152131cbb308a22dba07cc0550a0203e4953425f8742278a126d27d022a4c32075c0eb0a8e276c4fe89e9048f1b040964243844e1f043cd92af06720cdc2f585e90622341a0e1d543293e1812032c1510cc601944b78aa9153a061402f954f0752090a032d21102a2070c4ce83092a2e2e94572818d175a59ec03241c38f2a190c8b182a4838339f48af8d8c814b086405241a7807e169a0a6c2e11dd505160d381c3038233f496b8d82824f0d8c9a1803481831dbc25f80131fce174200dc013024e3fc425f801b02d609a419e814c803712fc21680130a7205149f0853b03a2006c02e808f0986187c060424586de3d120b0c1611ca108ee1f1805483cf06fc0f342398a9e2db20f3c1e712a508de009833b0d190896206970304c60dba110d2d103aa40aa10dc1090aba5b2a10ac5451a2d082608486950d66055c2808ca1061e280c1b5834f0fce56a20fec6b30a02121cb6d41e38436188a0f0ca2f015a2f220efc5e70d2644e44b684b710a60c3c11287e92b520d4a075c9c901d627ba0dac6610185068e2688165815a0b8a0aec1e129a90556219801523e212fc29f936f006900c60aa803082670db434641318a1630e207fc27b2089024ea4980130da61c248c38ff506d60b54ac492fd015203fc1e48209012503fe009870705aa186c30b8ff505de40ac14e40938e121b4c0f180ff2d42024a070c17706f648e4a118317293e09c407040ff9352235c4d540e190ae))) (q (q (ReplayFast.packedGroup 6 0x2d9a027c00f007a1a94027918700be312c557839917f1017e027800f064600f401f820b0d4a19fc02f812515520edc7b1405f864600fc02a81f51bd1013e19186a50cfe003c191803d007e082c02a81fb001e0c8c01f820b009e064c9188d29016a049409f404f801e0c8c01f820b06a100f64dc89b50a021a8c01389c713821914919898a804f0c8c013803d009e26744dc831300be430c7e489b312f60a2412b8065100a20243ed882721c20e141e487192c1626fc23189b680cb430c4d991331369017e02789b9004e0c6402f87b5100e40e49f789b7230a26ca02fc03d009e009c93c83c9133a4e344b7404f807a0c8c013803f023d00f601380210646003c62889c3007e16b402a820b03264912013c00f004e015402789c1189e310c55a83b7007a02d2027c00f004e0154010804f18a226ec1258c2f187a1a943638ffd0302099493c8aaf07560c145b383b7027639249188e2a809f003c013820b00aa0084191804f00be01944e181f503024914a0a852b1bc901967fe802700aa0084027805f00ca0b1c74a8181230a0e2c81c88030fd6229c05a40659ffa036202fc00f041601546058c450b52461435286c71ffa099418295d3071238ca027c00f004e082c02a8021009e31142d48ffd060a574c762404f89a2009c02a8021009e1b3c02f8553016a49248c4913280bf11bc26890e300a9013e23784d100aa1294871800f041601544e186a50d8e3ff41329279060a0b1c126402780420c8c01f89c30d8e0eb2010c323001e009c01f8021009e07cc4e0899d05e226e44d98fd70169013e1918027050600fc2964021809e0c8c013803f001e26ec4dc80211369013e1918301004f1b4c0078d1b00ca017c00785a9004e01bc36786d300da013c34b832306f6446c4c58071210a25eca9083d7137e02241b089b30fb25bea038c19306323a1202fc05f06461b4c007820b071901be02f806d004e00dc369804f06460dec4db854d1ea501b602789c080cb254c027c05503ea003c1058323009e07d4007820b0da60dec2098eca804f3eb4013805f80aa003c10591e32819013e1918125021237949748ee6804f01543698323001e082c01381f5071900a618c8e76804f015400789b5021204144c540218d661a5c650810902ae0ca40fe860f0165003e014800f0b0a484401380f521860ab401080eb0069009e00785850052009c8c2806c804f003c90885850052009c037804f2a8600d42a394a1006e0e9c4f089cd13de27e41e685b4809f003c0148064804f009c00790510d0219749088585005209cc08d85ff23420f347ce4027801e48442c280290876017c31d86ab2a4e549403280230b0a0fd4013802920de01c402789b680e300d4a508dcb02de03240f3404f8052254c00782730d563fd431d92110b3a527c9e281c32c5e5464190804f06860a4403c83ca80bf003c014805f12a601969a682d480bf00a40079211079a06dc1be404f836e00a401a8381136e446c9708160805300a4621804f00520084331404f8052003c85981b28053003c02780b52166054418283151e8a00a4712404f8b0a017c0af804f007d017e007859100be1a942c280f50d8e430c1568c75006a1c5c925921124f2151c2dd86170af6007492182eb117e200c09092d70fe606fc53f8a5f14d202bc52a405f984a003c02f803f0246056202fc05f03ba045c93d405f98d22ce4191803f00be140494b880311b62db202fc18100a9013e010800f0e124d3415b83051e8a019491f4029824a5ab2010c297001f16140078095011e013c01080b505862e92010c04f012a023c007803f005203e2007c02100be003c0478029053202540278987136a26c44de89c30a0218c420486b301263d8c03883d3064a569428d40719ec6261c14c809706623bd40388f4d04be1acc04240979c16506c049841d04be3872042c32b0662546c77a885300e2582436e4021875200a4047804f001e021405a802110ca201488e80b7012e2ac41348b34812f200c3f588050f9e11b42048333041a2a3a010c501053226c46008b29154a2fec01f8125044e00849538805100644743f5879b2ca24aba042c3a9012a023c027809713622e8401f8084812f013c0478095012e1404007809d164a2eb44ce8409007e16b4aad917304190276027808f012a00a40d380858632021204bcba5136a061401f8085810a008204ac02918e1017e04783148053161402f80291361017e01489b5001e00a44de804f011e00a44c3896f044e5bb2014c08f001e1a9433f803f0b0a1b4c02780550186025404b802900be027401a84772486347c1758cf5028a0b2204ac03f00aa06045948bf311e623dc5fd8bff0d420edc092822705b6201440188090f061d9c04a8243035d030e2c28aa5009e023c01f805503021614352800f00be00d42a383b5018a02d47e68ab080bf04d42ce805e813b037c862408f809e003c2c885850052023c04e803525c6030c1028203044200640838a010b660cd42ed825d068e0c3425f811d15622a9444d8aa8823b59b408e8c0517e62e845ff8645027a07fa08ec097023a324c8b181731acd0476612893d18b1041e061808f013a00d41108585009e003c6388f43023a0a2c0ac80970c8a1284131818d1759030e00785850052023c04e803503ba16b40c98055293e550c0f880132a72) (ReplayFast.packedGroup 6 0x4d3c3b9849501ee4d5c23a863f27e63fc4095840707464bfc29f823f054212cc0f18234800f003c000802101ee4d5c09584070082004c37786f3041e1b242868175041e003c00080f726ae082c9a7877300864fcc7f881b72dce07541b88569059500060208013001e001c0c98001002e1b1c021802909e218fc24a95fb0cae013c05f807300764d848e0404f805a014a014c007004201040098001002e1b1c0078193010207cc1aa82f8802f005c0078589000e00a4086944300024054379804100261bbc3648349009e4cbc9fa95f3092a0be2014c04f000e003c0288029299645747f382f880a7003c738405180020084003817d0082004c00786cb0102014400b87052bf61bac377827f046e162427e805304fa12549b0803b0c06196c01983e911065c0c860840c80a7014417c804e80a300b4000404f800e01ec0c9402d8082004c007800505fd00060038001009e003c016404f800e0004a34802983f60082000c00f0042346c17c820f03f60004634800f1a36005c02082f90b1212543828007002640541a4932f0b7a56448d44001802e00043828007032605f4014804f021a0ebca1680ab0cc20f2407381b31b2e059a027c00f0042346c17c820f03f500a600780211a360be4107830b265e07ea000c021001e001c0c98d1b00864d3400082f9041e13c424a830b265e05646b682b70436059a000c00f002e00040ac40178082004c0078ece800f00a4003804f001e346c00b95330c020104009943328c61a2407f8050809f00a4003804e80a354ac17c404f8042013c0294017808200844208d951031001e014806d00ca0c14028919b001e005c0028373000d005e0278705001e0c140208013004201bc16f85c300c6005c365834b00f21bac1a185890a12141c048802b21d60a34b86822300760b44aff4063801e001a028c02900da0194a99800f0c0201041a08345112a018c05f837327b20fac028406d8052003c010806d00fe036c10a407f80da00a4010804f1a2d01b60208345069200a4a99800f060a0c8c01088950e0a0be4867952b041e087c17a848f04de163c6b682930132349c166942d1af6034c157406385ba01e2014cf45005200840c48ea8805300847548063030a00a410780830b5a4dccab9800f175601fc5db864500420f243888b53099e1afc5d08ba5124e01b2031c02900423aa404185ad26e62ea403184470041020e010840d030a05b454e407f9f92010cafa8bb3174607dc5d3406da22e2e8a031c3e503d500a604480290042018c0c4806d1569018e01080cf00c6008468b83a903662ab4041807f189102260108053153a01b40108089033a35b2044c0410042345c1a4962c810757d41f2933a80ff5a045b2407b8042003c0f98aaf1756313c61e8c550762061418f8b668053003c010802900aa07d4557831900db01040108d1700a60d2414f406380a6008202fc0a9014618fc041404faaa203c4685863f29e61bcc1fc804e8083003c010803f0416017c775402783aa05d2010c96f136a008435280770c7e1c1c0138987077e008403b800f0c7e1a9438383c1008226dc00283f906860ddc4dd806305f240c4b0d964280c718fc35287070d960fe41a18377000a1bac079827d2c85008602089b7138600844c389b9001e26ec036895300c601fc1df807a80ff00844c3800f13760dfc1d4807b8412271a031c9c300c613ca036c06d138600844c380770c7e4f2c19380430b4d01b64e189b9001e26ec7eb89c080c71b3c1d64049860a0912020c00f1372009c4c38049079226ec815899d00821c644df86c100c6270c2a6812d1366010c9794063879249e2020c027130e01241e4902b0081012602489b8809f003c1ae40498092018c00789bb0a3e270402789b100fe460440388e324f2271a031c96f004e261c1438285133a4b1c4bd83bf2361013e4e085030092147c4c586c5009e201c39387ef0fee1b1431f800f004e140c4dd89b5207215ecb6485491fc64254926817d08d226cc2cb8595083e04dc4a981f10992136c0f2959503364dcc05e80630195013e31f800f004e261c00989bb0f6a216c47189c7009e0ea403689b513860b3c0ef8fd7227205a4b9989bd1366176c4ce89bf084a0fca027c027130e4124815899c809326d44e0800f1376012435e89b911c6201c868860f0e2621dc3c784690c2644cc4d987f71fc6107c84a92970a9225bc90080e31f76132409c959500f6013a024c9b90112271c28f8027130e01241f183e1077e254c208898b02760c141638e4a809325bc281831900860f944d9897b131645dc4028827119226fc32b86cd00922702044c0890a0615f440490e1133a25bc709898a8113023c4bd80891381023e1f089c6811302d400782b1060a0b1c4dd851f0a923d0401b89c6810b4fcc9a78071041501f6a7d81910226134a03cc6a50d961a3203bc00f0b1101c60b8942d29e24a4a037c33b0881001e1f5800680db1b1c9384065801e346a02fc00f08c2009e0108027001e314403689c2809f0b144bd403d872a3092013c05f009e3fd41d4800f064600f401f820b00aa009c0c98319248a003c191803f00aa2eac61e82bd062601dc60f405f807a003c191803f00aa01bc61e804f00ca017c05a406f807a003c036c323007e082c8f1805480cb3fd40078323007e009c03e405f8356)) (q (ReplayFast.packedGroup 6 0x1a9c009803506be527caa1837909150086139802080f3008c8284077a0ea1c8c84d917680e7000c2b1806e8033000c367806f04ee52240fc4011815a411a005c01306e9000e8ca960b00221c6c001800b0b2200644e0401180e6002c38c960b28d600445b6407380e6008c38d407380161c64b05946b00e6284453f8a5514d20fc441188c916d901cea35800b00e62c245e483d11ee501ce0058afd28d6582c38c800b0caa02b403983d1030e36ac8d78e9280e72b945d781e1179247545ee401180e629c2005d60b006e164400592790e36000c00c89b7133a270c98b8f6f0a9626d2005c0552c1600dca3581b700ea1c64b058273006a1c6c93c80110006066421e955d001653fc12a82bf0c1901d696f803480e732cc58a8c8900da3312000c02f0002353c020406f801e00d2011c00307c61b3c0388023006a00dc050802c804701cc00183e1004624341c983e30d9e4b8403786cd1ec6527caae82531e8a001c16383bd151a052c5494023804601ce11d80028047000c1f186cf25c20f8403786cd00e600dc7348ea902a607146dc80e9018e008c1ce407384022db2027cb6d15fa31840368c12800742cc3678075009e426402a946b235e34b4039836b0d9a527caae82531e8a065c0018ada809f01d40be946b00de1b34363909d075206cc02782b7060a1a447a286fd10c2427cb648e95182501ce038946b00de1b3436386cf0d021c7403980350a8e00dc6308c13048e310a039cf550c2e48e42c9943f060d00460dd92e1002101c63638d1b00de01c42a686c70d9e1bd2038c07300e201bc3638ab725da218484f807705e23114b648c1480ef01cc363820b23c6291a039c6c7138501c6859800680df1b3c03790b315e501be36782b10091011e01280471ec50086010815480db0904327826a80cf3aa41f38e6880cb0a3c90e40638dde09843754061840a0cd2000c0010261017e00080ec80af00042b540538002156a028c00100c1013e00080d4808f000410e40458002576a020c001160100ee00089c4806700045da402f8002305a016c00118d500a6000858c804f000410c400f801e167490891850d9e550c013960f00ce470c9164027aa865064b07400f8002167436781d907c6081410184cb25fe051ca31800f078a2e22012c001078d008608890890866011200dc56108522514b51401780020292007c001007e0f0c1ad8f62801b00042c54007831e000603b80412d8a003c000800701ea00349a7820b0036076402186cf24220d92003c01b07d2003c00b80010416006c0ec800d000e4fccb7395f9004a14fc013802102e20b7499480470795009e00780010416006c0ed8007269e4b8ca41803b222e008c0bd40218002003c010820b004e006a012c00f00420004105801b002e07549a7933f286605d200bc00d005a009400780010416006c00681d903b6001c9a78029002e0fea014c00d0002003c105801b03b2557c283804100261b2c96d81d50a7e4bfc1b4802503b64fccb73826d0cb600ac01d80910b1100961f4801b801e006c00093f32dce3d1200dc025001a001c010800f00024fccb73820b0036010cb2083a32e06103401481ef217e093c15f8ae500660cba014c0010066013a00dc00f0002082c014937301d2074c1088171003500a60078001041600940f780250052010485f800d001e00049a780130d9600b42a086eb09a6410c29f960f00ae023438282d280530094003800f000257e416b83671f290096007800127e64d3c105816b03a20174038801b82ea0082006c00f00024fcc9a7802f001a05ac115805d27b2006a006c025001a000401480f5001e4fccb73803300a60dc402882e480a700bc012800f00024fcc9a7820b03de4a4c9b98171003501460078025001a000401480f500664fccb73804100260dc485f93eb04a240dc36495fa805f00940068001005203d4003800f27e65b9c105964100650096000802901ea001c00793f32dce4d3c10580410026076c01294d5097e0fa433090a5036a1dbc310847b0d9209b4174802b0182409c0879357228e06b2012c00f0002082c0ed81d503b200a407a8373000e06dc9f996e7269e0104009805102e2084402e80d125ce4b6c9b286c9004a0fa421d8251056200bc02982ed1ad1014e007800127e600a49a7805125ce010400992db0d924d94012825100a6003c010820b03b607540ec81b727e65b9c0208ea301ae06941a28f5e80a7003c00093f32dce082c0db800703b207540ed802901ea4d3c028817100ba084406892e70082004c96d86c908764d94012825107d20ac401782ed06e500be4898f3b1cc236c46b2810b1f223e1478c802f0e8a056c222825a80a30004007820b03aa006ca418023269e4b8c31f80ef2436408c99f81d903b6001c24f83ce8037003c000802104160dcc003934f28064b9c176812e801b0004010800f0416001c0db93f32dce4d3c00d8f691e5e03940278da900a2386402981d1098a396421a8f671ae64b9c22181530019014e0f782fb0135014600780850001013e007802104164dcc07481d32856026a00dc001005203d4010800f0416001c9f996e7269e010400d96411e5e08940be81ef25264dcc0b8809a807703bc02f4029801e00049a7934b04160aec1b94017a22e1622003c00f0002101c0038d1b0576003c02080130362) (q (ReplayFast.packedGroup 6 0x1401f80130002012400693a100120014006804927420004997803f000e008c0194007836e5734003800f060a3dcc7a282f7071d0016005800100aa001483794fb021a00ac04394f11a55002ea16800080131b3ca314001802e0034005800100aa00140938009072600b2004c001001a0014093805500160532000c00d001600d400080490b2206dc01f802100a20c5c2b08029000e007c48b853103da4dcc2e1801b001232a430382a1045e14242d8804a803f06dc01f8007001a15842b2802100920bcc22493730b86006c65486048017000400680490b22002c0db803f040a014418b800705be0094ae68119008a1b2c368861b24361f1c04f801f005216bc0654025800200342c8800b00a200fc18b820505be06dc00382030b3a01241b181d300c214fc012923901c209c415f800e804b0a849d382588017011c002836300aa0094013839312365cac0054025862e004c002800d0b3a012448680e922d2021c147891b054254d4918953d2a76173403540218ac6014a00fd5cd001e0c1415f401b84260052008c0150022005c000801a8023005c01080a700221b2c0068563004a198403f800500fa167c00f8a80804b000402f4021814e000400680292aa6017a008c011137200ec2e98042802313ec00089c68017009c1c9831d1ec5001601b800502d649a4aa1949f00ba05d400583c9002200ec4e389b9002a00e44da400b800a49a4005802126e605d2010cea900420152005cf73001a000c01b80051d520154005802f0041002e02a899d07aa02e2002c00500aa3aa473481c71ee50016002806700a9001601b9373292205d401b949f25ea3aa401b93731ada00148b494911226151c00682731e8a01ac7128e6902023d5413380dd0a8e3e54712844f0252016401840059f3200dc0bc820701d2550ca4f804d000a08a4754805500ce49a40058025020500be034828f005d00de006803500aa00dc0df800b008d00de0068035006e171402a800b019900de027800d007a00d400580410a6a009401b83a4809f00f4006924300690126139800c8087481c4da40418d0a0dd201ec0cd00a900de30f862100ca0a3c04584bc805f0d8caf5922c805b0cfc9b98d2a80433dcc0e48db8800f0044003802107d2003c18286290792039c7a282f715264f3443987230f46059a010c02100a9008e5a98bb71752498c5d2402187be005a003c01900aa001c1ef803280330e0c00b40118002005a007c97b00822a341de801500022c0c3228adb0d7e15ca000d0b300f2003c0008af5002a18a40008aef12922bc2007c0410003000400790c324f20f8c0088b5f00e6430c6048055027600544d9827524f20f2460581bd030220243b4822d03990046000927907c6003c86182b1002a09d403a80730046484401a807b00c60e5ca7f400f800249e41f190c324220154008800f181a31345b3806d185d003e158800124f200441f180552186003a008c00124f20f8c02a90c307920054125802d006e00441208021015a00640174021802a1924160878b0f221ca439187dd108603ec010403780aa2d7c1738164805b015490881a31821004617b927907c6015486183c9048200443d6866b005a02b4553402da1860b8a008c649104620a441587230fba1ca40088021805e315c603401985620c1400a862903663d1474a84d100ee1f5c924400f802a00dc011871b001e082c066814f05f1003e84c811501010006000800f056201e400a80490032001c7a283ab1d2a377401e400185620b54007805b0046010c00995110042414400a8037056201d40168f45056e0004348804f0ada02b41c48d84809f394c00a404385620054007803700b6008c8288035005a3d1403a954306f6414400a859f242253147ca81c329fe19ac07e8f56805b005401b805b2aba00d2010c05b00a9003e00a82b1004646140a0800d0006003c0108055005a033408a8d2a805b14c41ba89170d1e0dec7aa84df01fa015c2b6911a804301bc001401d803a014200dc143007500660388b78802b3094621802d002a02c46364015805a005402a80431826310c0108948802b06dc00a8591041602ea00ac019186a006c00a8c6d005a1a6c35e92ef005a008631b8ab48037006c00c8cb3002e005403c80232166483c027401b989e000c1e480150a02006c00b90b300f2304c4e08b6d15fa11bc0568181039d006e61a8019805a2db400c869b188631b428086bf2419006600a81b7189e00b434d8003001e465c8c2921100e600d42a38afd1826056411c8c43138202b40c0846f03820fdc918839b00322ce200acc4f00aa270400a8c6d00060f8c00e807302b100564e0802d0d36310c00a8c132266201c435920b15690056627805513821c24621850100a200b434d8b6d0d7e006c63480210a8e00546308ab50c6e469c8468867101649841ab86dc804327045b6801b02b200b434d91c507b22ad40108afd0c6e150c630401b807e158c365801300fe0814031801b055502061058d2a80ff158c01a406b8de60f2a034c0e903ae48b400f80c680b7008cb7a4059a75e09e414040279ee636e40e58e68801f003c00140058b3a009c15195f90dc60014b90805b002d00263748008804f009cafc8f63000a3f9c9ab4027a6ae5c8400983a902f201ac034820b03aa009c18b8133074a1a1c02c857080f7) (ReplayFast.packedGroup 0 0x88015003200342c880050002014400e80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30742 : (runProg 6 (evenMask 217) (s30742,get4 s30742 0) p30742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h86 h91 h96 h106 h109 h111 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u113 := (R (R (R (R Z6706 u47 47) u64 64) u111 111) u128 128)
  have u61 := (R (R (R (R Z6707 u47 47) u64 64) u111 111) u128 128)
  have u125 := (R (R (R (R Z6708 u47 47) u64 64) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s30742 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z784 u32 32),(R (R Z4898 u78 78) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1712,(R (R Z5595 u32 32) u96 96),Z1712,Z1712⟩,⟨(R Z2714 u120 120),(R (R Z7115 u47 47) u111 111),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3976 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1018,Z5048,Z1018,Z1018⟩,⟨Z1924,(R Z5714 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2930 121),Z7337,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u32 32),(R (R Z5245 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2089 57),Z6764,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z603,(R Z4779 u78 78),Z603,Z603⟩,⟨(R Z1446 u96 96),(R (R (R Z5469 u91 91) u106 106) u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6910,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3530,(R (R (R (R Z7816 u47 47) u64 64) u111 111) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z4956 u91 91) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1782,Z1782⟩,⟨(R u117 Z2751 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z258,(R (R (R Z4140 u32 32) u86 86) u96 96),Z258,Z258⟩,⟨Z1090,(R (R Z5107 u86 86) u109 109),Z1090,Z1090⟩,⟨(R u110 Z1970 110),(R (R Z5765 u106 106) u109 109),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2955 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z452,(R (R Z4458 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1282 u91 91),(R Z5318 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2191,Z6791,Z2191,Z2191⟩,⟨Z3321,(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z657,(R Z4815 u78 78),Z657,Z657⟩,⟨(R Z1496 u125 125),(R (R Z5509 u32 32) u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2498,Z6976,Z2498,Z2498⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z935,(R (R Z4985 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1822 4),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,Z7216,Z2806,Z2806⟩⟩,⟨⟨Z322,(R Z4314 u91 91),Z322,Z322⟩,⟨Z1150,(R (R Z5140 u86 86) u109 109),Z1150,Z1150⟩,⟨Z2026,(R Z5821 u109 109),Z2026,Z2026⟩,⟨(R u57 Z3013 57),Z7427,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z518,Z4686,Z518,Z518⟩,⟨Z1320,(R Z5359 u120 120),Z1320,Z1320⟩,⟨(R Z2238 u111 111),Z6824,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3382,(R (R Z7679 u47 47) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z711,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z711,Z711⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5532 u106 106),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R Z2634 u49 49),Z7048,(R Z2634 u49 49),(R Z2634 u49 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R Z5018 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2848 117),(R (R Z7280 u47 47) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4370 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1174,(R (R Z5214 u91 91) u109 109),Z1174,Z1174⟩,⟨Z2055,Z6732,Z2055,Z2055⟩,⟨Z3087,(R (R Z7467 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z561 4),(R Z4746 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1349,Z1349⟩,⟨Z2273,(R (R Z6862 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3454,(R (R Z7762 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z745,(R (R (R Z4864 u78 78) u106 106) u120 120),Z745,Z745⟩,⟨Z1594,Z5558,Z1594,Z1594⟩,⟨Z2671,Z7076,Z2671,Z2671⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u78 78),(R Z4907 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1729,(R (R Z5599 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u53 Z2721 53),Z7122,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3994 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1038 53),Z5055,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u46 46),(R (R Z5728 u109 109) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2938 121),(R (R Z7359 u47 47) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4435 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5264 u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z6770,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,(R (R Z7577 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z620,(R (R Z4795 u78 78) u120 120),Z620,Z620⟩,⟨(R Z1471 u61 61),(R (R Z5477 u91 91) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),Z6920,(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110)⟩,⟨Z3536,(R (R Z7822 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3791,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z885,(R Z4965 u91 91),Z885,Z885⟩,⟨Z1796,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1796,Z1796⟩,⟨(R u53 Z2755 53),Z7173,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4201 u32 32) u96 96),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1099,(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106),Z1099,Z1099⟩,⟨(R Z1998 u47 47),(R Z5776 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2976 121),(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z462,(R (R Z4466 u32 32) u96 96),Z462,Z462⟩,⟨Z1291,(R (R Z5340 u32 32) u96 96),Z1291,Z1291⟩,⟨(R Z2212 u47 47),Z6800,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3339,(R (R Z7649 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z664,(R Z4820 u78 78),Z664,Z664⟩,⟨Z1500,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1500,Z1500⟩,⟨(R Z2581 u49 49),(R (R Z7006 u47 47) u111 111),(R Z2581 u49 49),(R Z2581 u49 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z950,(R (R Z4989 u32 32) u96 96),Z950,Z950⟩,⟨(R u4 Z1831 4),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),Z7228,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z329,(R Z4322 u91 91),Z329,Z329⟩,⟨Z1155,(R (R (R Z5149 u86 86) u106 106) u109 109),Z1155,Z1155⟩,⟨Z2030,(R (R Z5834 u109 109) u120 120),Z2030,Z2030⟩,⟨(R u121 Z3027 121),Z7434,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4702,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1331,(R (R Z5393 u109 109) u120 120),Z1331,Z1331⟩,⟨Z2243,Z6833,Z2243,Z2243⟩,⟨Z3390,(R (R Z7696 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z719,(R (R Z4841 u78 78) u109 109),Z719,Z719⟩,⟨Z1553,(R Z5538 u120 120),Z1553,Z1553⟩,⟨Z2646,Z7056,Z2646,Z2646⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),(R Z5025 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1871,Z1871⟩,⟨Z2875,(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z365 68),Z4386,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1178,(R Z5231 u120 120),Z1178,Z1178⟩,⟨Z2061,Z6737,Z2061,Z2061⟩,⟨Z3098,(R (R Z7482 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z574 68),(R Z4750 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1367,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1367,Z1367⟩,⟨Z2278,(R (R Z6875 u47 47) u111 111),Z2278,Z2278⟩,⟨Z3467,(R (R Z7784 u47 47) u111 111),Z3467,Z3467⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4872 u78 78) u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5565 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2678,(R (R Z7081 u64 64) u128 128),Z2678,Z2678⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4933 u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1744,(R (R Z5603 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u53 Z2729 53),Z7132,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,(R (R (R Z4000 u32 32) u78 78) u96 96),Z225,Z225⟩,⟨(R u117 Z1065 117),(R (R Z5084 u86 86) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u110 Z1955 110),Z5737,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z2947 57),(R (R Z7367 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4445 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5273 u106 106) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2150,(R (R Z6778 u64 64) u128 128),Z2150,Z2150⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7600,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4804 u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1475,(R (R Z5485 u91 91) u109 109),Z1475,Z1475⟩,⟨Z2454,Z6934,Z2454,Z2454⟩,⟨Z3542,(R (R Z7834 u47 47) u111 111),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z905,Z4977,Z905,Z905⟩,⟨Z1805,(R (R Z5619 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2759 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z303,(R Z4240 u120 120),Z303,Z303⟩,⟨Z1129,(R (R (R Z5121 u32 32) u86 86) u96 96),Z1129,Z1129⟩,⟨Z2007,(R Z5787 u106 106),Z2007,Z2007⟩,⟨Z2999,Z7411,Z2999,Z2999⟩⟩,⟨⟨(R Z490 u106 106),(R Z4555 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1305,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1305,Z1305⟩,⟨Z2219,Z6812,Z2219,Z2219⟩,⟨Z3353,(R (R Z7659 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1508,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1508,Z1508⟩,⟨Z2602,(R (R Z7024 u47 47) u111 111),Z2602,Z2602⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z967 u91 91),Z5005,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5635 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),(R (R Z7245 u47 47) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R Z4334 u91 91),Z334,Z334⟩,⟨Z1162,(R (R Z5171 u86 86) u109 109),Z1162,Z1162⟩,⟨Z2038,Z5854,Z2038,Z2038⟩,⟨(R u121 Z3039 121),Z7445,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4736 u78 78) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1338,(R Z5414 u120 120),Z1338,Z1338⟩,⟨Z2256,Z6843,Z2256,Z2256⟩,⟨Z3422,(R (R Z7722 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z732,(R Z4848 u78 78),Z732,Z732⟩,⟨Z1567,(R (R Z5543 u106 106) u109 109),Z1567,Z1567⟩,⟨Z2659,Z7062,Z2659,Z2659⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3881,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),(R (R Z5032 u109 109) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),(R (R Z5651 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2883 u64 64),Z7298,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4410,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨(R Z2077 u120 120),Z6742,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3102,(R (R Z7511 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1419 u32 32),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2290 u106 106),Z6889,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3472,(R (R Z7794 u47 47) u111 111),Z3472,Z3472⟩⟩,⟨⟨Z758,(R (R Z4880 u78 78) u109 109),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5587 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,Z7095,Z2683,Z2683⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4951,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),(R (R Z5607 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2740 117),(R (R Z7142 u47 47) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z249,(R (R Z4072 u32 32) u96 96),Z249,Z249⟩,⟨Z1079,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1079,Z1079⟩,⟨(R u110 Z1964 110),(R (R Z5757 u106 106) u120 120),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u57 Z2951 57),Z7375,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5303 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),Z6784,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7620 u47 47) u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4810 u78 78) u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1484,(R Z5498 u91 91),Z1484,Z1484⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6945 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3563,(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z915 u86 86),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1815,(R (R Z5623 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z7197,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z311,(R Z4282 u109 109),Z311,Z311⟩,⟨Z1135,(R (R (R Z5125 u32 32) u86 86) u96 96),Z1135,Z1135⟩,⟨Z2016,(R Z5807 u120 120),Z2016,Z2016⟩,⟨(R u57 Z3003 57),(R (R Z7422 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z503,(R Z4578 u106 106),Z503,Z503⟩,⟨Z1314,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1314,Z1314⟩,⟨Z2230,Z6820,Z2230,Z2230⟩,⟨Z3372,(R (R Z7672 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z706,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z706,Z706⟩,⟨Z1518,Z5521,Z1518,Z1518⟩,⟨(R Z2609 u113 113),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3862,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),Z5010,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2844 117),(R (R Z7262 u47 47) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4354 u91 91) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1167,(R (R Z5195 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2047,Z6719,Z2047,Z2047⟩,⟨(R Z3073 u64 64),(R (R Z7452 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4741 u78 78) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1343,(R (R Z5427 u91 91) u120 120),Z1343,Z1343⟩,⟨Z2264,(R (R Z6853 u47 47) u111 111),Z2264,Z2264⟩,⟨Z3428,(R (R Z7747 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z737,(R Z4854 u78 78),Z737,Z737⟩,⟨Z1571,(R Z5551 u109 109),Z1571,Z1571⟩,⟨(R Z2665 u113 113),Z7070,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3885,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),Z5042,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),(R Z5671 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2921 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4425 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1189,(R (R Z5241 u32 32) u96 96),Z1189,Z1189⟩,⟨(R Z2081 u120 120),(R (R Z6747 u64 64) u128 128),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7530 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4769 u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5456 u91 91) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2294 u106 106),Z6902,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3503,Z7801,Z3503,Z3503⟩⟩,⟨⟨Z773,(R (R Z4890 u78 78) u120 120),Z773,Z773⟩,⟨(R u65 Z1698 65),(R (R Z5591 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2701,Z7108,Z2701,Z2701⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z791,(R (R Z4899 u78 78) u120 120),Z791,Z791⟩,⟨Z1720,(R (R Z5596 u32 32) u96 96),Z1720,Z1720⟩,⟨(R Z2715 u120 120),(R (R Z7117 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3986 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1023,(R Z5052 u120 120),Z1023,Z1023⟩,⟨Z1937,(R Z5716 u106 106),Z1937,Z1937⟩,⟨(R u121 Z2933 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2095 57),Z6767,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u110 Z3203 110),Z7567,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z606,(R (R Z4780 u78 78) u120 120),Z606,Z606⟩,⟨Z1447,(R (R Z5470 u91 91) u106 106),Z1447,Z1447⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z6914 u47 47) u111 111),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3531,(R (R Z7817 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z859 u113 113),(R Z4957 u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1787,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1787,Z1787⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z7166 u64 64) u128 128),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4151 u86 86) u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1093,(R (R Z5111 u86 86) u120 120),Z1093,Z1093⟩,⟨Z1973,(R (R Z5767 u106 106) u109 109),Z1973,Z1973⟩,⟨(R u57 Z2956 57),(R (R Z7389 u47 47) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z453,(R (R Z4461 u32 32) u96 96),Z453,Z453⟩,⟨Z1288,(R Z5324 u91 91),Z1288,Z1288⟩,⟨Z2197,(R (R Z6792 u64 64) u128 128),Z2197,Z2197⟩,⟨Z3331,(R (R Z7640 u47 47) u111 111),Z3331,Z3331⟩⟩,⟨⟨Z658,(R (R Z4816 u78 78) u106 106),Z658,Z658⟩,⟨(R Z1497 u125 125),(R (R Z5510 u32 32) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3832,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z938,(R (R Z4986 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1825 4),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),Z7220,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z323,(R (R (R Z4317 u32 32) u91 91) u96 96),Z323,Z323⟩,⟨Z1151,(R Z5141 u86 86),Z1151,Z1151⟩,⟨(R Z2027 u111 111),(R Z5827 u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3014 57),Z7428,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z523,Z4690,Z523,Z523⟩,⟨Z1325,(R Z5376 u106 106),Z1325,Z1325⟩,⟨(R Z2240 u111 111),(R (R Z6826 u47 47) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3384,(R (R Z7681 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z713,(R (R (R Z4835 u32 32) u78 78) u96 96),Z713,Z713⟩,⟨(R (R Z1549 u78 78) u96 96),Z5533,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2635 u49 49),(R (R Z7050 u47 47) u111 111),(R Z2635 u49 49),(R Z2635 u49 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R Z5019 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R Z5644 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2857 u120 120),(R (R Z7282 u64 64) u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4374,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1175,(R (R Z5218 u91 91) u120 120),Z1175,Z1175⟩,⟨Z2057,Z6733,Z2057,Z2057⟩,⟨Z3088,(R (R Z7473 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4747 u78 78) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1358,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1358,Z1358⟩,⟨Z2274,(R (R Z6868 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3455,(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z748,(R (R Z4865 u78 78) u106 106),Z748,Z748⟩,⟨Z1595,(R Z5560 u109 109),Z1595,Z1595⟩,⟨Z2672,Z7077,Z2672,Z2672⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R (R Z4908 u32 32) u86 86) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1734,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1734,Z1734⟩,⟨(R u53 Z2724 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1043 53),Z5056,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1949 u46 46),(R Z5731 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2944 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5265,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6773,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7582,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z637,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z637,Z637⟩,⟨(R Z1472 u61 61),(R Z5478 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),Z6923,(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110)⟩,⟨Z3538,(R (R Z7826 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z888,(R (R Z4966 u32 32) u96 96),Z888,Z888⟩,⟨Z1797,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1797,Z1797⟩,⟨(R u53 Z2756 53),Z7176,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,(R (R Z4202 u32 32) u96 96),Z281,Z281⟩,⟨Z1100,(R (R (R Z5118 u32 32) u86 86) u96 96),Z1100,Z1100⟩,⟨Z2000,(R (R Z5779 u106 106) u120 120),Z2000,Z2000⟩,⟨(R u121 Z2977 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z466,(R (R Z4468 u32 32) u96 96),Z466,Z466⟩,⟨Z1294,(R (R Z5341 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2213,(R (R Z6805 u64 64) u128 128),Z2213,Z2213⟩,⟨Z3341,(R (R Z7651 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z666,(R (R Z4822 u78 78) u120 120),Z666,Z666⟩,⟨Z1505,(R (R Z5514 u32 32) u96 96),Z1505,Z1505⟩,⟨(R Z2582 u49 49),(R (R Z7008 u64 64) u128 128),(R Z2582 u49 49),(R Z2582 u49 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R (R Z4990 u32 32) u96 96),Z956,Z956⟩,⟨(R u4 Z1833 4),(R (R Z5632 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),(R (R Z7235 u47 47) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z330,(R Z4326 u91 91),Z330,Z330⟩,⟨Z1157,(R (R (R Z5153 u86 86) u106 106) u120 120),Z1157,Z1157⟩,⟨Z2032,(R Z5836 u109 109),Z2032,Z2032⟩,⟨(R u121 Z3028 121),(R (R Z7441 u47 47) u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z541,(R Z4714 u120 120),Z541,Z541⟩,⟨Z1335,Z5401,Z1335,Z1335⟩,⟨Z2245,(R (R Z6838 u64 64) u128 128),Z2245,Z2245⟩,⟨Z3413,(R (R Z7704 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z722,(R Z4843 u78 78),Z722,Z722⟩,⟨Z1564,Z5539,Z1564,Z1564⟩,⟨Z2647,Z7057,Z2647,Z2647⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z990 4),Z5028,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2878,(R (R Z7292 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),(R Z4390 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,Z5232,Z1179,Z1179⟩,⟨Z2065,Z6738,Z2065,Z2065⟩,⟨(R Z3099 u128 128),(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1394,Z1394⟩,⟨Z2285,(R (R Z6877 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3469,(R (R Z7786 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z755 u111 111),(R Z4873 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5571,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2679,Z7087,Z2679,Z2679⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z4939 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1750,Z1750⟩,⟨(R u53 Z2735 53),(R (R Z7134 u47 47) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,(R (R Z4069 u32 32) u96 96),Z228,Z228⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z1959 110),Z5746,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2948 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4446 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5281 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z6781,Z2151,Z2151⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7602 u47 47) u111 111),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1476,(R (R Z5487 u91 91) u109 109),Z1476,Z1476⟩,⟨Z2472,Z6937,Z2472,Z2472⟩,⟨Z3543,(R (R Z7836 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3808,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z911 u86 86),Z4978,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1808,(R (R Z5620 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u53 Z2760 53),Z7190,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z304,(R (R Z4261 u32 32) u96 96),Z304,Z304⟩,⟨Z1130,(R (R (R Z5122 u32 32) u86 86) u96 96),Z1130,Z1130⟩,⟨Z2009,(R (R Z5792 u109 109) u120 120),Z2009,Z2009⟩,⟨(R u57 Z3000 57),Z7412,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4566 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1310,(R (R Z5345 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2223,(R (R Z6817 u64 64) u128 128),Z2223,Z2223⟩,⟨Z3355,Z7661,Z3355,Z3355⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1509,(R (R Z5518 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2605,(R (R Z7026 u64 64) u128 128),Z2605,Z2605⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z968 u91 91),Z5007,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),(R (R Z5636 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),Z7246,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4338 u91 91) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,(R (R Z5174 u86 86) u120 120),Z1163,Z1163⟩,⟨Z2040,(R Z5865 u120 120),Z2040,Z2040⟩,⟨Z3052,Z7448,Z3052,Z3052⟩⟩,⟨⟨Z546,(R (R (R Z4738 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨Z1339,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1339,Z1339⟩,⟨Z2258,(R (R Z6845 u47 47) u111 111),Z2258,Z2258⟩,⟨Z3424,(R (R Z7724 u47 47) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z733,(R (R Z4849 u78 78) u106 106),Z733,Z733⟩,⟨Z1568,(R (R Z5547 u106 106) u120 120),Z1568,Z1568⟩,⟨(R Z2660 u113 113),Z7063,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3882,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),(R Z5033 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),(R (R Z5652 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2914 57),Z7301,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4421 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1183,(R (R Z5238 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2078,Z6743,Z2078,Z2078⟩,⟨(R Z3103 u128 128),Z7513,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2291 u106 106),(R (R Z6898 u47 47) u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3489,(R (R (R (R Z7795 u47 47) u64 64) u111 111) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z759,(R (R Z4881 u78 78) u109 109),Z759,Z759⟩,⟨(R u65 Z1689 65),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,Z7097,Z2684,Z2684⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2741 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z250,(R Z4134 u86 86),Z250,Z250⟩,⟨Z1082,(R (R Z5097 u86 86) u91 91),Z1082,Z1082⟩,⟨(R u110 Z1965 110),(R Z5758 u106 106),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2952 57),(R (R Z7376 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5305,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2161 u46 46),Z6787,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7622 u64 64) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z653,(R (R Z4812 u78 78) u91 91),Z653,Z653⟩,⟨Z1485,(R (R Z5503 u91 91) u120 120),Z1485,Z1485⟩,⟨(R u110 Z2491 110),Z6964,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3566,(R (R Z7848 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z916 u86 86),(R (R Z4982 u32 32) u96 96),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1816,(R (R Z5624 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u117 Z2784 117),(R (R Z7199 u47 47) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z315,Z4290,Z315,Z315⟩,⟨Z1137,(R (R (R Z5126 u32 32) u86 86) u96 96),Z1137,Z1137⟩,⟨Z2022,(R Z5812 u120 120),Z2022,Z2022⟩,⟨(R u57 Z3010 57),Z7424,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z512,(R Z4638 u109 109),Z512,Z512⟩,⟨Z1315,(R (R Z5349 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2235,Z6821,Z2235,Z2235⟩,⟨Z3373,(R (R Z7675 u47 47) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z707,(R (R (R Z4831 u32 32) u78 78) u96 96),Z707,Z707⟩,⟨Z1519,Z5523,Z1519,Z1519⟩,⟨(R Z2610 u113 113),(R (R Z7036 u64 64) u128 128),(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3863,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R Z5012 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z5640 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2845 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4358 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1169,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1169,Z1169⟩,⟨Z2050,Z6725,Z2050,Z2050⟩,⟨(R Z3074 u64 64),(R (R Z7458 u47 47) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4742 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1344,(R Z5428 u91 91),Z1344,Z1344⟩,⟨Z2266,(R (R Z6855 u64 64) u128 128),Z2266,Z2266⟩,⟨Z3430,(R (R Z7751 u47 47) u111 111),Z3430,Z3430⟩⟩,⟨⟨Z739,(R (R Z4855 u78 78) u120 120),Z739,Z739⟩,⟨Z1572,Z5553,Z1572,Z1572⟩,⟨Z2666,Z7071,Z2666,Z2666⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3886,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),Z5044,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),(R Z5708 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2922 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z384,(R (R Z4426 u32 32) u96 96),Z384,Z384⟩,⟨Z1192,(R (R Z5242 u32 32) u96 96),Z1192,Z1192⟩,⟨(R Z2082 u120 120),Z6749,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7551 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5457 u91 91),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6904,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3505,(R (R Z7802 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R Z779 u32 32),(R Z4891 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5592 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2706,Z7109,Z2706,Z2706⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z793,(R (R Z4900 u78 78) u120 120),Z793,Z793⟩,⟨Z1724,(R (R Z5597 u32 32) u96 96),Z1724,Z1724⟩,⟨(R Z2717 u120 120),Z7118,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3988 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1027 53),(R Z5053 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),(R Z5717 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2934 121),(R (R Z7350 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5258 u106 106),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2100 57),Z6768,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u110 Z3204 110),Z7568,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z609,(R Z4782 u78 78),Z609,Z609⟩,⟨(R Z1469 u61 61),(R (R Z5473 u91 91) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u110 Z2388 110),(R (R Z6916 u64 64) u128 128),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3533,(R (R Z7820 u47 47) u111 111),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R (R Z4958 u91 91) u109 109),Z864,Z864⟩,⟨Z1788,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1788,Z1788⟩,⟨Z2753,(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z276 u78 78),(R Z4166 u86 86),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1097,(R (R (R Z5115 u32 32) u86 86) u96 96),Z1097,Z1097⟩,⟨Z1977,(R (R Z5770 u106 106) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2973 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z459,(R (R Z4462 u32 32) u96 96),Z459,Z459⟩,⟨Z1289,(R (R Z5327 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2198,Z6794,Z2198,Z2198⟩,⟨Z3333,Z7641,Z3333,Z3333⟩⟩,⟨⟨Z660,(R Z4817 u78 78),Z660,Z660⟩,⟨(R Z1498 u125 125),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2560,(R (R Z6991 u64 64) u128 128),Z2560,Z2560⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z940,(R (R (R Z4987 u32 32) u96 96) u120 120),Z940,Z940⟩,⟨(R u4 Z1827 4),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z327,(R (R (R Z4318 u32 32) u91 91) u96 96),Z327,Z327⟩,⟨Z1153,(R Z5146 u86 86),Z1153,Z1153⟩,⟨(R Z2028 u111 111),(R (R Z5828 u109 109) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z3015 57),(R (R Z7431 u47 47) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z526,Z4692,Z526,Z526⟩,⟨Z1326,(R (R Z5378 u106 106) u120 120),Z1326,Z1326⟩,⟨(R Z2241 u111 111),(R (R Z6828 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3385,(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z716,(R (R (R Z4836 u32 32) u78 78) u96 96),Z716,Z716⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5534 u109 109),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R Z2639 u49 49),(R (R Z7052 u64 64) u128 128),(R Z2639 u49 49),(R Z2639 u49 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z986 4),(R Z5020 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2869,(R (R Z7284 u47 47) u111 111),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z353 4),Z4378,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1176,(R (R Z5222 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2058,Z6734,Z2058,Z2058⟩,⟨Z3092,(R (R Z7478 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z564 4),(R Z4748 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1363,Z1363⟩,⟨Z2275,(R (R Z6871 u47 47) u111 111),Z2275,Z2275⟩,⟨Z3456,(R (R Z7768 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z752,(R (R Z4868 u78 78) u109 109),Z752,Z752⟩,⟨Z1599,(R (R Z5562 u109 109) u120 120),Z1599,Z1599⟩,⟨Z2673,(R (R Z7079 u47 47) u111 111),Z2673,Z2673⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4913 u86 86) u109 109),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1735,(R (R Z5601 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u53 Z2725 53),Z7128,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5060 u32 32) u86 86) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1950 u46 46),(R Z5734 u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),Z7362,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5266,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2138,Z6774,Z2138,Z2138⟩,⟨(R (R Z3233 u61 61) u64 64),Z7586,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z639,(R (R Z4802 u78 78) u91 91),Z639,Z639⟩,⟨(R Z1473 u61 61),(R Z5480 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R (R Z6929 u47 47) u111 111),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110)⟩,⟨Z3539,(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨Z890,Z4972,Z890,Z890⟩,⟨Z1802,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1802,Z1802⟩,⟨(R u53 Z2757 53),Z7179,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z301,(R (R Z4204 u32 32) u96 96),Z301,Z301⟩,⟨Z1101,(R (R (R (R Z5119 u32 32) u86 86) u96 96) u109 109),Z1101,Z1101⟩,⟨(R Z2001 u47 47),(R (R Z5783 u106 106) u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2979 121),Z7405,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4506,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1300,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1300,Z1300⟩,⟨(R Z2215 u47 47),Z6806,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3351,Z7655,Z3351,Z3351⟩⟩,⟨⟨Z669,(R Z4824 u78 78),Z669,Z669⟩,⟨Z1506,(R (R Z5515 u32 32) u96 96),Z1506,Z1506⟩,⟨(R Z2583 u49 49),(R (R Z7015 u64 64) u128 128),(R Z2583 u49 49),(R Z2583 u49 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z964 u91 91),(R Z4994 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z5633 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z332,(R (R Z4330 u91 91) u106 106),Z332,Z332⟩,⟨Z1158,(R (R Z5156 u86 86) u106 106),Z1158,Z1158⟩,⟨Z2033,Z5845,Z2033,Z2033⟩,⟨(R u121 Z3036 121),(R (R Z7443 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4726,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1336,(R Z5404 u120 120),Z1336,Z1336⟩,⟨Z2248,Z6839,Z2248,Z2248⟩,⟨Z3415,(R (R Z7711 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4845 u78 78) u120 120),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1565,Z5541,Z1565,Z1565⟩,⟨Z2648,Z7058,Z2648,Z2648⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3879,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R Z5030 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2880 u64 64),Z7295,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4398,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1180,(R (R Z5235 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2067,Z6739,Z2067,Z2067⟩,⟨(R Z3100 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4754 u78 78) u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1398,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1398,Z1398⟩,⟨Z2287,(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),Z2287,Z2287⟩,⟨Z3470,(R (R Z7788 u47 47) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R Z756 u111 111),(R Z4874 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5576,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2680,Z7089,Z2680,Z2680⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4944 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u106 106),(R (R Z5605 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),Z7135,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩⟩,⟨⟨Z242,(R (R Z4070 u32 32) u96 96),Z242,Z242⟩,⟨(R u117 Z1069 117),(R (R (R Z5092 u86 86) u91 91) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u110 Z1961 110),(R Z5748 u120 120),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2949 57),Z7371,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4449 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5288 u109 109) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u46 46),Z6782,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3255,(R (R Z7604 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4807 u78 78) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1479,(R Z5492 u91 91),Z1479,Z1479⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6940,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3546,(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z913 u86 86),(R (R Z4979 u32 32) u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1813,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1813,Z1813⟩,⟨(R u53 Z2761 53),Z7191,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z309,(R (R Z4262 u32 32) u96 96),Z309,Z309⟩,⟨Z1132,(R (R (R (R Z5123 u32 32) u86 86) u96 96) u120 120),Z1132,Z1132⟩,⟨Z2010,(R Z5798 u120 120),Z2010,Z2010⟩,⟨(R u57 Z3001 57),Z7413,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4571 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1311,(R (R Z5346 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2224,Z6818,Z2224,Z2224⟩,⟨Z3357,Z7665,Z3357,Z3357⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1510,(R (R Z5519 u32 32) u96 96),Z1510,Z1510⟩,⟨(R Z2607 u113 113),(R (R Z7028 u47 47) u111 111),(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z969 u91 91),(R Z5008 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R (R Z5637 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4346 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1164,(R Z5176 u86 86),Z1164,Z1164⟩,⟨Z2042,Z6713,Z2042,Z2042⟩,⟨Z3062,(R (R Z7450 u47 47) u111 111),Z3062,Z3062⟩⟩,⟨⟨(R u4 Z548 4),(R Z4739 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,(R (R Z5421 u91 91) u106 106),Z1340,Z1340⟩,⟨Z2259,Z6846,Z2259,Z2259⟩,⟨Z3425,(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z734,(R Z4850 u78 78),Z734,Z734⟩,⟨Z1569,(R Z5548 u106 106),Z1569,Z1569⟩,⟨(R Z2661 u113 113),(R (R Z7065 u47 47) u111 111),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3680⟩⟩,⟨⟨⟨Z175,Z3883,Z175,Z175⟩,⟨(R u68 Z1008 68),(R Z5035 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1900 117),(R Z5659 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2917 57),Z7302,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4422 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1185,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1185,Z1185⟩,⟨(R Z2079 u120 120),(R (R Z6745 u47 47) u111 111),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3104 u128 128),(R (R Z7521 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4765 u78 78) u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1435,(R (R Z5454 u91 91) u106 106),Z1435,Z1435⟩,⟨(R Z2292 u106 106),(R (R Z6900 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3491,(R (R Z7796 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z762,(R (R Z4882 u78 78) u109 109),Z762,Z762⟩,⟨(R u65 Z1692 65),(R (R Z5589 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,(R (R Z7106 u64 64) u128 128),Z2694,Z2694⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4954 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2744 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,(R (R (R Z4137 u32 32) u86 86) u96 96),Z251,Z251⟩,⟨Z1087,(R (R (R Z5102 u32 32) u86 86) u96 96),Z1087,Z1087⟩,⟨(R u110 Z1967 110),(R Z5760 u106 106),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u57 Z2953 57),(R (R Z7380 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,(R (R (R Z4455 u32 32) u96 96) u120 120),Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5308 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u46 46),Z6788,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7624 u47 47) u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z654,(R (R (R Z4813 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨Z1487,(R (R Z5504 u91 91) u120 120),Z1487,Z1487⟩,⟨(R u110 Z2493 110),Z6965,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3568,(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,(R (R (R Z4983 u32 32) u96 96) u109 109),Z917,Z917⟩,⟨Z1817,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1817,Z1817⟩,⟨(R u117 Z2785 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z316,(R Z4298 u120 120),Z316,Z316⟩,⟨Z1138,(R (R Z5130 u86 86) u109 109),Z1138,Z1138⟩,⟨(R Z2024 u111 111),(R Z5813 u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3011 57),Z7425,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z514,Z4674,Z514,Z514⟩,⟨Z1316,(R (R Z5350 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2236 u111 111),Z6822,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3375,Z7676,Z3375,Z3375⟩⟩,⟨⟨Z708,(R (R (R Z4832 u32 32) u78 78) u96 96),Z708,Z708⟩,⟨Z1520,(R Z5524 u109 109),Z1520,Z1520⟩,⟨(R Z2611 u113 113),Z7038,(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R Z5016 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2846 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4366 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,(R Z5211 u91 91),Z1172,Z1172⟩,⟨Z2052,(R (R Z6728 u47 47) u111 111),Z2052,Z2052⟩,⟨(R Z3075 u64 64),(R (R Z7460 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4743 u78 78) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1346,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1346,Z1346⟩,⟨Z2267,Z6857,Z2267,Z2267⟩,⟨Z3441,(R (R Z7758 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z742,(R (R Z4859 u78 78) u106 106),Z742,Z742⟩,⟨Z1573,(R Z5555 u120 120),Z1573,Z1573⟩,⟨Z2667,Z7072,Z2667,Z2667⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z3915 u91 91),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u68 Z1015 68),Z5046,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),(R (R Z5709 u106 106) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2928 57),(R (R Z7329 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R (R Z4428 u32 32) u96 96),Z387,Z387⟩,⟨Z1195,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1195,Z1195⟩,⟨Z2083,(R (R Z6761 u47 47) u111 111),Z2083,Z2083⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7556 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4773 u78 78),Z599,Z599⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5462 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6907,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3527,Z7806,Z3527,Z3527⟩⟩,⟨⟨Z780,(R (R Z4894 u78 78) u120 120),Z780,Z780⟩,⟨(R u65 Z1703 65),(R (R Z5593 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2707,Z7112,Z2707,Z2707⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4902 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1726,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1726,Z1726⟩,⟨(R Z2718 u120 120),Z7120,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3990 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1032 53),Z5054,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1946 u46 46),(R Z5721 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2937 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4433 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5263,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2123 121),Z6769,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7576,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z615,(R (R (R Z4786 u32 32) u78 78) u96 96),Z615,Z615⟩,⟨(R Z1470 u61 61),(R Z5476 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u110 (R (R Z2395 u106 106) u109 109) 110),Z6917,(R u110 (R (R Z2395 u106 106) u109 109) 110),(R u110 (R (R Z2395 u106 106) u109 109) 110)⟩,⟨Z3534,Z7821,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z4959 u91 91),Z882,Z882⟩,⟨Z1789,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1789,Z1789⟩,⟨(R u53 Z2754 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4198,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1098,(R (R (R Z5116 u32 32) u86 86) u96 96),Z1098,Z1098⟩,⟨Z1984,(R (R Z5775 u106 106) u120 120),Z1984,Z1984⟩,⟨(R u121 Z2974 121),(R (R Z7395 u47 47) u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z461,(R (R Z4463 u32 32) u96 96),Z461,Z461⟩,⟨Z1290,(R Z5336 u120 120),Z1290,Z1290⟩,⟨(R Z2210 u47 47),Z6798,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3337,(R (R Z7642 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z663,(R (R Z4818 u78 78) u109 109),Z663,Z663⟩,⟨(R Z1499 u125 125),(R (R Z5512 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,(R (R Z6998 u47 47) u111 111),Z2576,Z2576⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z944,(R (R Z4988 u32 32) u96 96),Z944,Z944⟩,⟨(R u4 Z1828 4),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),Z7227,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z328,(R (R (R Z4319 u32 32) u91 91) u96 96),Z328,Z328⟩,⟨Z1154,(R Z5147 u86 86),Z1154,Z1154⟩,⟨(R Z2029 u111 111),(R (R Z5833 u109 109) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z3026 121),(R (R Z7433 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z532,(R Z4694 u120 120),Z532,Z532⟩,⟨Z1330,(R Z5379 u106 106),Z1330,Z1330⟩,⟨Z2242,Z6829,Z2242,Z2242⟩,⟨Z3386,(R (R Z7687 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z717,(R (R (R Z4837 u32 32) u78 78) u96 96),Z717,Z717⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5535,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2645,Z7053,Z2645,Z2645⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),(R Z5021 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2871,(R (R Z7290 u47 47) u111 111),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z361 68),(R Z4382 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1177,Z5224,Z1177,Z1177⟩,⟨Z2060,Z6736,Z2060,Z2060⟩,⟨Z3094,(R (R Z7480 u47 47) u111 111),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z566 4),(R Z4749 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1364,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1364,Z1364⟩,⟨Z2276,(R (R Z6873 u64 64) u128 128),Z2276,Z2276⟩,⟨Z3458,(R (R Z7779 u47 47) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R Z753 u111 111),(R Z4870 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5563 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2677,Z7080,Z2677,Z2677⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u96 96),(R (R Z4924 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1736,(R (R Z5602 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u53 Z2728 53),Z7129,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z5075 u32 32) u86 86) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u110 Z1952 110),Z5736,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2946,Z7364,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4441 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5268 u106 106),Z1235,Z1235⟩,⟨Z2140,(R (R Z6776 u47 47) u111 111),Z2140,Z2140⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7587 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4803 u78 78) u91 91) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1474,(R (R Z5483 u91 91) u109 109),Z1474,Z1474⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),(R (R Z6931 u64 64) u128 128),(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,⟨Z3540,(R (R Z7832 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,(R Z4975 u120 120),Z899,Z899⟩,⟨Z1803,(R (R Z5618 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u53 Z2758 53),(R (R Z7185 u47 47) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z302,(R Z4213 u106 106),Z302,Z302⟩,⟨Z1102,(R (R (R Z5120 u32 32) u86 86) u96 96),Z1102,Z1102⟩,⟨(R Z2003 u47 47),(R (R Z5785 u106 106) u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2981 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4515 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1302,(R (R Z5343 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2217,Z6808,Z2217,Z2217⟩,⟨Z3352,(R (R Z7657 u47 47) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z675 u46 46),(R Z4825 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1507,(R (R Z5516 u32 32) u96 96),Z1507,Z1507⟩,⟨(R Z2585 u49 49),(R (R Z7021 u64 64) u128 128),(R Z2585 u49 49),(R Z2585 u49 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z966,Z5003,Z966,Z966⟩,⟨(R u4 Z1836 4),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),Z7242,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z333,(R Z4333 u91 91),Z333,Z333⟩,⟨Z1160,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1160,Z1160⟩,⟨Z2036,(R Z5848 u120 120),Z2036,Z2036⟩,⟨(R u121 Z3037 121),Z7444,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4734 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1337,Z5405,Z1337,Z1337⟩,⟨Z2254,Z6840,Z2254,Z2254⟩,⟨Z3417,(R (R Z7715 u47 47) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R Z731 u47 47),(R Z4846 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1566,(R Z5542 u106 106),Z1566,Z1566⟩,⟨Z2649,Z7059,Z2649,Z2649⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),(R Z5031 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),(R (R Z5650 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2881 u64 64),Z7297,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4406 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1181,(R (R Z5236 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2071,Z6740,Z2071,Z2071⟩,⟨(R Z3101 u128 128),Z7503,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2289 u106 106),(R (R Z6883 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3471,(R (R Z7790 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1659,(R Z5583 u120 120),Z1659,Z1659⟩,⟨Z2681,(R (R Z7094 u64 64) u128 128),Z2681,Z2681⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),(R Z4948 u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1761,(R (R Z5606 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u117 Z2737 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z248,(R (R Z4071 u32 32) u96 96),Z248,Z248⟩,⟨Z1077,(R (R Z5093 u86 86) u91 91),Z1077,Z1077⟩,⟨Z1962,(R (R Z5753 u106 106) u109 109),Z1962,Z1962⟩,⟨(R u57 Z2950 57),(R (R Z7374 u47 47) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4450 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5294 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2158 u46 46),Z6783,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7617 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4809 u78 78) u91 91) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1481,(R Z5493 u91 91),Z1481,Z1481⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6943 u47 47) u111 111),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3548,(R (R Z7842 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,(R (R Z4980 u32 32) u96 96),Z914,Z914⟩,⟨Z1814,(R (R Z5622 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u53 Z2762 53),Z7193,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z310,(R Z4274 u106 106),Z310,Z310⟩,⟨Z1134,(R (R (R Z5124 u32 32) u86 86) u96 96),Z1134,Z1134⟩,⟨Z2013,Z5800,Z2013,Z2013⟩,⟨(R u57 Z3002 57),Z7416,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,(R (R Z4574 u106 106) u120 120),Z493,Z493⟩,⟨Z1313,(R (R Z5347 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2225,Z6819,Z2225,Z2225⟩,⟨Z3359,(R (R Z7666 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R (R Z4829 u32 32) u78 78) u96 96),Z705,Z705⟩,⟨Z1517,(R (R Z5520 u32 32) u96 96),Z1517,Z1517⟩,⟨(R Z2608 u113 113),(R (R Z7030 u64 64) u128 128),(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z970,Z5009,Z970,Z970⟩,⟨(R u68 Z1851 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),(R (R Z7254 u47 47) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4350 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,(R (R Z5183 u86 86) u120 120),Z1165,Z1165⟩,⟨Z2044,Z6716,Z2044,Z2044⟩,⟨Z3072,Z7451,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z551 4),(R Z4740 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1342,(R Z5424 u91 91),Z1342,Z1342⟩,⟨Z2261,(R (R Z6847 u64 64) u128 128),Z2261,Z2261⟩,⟨Z3427,(R (R Z7732 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z736,(R (R Z4851 u78 78) u109 109),Z736,Z736⟩,⟨Z1570,(R Z5550 u106 106),Z1570,Z1570⟩,⟨(R Z2663 u113 113),(R (R Z7067 u64 64) u128 128),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3884,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),Z5041,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),Z5662,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2918 57),(R (R Z7304 u47 47) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4423 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1186,(R (R Z5240 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2080 u120 120),Z6746,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3158,(R (R Z7528 u47 47) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4767 u78 78) u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1436,(R Z5455 u91 91),Z1436,Z1436⟩,⟨Z2293,Z6901,Z2293,Z2293⟩,⟨Z3501,Z7797,Z3501,Z3501⟩⟩,⟨⟨Z771,(R Z4889 u78 78),Z771,Z771⟩,⟨(R u65 Z1694 65),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2700,Z7107,Z2700,Z2700⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3782,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4955 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1765,Z1765⟩,⟨(R u117 Z2745 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z254,(R (R (R Z4138 u32 32) u86 86) u96 96),Z254,Z254⟩,⟨Z1088,(R (R Z5105 u86 86) u106 106),Z1088,Z1088⟩,⟨(R u110 Z1968 110),(R (R (R Z5764 u106 106) u109 109) u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2954 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,(R (R Z4457 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1280 121),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R (R Z6790 u47 47) u111 111),Z2189,Z2189⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7626 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z655,(R Z4814 u78 78),Z655,Z655⟩,⟨(R Z1495 u125 125),(R (R Z5505 u91 91) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u110 Z2495 110),(R (R Z6970 u64 64) u128 128),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z924,(R (R Z4984 u32 32) u96 96),Z924,Z924⟩,⟨Z1818,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1818,Z1818⟩,⟨(R u117 Z2787 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z317,Z4302,Z317,Z317⟩,⟨Z1146,(R Z5136 u86 86),Z1146,Z1146⟩,⟨(R Z2025 u111 111),(R (R Z5819 u109 109) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z3012 57),Z7426,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z515,Z4682,Z515,Z515⟩,⟨Z1319,(R (R Z5351 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2237 u111 111),Z6823,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3376,(R (R Z7677 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z710,(R (R (R Z4833 u32 32) u78 78) u96 96),Z710,Z710⟩,⟨Z1533,Z5531,Z1533,Z1533⟩,⟨Z2613,Z7042,Z2613,Z2613⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),(R (R Z5017 u106 106) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2847 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4369 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1173,(R (R Z5212 u91 91) u106 106),Z1173,Z1173⟩,⟨Z2053,(R (R Z6730 u64 64) u128 128),Z2053,Z2053⟩,⟨Z3086,(R (R Z7465 u47 47) u111 111),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z560 4),(R Z4744 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1347,Z1347⟩,⟨Z2268,Z6861,Z2268,Z2268⟩,⟨Z3451,(R (R Z7760 u47 47) u111 111),Z3451,Z3451⟩⟩,⟨⟨Z743,(R (R (R Z4860 u78 78) u106 106) u109 109),Z743,Z743⟩,⟨Z1593,Z5556,Z1593,Z1593⟩,⟨Z2668,Z7073,Z2668,Z2668⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z3975 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R Z5047 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1919 u109 109),(R Z5712 u106 106),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u57 (R Z2929 u49 49) 57) u61 61),Z7332,(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R u57 (R Z2929 u49 49) 57) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,(R (R Z5244 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u57 Z2086 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7560 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z602,(R Z4775 u78 78),Z602,Z602⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R Z5465 u91 91) u106 106) u109 109),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6908,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3528,(R (R Z7811 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R Z783 u32 32),(R Z4895 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1706 u113 113),(R (R (R Z5594 u32 32) u96 96) u120 120),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2713 u120 120),Z7113,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30742 ok30742)
