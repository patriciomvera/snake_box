import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s32917 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 13825064988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551768223) (lf 981902374564741206) (lf 140200551768223) (lf 140200551768223)) (node (lf 16040648871) (lf 6936768487716607623190) (lf 16040648871) (lf 16040648871))) (node (node (lf 5033271307) (lf 3539307) (lf 5033271307) (lf 5033271307)) (node (lf 33538393350181) (lf 9298140884738121613342) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 6493974566855176880140) (lf 13893214411) (lf 13893214411)) (node (lf 16980484269) (lf 7674728328156437577760) (lf 16980484269) (lf 16980484269))) (node (node (lf 7674638256168252850316) (lf 94566925910060) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91882494582086001678942224) (lf 981880384332185646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523155985) (lf 6936651389728249266190) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389599349) (lf 990899681972748336) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698373259) (lf 14630469637) (lf 14698373259) (lf 14698373259)) (node (lf 93696104730989123407855654) (lf 8412643141396086767674) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 8560009907512451268628) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1148555360443678910))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 10846892702916925472774) (lf 981902372551442460) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6778626117) (lf 137998776385558) (lf 6778626117) (lf 6778626117)) (node (lf 16175145189) (lf 882787996645490710) (lf 16175145189) (lf 16175145189))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 117659287601196) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 6936768482219049484300) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958063) (lf 8560081973902582349860) (lf 1958063) (lf 1958063))) (node (node (lf 99516071190675) (lf 98964972421172) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 8560009904213916385294) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147479) (lf 990896383974686776) (lf 8121147479) (lf 8121147479))) (node (node (lf 18144022421519) (lf 17046741118) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416516248) (lf 131955086458956) (lf 12416516248) (lf 12416516248)) (node (lf 16980353229) (lf 7231952420594004721684) (lf 16980353229) (lf 16980353229)) (lf 3326217))) (node (node (node (lf 122887) (lf 3424597) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 7600842271570151194654) (lf 7046897705) (lf 7046897705)) (node (lf 118211393151171) (lf 972880880249536572) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 6936723457217891975200) (lf 811083) (lf 811083))) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189316623) (lf 9371756733043346669614) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 7969840193544191967244) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057856689) (lf 7010591501604692099110) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7895918115861830975622) (lf 113254932594695) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579237) (lf 16912449590) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973254165) (lf 7969840194643703595022) (lf 5973254165) (lf 5973254165)) (node (lf 13872496542763149099064) (lf 882808887366418492) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 105014166282383) (lf 1144039658604183652) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 139652339056726) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832836769) (lf 855765299369590804) (lf 14832836769) (lf 14832836769)) (lf 3293463))) (node (node (node (lf 1384583) (lf 3490139) (lf 1384583) (lf 1384583)) (node (lf 3154468875) (lf 113260301500446) (lf 3154468875) (lf 3154468875)) (node (lf 13490512069) (lf 6789068428839538032652) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 8560118000500578123808) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 113254932381703) (lf 2214731789) (lf 2214731789)) (node (lf 96218744414351) (lf 139649654702126) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 936825694615896076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811091) (lf 7010591507102250238000) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 927843783054671879) (lf 10805780631) (lf 10805780631)) (node (lf 134702591025317) (lf 112162668904506) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 7010438369321756573716) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549853) (lf 8560226106682844512324) (lf 16980549853) (lf 16980549853))) (node (node (lf 2885984291) (lf 12080021532) (lf 2885984291) (lf 2885984291)) (node (lf 138551150198956) (lf 7896134317226884448332) (lf 138551150198956) (lf 138551150198956)) (node (lf 130307766132933) (lf 6789122477532624715798) (lf 130307766132933) (lf 130307766132933)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 16107044892) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019321196232862) (lf 9372081014206750490710) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130857454583974) (lf 7010591492808599076886) (lf 130857454583974) (lf 130857454583974))) (node (node (lf 13624254603) (lf 3441009) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 95669054717996) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198019) (lf 7674566187574735667212) (lf 13893198019) (lf 13893198019)) (node (lf 8523751535) (lf 891800693458386976) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220755) (lf 1026915281966759980) (lf 1220755) (lf 1220755)) (node (lf 97318524526737) (lf 1144009971320422446) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553901283135817486237712) (lf 990874390923231246) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 8560226095687728234544) (lf 8389566565) (lf 8389566565))) (node (node (lf 119859250970762) (lf 16107044869) (lf 119859250970762) (lf 119859250970762)) (node (lf 1515577) (lf 9371873833230728282170) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 6789149498030877360148) (lf 1794139) (lf 1794139)) (lf 2072817))) (node (node (node (lf 1597603) (lf 3440973) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 1026940568519524380) (lf 11745419427) (lf 11745419427)) (node (lf 8412634141899923931268) (lf 138003474546720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145129) (lf 936831192174034966) (lf 16175145129) (lf 16175145129))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 11543707692) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 990888684440387596) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 828752497698340900) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 963869285229969460) (lf 98966046916740) (lf 98966046916740)) (node (lf 3959873587) (lf 927840487338524724) (lf 3959873587) (lf 3959873587)) (node (lf 680003) (lf 6936768483318561112078) (lf 680003) (lf 680003)) (node (lf 7986667575) (lf 882806688343162936) (lf 7986667575) (lf 7986667575))) (node (node (lf 52229017165839) (lf 1026932871938015239) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751533025091634) (lf 117661569302606) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 52232909938719) (lf 828743701605318676) (lf 52232909938719) (lf 52232909938719)) (lf 3293453))) (node (node (node (lf 1171591) (lf 3408215) (lf 1171591) (lf 1171591)) (node (lf 15637749927) (lf 6862999530218191224862) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 120960775381080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 6936768493214165762080) (lf 1958125) (lf 1958125))) (node (node (lf 113811198697611) (lf 113258623778823) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169870) (lf 102266258800686) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 7231979437793722482700) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145169) (lf 7969840207837843128358) (lf 16175145169) (lf 16175145169))) (node (node (lf 1253401) (lf 125353251864630) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 1144026463994478646) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063285182484) (lf 855762000834707470) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1007675) (lf 972880879913992252) (lf 1007675) (lf 1007675))) (node (node (lf 855771900802154638) (lf 139646903238776) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860077) (lf 138553095848026) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777873) (lf 882786897133862932) (lf 1777873) (lf 1777873)) (lf 3522847))) (node (node (node (lf 1384581) (lf 3342687) (lf 1384581) (lf 1384581)) (node (lf 11745468587) (lf 131951999451166) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 7674512144379207122956) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 7969840204539308245024) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 10604290078) (lf 5436088337) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 8412634127599762243630) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 1044956069225103372) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 828759094768107568) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 1026922978548154426) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 125356808634426) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 675621314274443284) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980353213) (lf 1044942872669569092) (lf 16980353213) (lf 16980353213))) (node (node (lf 12013838499) (lf 125351036895260) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148511) (lf 9298086866831360507980) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474179749) (lf 7674566193072293806102) (lf 128108474179749) (lf 128108474179749)) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1026932871938015260) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 1144046255204139120) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 7010609507207108591638) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 98967589650476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 8560009903114404757516) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 972865486751203360) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 810743599498428462) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833321) (lf 7600896326860307644468) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595533) (lf 6789122473134578204686) (lf 132505178595533) (lf 132505178595533)) (node (lf 7852564533) (lf 7231970454783723536440) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477269) (lf 983045) (lf 33537319477269) (lf 33537319477269)) (node (lf 66524279119897) (lf 8412697184591615311930) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558312547387064394) (lf 6789194534027151147028) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3449251))) (node (node (node (lf 172037) (lf 3457359) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 138546787581980) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1130506872374657072) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1044917583902130198) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 8043708252224643252268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 7231952416195958210572) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992464) (lf 972867685774458916) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84022336846697872777953286) (lf 98964972961844) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 12482723894) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 6936804512115580141582) (lf 14430134467) (lf 14430134467)) (node (lf 66528440164409) (lf 936849883871707192) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 52231030431767) (lf 963883579015348302) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819341499) (lf 13825409102) (lf 12819341499) (lf 12819341499)) (node (lf 69825364418639) (lf 7969840197942238478356) (lf 69825364418639) (lf 69825364418639)) (lf 3293455))) (node (node (node (lf 335889) (lf 3211609) (lf 335889) (lf 335889)) (node (lf 12416589993) (lf 927828389891850270) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 6493893502061884063756) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 990888685782564896) (lf 1958059) (lf 1958059))) (node (node (lf 7600842263877932630150) (lf 98965106622492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155307) (lf 112161863598126) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784583) (lf 7674728317161321299980) (lf 52232238784583) (lf 52232238784583)) (node (lf 8892402629997261095088) (lf 7674701309857208188966) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893719) (lf 8053506055) (lf 5972893719) (lf 5972893719)) (node (lf 93091568007182266614972436) (lf 113257751363638) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775721043) (lf 990906276760911886) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056379) (lf 990899682912272446) (lf 2056379) (lf 2056379))) (node (node (lf 10625473221738958618640) (lf 1144001175226662940) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570810909) (lf 138553766936676) (lf 68723570810909) (lf 68723570810909)) (node (lf 827491) (lf 936830092662407188) (lf 827491) (lf 827491)) (lf 3178789))) (node (node (node (lf 1646737) (lf 3424613) (lf 1646737) (lf 1646737)) (node (lf 11745452195) (lf 7600977379558972555294) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 6124994649384040972300) (lf 15638143177) (lf 15638143177)) (node (lf 16175177957) (lf 7231979448788838760480) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 963857190736281630) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 8043708253324154880046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 936862535504150670) (lf 7305577264003856629774) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056439) (lf 7305757426680649449520) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 1135009369605242938) (lf 14564139161) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 139650460008506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 6789122476433113088020) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69826438225983) (lf 120959567380550) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 801734203301724323) (lf 139646432886812) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 69823216705567) (lf 8043744299713359953998) (lf 69823216705567) (lf 69823216705567)) (node (lf 1062977070777794724) (lf 8560009908611962896406) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 963883575726948380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 945866985711370435) (lf 828743701940862996) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 66527500738601) (lf 7674701301061115166742) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42333143965709) (lf 3539315) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 102266124582956) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 7010510422517748121612) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 6789194542823244169252) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 11677319175) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 119858847760436) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 7674566188674247294990) (lf 16174948557) (lf 16174948557)) (node (lf 16443547829) (lf 8560136028093227171896) (lf 16443547829) (lf 16443547829))) (node (node (lf 1279055281669775380) (lf 16912523388) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 101716906541208) (lf 113263388508236) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126020867820241098) (lf 990888684977258516) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3211529))) (node (node (node (lf 1220741) (lf 3293521) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 6641611579735509680158) (lf 3825541157) (lf 3825541157)) (node (lf 12027664488512367419398) (lf 972878681226281016) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 909411) (lf 7010501426313609642016) (lf 909411) (lf 909411))) (node (node (lf 81604190059559036492267526) (lf 3359103) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 8412697176895033917484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 828739303558807564) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194321) (lf 6936768496512700645414) (lf 16175194321) (lf 16175194321))) (node (node (lf 118207768879251) (lf 1089590) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824099) (lf 14630469686) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 990893082621181966) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872496543863466164280) (lf 7231979464182001549372) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805829775) (lf 1144031962157006934) (lf 10805829775) (lf 10805829775)) (node (lf 12819325099) (lf 125358687682646) (lf 12819325099) (lf 12819325099)) (node (lf 12913148743045081579550) (lf 7231979442191768993812) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3293461))) (node (node (node (lf 598057) (lf 3359067) (lf 598057) (lf 598057)) (node (lf 3154485291) (lf 1144001175226859550) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 990869992742436876) (lf 7047028805) (lf 7047028805)) (node (lf 1126030764565676202) (lf 7674674284960909033504) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1140973581) (lf 1089564) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 125356003328046) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 8560172032700990390284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 990906278371524646) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 12483338298) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447589) (lf 1080983764853276726) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1044913185855619086) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065756220) (lf 120959030509630) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805829777) (lf 11677319196) (lf 10805829777) (lf 10805829777)) (node (lf 139100906021037) (lf 139654083887216) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280644) (lf 1044956069761974292) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309861))) (node (node (node (lf 7379454317793767374980) (lf 3359083) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 9298086841542593069086) (lf 12550758539) (lf 12550758539)) (node (lf 5167996995) (lf 7969669056758351577100) (lf 5167996995) (lf 5167996995)) (node (lf 16980484325) (lf 990896382364074016) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940557) (lf 1134993975837704199) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688745) (lf 963865985822670894) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071970524325265550) (lf 5903633721598635327502) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056371) (lf 846773493277622320) (lf 2056371) (lf 2056371))) (node (node (lf 12550660235) (lf 13691314252) (lf 12550660235) (lf 12550660235)) (node (lf 34638441930791) (lf 918836586618650682) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 7674566191972782178324) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 120960238469200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528357437477) (lf 1026922976333217820) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216607263) (lf 8412697195586731589710) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040927399) (lf 7305658333195195957270) (lf 16040927399) (lf 16040927399)) (lf 3260721))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 14362001436) (lf 95119098552483) (lf 95119098552483)) (node (lf 105015844126878) (lf 9298140915524447191126) (lf 105015844126878) (lf 105015844126878)) (node (lf 16577519783) (lf 990888685111476246) (lf 16577519783) (lf 16577519783))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 8855464062964560855070) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 6789122472035066576908) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 990899680899006496) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 837764097616855084) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 9371927869829187059758) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434569) (lf 7010438366023221690382) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121131109) (lf 8560172052492199690288) (lf 8121131109) (lf 8121131109))) (node (node (lf 102265185779850) (lf 14630821978) (lf 102265185779850) (lf 102265185779850)) (node (lf 93696104730989123407855638) (lf 8855364999165921312826) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 7231862348601457147924) (lf 14564384969) (lf 14564384969)) (lf 17114833137))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 10846928731713944436742) (lf 117655797940252) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 125907840311491) (lf 1130507970812559392) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241481) (lf 990900779739562006) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 119858310889516) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531337228) (lf 7231916387398939181068) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718415) (lf 7010591500505180471332) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 12080685108) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691421747) (lf 139650057355316) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 6936723447322287325198) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 855785090578890808) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636831121431) (lf 17046683655) (lf 34636831121431) (lf 34636831121431)) (node (lf 101716906541208) (lf 13691191372) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297944780) (lf 7674674278363839266836) (lf 138553297944780) (lf 138553297944780)) (lf 3195149))) (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 8043564129339985739806) (lf 11342766245) (lf 11342766245)) (node (lf 13893165251) (lf 120958896332860) (lf 13893165251) (lf 13893165251)) (node (lf 811051) (lf 7010510433512864399392) (lf 811051) (lf 811051))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994319) (lf 11677384750) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 990895281510252556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177937) (lf 7674674288259443916838) (lf 16175177937) (lf 16175177937))) (node (node (lf 963853893275631750) (lf 113258757996598) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 29140480991253) (lf 17046683702) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852466197) (lf 990895281644470286) (lf 7852466197) (lf 7852466197)) (node (lf 1024123) (lf 990906279847919676) (lf 1024123) (lf 1024123))) (node (node (lf 10671546511) (lf 1144039658738401380) (lf 10671546511) (lf 10671546511)) (node (lf 33539064504349) (lf 125358956118106) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810641) (lf 7305793440084505690132) (lf 1810641) (lf 1810641)) (lf 3326231))) (node (node (node (lf 1646727) (lf 3539291) (lf 1646727) (lf 1646727)) (node (lf 3959775267) (lf 117658348077086) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 6936642381429482881036) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 7010609512704666730528) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 117653515763719) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904783) (lf 7600977388355065577518) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300615) (lf 990910674673270796) (lf 114912858300615) (lf 114912858300615)) (node (lf 811059) (lf 7231952435987167510576) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 927843786880041018) (lf 12416393367) (lf 12416393367)) (node (lf 134702591025301) (lf 113262180548666) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 7674521155976508391444) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549821) (lf 972885277960503364) (lf 16980549821) (lf 16980549821))) (node (node (lf 3422855203) (lf 442396) (lf 3422855203) (lf 3422855203)) (node (lf 138551150149804) (lf 8412643151291691417676) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307766132901) (lf 6936696430122569564182) (lf 130307766132901) (lf 130307766132901)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3277113) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 983068) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650795946142) (lf 8855464095949909688410) (lf 139650795946142) (lf 139650795946142)) (node (lf 135255501095078) (lf 7674674279463350894614) (lf 135255501095078) (lf 135255501095078))) (node (node (lf 1171595) (lf 3457393) (lf 1171595) (lf 1171595)) (node (lf 90673421238059478307651620) (lf 7600842279266732589100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 7969714092754625363980) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 990906277968871456) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 1026915279751708679) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 12080037940) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540187664) (lf 675618015739559950) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1024117) (lf 120958090985520) (lf 1024117) (lf 1024117))) (node (node (lf 119859250872458) (lf 16107217008) (lf 119859250872458) (lf 119859250872458)) (node (lf 66524279136309) (lf 963872582892437562) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844703002698) (lf 6936723450620822208532) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 17047716080))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 1144034160575987740) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026930679425286276) (lf 828759095103651888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 990910675344359446) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 138550008840236) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 792710506539778060) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 8560118002699601379364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 98966248267908) (lf 981883683739484212) (lf 98966248267908) (lf 98966248267908)) (node (lf 3691405347) (lf 963869284357554228) (lf 3691405347) (lf 3691405347)) (node (lf 679955) (lf 7674638246268285353998) (lf 679955) (lf 679955)) (node (lf 2089207) (lf 7674737348549831868472) (lf 2089207) (lf 2089207))) (node (node (lf 52231030448159) (lf 1026932874287022156) (lf 52231030448159) (lf 52231030448159)) (node (lf 11585104751533025091626) (lf 119860592590926) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 69825364451407) (lf 7010609506107596963860) (lf 69825364451407) (lf 69825364451407)) (lf 3162383))) (node (node (node (lf 1237127) (lf 3424599) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 98966650126366) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 14764761182) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 7010555469509138186272) (lf 1941707) (lf 1941707))) (node (node (lf 113811198828687) (lf 131950321729543) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122137102) (lf 7600896323561772761134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 7674701295563557027852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145137) (lf 990895283255083046) (lf 16175145137) (lf 16175145137))) (node (node (lf 1677910037) (lf 131950321729590) (lf 1677910037) (lf 1677910037)) (node (lf 33538661720085) (lf 981897974504865846) (lf 33538661720085) (lf 33538661720085)) (node (lf 1531287650483863572) (lf 990899679691046926) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2072827) (lf 120958896291900) (lf 2072827) (lf 2072827))) (node (node (lf 1318945) (lf 86865042718748) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 139652607492186) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777825) (lf 990900779605344276) (lf 1777825) (lf 1777825)) (lf 3178785))) (node (node (node (lf 1646725) (lf 3514795) (lf 1646725) (lf 1646725)) (node (lf 11611234467) (lf 10604183582) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 990873291277369356) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 990895282852429856) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 10603446279) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 9298077843139431333934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 5903624714399380570126) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056437) (lf 8560118009296671146032) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 1080966174076698682) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 131953878499386) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 8559964871516177481748) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664395965) (lf 990906280519008326) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11476983971) (lf 131948911968284) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705591) (lf 9298122895628379537484) (lf 69823216705591) (lf 69823216705591)) (node (lf 134706081079461) (lf 7969714098252183502870) (lf 134706081079461) (lf 134706081079461)) (lf 3440941)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1080976068271767580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 792710506875322380) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227529) (lf 7969840199041750106134) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1663115) (lf 3424627) (lf 1663115) (lf 1663115)) (node (lf 103915728511147) (lf 7896017206044386557996) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043708269824413548682) (lf 738667311011233804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 120957017243680) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 837765197128482862) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 112162266251316) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448521) (lf 6936696425724523053070) (lf 14027448521) (lf 14027448521)) (node (lf 958517) (lf 7969840217733447778360) (lf 958517) (lf 958517))) (node (node (lf 33537319477261) (lf 1089656) (lf 33537319477261) (lf 33537319477261)) (node (lf 11511025036863824265240) (lf 9298140900131284402234) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696389844703002698) (lf 6936768486617095995412) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3514795))) (node (node (node (lf 303109) (lf 3178833) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 1144052852273938460) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 120958091026480) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 6493992592248802672672) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3473789) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 8412643133699505373228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 7674674273965792755724) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 120957285679140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517438318590189256710) (lf 1135006071070359604) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 13690830902) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 7010591488410552565774) (lf 14430134419) (lf 14430134419)) (node (lf 66528305946681) (lf 990910677626060856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 52231030431759) (lf 113258758340686) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685107379) (lf 138552290541646) (lf 12685107379) (lf 12685107379)) (node (lf 52232641437727) (lf 990895282047123476) (lf 52232641437727) (lf 52232641437727)) (lf 3178773))) (node (node (node (lf 598033) (lf 3227993) (lf 598033) (lf 598033)) (node (lf 15637815465) (lf 1026907583170396190) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 6789041407241773760524) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 792721501656055840) (lf 2056395) (lf 2056395))) (node (node (lf 7600842271574581174406) (lf 8925921308) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 113261375242286) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 7969876222341210996748) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 990896382766727206) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 138547391594550) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 1144027563506122806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 990910674807488526) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 882809986878046270) (lf 2072701) (lf 2072701))) (node (node (lf 1297054836638023696) (lf 11543085084) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 68723570745373) (lf 139653278580836) (lf 68723570745373) (lf 68723570745373)) (node (lf 811043) (lf 990910675210141716) (lf 811043) (lf 811043)) (lf 3195173))) (node (node (node (lf 1384601) (lf 3457381) (lf 1384601) (lf 1384601)) (node (lf 12550791339) (lf 918821193455861790) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769540) (lf 6493929530858903093260) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980517101) (lf 7305766425083811184672) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940559) (lf 1080950779503951879) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 9298086850338686091310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781587041621250719886) (lf 7674512145478718750734) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023635) (lf 7674692308155511570480) (lf 2023635) (lf 2023635))) (node (node (lf 7969822190145161576596) (lf 13690830853) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857885867424645268) (lf 7600977394952135344186) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 6936696429023057936404) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14093884496544902529118) (lf 990910679236673616) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 12482723868) (lf 1351717) (lf 1351717)) (node (lf 34638307647519) (lf 8412679181188222074958) (lf 34638307647519) (lf 34638307647519)) (node (lf 1099005867796758692) (lf 738672808569372694) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 981897974504865820) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 828743703551475732) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 7969849206241004863510) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059277) (lf 7600896322462261133356) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386436) (lf 7969741114352389636108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194287) (lf 6936768495413189017636) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946361877) (lf 11678048302) (lf 1946361877) (lf 1946361877)) (node (lf 1080961229026328720) (lf 125356405981236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432081) (lf 7969714093854136991758) (lf 14027432081) (lf 14027432081)) (node (lf 138554908639412) (lf 7305766438277950718008) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1279055281669775372) (lf 16912449543) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 12416614568) (lf 117661435084876) (lf 12416614568) (lf 12416614568)) (node (lf 14832853197) (lf 792714904586289172) (lf 14832853197) (lf 14832853197)) (lf 3227913))) (node (node (node (lf 1351813) (lf 3342673) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 783713200205316126) (lf 7046766629) (lf 7046766629)) (node (lf 118211393167559) (lf 120958627897400) (lf 118211393167559) (lf 118211393167559)) (node (lf 1007727) (lf 7674584212968361459744) (lf 1007727) (lf 1007727))) (node (node (lf 81605370651179753903570950) (lf 3383707) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709976289488437388) (lf 8855419034664868462636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 7010609501709550452748) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194289) (lf 990888686185218086) (lf 16175194289) (lf 16175194289))) (node (node (lf 118208171548823) (lf 442375) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 15301640246) (lf 12550824083) (lf 12550824083)) (node (lf 5973368901) (lf 828740403070435342) (lf 5973368901) (lf 5973368901)) (node (lf 13872496543863466033208) (lf 7969849227131725791292) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819112095) (lf 119855693889626) (lf 12819112095) (lf 12819112095)) (node (lf 12550824107) (lf 131955757547606) (lf 12550824107) (lf 12550824107)) (node (lf 12913288357382577635358) (lf 7674701299961603538964) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3162391))) (node (node (node (lf 79791760605869320014184452) (lf 3391835) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 102265185058846) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 639588119208902668) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 7969822190140798730272) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 229383) (lf 2214731791) (lf 2214731791)) (node (lf 131404458762415) (lf 131953073193006) (lf 131404458762415) (lf 131404458762415)) (node (lf 100948774286038799349235726) (lf 990900779068473356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 974947) (lf 936839988267057190) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 12482723847) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447573) (lf 1135026961187029046) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 5903633724897170210836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065690684) (lf 1044956072580546622) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88521290481808) (lf 927837185984806940) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100905971885) (lf 16912449656) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280612) (lf 1044916484390502420) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326245))) (node (node (node (lf 1138699) (lf 3391851) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 9371873817837565493278) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 990874390789013516) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 855771896439357472) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 1134993976576671774) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688721) (lf 9298122879135705120814) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 6124994650483552600078) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8560136023695180660784) (lf 1728691) (lf 1728691))) (node (node (lf 14698143883) (lf 13825515598) (lf 14698143883) (lf 14698143883)) (node (lf 34638441930775) (lf 9298077849736501100602) (lf 34638441930775) (lf 34638441930775)) (node (lf 8120901719) (lf 7969714097152671875092) (lf 8120901719) (lf 8120901719)) (node (lf 115457101795695841518534718) (lf 120960775340120) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 1080966172666970140) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911243935) (lf 981897976518230094) (lf 105015911243935) (lf 105015911243935)) (node (lf 16577798343) (lf 7674593214670058078230) (lf 16577798343) (lf 16577798343)) (lf 3309873))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 90119) (lf 90119)) (node (lf 125905424130211) (lf 14630469660) (lf 125905424130211) (lf 125905424130211)) (node (lf 139650796044462) (lf 8855464093750886432854) (lf 139650796044462) (lf 139650796044462)) (node (lf 135255904026822) (lf 792716004097916950) (lf 135255904026822) (lf 135255904026822))) (node (node (lf 1155211) (lf 3375473) (lf 1155211) (lf 1155211)) (node (lf 33538393350157) (lf 1134993975838441502) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698520779) (lf 6936696424625011425292) (lf 14698520779) (lf 14698520779)) (node (lf 9298240007367613317292) (lf 882793494203629600) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1543675923) (lf 11543814188) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 1026916380605972526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434513) (lf 7305586271203111387150) (lf 62127843434513) (lf 62127843434513)) (node (lf 991349) (lf 990906279042613296) (lf 991349) (lf 991349))) (node (node (lf 119857371824266) (lf 14630469639) (lf 119857371824266) (lf 119857371824266)) (node (lf 93696104730989123407757334) (lf 927843785873408058) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384921) (lf 7674584206371291693076) (lf 14564384921) (lf 14564384921)) (lf 2089213))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 1135024762163740700) (lf 96218610196643) (lf 96218610196643)) (node (lf 125907840344261) (lf 972865487086747680) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241449) (lf 891795195900248086) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000834017453136398098436) (lf 3473785) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812916909) (lf 125355869110316) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082885) (lf 7674638245168773726220) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 7231952429390097743908) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 918833288956182580) (lf 83572884127876) (lf 83572884127876)) (node (lf 3959857203) (lf 7896134304032744914996) (lf 3959857203) (lf 3959857203)) (node (lf 712787) (lf 7305658328797149446158) (lf 712787) (lf 712787)) (node (lf 8523800663) (lf 8560145035292481929272) (lf 8523800663) (lf 8523800663))) (node (node (lf 52229017165847) (lf 17046757502) (lf 52229017165847) (lf 52229017165847)) (node (lf 1531963) (lf 138552156323916) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 7969822183543728963604) (lf 52232909938767) (lf 52232909938767)) (lf 3244301))) (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 9297942726354516951070) (lf 11879653543) (lf 11879653543)) (node (lf 14430036163) (lf 972891875365814352) (lf 14430036163) (lf 14430036163)) (node (lf 614443) (lf 990883188224344096) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770711055) (lf 963865983540707374) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 846753702068322316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177905) (lf 8560118003799113007142) (lf 16175177905) (lf 16175177905))) (node (node (lf 963857191877664902) (lf 117656670355510) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538930286629) (lf 927853678659469366) (lf 33538930286629) (lf 33538930286629)) (node (lf 1531287650886631492) (lf 846754801579950094) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1040507) (lf 936852082894962748) (lf 1040507) (lf 1040507))) (node (node (lf 12819095703) (lf 1144046255204073479) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860085) (lf 131956025983066) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832771233) (lf 7674728321559367811092) (lf 14832771233) (lf 14832771233)) (lf 3490077))) (node (node (node (lf 1187973) (lf 3277151) (lf 1187973) (lf 1187973)) (node (lf 3959775243) (lf 119857371365406) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 7010429357724455305228) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 7231970441589584003104) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 131948911755271) (lf 5435957261) (lf 5435957261)) (node (lf 105015105872015) (lf 7896125293534955274286) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 972854491634925580) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 7674674293757002055728) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 963872583764852794) (lf 14563877015) (lf 14563877015)) (node (lf 134702859460773) (lf 117660227125306) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 7969669061156398088212) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980484317) (lf 8560262135479863541828) (lf 16980484317) (lf 16980484317))) (node (node (lf 11208532131) (lf 112155286749212) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 8855365009061525962828) (lf 1564735) (lf 1564735)) (node (lf 134705812644037) (lf 7010483406417541988374) (lf 134705812644037) (lf 134705812644037)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3309881) (lf 548875) (lf 548875)) (node (lf 99517413531813) (lf 16912449564) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 1144034160576233562) (lf 13356277955) (lf 13356277955)) (node (lf 135255903748262) (lf 990893083158052886) (lf 135255903748262) (lf 135255903748262))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 90673421184014633310388236) (lf 7895990184446622285868) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893197963) (lf 990879888347234316) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 936836689732173856) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 1080958477495304236) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 981883680853508148) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716465226405969936) (lf 8559964868217642598414) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566517) (lf 1044956071641022512) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983952547978) (lf 16107044871) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 66524279136297) (lf 9298122885732774887482) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558312547588464722) (lf 7969741118750436147220) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 3162371))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 125352379449372) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 846773493613166640) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388457) (lf 972859989193064470) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739076749) (lf 139649520484396) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 6936804511016068513804) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 846766896207855652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 1026919680013271092) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 8855419039062914973748) (lf 3691405331) (lf 3691405331)) (node (lf 6107619411) (lf 990888684574605326) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 891813887597920312) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696838159) (lf 1080976068271767559) (lf 34636696838159) (lf 34636696838159)) (node (lf 11585104750433446281258) (lf 125358150811726) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 52232909873183) (lf 7231970434992514236436) (lf 52232909873183) (lf 52232909873183)) (lf 3244303))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 10603642910) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 5903597691702104670220) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 7305703374689027883040) (lf 1941675) (lf 1941675))) (node (node (lf 6420178585566483398790) (lf 139646903238663) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943849737030778894) (lf 7896044228741662457902) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 990896381021896716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 846767995719483430) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 131948911968263) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 1026933971449659446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1531287650886516756) (lf 882783598598979598) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2089211) (lf 1044956072446328892) (lf 2089211) (lf 2089211))) (node (node (lf 18144022470673) (lf 10603446300) (lf 18144022470673) (lf 18144022470673)) (node (lf 33538661785629) (lf 131956697071716) (lf 33538661785629) (lf 33538661785629)) (node (lf 1712289) (lf 891794096388620308) (lf 1712289) (lf 1712289)) (lf 3244321))) (node (node (node (lf 1253521) (lf 3375461) (lf 1253521) (lf 1253521)) (node (lf 12550774955) (lf 138549069316126) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 666609716973174796) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 846764697184600096) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 10604306462) (lf 9731956877) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 9371864819434403758126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 6789068429939049660430) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 7010609521500759752752) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1080966172666970119) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 12483231802) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 6051252713483388846100) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 990910678565584966) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013854883) (lf 8053506076) (lf 12013854883) (lf 12013854883)) (node (lf 34638576082975) (lf 8855464088253328293964) (lf 34638576082975) (lf 34638576082975)) (node (lf 1099008067021611204) (lf 990879889018322966) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 112158239719452) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 828739303894351884) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 990895282181341206) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 8043591158634331406380) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 6789149493632830849036) (lf 1679437) (lf 1679437)) (node (lf 1974511) (lf 1044956070567280672) (lf 1974511) (lf 1974511))) (node (node (lf 1466515) (lf 11677319173) (lf 1466515) (lf 1466515)) (node (lf 797232803100295312) (lf 113261777895476) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16174948559) (lf 7010483402019495477262) (lf 16174948559) (lf 16174948559)) (node (lf 16980549861) (lf 990895284463042616) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 983047) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511308765289750265880) (lf 9371927876426256826426) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853203) (lf 7674638249566820237332) (lf 14832853203) (lf 14832853203)) (lf 3383707))) (node (node (node (lf 565253) (lf 3244369) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 94568603549726) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 846777891659677752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 6789140497428692369440) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 8412679162496524402732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960662733) (lf 7969822179145682452492) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510795824) (lf 1044956070835716132) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517546404981246148614) (lf 102263507337270) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 13825065014) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 7305739393590442262542) (lf 14698569923) (lf 14698569923)) (node (lf 66527500640313) (lf 120958627856440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10551960982613777367054) (lf 1144027564110495822) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685107371) (lf 139651802185806) (lf 12685107371) (lf 12685107371)) (node (lf 69825364418591) (lf 846758100114833428) (lf 69825364418591) (lf 69825364418591)) (lf 3195157))) (node (node (node (lf 335897) (lf 3277145) (lf 335897) (lf 335897)) (node (lf 15637881001) (lf 86869472100382) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 7010402336126691033100) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 6936804522011184791584) (lf 2056363) (lf 2056363))) (node (node (lf 7600842271574514024582) (lf 102263507337244) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155303) (lf 117659421818926) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 990899679556829196) (lf 52232238784527) (lf 52232238784527)) (node (lf 958563) (lf 882796792738512934) (lf 958563) (lf 958563))) (node (node (lf 3825410069) (lf 139646903238710) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447603) (lf 117655797940278) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775720983) (lf 972855591146553358) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756268) (lf 990906279982137406) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1297054836503805968) (lf 918828887084204060) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 103916399665325) (lf 16107110512) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 972858889681436692) (lf 1876069) (lf 1876069)) (lf 3227941))) (node (node (node (lf 1646745) (lf 3506533) (lf 1646745) (lf 1646745)) (node (lf 11745452171) (lf 9298077834343338311710) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 6936651388628737638412) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 7674701306558673305632) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 86870479274014) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 9371873826633658515502) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656526) (lf 990873291411587086) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023603) (lf 7969840213335401267248) (lf 2023603) (lf 2023603))) (node (node (lf 12550660243) (lf 13691297868) (lf 12550660243) (lf 12550660243)) (node (lf 34638441930803) (lf 8043699252721969889338) (lf 34638441930803) (lf 34638441930803)) (node (lf 1108004270018969750) (lf 7010483405318030360596) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14093884496544902529086) (lf 972891875030270032) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29140078338083) (lf 918836583665713180) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216672815) (lf 963883578008715342) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099008066820014244) (lf 6789149499130388987926) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211569)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 113257751363612) (lf 1368103) (lf 1368103)) (node (lf 6778560579) (lf 846758100450377748) (lf 6778560579) (lf 6778560579)) (node (lf 13282196222757233557544) (lf 990896381692985366) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 112161729380396) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 990883186882166796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2089199) (lf 990888686051000356) (lf 2089199) (lf 2089199))) (node (node (lf 3557007381) (lf 927837185984806919) (lf 3557007381) (lf 3557007381)) (node (lf 1080961229026295952) (lf 131953475846196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16174948553) (lf 990879888481452046) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 7674701319752812838968) (lf 2023543) (lf 2023543))) (node (node (lf 1279055281468375052) (lf 16912539772) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12416614552) (lf 119860458373196) (lf 12416614552) (lf 12416614552)) (node (lf 16980353243) (lf 6936804515414115024916) (lf 16980353243) (lf 16980353243)) (lf 3260681))) (node (node (node (lf 1613957) (lf 3375445) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 95668115193886) (lf 3825606697) (lf 3825606697)) (node (lf 13893181639) (lf 120958628094008) (lf 13893181639) (lf 13893181639)) (node (lf 909387) (lf 738678306127511584) (lf 909387) (lf 909387))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1433647) (lf 8855464070661142249516) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 7231970430594467725324) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177961) (lf 8560081975002093977638) (lf 16175177961) (lf 16175177961))) (node (node (lf 118208171532435) (lf 112159112134710) (lf 118208171532435) (lf 118208171532435)) (node (lf 837768498751226002) (lf 16107044918) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973368853) (lf 7010609502809062080526) (lf 5973368853) (lf 5973368853)) (node (lf 113643491687329514818043960) (lf 855787289602146364) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521357582479) (lf 1080989262411497479) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029098) (lf 14362280022) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832836817) (lf 7969849205141493235732) (lf 14832836817) (lf 14832836817)) (lf 3227927))) (node (node (node (lf 1187975) (lf 3440987) (lf 1187975) (lf 1187975)) (node (lf 3154468899) (lf 7600896314765679738910) (lf 3154468899) (lf 3154468899)) (node (lf 7047094345) (lf 5903624713299868942348) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 990893083829141536) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 1105948) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 11677925422) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364581849158054887438) (lf 891789698342109196) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974931) (lf 120957419896870) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 918836587491065914) (lf 5973155865) (lf 5973155865)) (node (lf 134702859493557) (lf 1144034160575987766) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151126) (lf 6789077440436839301140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 7969930296323065118788) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 963865983540641820) (lf 1335331) (lf 1335331)) (node (lf 103916332548268) (lf 17046683768) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076771388835266596) (lf 6125039690877872898070) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162407))) (node (node (node (lf 1006739467) (lf 3457387) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 963857189729648670) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996939) (lf 675616916227932172) (lf 5167996939) (lf 5167996939)) (node (lf 15906676909) (lf 8560145022098342395936) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 1144001175697211422) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 9371909855430677545006) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523156041) (lf 6493929531958414721038) (lf 44535523156041) (lf 44535523156041)) (node (lf 1126035163149123762) (lf 990896383437815856) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 14698373279) (lf 13825531982) (lf 14698373279) (lf 14698373279)) (node (lf 31339772698647) (lf 7896134307331279798330) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901705) (lf 990879888884105236) (lf 8120901705) (lf 8120901705)) (node (lf 17114783935) (lf 127558113624158) (lf 17114783935) (lf 17114783935))) (node (node (lf 88253503491431971867082756) (lf 1135009369000722460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 9298140911126400680014) (lf 140200551866543) (lf 140200551866543)) (node (lf 16577798311) (lf 990883187553255446) (lf 16577798311) (lf 16577798311)) (lf 3375413))))) (node (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 15301640220) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044446) (lf 1144031961552978006) (lf 139650796044446) (lf 139650796044446)) (node (lf 135255904026790) (lf 6936804516513626652694) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 1144001175227400222) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 7010483400919983849484) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 7674737335355692335136) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 918828887084204039) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 9371972905825460846638) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396576851988690042896) (lf 7969669057857863204878) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121131061) (lf 936845485825196080) (lf 8121131061) (lf 8121131061))) (node (node (lf 119859250970770) (lf 15301910628) (lf 119859250970770) (lf 119859250970770)) (node (lf 93696104730988573316399126) (lf 9298086856935755857978) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311374549144) (lf 6494001592850987663380) (lf 119311374549144) (lf 119311374549144)) (lf 2089201))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 1144031961552699420) (lf 11745435815) (lf 11745435815)) (node (lf 918844288368394372) (lf 120957017284640) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175145161) (lf 990906277297782806) (lf 16175145161) (lf 16175145161))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 131952938975276) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 7969786150348663422988) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 990893084097576996) (lf 16040714415) (lf 16040714415))) (node (node (lf 810731505810817156) (lf 927840488210939956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187619) (lf 8855364995867386429492) (lf 3557187619) (lf 3557187619)) (node (lf 745555) (lf 990883187016384526) (lf 745555) (lf 745555)) (node (lf 8523800631) (lf 990899682509619256) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636831121423) (lf 1026932874152804428) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665770) (lf 139651667968076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451415) (lf 990893083023835156) (lf 69825364451415) (lf 69825364451415)) (lf 3260685))) (node (node (node (lf 581639) (lf 3359063) (lf 581639) (lf 581639)) (node (lf 12416524455) (lf 810734797969588254) (lf 12416524455) (lf 12416524455)) (node (lf 14430101703) (lf 120960238510160) (lf 14430101703) (lf 14430101703)) (node (lf 109412288176133264657432618) (lf 6789194540624220913696) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113810124955787) (lf 8925921287) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169894) (lf 981880382318624814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 8560136003903971360780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 7010609516003201613862) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963857191810515078) (lf 119855693643830) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538930286613) (lf 1135019264605519926) (lf 33538930286613) (lf 33538930286613)) (node (lf 1531287650886631444) (lf 990896381156114446) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 1007707) (lf 990910677894496316) (lf 1007707) (lf 1007707))) (node (node (lf 12819095695) (lf 138547391594616) (lf 12819095695) (lf 12819095695)) (node (lf 33539064438813) (lf 14630715482) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810593) (lf 7969876226739257507860) (lf 1810593) (lf 1810593)) (lf 3522845))) (node (node (node (lf 1253509) (lf 3318163) (lf 1253509) (lf 1253509)) (node (lf 90067113590792198824411146) (lf 125354929586206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012103) (lf 7231790286609372577804) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 7674692299359418548256) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 138547391594524) (lf 3288604689) (lf 3288604689)) (node (lf 131403384938639) (lf 8043699246124900122670) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 120955675066380) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395718072385586) (lf 990893084902883376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 981886982274367546) (lf 10805780629) (lf 10805780629)) (node (lf 134702322458773) (lf 119859250413626) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 990874391325884436) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980484285) (lf 120959433162820) (lf 16980484285) (lf 16980484285))) (node (node (lf 11476967587) (lf 113254932594716) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 927853681478058060) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644005) (lf 7305631311597431685142) (lf 134705812644005) (lf 134705812644005)) (lf 3244331)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 17046683676) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713411) (lf 9372081016405773746266) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 828744801116946454) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3359091) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 9371729710346070769708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 720652912501719052) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 8560226086891635212320) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237139) (lf 1080958476085460999) (lf 1237139) (lf 1237139)) (node (lf 132503030849681) (lf 102266661453876) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027448525) (lf 6493974567954688507918) (lf 14027448525) (lf 14027448525)) (node (lf 958565) (lf 7010609525898806263864) (lf 958565) (lf 958565))) (node (node (lf 18143888187405) (lf 16107233392) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279136281) (lf 9371909862027747311674) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558312547588464714) (lf 990883187419037716) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3416479))) (node (node (node (lf 106501) (lf 3408207) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 1144046255204073500) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 846773495223779376) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992018976014504) (lf 120956346155030) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 8412634126500250615852) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 7010591487311040937996) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 990896382632509476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447049751) (lf 1080962875541815348) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 981883682867068980) (lf 3959840803) (lf 3959840803)) (node (lf 14698602707) (lf 792711606051405838) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 990906279579484216) (lf 2023639) (lf 2023639))) (node (node (lf 52228882882575) (lf 112159112495180) (lf 52228882882575) (lf 52228882882575)) (node (lf 11585104751532957909034) (lf 131955220676686) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451359) (lf 7674692292762348781588) (lf 69825364451359) (lf 69825364451359)) (lf 3260687))) (node (node (node (lf 1630343) (lf 3178841) (lf 1630343) (lf 1630343)) (node (lf 15637749925) (lf 918821190502891550) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 6124958620587021942796) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 7674638256163890004000) (lf 1958091) (lf 1958091))) (node (node (lf 7600770206283894702214) (lf 98964972404764) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524510375) (lf 9297996778346138517550) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 855760901323079692) (lf 1695823) (lf 1695823)) (node (lf 16174948529) (lf 8560136018197622521894) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825410071) (lf 8926462006) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 1080977167783411766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 990900779202691086) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 1044938474623057980) (lf 2056411) (lf 2056411))) (node (node (lf 10625473221738958618640) (lf 1134993975837704220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570810925) (lf 15301804132) (lf 68723570810925) (lf 68723570810925)) (node (lf 120960776274080) (lf 990906277163565076) (lf 120960776274080) (lf 120960776274080)) (lf 3277089))) (node (node (node (lf 1384593) (lf 3391845) (lf 1384593) (lf 1384593)) (node (lf 11611234443) (lf 139648580960286) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 8559955859918876213260) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 8560136014899087638560) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 927828393717252126) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 7896134300734210031662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416656582) (lf 6936642382528994508814) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007219) (lf 7231970450385677025328) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 102263507845178) (lf 14563942553) (lf 14563942553)) (node (lf 9002839869819446395028) (lf 138550948364346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 6493974571253223391252) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2089087) (lf 972886377472131142) (lf 2089087) (lf 2089087))) (node (node (lf 12013887651) (lf 138546787041308) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705583) (lf 1144026463994839116) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099008067021611172) (lf 720658410059857942) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1144026463994478620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 138003474382860) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 846759199626461206) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143932939) (lf 3506547) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460059301) (lf 11543167020) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 6936723446222775697420) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114734831) (lf 1044923081460269088) (lf 17114734831) (lf 17114734831))) (node (node (lf 1728659) (lf 11678031918) (lf 1728659) (lf 1728659)) (node (lf 1080961229026328744) (lf 117659824472116) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027448465) (lf 7305631307199385174030) (lf 14027448465) (lf 14027448465)) (node (lf 16980549813) (lf 846777891324133432) (lf 16980549813) (lf 16980549813))) (node (node (lf 1279039888305586188) (lf 16912449541) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11511308765289616048152) (lf 1144016568390189114) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832853195) (lf 7969786154746709934100) (lf 14832853195) (lf 14832853195)) (lf 3178761))) (node (node (node (lf 1155205) (lf 3260753) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 9297933719155262193694) (lf 3288670245) (lf 3288670245)) (node (lf 12027664485213765386246) (lf 882806688678707256) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 892971) (lf 6936714450018637217824) (lf 892971) (lf 892971))) (node (node (lf 43433863667727) (lf 3539325) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488486540) (lf 9298122878036193493036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 990893082486964236) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194345) (lf 6789194543922755797030) (lf 16175194345) (lf 16175194345))) (node (node (lf 84023517546408279848181766) (lf 442373) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 14362001462) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 7674674275065304383502) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543863466164312) (lf 1044956072177893432) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829783) (lf 981902375571374166) (lf 10805829783) (lf 10805829783)) (node (lf 12819325107) (lf 119861129461846) (lf 12819325107) (lf 12819325107)) (node (lf 69825364353055) (lf 8560136008302017871892) (lf 69825364353055) (lf 69825364353055)) (lf 3277077))) (node (node (node (lf 598041) (lf 3342681) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 1134993975837900830) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 7674485122781442850828) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 7010591498306157215776) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 229381) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 119858445107246) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 882782499087351820) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 891803991993270310) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 12482723845) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740197) (lf 1135024762163740726) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 120955809284110) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 990910678028714046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805829785) (lf 927836086473162780) (lf 10805829785) (lf 10805829785)) (node (lf 139100906021045) (lf 138554572243056) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 120956211937300) (lf 57731139018789) (lf 57731139018789)) (lf 3260709))) (node (node (node (lf 1646761) (lf 3309929) (lf 1646761) (lf 1646761)) (node (lf 12550758563) (lf 927828392710619166) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 7674521151578461880332) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 7969849211738563002400) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 1134993975837704197) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688749) (lf 8043744282121173909550) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071971074416623758) (lf 666610816484802574) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056403) (lf 990895283926171696) (lf 2056403) (lf 2056403))) (node (node (lf 14698143891) (lf 13690830855) (lf 14698143891) (lf 14698143891)) (node (lf 31339772796967) (lf 8412634134196832010298) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 7231844334202947633172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902398014) (lf 8560262142076933308496) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 55528894275619) (lf 927843783054671900) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216672799) (lf 9298122896727891165262) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040927431) (lf 6936723451720333836310) (lf 16040927431) (lf 16040927431)) (lf 3244337)))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1144027563506122780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6778593349) (lf 138003474448404) (lf 6778593349) (lf 6778593349)) (node (lf 13282196226605859799080) (lf 855766398881218582) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 113261241024556) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 6789194529629104635916) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958095) (lf 792723700679311396) (lf 1958095) (lf 1958095))) (node (node (lf 83417800140907063963435012) (lf 963865983540641799) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961228892078224) (lf 12080578612) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16174948497) (lf 720654012013346830) (lf 16174948497) (lf 16174948497)) (node (lf 8523817079) (lf 7969849224932702535736) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (node (lf 101716906541208) (lf 125358016593996) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053766861) (lf 7010591491709087449108) (lf 139103053766861) (lf 139103053766861)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 7046832169) (lf 7527055295275178770462) (lf 7046832169) (lf 7046832169)) (node (lf 14430052551) (lf 101161714303032) (lf 14430052551) (lf 14430052551)) (node (lf 909355) (lf 6789149504627947126816) (lf 909355) (lf 909355))) (node (node (lf 81605370723245044590043142) (lf 3441023) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994343) (lf 98967723868206) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 7674692288364302270476) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856721) (lf 6936804525309719674918) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 711652314142883974) (lf 113258623778870) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1482805) (lf 983094) (lf 1482805) (lf 1482805)) (node (lf 5570600981) (lf 7674692289463813898254) (lf 5570600981) (lf 5570600981)) (node (lf 13872496543862660726840) (lf 990899682778054716) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014166282391) (lf 125353252028516) (lf 105014166282391) (lf 105014166282391)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (node (lf 1810649) (lf 990896381558767636) (lf 1810649) (lf 1810649)) (lf 3277079))) (node (node (node (lf 1253511) (lf 3473755) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 112160789856286) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 6493920523659648335884) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 828750298675085344) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 112159112134684) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904807) (lf 138550143057966) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465358) (lf 990906276626694156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974899) (lf 6936804530807277813808) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 927843786745823290) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 1144039658134208566) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 6936651393026784149524) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436585663037500) (lf 936856480941473860) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2617548835) (lf 1026916379263352860) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198964) (lf 139654889193596) (lf 138551150198964) (lf 138551150198964)) (node (lf 134706081112293) (lf 6493974572352735019030) (lf 134706081112293) (lf 134706081112293)) (lf 3211559))) (node (node (node (lf 2885787659) (lf 3506539) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 9298122870339612098590) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107553867) (lf 8559964867118130970636) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 7305793446681575456800) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027202705) (lf 1144001175831429150) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 8412697177994545545262) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434573) (lf 6789077437138304417806) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 7674728336952530599984) (lf 2007157) (lf 2007157))) (node (node (lf 14698373267) (lf 14362402902) (lf 14698373267) (lf 14698373267)) (node (lf 34638307581975) (lf 8043708259921224646714) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901657) (lf 720657310548230164) (lf 8120901657) (lf 8120901657)) (lf 17114718399)) (node (node (lf 88255274378863047984037892) (lf 13690830876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866527) (lf 1144027563506466894) (lf 140200551866527) (lf 140200551866527)) (node (lf 15637995687) (lf 747680007824130070) (lf 15637995687) (lf 15637995687)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p32917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22344184db98b4e1dca664c039006e00f46dc8e71031e3322407cfc5101d42d62b086fca1671d2412f83e7074d21ce1a6880390e6223440150b1806e00ec18582690569224e451852311253ed67da86e68fdf22ec3f7509980b6426405248e7823a239a857c6950c0d42b64468872a157296c854c3f71661429e28590a583a620dc44187ce8f37226c3cd805aa147142c4e1c9c300b5421602d908503f9428638486650ba20dbc1b681f3077e176c3ab909f90e2228c458509d8ace0722429c1d310a6160284dc84f0f77229c3dd4891915e22443734bfd97fa2a641e28a9097fb0f241e78b0e9153016c3cd889b0fee0c0a0e8c1d117fa1ef23dac8a90f6942663d18798a12f1f340ea47b18ff6219c3d85095820a04ca849c165027d424628f80789013228c404508f8e224236451889391261b9a3ffc8af0ffd1eae45387aa90a7214c5fec89b0f992fde5fe8bf718052ff62d385b117f9422e8458b6e8f4722a43d1439586fa0e52845c3eb1681422607e8078a10f20f42a350858fa61e624e1c79b113620d24e0c7ad0fab226c3ea48619382270c03c41898e4a169c296858d10c221ac40b88c3075618fc3bd41878312007c0c34bf78b562fda841c25b07920eaa840c30b20ff1a6c1774593875620642c944158a5e1054224507d8e9e1a8c24587810de6166240cc819103a218a83dc74907d64142836c72920d9212e451884a9f7f1d247df5079903a2062800c74907d6400283bc74906520fa41d35075888e181245cc8b9101e1dd63a287750dbe0e9a839cfa9115541c603b831ea0df03c4067506d825e0e1a2c7d04f0b1d41ae12883a2a0d3027421084a089e7144427950678902130a832c46d00f1418e3e7879d8f3a016a406c86710194186296855c8f2b1e543b9505f8d121dca43ec87d0c8d22b629a802a8f1f1e3c4564fc189fe1ad23cac747117222f43ca878f1156216c7e0505d8cee1464264505b84e6196282cc0cb09e9411e823884aa04f1d4413983fd0d4a0ef437a878090b322ec42c458f8e8e163c2c6863d204d1de63a28778a0af1a3c3bc50558d323f92829c12f1c3d41463938776a09f1d0c45c88bd0f2a1e3c455885b0daf163c2c686350dae1d52826c0b71aad412e08781468aeb1d441ff87808637030c18a4317863601bc18b4225844a0bca2b8c5750de615c2824c6910e8a1c9c1fa8774a08f228c45f5045891a122401550438d3e111c397860ca083120480b503f8cd61d7e385875e90f31e5443c86468ebb1d7432388ab117621e23c9c79310c140f6335903b8b561d1481c875511561e5442c88b91f3540e62d5847f0d1e1d1436986d70ee63e942c55037915e216a81ac09302fe123c0155033890e120c01550318ee63e967d2885aa05f009c0c2502d8dfa105e0498417022e00aa815c3d90d020aca814c2d50639409e36e8772a04b1c942d88772a04722cc415c88d1055408633184ff08ee027424f501f8d66407645688af110d406e7c08884a033198c80386b30fde22ec44250178d063f9280ac68920271d143ba50118e2a19e42f7500f819609cc1fd82eea01b09cc177500b8cfa3f92804cffd1171401e12c82f7058d401607b831ca007191c42f888d10f9400619483a68ee71d143b948278b16127c42c88bb104d3ffe42c8ffd917622aa3f8c88d0fe13fee02686a104550e561ca805b10161e76441879c86e700ec12181e5042d0da61b486ef06e53fe607081ce8217043408586fc9fef0ccc1de4ff588c6139c2904ff38dea1bec2b74ff18c0219627f7c1e504293fb60278413090211227f5ce7308a639f27f4cfe50cb21d3c0c64e7f9cfe113c2268e809cff3a1c22a8e7e9fcf118423184c29fcb1d4413686589fc71a7c7f0c4810cb13f7e026824700f13f7620186a5080d3f6e11e8392824704240b481229fb31d3c05580ad1faf09a43418fd5890a19627e3cfc705fd3f4e0b681da9fa3013c23380789f9f1d3439586fc9f9b04241af81229f9702ac0568fc98d060aca055c03701553f1e3fa87d391521f4a40fc8a7103d3f163ca88ab0eb93f0e3a1880f102e1e543c988ab10c23f062c6858f0dae18d43ae4fbf875a1b942c84fbd84da0ae4159808501ee02b27ddc1fb079a1e427dcc7450e4e0fdc3bd4fb79f6e1d744558795101e223c1d386430dcd3ede31986370dce0e9c7dac8931146204a7d9c10702513e463a78f909f631d141f88f991f2a1dea3c8c4210e1e02742e885dd10e21e443f588291f5f3e3c32284a090ff20b4323879310fd3eb635384f89f5705dc0bd802a9f5322ec4074fa78e8a0ca439383af1f2a1dd27d2c78f11793e3e3378f8e9f471d141f7869104be1de47ca83aa9f430ccc1b84f9f8f7a226c3d64f9d83e60bd41454f9b8e8a1a3c23f87730dba162a7ccc74507e20f1c12d83aa8eb71d6c31b83a69f2f1d3c2978f91891616627c5c70d0cda0f3c3ab48118e8a3e443ca88ab1f1620443c788bd0eee1de436986310ead3e2e1d486d91f153e5645e8f93915e20427c8c745101e22e41d486df0eed3e3e04e82909f1b0c941d34f8b875618dc3ab4f898e8a216442d87950f1e22ac45e87550c621dca7c3c60f0e7121ee3d588a710650e763a2869104b21dd432388bd115e21ea1cdc39d00e60e6a7c2c7010cd61d5a7c1c7470a4e162a7c0c8bb11713dfe0368073063d) (ReplayFast.packedGroup 6 0xdb28bec72d0f0145ee71681a11aa90aae1558658a2f3058409f51258a4a44928bbc21122eb19f42fa51738cf610aa8b8c6350ea945be1eb876ca2db0c941d6516b84b60eaa8b4c6a70cb1459e2928544a2cb0ec4203516384da0ef24e1c3330df9142622e8241138614228b0c79311861dda8afc71f0e0245028aec8bd22b71e3c3aa51598cca1c243aa40d5811a03528abc26d1fed455604380aaa2a7081c15951518a4e4522850c4852141453e22384eea29b1044213514b8e2642328a4c70b22831b5c7c4858b117a45028a3d0470ab9207640e8834a28b1d543188772a2873e042c591418c7a1dca89fc60f0862181289ec60f0af21cda89dd0090ead44e63508604a26f04741e8854b0eae44d642288b4a267103422451238eae41cc1d448439056210a888c7010e4244442bd8f83086221748918604a2631c0c296857b223544be34e872b08ca11c4302512d8cca40ea895c249045544a603a843b0b0641442b8512787a21d5a892c57b0ab5448e438860f0e6d448644888bca23f09cc179511d87120daa87dc67921f5446e2109094a233022c06651178f1e227a3aec4770eb94456087911382c604fa888c52d0af63e0c2ad910f90962172886c7fb0f3d442e13983bca213022c06a4ffd8cce3ff284ad0951f4d441e108836aa20b22f481b8fa6a2073ffc3ab51018cda1d5a36bd0370f1e1b5a87fc6790bd943f63dd8796a1f71c542f650f98116033a87bc50f090213ba87ac5d921e715144228874a1e319ac3aa50eb84be43aa873c66b21ce43be7ff8754a1db122c2ce8598a1d70f2c3ab90e9a0e60eaa873c52d21c311ec2c550a18b3616623aec74304be0f2c3ae509988fe162a84ac5452107210442e5051821e04fa80cc79f0ff60c12803c52f0b313ff621085d89fb3097c1d74fcd81e2034a7e5c25910f913c632784f09f7f00443cb4fb78af61cda7d3c47b1f053e6e01790989f1b1d0c85045938e92164a413c747104d22ee3a18fb68eb71d0c3ad48af80924382453c47b1f7d06263a481888daf1d0c36b48a385ee4062450c0371fb1226e01b8fca8f2319bc3c848998b563e6a44bc3eb1f4d22563a48f8c911f010c84a488d8e8a3ff2445c7492105220e3469006844b09c4112486f8e8a4142435c1691f990eae3a483aa8bb317442ec411f8062047a0ffc03303fd0806019820083fb00cc0fe40a3805e028a04fc02f013d028601780a0814b00bc0524135808604d2099c043026504de02181368263010c09840b9808202e205ec041017902ee02080ba817f010405f4221808a0882111c0450445087e022821e886f011c21b4435808e10d221cc04708711dde3a28776907f22bc41f4847915e21ba3d0c8bb0f4120de45d8846900f22ec40347e391061f8a3ebc8830fad1e9e44187a68ff3220c3fc47af91061eba411c883106d208644188228fc3226c3f047bd91361ef240ec89b10411f2640e87c88f8f20743e3484d90d62132422c86b108920b6435882c8f8b21ac3e2487d911a21f243bc88d111521c645188a09003228c400484191462102434c8a310e1206e40d886890af206c42b483b903620ea412c81b1049219e43388768ff7219c3fd47e590ce1f923ecc8670fb1004645380108fbb229c3ee46e791321b9a440c8970dcd1f9e44a86e68f43223c37346479102191a133c7e704cd016e3d0805a8f3f1e7c02d47998f32016a3cbc79700b5439621086670e1e128404a82b903e61772871c5af07e20ea437287450756191436f863f0ef6216e45e88af10b6162a82bc74520ad0e9e3a483a6875f1d241d743a98e920ea21d6c74907591d563a187549f0b1d0c7c2477b8e8a1dea2c5c7470b1516363a3858c8b231d1c2c845db8ba2176a2eec5d10bb93eee3378fbaa1ab012486a50938096424a837c04920dd433628890cca17f19d485f4415809e1052840c269210142c61218ffaa05709b4815500f8d4e403a825c04b2095409634790249fef1d447fb4fef84863fba091c039024508ae026822a8893013c22447818e9a1e0210ac03b042916663a78598816300dc05840ad806e02b2094c0390251049601c812481a3012406840d5809203527d9c0391f65050602581408287012c0a141478096051a0a2c04b0289034e02480d2819b012406640cf8092033a057c037015d02ce01b80b2824f00e4093413f809604fa095c0390255084e01d8212843700ec10d42178076085a10cc03b043110a601e8428884f00f4213442d807a10b2215c03d085510be01e842e877b1d441de4f8b8e863e2a3b6c74b0ed9139602484e497271d0c5c9478d8cee42c2008c78d002128ee1608a3aa1c3033404690df811e19623dac05b023e1ed43cc50dd97ae2b7c17b8aaa84f309e413b86fd21b714c4299802aa1b33ae476f837d1c01435e013801f0925139607984e521ab023c0674b938e8e1d245c950d38cd207ec14550d1809e15c2759cf7d1d66175c7b350cf999a36fc0c78e78a19b1a64865c48109e943266eb818f19cd37366e88cf709a63732863c01900360612407c743101d43167c0886c9f8b1d0c7e250c38e1219943abc7430ead430613682b48fdb22343f650bf806e00f428c84cca17b11fc7c150bb87120da285cc6990a2a13da3acc7430eb13e3612f8f8ca16f0a4c32c4ffd8a5a169c2c64fc58eae22e67fe88b89063)) (q (ReplayFast.packedGroup 6 0x39f47f5845d08b239d4738840d0a36109a03dc07b184739c451dc455014b1f7c73a407b850649540298059089628ec03d8009001601f468a80f31cea113c739840d0856109c2ea849503fe1f443ea87bb0f4a0294611926182120492611c44b081a492c6ba8e79032a398c2b0c44b081a109c1118e7724aa015c61185870a9e159c2b085650b36379437e8133076604540cf818c947728ec225842b085e103492dce73089e146c73a4a3b8506014c02c85d51476125405187a50faa07fc0ef8e430a3639d422792598bfe39ca51dc44b084e10347398a3b089e34540798e74a4af027c0ff87d90f5128ee17a8095016a04043efc2231cee16f473c422380ae014c02c844b08be116c22884571cfa39d47398e71081a49846f2822301e603e407f8d15190e392c03e92590852495c2ea85e9099e38e473d82830aaa06bc05d87ad0f7a1f54099800f03fd139e2f4842a844749846f284571ce21144739840d009e116c73a845f1cfa495402b80590896308c8328249049e09541298e431c72395c72581df06fa139c24a84b3094a12c464382830fbe345427484490a9e17dc11186590fca02343e080cf033e04da3efc05300b20b0403e87df043d139e1248e431bca095472b837d04a6392c206842924b613a42738e7b1a2a072417881af1475495e22f8e7d08ae39c42288e73081a112c21485e91c72175422d8e7500b2496c2ff80f901fe390c6438e4b03be0b0492b52659cea498e2578426a4c3112c22d8e7508a239cc22b8e71081a013c22f8e7d24aa01642fb85ff1c861b2493092630a3603cc07c80ff085234546438e4b0baa17a41608e3903be495e141822124ae07fa931c44b08a239cc22b8e71081a112401e804f08b639d422f8e7d24aa308c8328521049e094c24a84b3094a12c471c8e4b190e19640ef828324c6345404680d1019e09c409e802aa4c7014c02c82c100fa08843efc0a30f461f7a930c50f0a2e10a43129064a4bf0214056525d8e5e15ca92dc6210a41495692a8e7708ae39c42288e73081a112c21392551cee496622b8e7108b639d42578e78a4ab0164225816502e205ac6f28e571aea49542e48e75089e115422e8e731ce239f422185ff1c860df421585d50bd238e41a481df0402088c92bc7dd0fa149562c2925124a7172473a52518896113c22a8e73226639c2927c40d084d493619b802a88831104213524980fa02f227ec07d00ae014c2a785671bca06bc05d87ad0f7a04cc4478103024a35d2093c44b099e308c22784fd08b611747398e771cfa013c20684490bf6153c2b085671bca39ec26a8d1524961bf4924803d00ae014c884808b022a067c068802b00da03c4076833503d2392c6438e390506028c3d287bd111e049c6ba52499846113c739845b1cee112c20684490ac2117473e85fb24961bf42b38de50a9e17dc2ff804f007a015c02c82bd0116045401581dd04e2492417587e501e241bc12987c1033e01e4447816b1ae9492e2f2842aa493113c22e8e731cfa17fc1108e42a48f020c07680ce8eeb3e047d48774a48b1d24921887d102a23043ba52438db61b8c920d013247f3e541d3523d810e03e4056501fa03e1d5291dd045240548e61268214a46f077c1115065807a419291ac45b01d2428a919c5e9085d48c65908aab07822dba917c52f0ae520fe2a2883f113d48b64388738a457169c8af52298c62404a913c7a11139489619488baa447427c2ec522181ba036c727521f81d2037c6874d83806200d40198d82a43b1a6427a483990ce20e290dc16906e1486603a80770741484e03792129037206c3e15217a1b615ca89bc70d226d485637a86fb0ae5484e03683a0a423097c164520f84d61962906c871117d482e1e389e0a41348241e083c313a5482654c83cd13e52ad6332866d1569481e1e889d2864f05ac09541f5864e07d41a9520581de034a901c69f0cb148060428184a3ff022c0c251fd81da02ca8fdc11d069d47e63808758a3ef0f4c88051a38a4a468a880c70b220147d633391c0a3e701b418e51f188f612828f7c71f0eed14e608b8539004606127e5c5d11f9547b613c83bc8597087416551eb8c7a162a8f4c3230705463e12c918ea3cf1c7c8da51d990c61e4c83c88c323b147960f985daa0eb1a7c3979074a3c711c431751e183f61c442ed51df87ee21ba8eec3232119476e1fc8776a3b30fc43bc87770c7e1b7c1d751d387f2474a8ebc5d1211947561e28894a3a71a443bc51d18e161d628e7c6370ead473613482b6a39709a417751c984d219628e3c41b098d2af6332866d15794716293858ca3871a941fe8780a38310842ee51bf84220dc28dec33304f23fda8ddc47f0d2613828dcc3b30df946de8228658a20f1c6488351b58eaa40243bb51b38e5e1bf28d8c50f235f12048a7c69f229d46b620d867b23571c642f651a98c82162a8d3c66d0ea9449e386912698231c9c3918c10a34b1a3c7dc51a3825e15762bd855ca34315ec2a2519f8e1a3e242c7519d82be04fa8cdc2110bdd46663978606a32f413c3bb4fcb8d263f2a8cac60f0c0d464e1e8870d0eb14646438873aa31f02dc34982c8a0c71e8445541cfa0c6073a8c6c12f20c1462e32b82b6a3130ca41d44fc39f860ea28c3c1650289461630785eea3070ee432c502d8efe1df48168fe4a30305b41d0517f8666) (ReplayFast.packedGroup 6 0x11c2295325802a006c03c41e983d20cf2009c013003201e21b0c10b02490d5e1b083570df94c8e25e8426a643069496a435b8d3e181a091c35b0245021e04380890cb14c7e26a81a90175139e23684e6a573090c95c531d838e446298dc0ed01554c6601b80f500f14c5e3518780a62b100411544b987b612e2275c41108590b7627584ed0cb10b4e16982dd0cb1015e2368056a6271e7c4068392a62308e41bd8392a61f05ac092530d845e077c100530b81ce4af2984c08d05a60342983c2b3057203dc05650aba1562dc45a183e914dd42ae85583eb260b0fc4526530382960414098530181da020c06652ff807600dc15c52fd803e04921cbc79d0e6a202c1cb52fb824a0db297cc46b08554bde0af810702494bd62008780a5e71cd45ea52f1896e02b2977c2c113b1486e1cd921b07414bb60b49260a5d7006402e80aca5d309441d052e781060342972c7bf02654b8e037806d07454b8603a80770745407e32e901e837f05840df81daa5bf059c095481d8aa6207296ec10902514b6e3d580b8a5b30e2c4f152d79f521ff296ac14d02654b4e3228590a1eb093c15a48d18cce108487a48cf919e234403c52d1917a3e4c1d452bd8f364af2967d10d05fd4b3612a8398a5970f943c052c98e2a1db2963c6890e3e404a865c7192195207622d84d1086a207428352c58f3e20347ed52c38c92193417741ed83da0cf2933c16524cd4b062328586a57f1034215456d891613d22b5c56b0ada1bf295ec7cd03a54aee083815f02854ae60f28212a56f03dc05552b5842e0dcc1278606a5670ce413b83bca56318348958604a55f17d412785eca55b1a0c15c52538e06494a955ccc51d5a0a0c77c52a99a3e37bc0d68e7aa54f03bc88c52a5825e38ba43ac42110e9452629385ab22914a8e3939012a29f1204288914ea0cb1cbc83252a1913a1cea94fc7931186409294ed13b0ee54a6e7ff8590a5331d547ff9098a52f1a8c2ba52958eaa4a4e88b8736a523111c83a92890aee18348498249004a08aa947c06d027d4a36297856ea517081c92b5289888e1cbc2b74db98e4a36e284bc79b212d4a1e33e82b6a50b184439b528388361762926c8bf10e21cda137c26b04de4932940d079118a404a93fc48b09dd1fd61258314813f038c17f809f0f461fd293ed2510e6d1ffe3ff889ea4f7404c31f83a6a4f32004438908d069e14f439d52778e7221c444452758e5e1812939c7350a891fa643c87e88fcf21f43f35271a41a404a937d14d084e10342b7526da15a217a416c82d094121d62ec849b105b20b443a526b86461e82934c60f05ea1aca932c2550741407e344871f0c22407c80950678a1e419a88ec8c1117e42b443885db0e7207cc88e525b8cbe3faa92cc6f506d548ce91988c0a4af0ccc7d0836b02d2049292ac2110cfa0aca423c847110d48b691688bea4a718442ec5251908e227a8f2d0ad23c9493e7c09012a46721dc35951f3879627628dec70d078a1d5a8cdd01b0ee5432e33e919aa0cb1d448de501fa0361ac27f5c70b0ea904e6012801f0272485a71cc10b1c71044e2248fed2405044608981110df93f8604180ed015602b492380cd0f53120435387a89cfb09c473cc2291cef1a841754e73804a06f48bc4e7181de06e40ed44cd899a192c26244c1898212b432c4e3982ce0492664c42b084e19ec7f04c23805e03943cb4a418c9a195c26444f78e3217d2278c4f109ed28ee02380431c491fee34e878086031e7c3fd8300938301cc8f9400f8262003c10f47df8d46432a3ecc6490c9e13223d4c683239117a608790928acf197c80f445388a61e6a2b0c077063913f63258657056512e634084a78e2e1db2111c4a709721962093c157020a155c09a401d88960074725856101fe39d422784551ce639c42068427003a392c2b080ff1cea115473880f7190e03c468a807d024e113c73982231cee495473d856709fa49422b3c01d1c96158407f8e7501e2117473e844f1ce612042fb84f48ac3308c00e8e4b24aa00f43ef8e75089e11747398e7d04a63f4200ec2231cee0074739844f24a502f608a80850766062a029c515167900761118e7724aa112c2c3801d190e014c2ff85f7089649541118e77006e159c2238445017a3f44312842b0f5239c205ecde51cf6390c17a80f901da39d468a82f103920b0426a81af1481014e2258e7d1fd6117422c8e751ce212cc927401d844639dc00e8e7d08ba494a00ec0531c7200ec92a844b049e28ec738923309ce0074206925b00f10296127802502160d9c2f3821680f7090c11540578bd218ba029c0531aea49549304053814a01ec14192550896015c73c81951cc61f6472181df147639c466485611a2a01f416080531fa201e4739801d089e4992029c2231cee014c02c82550b7a395c73a8349024e07f44e080bc8ac3088c73b925500a6016422580490116419412a8e57069207f43e887d50f761e942de8e75089e39cc206924b084e12542b0800901451f6692a844b009a092403c8cc9089a496202bc0a500f6495402b81df1c86013412490651845015e052807b0506495402b83491cae095451d8e7124ae41923d4c45524a5015e02b805300b207f43ec87b90f52047c004809ea4af014c02c844b0092007468a842b00fa175492b52678ace050a052ce7d08ba029203dc44b00f6))) (q (q (ReplayFast.packedGroup 6 0xd8e0188051004e01c406b80f501de114c6508d290f4a02869a0807d092a028209ace010086015477d810d1dea117c0408d93006201441b18ef10aae113472485431dde04d406b80ef01fa1e5c6948ef3103e134c21c4543821a1e9a09ac1351de6171477b44bb896602b209ac0551df6043477a80811b26007c2a1813519420b7e9a58ef6826b015477d810d1dea05b476f80750086117c0408d9300a2040c01280271862308c77b87bb026a0d0c1bd93411ff608ac77684a909760b7c32c45438086117c028801f1dee4d2c6508c230f76223c239c19f03b5113677a801f031e0a242268ca11dee11cc038934a86c7043477a8d9306c611849aa4363821a007c00d8015004a0d8c3979216889b009c0c78ca126be3bda1b1ce01089a0d8c77c819f021a3bd40408103003600542aa81a5035e06c409a8e491a523bb4077911905ca0d0c03c446f85ca4462226c0270892010c02a8efb021a3bd422f80811b2600c4028801f003600543df87c30f3a215c06b80791df215542268ef309d234a406c8ca1015a12dc77b444d88be03a4724858102da1cd476f43639c02043477a808102064d64099410d8102015477d8d93006201440818025004e30c49ab8e49021a3bc423285c91de603a422e8363021e063c7008ca100864cc43cb87ab0f7604cc098854f0892133c226822b057a02fc69480cb1fc1113686c81710b0d0d8e02a8efb0b923bcc22e93571c9202046c993430062014477c80e9008606940e7410d821a17247794289831e328477b80f925e107460d28ef8821b014402a8efb0102364c01893571c9203a422987cd021e4d4c70040a5892a109a040cd9302a6055c9ad8e4880ab364c00d808100aa054c0ab8e4906c63bd202ac081014a015474d8d93003600541448ef508e20d8c724810d00f2161c06b80ed0a9e34a49a281d1111e4d0a086c01b06c63924238935100620144081802502ca05c47008edf0692047c3d987b70f721eac3dd87dd101a4ca49888ef11dda1134237810d04561e7415e82e51a524d1405f8433111d11be081811f0f661eec72493310261113675c90d9246d0a260408d93004e0a221a1c16102da436215dc46f0cfa1afc31742898a823bbc77b846d264502066509351014a015474d8d93006201440818027185e30b461882bb1dea055c2a085430a7a3bbc77b846d0856109c2f28495095e3bcc072845b0f3a1e643cd8f9b0f6e1e8c41a828904fe047c05083430102045c08a86fd0e3a1f9c286868b0a0d0aee05280551d36364c77b9343029600c408185c11c92038415d811f067e0d2476f817125990aee021847100a2040c01387b30f6e1eec3ce82bb26563bc4226844f1dde498c77942bb8b8239242c3854f045f4c8477c40a580aa3a6c6c9811b023a48f49ae8ca11dee043c08b81151c020aec0528043006201440138c310a824d0477784af08563bcc2ea85e501ca116c37e87990fa64c34117535d803e006c07a80ad06c63bd42a08eef097a3bda1b1c47106c548f608d803100a2007c0138e49031e328477b810f26ba380402180a526463bbc91e8ef308aa1e743e79352a47b03e425b923d11354d7e2a09341097a3bba9aec0d701d2497c25b8ef28577170477a42b18562193415d40a588e2029477a535b9dea4d5e2e08ef6a6a3011c0228ef10bfe3ae299bc5411dea16f477b532b82de39240b8932982063be409681a5026217fc86c47a79b26150477a40559b26009c02a93571de90436096801b002a009406b807902e205bc76f90d91c920dec11580db266d0296236935480a3014476f82411df608e474d82331d7230c408685fd0149139e08a81170df90d8e0b79318821b009c0288edf04723a6c1208efb09ce3bbc6c985411dea01562df8ef680a308b4013839b066e01440868d9306c60dc4273805486c704346c98051073608b40138719269a0152086c05107360cdc618810d06c64ca437e822f8bfa3ae2028c39b045a00940138efb04763a6c1af8d9300a208549a88ef50f4e1a0c11747a78736009477d823b1d3608b411a8eb904563fec1af8d9300a208549a88ef504d20adc0138c311dee1304117c541085a3bba02cc1b91fc101461168efb073608ec74d835f1b26014402aceef0a824d3c77a40519df608ec74d839b042208b41d0822f1df60e6c087823b1d360d7c6c9833f1de2380402c805500a2040c013807500da05c40b684271dea392424a855726b632840c7811f0f661edc40f87a7086f4cac21b535b803e02aa9abc4e726ab1504777422f845a08bc9ab8d9323024d5472453598aaa3be29abc22d186205a4085839f2652180c75c5355a6a23bd40878e0100aa01449a987cb0f764d52117c22f07354d560878e0102063be42aa9320a6a707540e9818f26623282117c6ed0dd230c41ab8e9b045e08ec75c85ff1df54d46116934f82e20e829a6c46d08554d2e25e80aca113006c00a846921114d2607a80aca66f4cdc6945347819e34a29a2c1a12687043c70053418a82109c777533f881a1184213533d8e5a4c5a3e0c80d0f814cee0db8144a67301f406c80baa66f0b94776533582220502999c46508914cc6618819f03423f84694532f821e050a996c08301da02b247fc24f1fa123f647f88fd00f14cae00680a0a65308cc1178edf06be3a6a993c08511354c3e084930e88a7) (ReplayFast.packedGroup 6 0x4afc26350598d4e41629adc4810cea433404184c88c8f11ec323887d20f2217c453485b9b7214b42d3885aa5f702140584e9b8b423a6a8f2c6110e0619743bc92c705ea23048f282b2a4730ccc97d81091f4248e41b652fb8666495c10a8073049a4bea9acc4670c5d49663749258a2a709ac8a953578c1e1aca9aac2731fed4d4e06184f0820f041c0a05351890a19d48c1534d8cca1c242ed534b8916460a9a3c49100554d1629a848f0b314d0e2429016a437486c1b55341840e07c27eac6751fa941de3ab907320ed163e2d7858ea66f19dc998c26d05654cae3089329a45a4b1a919c2550c5d1de6344865d258e184491946dd84d219dc32c45938b5e1de43bb863f0c7a1b742c9532388ce1122388c7110c224bc282ac6770916415298fc52f21414c6e010802503091fa617b82590fd20a3a93bd2770d654c46010826b260d494633487110c224bc492891e0a61b0fd4978913ba41a4b1a848d13b2025147628e9090a3ab46f483991d4a6130c941e183a8a5e30e2c3918738a3db1d448f651838ea2460a8aec65f22b9473632f91cc80ab118402a523582b648d213cc75104f1209e23d8826a4c71c9c93150d98e324362951c06d24c1459e385916686871c7c1a1413980ce04e28cec1072339490e31c9242a3471ca48d150958a4e425288dc70f2235228e34688a2a4970ca4925523d8d3a48f2905c68925450f061e0920aa40f0f3c903414382ca050a259c3d70965015e1278056a5cf1cb48e152538cba494a924c0d92491488606f9220a43f03ac90f4abd8cbe2af28d2c5b72349223e0a5888e90d700e44354d2981da34a2041c0832635059e0b39260a57f118495f52c981da4b9a3fdc72b0ff545de38c9176a267118489950b183ca42c27f7c03b1fdd4a0635380cb05e5498e1f592812001492e12d83eb074d48f639592b0a46f06840d28d3aa2bb457495147b3866e1eca8e6d13b254546ae0c78d9ca1b308448bb84bd2559422618591cc9ff741e445b87589ff320641d64fed9f4a1dea7cdc6310c6e49027b7c485200d3bee35086089de3094c31741438ad2050a777c45b01d61e5a75cc0f901653a6e33f876c9a53020c9238cc98d4e0332618c04302a21e6a617c21323560852616c0f101a24c2486f4c2384ea0b9c86f49c38d321b4443dc64b09e9219e12889c10741209633b86d0903f03dc1ad480d81e244623fcc0d900fa135498f887b0a0d1f76328865709f112de07c84b724bd1f5e17186588f9f192432882b28f87103c21347b98ff21f3a3dbc0f301a11ed604980910cb11ece19a802a80f7079403d47a78d32120433a86588c3b05fc01545c18ea2270a2a1c2d301e222ba262c47709350bc680e86b485d30bc432882e885931a3416444bb8cf24b22259cff70e2e19343b644af917a3e4c8c442018402130a229c20903e111368b984c888731314264867b257d10de07790f88733008c013818286c703d41adc08501550d0e380929c8513097c44b422f9aaa3dd42698f6e84031a0c05584cc83bf1e7442a858083a313c499f8fed0d3e13d209ac427267e103c2774055a266103466440518ce217ba00fd343003e015403b854f00e601442c38ef4824f0d6c2244051a6b2007e028801f0b9a3922028c01f1c923bcc028815126b5047e33d85ee80a301440848d9281430a6432c40518062010c02a8051004e047c3eb812701421e74777845d1df6092412782551d723a6c76f81df069208042ea934c824f007c7248c3101ca037c65080591a51047e3df888f033e007c7248055010301cc03781da803f010c0288103004e053408b81150212364c018801f1de603a4040879d0f7e08ba00fc1091b260534081801f03a20a2496a87bb0f964cdc777805500ee009c21384b31ff23282086c2230159028601a84550f39015608480548103112c22e844f1df63bc461884551dde492c2fd86fc80ab043c0868ef51b264d5409a8e0100aa3bec0868ef50102364c9ac80a11c92117c1a193590086049c08f4343808600c402884691de60b7e0749096824f3bdc22f803100a2009c9a0935f092a12bc6508ef301c2308c229881f0f4a10da08fcef708be010c01880510206009c778846126be328407083430f3a3b7c3db811f067e0e6a050c01f0142328407a82de8143049c7788461026a380402180551df6043477a845f0102364c0188051004e0d0c76f816d264a035c07787991a521e8c05043439de2118422f803100a2009c39a9341085617541a18ef3095e3bda1a1c04301ca1e7c433861c824f04d4700804300aa3bec0868ef508be02046c98051003e009c1b18343024e1eec77b934b1942308c7798469095e4d021a1cd9300aa3bec040810d1dea3804021813506c6117c0188051089a32841a18d2907323bcc26980df0872209402d4399803e12ea1a1c0551df604d4700810d1dea117c0408d930206150c75c90d906860dfc776839903820cfc923811f099e1ecc40f84388a873804012822b05ca3bb41bd91811dbd113601280551df604d4700810d1dea02046c985430456113407280d91de634a484482e502da3bb41bd8ede889b010c1b1845f0062014400f8797103e1eec21c888f099e067c22693468a8704d4700804300aa3bec0868ef508be02046c9803100a2040c86c834321120e64779833f01ca1ed2226c1af1df1)) (q (ReplayFast.packedGroup 6 0x41aa58c4470e5e1a7c95854af8a8247c2882d1050eed4f9e37a8780a1cb20ac85685d10cce4f9c87254ada0623e9a862d2c7218a5022a55c62120e90cc62d39130865f0cc419787d180221f440fe536b84d219dc185936aa17b16ac85e54a98b3e1db28d4d03723511b9e3a286e6a8ab1d247c99454a94f169c8a854a58d22404aa51c6890cbe4242927d24f115552863c78758a93f1d3c34d8fd6a93b3e9484c549b9026526a373d2430dce423483c949b917e49ea921c643248552667d291c4a3b347649d54ffb8392022c06848959ff6225282dc69b20b5525e2d79150a92b01f406c80a28dbb1a6c36e5493848a0c52a48c74d0d4a416a2b0c0710ac1523e3a686a51fad523693c88b0a1df43bc9d5548ba4d61ff296bd2d7261152261da8658a6b714449ad5455a8aa2242a43c6210da152163968574a90702dc2d98d54a79b19d428893cca9031444a3fc481098d51f60f98715230943f687e8132a8f7100498b54798f6a4ffaa3bc41b22ed436613690d8a8eb0f648b1526b8e4649aaa39c69d0c0951c639092271f6d472634091c8a177046485d487f88d610ba262c87f098951be39692f4a7a300f401d85f4a6c34d849e850f38e0a10848799408a7d3183c83a52f58d4a4bd288dc527223530f61918c3c9ccb14949f44c85990a399c24c8e648abb14942ae546d8a3219d42cd946b890a1322a34c8b110e24dea7cec7191f3949ce7fe842124e5519e28a90589f3b19c43688f9d0bdd51962bd94639f6e512c2a25403842213dca0191bea8c31a6c205545fa82222aaa2ecfff22b15106194870b2881516e22f81dea8b3143c2e753c9a7920eb2a2bc7b30df9515632186e3074d51062929440a8a713ec2e7545188ba1e6aa27c4210989513635384f48d0b178c342544b8c1e106c2f6544988ae077a9c7c50f271d511e0aa8546a88b11dc43e475d8cd61a4c3ae54438d2621f2a20c729117550fe39b853b24a550f67d488590a4e503aa1dc52f1f2e16fc9445439809a013c30647e38cae0ad210fc21f0fc61efa912c723244950de0968570a86b1c8c1919278a867032c27854318e321702a17c72d251950b628784eea85750ac2e385c31d1950ae7bc85cd1d2530ee1918c3aa85319ec2f65427806200d42a542cb8d3a1cac3fd860707ca0b2aa12c41b0cf617c2566cacb20ea2b32a11c3e50ff5508610e88a28217042c094541f89fe1312a0ec4e70305506e24590588d57108438785d108f61984856882b10fa3ff4355849aa83315144228880987730ec93c5417841217c240cc8190755505629786fca82716140b9541190b24e8a7dbc7051f6d503e2c8864507554dee382937aa34314948d0540d8d164fe2a05c6a709161962a04c42124a5501e042818a9b5b39940c78daca80b06ec0ed5403883604642a554018d4e13ba7dbc7211f6d4ffe273818aa7fb01d4039862ea7f74d147d553f989fe1ac29fbc68b0c22197421084ff24a6211e42386b0a7eb204c9f9c5910c8242329f8c21127a6008c98353598c0e4d6430653ef8fe221dc16386b3232b08748ca48ada14205ec0bb88aca6830cd49a053ed8a4e1a3412f87490cc24e8c80186db0dc64f8a9f5c69d0e56181a9f4c57b0a8d4f9e12b887ca7cb1a8c9d353e38e922174431908d20f2190c1d752798e0a49e29f0c46b084d4f7e293847f0b21400e23d9002a7bb3a5c69081af1be14d061359340a74f12049d3440f8cfa45dc20793d2a7b709c49ecc22903e14f5e01d803705614f5610e8606a7a313dc9e885ee882310449e8455d8e4215729e9d17721964f462368426a79f143c9e6c48109914f2e013818ca37f1c648df53c98dc621f29e3c22927814f1632586d0a3bb1c8c8ee53c38352395a9e0c72f215d3f4e9718fd2a77f1f140ce428f813a19bc14753bd80e601b418a5003a0064e8a9ddcdb31986063c73553b98cde21f29dbc2510629346e6f581af1a354ed66898de3035e39b29d9c1951cd54ec668e8ded035e3a4a91bd2371c2e06a46805237834a06846a24e0f9c1e397c6f081af1a21383e91b8e0f035233fa9d7cd5b1afe06bc675515787aa455a9d6c13f00da4c729d5c5270b5a42627e0c68b1f814ea62d68fa6a74f143c27a44bf8b0e173a255c4ab097e19629d2c4131fc949b6387842124da4e8e293939aa74304746d9539f93824dc29ced0ad10564392637c191032631ba9cdc47b0b214e6604380aca72f06440c98c60900f0e0c403889ca72b4c7c0c25393a60e021415c53918cba184492988470d6549b693685dca71f120482c440f881e19629c6c6490c9e130a9c5c67f20cd4e26387865d0c22149c210847b0bb249b42c853878d1a1aca9b0c20b00554abe9579361084d40be011902ea70b0fec9aa538380b620ec2835381813a32a29bfc5ef0be61184206867b084d4df6038807503b54dee390857b0e754de630781f30bdd4dde027844500554dd603b8586a6e703e41ad537181f6076a838cf7f20e2161a61ecc3d18761e829b7c093010a1322838c07120e13c9e7998da70a823c9a9b6c5270b214dae15b932d23954da6025804903914d9e07f831ea6cb189412585ee981b06e42e74c07981a2ffc2d28c06a0df0bac83782f2a6c73fcc849d0930aed4d86957807708da084c2f7535f87420dba957c5f5255e084a9aec6750d32120486684ef0106) (q (ReplayFast.packedGroup 6 0x46922c9d0e31f2a164a601c5b5180547ae1d283de964f09a434d830b05d5231683c88c5102e1e4c29685a723d61dea4bdc69b05d91f96391870127e908863f2822084c725ec1df87052ace0fac3918329132e266c373949b1f36490c295852910e22c8459392d117ae1a24963951b24c623045e8826504c621dc92790caa5a325ec1df87052ace1c8c194924115be1a6c1f586e70a4e2f243a78525177e490c590949b10d24c7c5d28b270cee09a4185840f17a222867fe91f50c1e07cc36882b50a3e021c4504b27874a0f824bdc97b0f121c141df83eb0e460ca437392430a4e2c645e283db0d125464551497baac225ec3c48705077e0fac3918329164e1a24373924324c6149c58c825b07b62a8a593cbaf178a149ca2a497b877e2c9c38b874b0e0a0fac39183290b3a1b9c291852512f61a3c2579012964f1e241df83eb0e460ca492192d1164d55862458705077e0fac39183290ed21b9c291859892f725ec4be8ba90b3212442479560aadb1c1439183290e92200484695470a4e2812ab5ca032a8e2c5a8ebcb191636149c8eb54e78b622eda593d2c720261a3c5935455a8aa1a3c2d594e6aad31a3c2d5877aaacf1c8c9fa554f8d1e16c43bd55478e0a0ca4aa353f586520fac7cd875727ea553aab2c26905d9558e39786a10c0d3bbe35986b11dde1cda21fc6270e5e1a5421f8604a83317442109418aac31ecca8f42898d220a22437c3f710dd44f693a913d0add174e2e9832b0f41514e39b86b10af2514a8c7c2f7231d556e33d90332ab600aa403c72307160c8c403528784da4a1a96dc3d32ab11fce97b857289bb11dc27f90211f821ac424f823f0c1e026404b927505fe10c43f992db09b9557e397852f268a11142df856eaa4314bc3a7872f2a3e54842b755579082555aaaec0b70b6e3522aadc423098551963829464aab3096417b828ea1d30f2c87494c2a37702dc8dd5557832239928f4c38b23d1418629387230af64182aaac75128621ed486d55538af604bc71553618e324d82a1fc8710e0a1744a1f523da7e245dc135933f247955461c5811d07863672aa7cf9b212148a62939228a7eb22ac31f8fa920014f8e9f193f4aa571c14a95554d8d4e4722a1fd43f211942162bf9084a4eb1a8493a554b8dd215caaa4d00922b1551e1c5811d07860d3aaa2c329075d4636391857b0b524632a7cc3290e8e53e49fad3f525a5550e40783a6a49f183c00893290e6e1ac4359838f071a3bba914d2290c6618e49278754900f201c9bd54358e0a1084887486faa2a16d4425886ea37b1d0c382838b078a46f483b88b10c8650d2aa0c65f0e861c143aa952d116622c48568871287d473634491cca7ab1a7439593d4aa7f1c64a31553d8d2a5302a9dd3770c1954e62d794990ee554de8fb94bda97a22aa732c7051cc930ee391838b187554d632f8754aa67190442c936caa630ccc1b8810924ad54be1c5811d06a154b62e8906322b154ae1c5832307a247eaa94c11d1bad549e3a1838b07a250d2a92c3f52949518e2bd870528c5548e04a849eaa430cd42228faaaa3f14bc8d9551d890a167ca5486ed0b31490e1c583eb06521c7c3a4949b248650d2925c3c72495546ea6d92c6aa33096c9315517804a060aa8ac5b5234544fe23b86b1227e1362a80c52f2a01544e0888146aa234024812550fa65a0ad28e7cf930f1e473c1d3550d87965102950d26b2541456e8ad889eaa171a3c92755098d124572a6bc25f29ad541e1349254a5a74b4c1d7543f8e0a1844a1f527d84b60f24a5f9073074d443e308927d24a5418609785a920c2443c2c655058e92096c9dc5503890a167c80353b988ee4ee2a80c72f088e4a242f48576a9ff18fc1d754fd8b5e0fa419487490a4e53e42c586450c823ed41d752298e86224484688bd116248a2a7dc1ab1bd553e61f4832927c553de38f905ea9eb2234a79cfa51b7153c63448db8a9df1ed40c5535d8a224d729e4c3c704b6198c9e454ed87ca4b1aa38c7050a4a51c2a75cf95258d51962929464a69302149a454638f4220f444e9462a9d30fe480954a98cfe52a2a73c8bd0ef553962bd85250e0a210443894e50a9149061f7869104be4902a72d44b1f6d538e3da8182a10f1c14292857b0f42421a1a0c6110cba1c7c3828340a9c30bdc3bc4341918222fca6d90ad10e2176c1a08738a9bf208c40554dda11a21742c554db8c22174438f87450e0a230445f90ad10e250fc84654d9a2fa193c80354d78d2611dc43c544388fe510a398c527023a1c1419283c30e62164432286411f6a0eb2a6ac0cb0391534e32882b6a9a319c42f654cf8cee0ad2914d2290ea90e46382857f07221cea9a3d345268e1662a66c68f0b6e1dcaa65d075227a4a22a64c677056d45c681b878f22e24db2a63c3ef2949531645a9192a58b097c1d64881847a4b12398c3250e0a217443187931082200483c8547069e0eb439886431101530e1e58758a9831c842bd8525109621c42ad913f1f6d52fe1e49100a97b21648e24895878a2252a5dc24506312af655e8754a97309a49f8486f917e21ba8e0c667238152de32b848f09224bfc015481b8e5a1bf22ddc81b0b7550763a7872d200e1244a0e5361a7a24d82a5ac03b00720dc2a59c68f08ee49128e0c38908421c14434884123823ff40f9873506d204642a6410782be) (ReplayFast.packedGroup 6 0x31242e49071188e30cc3578737114a227c7c993c884df22843c387f304de2284382872306521fec1f2931f24fa0e9caaf840f0796530c91288b111561b847d4952721662afc56d8a8927a6550456c440fa4fa1c1450489d913a6550444a8a0727a627821d3c8a104de1fcca1d931f0ff60f943828329057a51bc20783cb2986473c45988ab105e221c4158fa9288a0e9c5348a5f14c218dc31f84dc881f2284a3783290fe609bc3fd83e524fa4c7c34e874f0e46282432f9541139a274c50391bd04d2103c4f047f391421e1c8d2826f11421cb429783a524de492c1cd8b2107be1ffcaa885790fe5492e137931f174a2f5c4ce899911420e94a1d955f17664fdc27f8bd10e32492c9e98fab15564bec1f0941d078e02742e18cbea86719e49e852d780d200ec01c806707420da2937c7851141469645087851419228693792d7234a09bc382826306522f7c98f83cb298622cc45888ab215a20047d4954721662c8c57088a1155a096c1d648a18d362e9c3a787050cee0c2c134840f11422f4aa0cd2bf0c09500e31085f0a5af1e248d2526f84c6283a92ac0cb1f59131623b84c4a4971d3c38c83352a3d48f60368520a34b09bc382826306520e94507923d14de101c1f491a516464c7c9258ba717be19ac1e59122a497283c98f859d174e12e455692fb013a333291ec263141e2f644d289a104de1c143918329247a2f7c1e594c32a8222c44558bd3100221c47d4954721662c8c57087190e9e5484a8f8579066e0cd439b817b26ee183c93a523d84de098c5ec8a0f2a062e9c4d2852f21da16745da9345200e4fdc325849102ee2f4c9b0842396460e6c96e838b023a369a137c705286609bc2118a050f062f241e594c311563ea4a2290b314ca51bc56b51a5a5ae551a211c26f178a09bc50294330e5a1c14194842315ae1a943c0878507ca2f241e5865f2245108e502870506520f9c12f878517920f2c32f954284df50cc3c385270e0a1c8c19491a5283249bc38287230e920ca4a9694331412273446c88dd140e197ca37875513b222cc45883e70d1a225443b884124fa48944f0924b077e19f48bb940324aa48f4211826ea34b50cc396872306521e148d283e507ce1e043528adea88b0ca41f483a88fff1c14391838b2a8e1ffc39d543384c62f2c7fcc70504c61c8c1948a0f28322f7c3c48ff8a833149c3a494c3116222aca99908c9ff3098c5ec8749141e1c8c3988b23065246941f38ae107d229bc7fc8749141e1cc459185270e0a2e9c23d93a32712217c42e886317a6423483c86790c8618e49e483ad155a0efca5c4ff98e2e16849c78e9b09722ed41df8aad27be096c7fc53c18836183c87d52d187162afa937c3e929f1493e11f809ea1670ca4859522797a650645d351d78ba2489c9314fc197a618445ec48938cc23f023f2d2130a41098e131878911261f941f58723258e0ca48d28bc49127098c3f283eb0e46404c31f870523ae122c2ce8892a3af098c3f283eb0e46404c34792c720f71e245d7426387d61c8c194870504c641ec91491d6a0f7098c38283eb0e461f94809868f2a4a41ec9638bc917ae2b7c5d994fd0b4e14549278a6c84c71c143f283eb0e46404c318832928961d3c38287e507d61c8c809868f0c7e549496382630ede0e945eb8adf1766122c36e8aab1126166c28a8a0d174a506c90e83c7013a101c9968cbaa4b30f2c4e9524f977e111ca1951d7940a4b445e451c1861620923f2d1c10fca0ca439183eb117a3e4c8eb859d2496096c1d7524ba34a2a8a8ebd1c10fca22f47c9826307d60ca425d878924b2492c553951b1549470638287e50d0222fc438826307d61c8c19491d70e2e12e474d859d0f12493c8d28b9d178a2f0c8e0932aa4b3281ca8d8a08a49f0844865917727e24c44307933f0ca209a439c92b1071249628ebc7e507d60ca4927878923ae0e2c93751d7917e493c8eb87e50d0221c4404880104c60fac391832907061cec9bd812d0af24a14ab551d790021c8c194874923ae551cab685d1140d4a162ce852f2a961db2927c7e504c60fac3918329097616748d2924ea4df2c6ca8d8b1ca49f28149278b188fcb49bc3f292850796274c93787e5078a0f2c38088bd0f1e22fc43883eb0e460ca43a489e1245243c450289ff288a183c8658a070ba2423429293c0a88b3edc9e0d31f140549bea2288bd1f2622fc438826307d61c8c1948749141a492c5558705234a2f249378bd10ba242342928bbf27824c7c8e08ba4aa9b09ac115526f8e0a1c8c10890cb22ee183c2368fb70e721cdc5df83890af24c7c92c926ea78321c4404872307021ce410e860f21962f4499593c117ad51161f58b21288a2832214c40d0851030e0618100aa2b13ec36854ff8d121ac29dcc68f277152763a786a11fad521e34a9486a8971d544558f811f52512a941c6d10986183c941544ba9fe404a8dbc699236d49a6358944b09394956865926924a9526e99684f4a8ab06446b35445917a3e4c98453e38cd65112978c5d10cce225a968c3cb0fc94a161e487e4912f1d24348825f10f9215e38392f08fb7215c3ed489387d60ca43a483af112e166440986391125498e3819284a49f19e41f5872306520e2c38383c329362004438834d28fa4bc2921c74b2a9946963a487050a4e4f8a871d5690b565272823d515208e))))) (q (q (q (ReplayFast.packedGroup 6 0x30623b5cbcb0a4e1d1c085870500b62f7c3b5883d0f4220ec1cd8b23186a49aa41dc859179620149d18ba6900b1c5c74d47a18216016c5ef883f0e2e1e843fbce9b174d1e8641e885927462f2a3b5c52702161c1402d8bdf134a26841078b710a8e152c2bc841b0b422e9c2108bd30cf21c5487d85f50c1e1dac1c4883f22fe082c97b85f78ae217dc39795548ed71c143918739098f227c81b93a282171c14507805b17be083c5b887510e460efc1eb839b107e2c8c191811d23f61ff440288450fee2f2c3a385270f4239942638c1917821dac397810a8fef0efc1078b7100b62f7c1eb8b230e0a283c41f832323f620143e2811d07b22ab43fb8ba7013a06723fbc05b17be0efc1078b7107ae2c8c3828a0f107e0c8c8fd87fd023a0e6c96e8c19183649ac292931f178118ce1e68872898f1c8c1cd883f187a2c8a02dca0f0ea6016c3c5430384e645a202dc701041e2dc4319805b174e19ac1818aad07a61d5c45988b1215a20ac3f68871098e1e447e88bd28f23027433887190c421e42263c09d0c1e131c5e986710e321e462f685ef083607cc7d744c78c1e027435489a3133e185c30c87910bae1284251864508ee0a3c5da80eb20ea428c5e0838f26f50c0e34a8ba70cd626944d083d50cee09b47f2939303e608441038bd3206a49b45e5405b8d2a4174556866d0e020f4c1078b710eae22ac42c805b15c209cc33a905b1faa11d49b68bca83f314b42d2909880b7146433a805b20ba2ab4336870107a6083c5b886330eae22ac42c88b1108222cc3f687430ea209640fc86cb06063f8c7ea8bb51796510c2e88f9d17a50c0e32b8a41098e166c20d8bcb0a4e15142bd8bc127be46c45da41f9a15a19d48c486d117a6183c7e585d90cae471a02dd05d155a19b438083d3041e2dc43ab88b110e222cc85686750a32125435487430ea2268c4cf872301061a5404380ab256e035c8c486d117a6183c2e8934d0bb207e439b873908ae0e3c02d879b10761fdc286830304b23f2c32b92830b362f2c9d3923c86072b8418182731de60ec41774fcb8cea3f8c3108659176a2f4c23a8fcaa0bb18cc1078b71244e2ed434a89a1134a455c82e8bcb04da0f5433a85190ea2492c20581750cb240cc8a986cb21962f4c8ac88ab10b24f7a925c30b0566541c41281f317a6183c9a6909f22b1489e1078b7104da19d43a88fe2a0bb4d440be9460811302c40418eb9011213d2319c20f16e21d4c92583e316460f44191883f07361c043918633244e2e9a319c7510c662f2c2cd848502fa417436e8fe108160a8c5708d391e420b0c773463386460f443a191fb0a4e1ff440087a1116218cc893524b96460f44191883f07361c043a18c351e2a492c5d3859b179647ec293948aa4970f44913c66b244e1d5a91ed4431769489e458880123f5489618582b4a43b132440f9282a3eb1cbca3c51e1a0224ae4303459387e2164a82dc75120b5473e38594c29faf1d3c7eb51c9831e4eca8dec74f28153f563a78fd4a34b145490e413980be04e28c4c671290d4476392954ea1ff1d3ca8f50718e1e47d2816c70b21e13ff633a94809ff31d2c8e44fd18e1e3ff2624c66923c1311e7e88079009213c2622c7512059310e381911c988301bc31748738cd247840fd88729867203c8c44c279ff603c40e4473d900221c41a6947d0e79210e8648e92907f0e2c591482f8e5651ca3ffc85d10c6423483c85118c860eb21d3c51109dd0b7e03a923c84df01ec9bf420f85be083c29283a704de1c1450194c3079622ac7d490b3288a2b5453187f388021fea16fc20f0a4a0e9c13787f2841f1ffc10787050e460ca43a4882f11620b7c846482fa9861d641e289e08fff083c137872306521ffc16fc705041e18cc3aa88b11082509c4558fa910e2212c3218723065220fc2bd882f26f63edc2a2838f071a116416f83cb075920fe10783a704de1c1450183cb284648923ffc7050e9254b484688b129861d5432d8a032a7e281a3c1c7871411083e10783a704de1fcc2bd8785141a1ffc590420f841e0e9c13787f30af61744382878517a21e0c86591770c1e106c41f8fb68f0728341d28aab07c20f1c62185bf1881083e61387830e921c8c19487051122227c1d388430e760e2c3c28b21041e2f42613c7490e460ca438283a71086475c612c7850f0e2f5a3c1c3290e0a1d2439187a1107a0e9c3fe88430a8a106c448889f0e6e183c1378bbf2ad61c5c87f8bb923ae1e0c5dd484384de15ec3f9c785177d0b7e3f985bf0b86171c62282df18491fce62485c90b96311c16f8c268c831e1c5dd420f8e320e9c395869d0e0a1c8c194874911221e84a388849107a183c2a294730c0e106c21885f30abe082c107812f0ff64c5453643a784de098c1d3852517810e9e3f983a704de1c14131872306521d245e08a0f174e15ec3ff9227164619c438c94630c66190431090cb0bda2ab420d809d0a8a210c25047f39ff230cc1d386750e0a098c39183290e92283c3ff8b2320e22f7ca9694c30fe62f4a838c789074d3fe61378263178130ce13782630af62f02450c71528c920be02380430abd1fce458871909bb21044389464881f1c5433c9464874f098c7fc8bcb06521c8c1378bc10af6283c3ff8b230f161d243828bd9178215ec29291d717a61c6433c859d0972518c55686410c72) (ReplayFast.packedGroup 6 0x9fa3edc25b079241da355c6ed13f1185638b8bda84ff1c5c13f8bda859b03fc290427f8c621bfc13f8bd50c2a0b345e346158cca2e8c5d8842121e2184e811941e859b2f54318866517ba1bb437486a3262e3e441f29159116642b441587f10b862e8c2b684211fa202d43078607043a0b9456e868d05960b343578645093509fe3ae8bd50c62517413f93b314e509fe8e2863122b20cfc37f85a9174622c442088b3105642b429386650e86108435590711fa247c42a5854503c21854309827f02ae07f43ed8580955f3f4484f87568ebb2f7437492f50c621c5c37f8bd517b6197456e875d17624c5c94b83e5167e2db412f83292a862a0e1e58a0a8ebb18c432e871717b6174437f86ed0dd21a742ba8b6d04be28a45e390a114161d745d14a298e861744a218a11916645624fcd0a1178d277e8fb90731f3118c638c8631179d26ae39393f48c6318c44558f81116221c45af871f210e1c644d586910ee6404c1fc83ef14ce2da40be8bc32292169c5d689a7177126ae8b4922c934f1bfc37694ca8c63421c37f89a7238e18c24d3d087205a1c644d38aaf23ee28424d3c719210e1bfc5af871f15662ddc55c91f7145118c68b48b5f0e3e421c38c86ff134e18c495b89f913be28a434883ef250518c684387190dfe455c1f287550c62404c45e91711785269e843902d0e321bfc5749157150626ac4d387550cb6197ca05869517d92a0e38c908716be2ba40be86ff26864c7c34a87550cbe3014541886f16792ba638c908716be45a48168ae916ef1bb48504ae996ee284445c8ae8956740b48a891490b4e1d548d38abd15662ad48a78aaea2d32d7c38f90870e3249bc1399169247a0fec81686ff249609ec3aa865f14ce525c913524b940e47dc552523da10e1bfc37783bd238f0efc3ac51698e32421c5af926f116245a491e86a10dd2492c8e38bb90b6a53028e3d1c714cd492ea1d8bc2a47b1c7c8a885af276648f28b4c719210e2d7c38f916922922eb28b4c719210e2d7c93788ab1f0209cc38f86ef24961a3c80983e524fa0ef285dd41b0b863e425afc7190dd22d7c8b490870dfe2d7c38c8787179a197c85d8bc30eaa22ac42c88b110961a7437686e921ce15d45338b3b275646345d69291177142ee38c90bb21cd4b6e233824f0c5d42ee843871916be1bb48508b9f205a22cc3f68787179a1ba48e18ad9140e42ec96d8aa4a1771c645af89870dd21a74a1c85752386421c37690a1173e40b4458887110821e1c3fd83d526b2502c0bf864b0b3216fc9bf85731772399485d937aa6ff444c9bf51118dfe1ba488894c10c6a22c43aa4b5f8e322d7aa08c69f25214d6603d820d26b1502e1dc91832726081c81a53b3a7463ffe7ff902c91731a4412f83ef079622e48e75283a506404a9bfd2f706d1445e88b902ca6a319d482d52b7a39e2da2941d171117949f61df91c70e3e1bfc3ac88ab1f025334533526f8e32439e8738b68a4971c645d6523d94ce4e3c5cf522d8e322b62913caa5179a2f0ca4f8b9e96bf016c5af51c782fa2f0a8b4cb3b041e470c5b450e7841e2cea843c7190e2e2f427f6c68f0b561dca446c5a71fda223260dc47f1835417e38f922d29ed4176345868d15e92ac655890750d3e4b043024fcb978e18445e14fc19666428459c4faf88423d8a7cec27f09413e1e1a094f69de71a8c2774cd58212322e0458182987b22a411e823f0e7130e607d831e986b16dc82b4c1b8d1e216a60cc68910b5268e2459254904f19bc04e8826933f1c9482f48738b4a439a422c78f22b120fe38f8772907709c48de480586461c4c4484803a01240b23fbc78f0ebd1f86299818a8f430084012818a859f09140f582cf04551dae382865f22b63eda339cfb7241a36e2319c52f21d9003e3de87e1001d17de03e80b8898f2ab454c83eb152d108e151881e86a31594278410b8cea1464368405b841e2dc402d8bdf0216108c263883f16460c8c1a8951d174d0d4650787050bee047424a86330e2a06045e98fbb155a09b498381f306a2200c83846338b3a1db22fbc6730d0219e47e08aad0c662f4a263c42300b62f7c1078b7102161674507871729522e9c25d84b917a64bec91c8aad084200a404e842d19a9108e085805b17be2f2c26384bb17a6108c38b876d0f1219fc5ec9389174d108e2638423141d131e5078bcb0e8e1c8c2fb8bc10af6131c1cd883f16460c8c08e908718320c9c61c44c7979617dc5e0810b00b62f7c1078b710ed61e841c484c726f51e8638b833306da0464732941110791dae02d8bdf0e2e042c3fb45f78216283c02d8bdf041e2dc42fb8119023a2c8c199871706e20db40f9824d074246040b881630ed62f4c3d090710fed1e8641d886c8ed70464507811d16461c5c199837117960844556876b100a2e9c97d809d0b861e2465f8bd90ae213fc2238bb48ed72ab4507811d16461c5c0ca81910fee125433793a325f6217c645882b295d17de5e5852702161c1402d8bdf134a26841078b710e461dac42283330e2e21cc1c487a106d60db42a3854b25ee15e420d85a1174e10845e9867921f6082c2fb48739796149c41d8705107a22742a5880508362e9c2108bd31f0e43ea422c527141e1d1c085870500b62f7c4d0820f16e20e6c41f8b2306460f345568681108a49ac3fe835103e616847de4845a5ba)) (q (ReplayFast.packedGroup 6 0x74c2868af38b92172c7464ab79ec6172c2e48e851ebe03a453ad0a50a1921b613f86690c62199438f87190dfe1bb437485790ade4afc53a8735156e17647b4886d0bfe3e0476a83790eed2ade33287450a7629e6a968375236929d613f86310dfe1ce479485410bae36a41b38ea894af21648a146698e2e09fc1988669177e18c452b8bc902c61ba453a8bb3271e2b7c34894f494eb15ec5118bd70e3e3fb4a9e88be94af2ddc19846698e2e058c13f866902fa28de5b786df84c62d02334c717066209fc38f8bc923622ecc347903127bd0e167d28fec86631c5c1988b41070a058c0be827f0c621994198871f0dfe1ba45998b31205a46d445988b111560fbc8568f8115863f443b986a10c1e1a3ca608605166a111c59b438584fe0cc438f915116710cc613f871f0c621c5c37686e9070a19a45d28bc922360cc4a568579177e1a3c2b78447176519a61c2827f04c61c5c5b7817d02c50e1613f826302c61c7c31886ff070a19a40be826316c119a633286ff084240b48da88b311560fd44158f810ee618f4347849b09f605f45b1941b15910e1638f91510cca098c5ce902d236a22cc45583e510563e045b3877322ae18f4551906914090b260ad80e9214d058e0b194990591058e52b827f0c621c5c0b182c917ae2f243088afa82c7295c38b82c902c62f22164ca570e2e29b48ef8b4082c7230485688bf0592295c13f87450c62174438b86e90d2a54f43348163070a29d453f8667084241c4a1d81f314f21b7c7ce8a3682c709fc52b82c9118242b434a86e9117e54f433486ed0c621c6457984211fa2183c8578605257e2adc7b385bf1ec615cc39a8f29048e058c1d04ab78dd209fc45f953d14ae1c5c5ab46698c621c5c37f86750a32166c98f8485268648743348ab695e7295c38b8b46870b1ba413f88bf14ae1c5c57986e904fe22fc34a8809118242b4318871908423f44838860f03e642bc30292bf043a183c1fb871f0ede3d4c759840b0b8e16fc1728e851ec635340d0873507090b2652b82c90e2e2dba57dc8bf10e223048568fd11f6e3b2a579d53d1d952b2e57991b115f5295e3188a571162456252bc6312a92295a4e5c3f907ea272a52bc27f0e3e454437487730d0e1a3ca60859323be2994531950114c1164e59c8b372a022cd21d7c68f0d222b2a164c27f0e3e18c413182c9075e430c4558f81260a1dda1d7c2c904fe098c1d2876f0c621c6438b86e9075e2fb4434840714ae164c5ad8fb516ae15ec511953d16793ed698f8b4708423f443c58f530c1e1a54a0c4ecb974a4c7c5df4bed875e22fc8f7482d89164692197c26313dd0b26164832f079249621d7c3f114d90cbe38b82c915560f1c50642c984fe18c438b833f0dfe3b2c16482630e3e29b44cb899b17ae0fc451187792656407c2be857f01d62202164c7171d9629b41f8899b132e0efc1d2876f0c621c6419f86ff141a0b245d28421075e2b7c204832f17da2efc5d99129085e3d4a1d7c4210cce19dc37586dd061609a423a84fd056e07cc04a882d20e10b2653686ed0dd60ebca4f87a917920b245d943af94da0fc456f825f075e42845e44ecb84fe1c7c31886ff0cca0f2c8da83f11399288e38f94f7241a498a30fcf59034e355a30ac725144511e61f683aa84ff11e45ee861f1d96185413f871926ba2ec230acb77178e18c489686149d97187c7da86310c2a199413f8ecb176240ec1f2915716da0fbc56e949f204540ee7658bb10c621854332911d177a4c7c811d03b178d3b2e31886150cca09fc37f86eb0d321ea48208a0b15ba2db41f790ea94233bdc6a182c11d9520e623d868f217a439442f461f8c6218545088ba30c2a09fc318861f107242b483881f3084220ac33287430ba22ec4554868f08ee19dc9f184a12046095c04a922515b920e685686311fa2183c30a87f10cca1d0c13f86990a2a2aa433b882505ea0c2c56e902308ea20e2811c6910ba2408c87248398d223f9427a8b6d016a0fbc908461f8c2a40b445a87c5215a18c48388fd1047600cc210882b0cca1d0c13f86a90ba21c643768f9d20ee187c28a86990d52421a30fc82b0936128422e80e50c3e20e42855087932a09ec23a847b178e3e4450592fb0b7e13bc1e9809d257e066c251923519a5420e8248b3ea0ef18c430a8665084242b483885d10e863e745d8502387aa225c5b64f9d905611dc7ce93b8a00319147ce454b884219948f8945f0eae06549d190830a953ed645e878f0c62456430a46df84da1b7a7d8c6771fca30ce23a936c980b11d4325866508422abc24d860f2a29131621084c48dbf19dc1ea939288fb1a5c96544798f0e09fa1d7c5af238a218c3c9907911860ebc36f91da865f1a443a285d10e4a14942da91db1f62230445f90ad25e242348388fd108fa11e411d832e97db11dc2db92f11182474a2a5c5270842152a5afc6ed0dd215da574c6ed0dd2424c2b74ab987960fac6194a838e8a0ca47da900084ff09fc3b787170f15184e32e84210c2640b24fcc727167d1d7639294a68d570fbc80986df25a50b262d591d884ff1d745d886ab04fe2f7430a86310dd24c5c35193a7016a0f945ea852722b222cc45587f110b23ea44fc8b6d20820ff45548add04b20bdc16449f99506503a3aec75d13f229aa559c527253127e631886150cca1bfc87786ab8d56) (q (ReplayFast.packedGroup 6 0x27404c863d0f3a404c40583e507e20fdc1c98acd0e76455c2bc8a8d25122a2a0e6c19f2146035c0e6809901be497c88c88e98b8e3132436c91f2876247208dc57f0236153238cc9db28762772305cdad1979131e0b1854b00a616dc2da871706cb2ecca1d8bbe84cf1c7c38c407f905642b433285d1084211dc9f18fd120e212840f090010c3201fc0fe87d504cd014e1b284c70c621bb42a5860b22b222ac7c088b110e222cc85690a102fa122c267827f28761aac308886d00a61b345b2405389161c7c1318053298e2b0a029c05320b121b65b089ff168e22e456846ab9fa23edc5cd460b8a9605f413f8717146d131e1b2854b0dda428413f84c702fa2d841318b32898f1c5c2a5827f0e3e18c4263817d0c16098c355902d16811aae4558f8120261a3c59a460b96de182c5b144c78a961bb4850817d07ca18c421086670e2e1dbc3a2827f0ba2422c8ac8afb116642b4415907103e619a435584c71f3a2d8c411c26316691aae13f86310dfe1bac355826313c62cf456183cb0d2a1b741858c048d572b245b5908104d20c2c33b950e8cd30fbc436436591d21aac1f2854b04fe18c438b86ef0dda293413183f50cd2296c51e910b04e60d940bf818127b24ddc57446ab8d56152c0b1827f0c622bac5a58b5b0cca153c2c4871f287616e45388865084240b457d8823116622ac856882b1f023f4480986170c7a128424d80e50a152d6e3188b4b04fe1c7c305c68f0c152d2e38b8a6c95d72ddc2a546ab8a9609fc31887170dda19a65368a630af623448508a5e8a97058c13f86310e2e19a42d7854b15d61aac5e44aeb82c619a42d78ad6959f0fdc59c454b82c619a42db85af1756058c33485b50b5e152c00a8bb695972d2c1318b7e8cd3152c3348a648d9b15ec46846698a9609fc31887170d9a1a4452683f50cd229b2366c1630b4e16ac2a58a3d14c2005453146ab8e3e0cc22a5c6ab04fe152c1318b388d5709fc366854b04c6058c2d58b3504fe1aac131938f27662cca355c63104fe149c8ac88ab10b23e047d486ab1563098c56146ab8d221aaa468c421205a44d48b34719a276498a366c71704fe1b7c2a5c7170a962f242a58ab102c61c5c2d585a7159e23443668acb15d51b360b185a70b561c6438b86ed0d9a4e3c5d946cd87f609cc5f48beb0196403c94090752512111c12284710c5e1b3427848d18a96058c2d5871717662d6c29388d10c612d6e2a581630b4e2d5e38b8bbe959f058c2d385ab0a4e18c438b8acf170e2e349c78b7b11a31bfc37690752512183c2bc88d08a97058c13f871f0c62152c5ab85ab0b4e4564458887116c6269c5b24b5796ce152e13f8ab102c61c7c31886ff0a962d5c9c28273077e0d940ba81791306430c45988b1215a21044388b5b176e1bfc37786ed0dd24f649bb913c96b716c4292937b175649cc9c78b9c96af2ac456b854b8c621bfc8ac88b310562d5c5ad854b13b12d6e0b185ab16ae2b4c0b185ab04fe18c48ac88ab16ae1bfc19f871f0e8a149ca9688b3215a21dc45888711f022d6c56d8b570c62456445588590e321a647d8935d15a12d6e332871f0d12184457d92530d661ac493192c7269a1ce420f823701d615fc1ba850729be0e4a5abc27f0c6245644558f8110b222c443888b310ee1c7c37f87450a4e54b40b185ab0cca4db49d984750c7a404c5ab86110d661ce417a8375201e2cd25abcb47271e4d445d74b479742519c5cc4afba8122bce84f902c95632bcc0b1863115f6169c5584afb84fe2bcc0b1871f0c622bec5a385ab22b222c44388b35134e2cda5a3caf3156218c257dc27f15e618c434883f50cd12ac6558915895e7058c38b8ab70b56169c5d98bbf168209fc38f9049117e21c44d34ab78e2e2f22558c8ab1f0229e68248b3890db0fd459846698e3e182eaa49012871f0fd4a84438797062e1c308856686cf3e04824435d8cda0fd41e9909086635524148c69129d10a3630893f8802b1a9c38c86ed0dd250e4944844720ea160c2c2860d15d2092400a93250c5e147406284f0851712049a8421d8522038c145416384fe1c7c334828d0ee61a44347821d22a20cc40b186ed21422d2c9c78ac6851b18c4aa48668843b09fc33486310dfe0874a7b86890c22536c8ae837520bd0876376833121420874334827f0e3e4544374828d0ee622fc5e2953d176d0a3637681630662428413f86690e3e454434786910519087610e835d0dda058c19890a104fe098c334871f22a21bfc3188665236a0fd45b3938515ad08760b186ed0662428413f86690e3e454410e889d1f021dcc824868f051b2eac9c78ad6843b1bb419890a104fe19a438f91510dfe18c433287190dd221b439b873b0c1e0a3420d92bf16be04b41b3869107ea41241a188c1117e0efc8568841101217740f98369023215243728387043a182a1b3d27515ad0a3613f838f0c62186430b860f1446058c3348665066212540cf871f0e8a1bfc55b85d7051a3ac41b38dd50a7e29e2146c035066209fc334871f22a21bb40b190a1130a0e3c24a819f0b0a2bec5588af301d603941464ab1806a0cc413f86690e3e45443768163214226141c7819f26160384146c6ed0662428413f82630cd21c7c8a886ff0c6219943749159236a22cc45583e50fda3e043b9863f0d1e0a34558915716cd2bee3cd87cd106a) (ReplayFast.packedGroup 6 0x722196c007007600e41b742cb800e0ccca5a9064858f001c034803b0072019c9af427f84163fbc30692db0c0d09be0038333296a128a08dc72b0d3a20bc13786068137083c4f18053879650f2008c68d0cbe1d5445987f105ee220c8ca8566800f18c4003827f0022046c390857b00a6026c8ac88b1115621c442c926304ba09863c38a6884bb16a48e2409b84fe18c438b809b04ba18445eb425d80a609fc008811b000e18c438b86ff0a4a15ec3908737113a20dc45290ad1fa2227c81b8a6d174a16a42ad84312756162c5d984750d4650b2029c25d04fe00442bd8721000e18c437690a100a650d44688c2484bb18c413f80110af62adc33280070e421bfc8ad92630f0e2f1208dc63104fe004408d80070f0e09741ff88e30c221daa12ec7fb000d046e374871704fe001c0f0869d0ae9026e3c38006802b12041d340118136001c21b8787002a09fc31887170dfe1bb4471865d0d1a078457d811b00a60be485091b100222cc47e088e1166900463a1868d0c221974391820f12b6255c5b38b630a4e456451487192a5a22cc458825d04c210741968877108221c4008857f1ddd046e32e8611108a1aca04dc007086e1e1c00a827f0c621bfc37682c70cca456445988b1115642b441587f1108221c442c841f013626344c48b3d0e461a744d39485175e29a434993ab016e2f148508ba10f0610842a5944f08ee41a408d860f0c32140480c82ca81370b1c37f863104fe456445990ad1156216421b8015000e1bb4308868d15f6026c2b3934d05ea07cc34e805323625214850836515462a7c9d58a3486cb09b41ea8fc8858f001c3c3801504fe18c438b833f0dfe2f5c4cd8b41132e1974308868d0e460d945e487470a4e23a49c886b324ee10744448885071a21a4a1f87ef0ba6176c196837706ea0b1c45182610fa123a638b8bd7057a001c17a90dd22ae1dfc47443659d964fdc1b248e98e2e001c8ab83ff14da0f5413682bd04fe18c49c48ba5202e1a0c82082b71766442425685ad209910de0038787086e185c13f443796ae0054003827f0c621bfc3768bbb15f623a45cd90a1176e456445588590d3a10da474cbbb01362a82471c8e31679185e30b8b64802b0054003827f0f0e190459e8adb25ce238e1078b6a8c2f083c59b4015800e09fc38b801515be07849738bbe83c32dbc1078b40802b0054318827f15f6001c37686e91f82185c10791c316ce42845b0401584fe18c4308865d0ba20cfc37f9159116642b42ed81e1000e09fc37488e3041e2cd45618b3728f60052471c0070d3a1ba447192f50aea2b22471c0070dd2238c8e18b65002a2d8a471c6ed0dd22b4ca088ad483c321dc3a1868b08fe159c358887d04fa08dc2828fc703c1185e30b878715f62b6a470c25f1451185e56890a115ad107e20f86170bb12116422888690db41cc86144c38ba2130c442828d8d160a32405c41b0d551f5634a92b08a3719dc84444c38e92535a0fec59b090a130c265851b06b5078611b827d03c207f22bfc57f288e1d0238cc66524464562375c66515651aae33a8519098712142cd84c28a972bcc7e8450b8796283a263c20f16a5128ea059156892f195c26144379866405a1c3c72122490cc607882d729250cae0dc8436800f001c13f81e380b62d0a0e6c20f1691058e1078b3280a7014c13f8b33041e2d82029c71700a62e9204dc6110d1a0bdc2b34053800e2e9c3fd80530c62199437f83ff07fa026c52f816321de2e620b1c6ed0dd2504204dc3ff00a61a7413f8a5f173616a4888405384fe18c43fd83ff00a62e6c52f8b33025e1494390857b22b222cc45890ad109621c4355855f0c1e10c441740538c6209fc3fd83fd173a0ffc0298665067e1bfca1d9159116622c485687f110ee21c452f8b9912ee25cc5998ad10d261c8c3c38ba10c22159caa086b124c6140c8c7934d01d60be4195908480a70f9400387fb174d001e04d800702c6152c3768053214216dc5cc409b800e058c2a586ed00a642842da943b1735001e13f84c70c6219940b180530b6e16d42a5871f067e1bfc210902d15f622cc45888ab215a20ac42088711f023f4483886170c3200cc198809b039a404c31e84a10936039428590a3106a001c3ea81fd20d250ec47141cd82c6014c2a585b70b6a067c2c483f70b25026e37f827f0e3e131c3188421205a22c44208871066222cc856907100663f4430c8617116a1f144558f8110562bec0e682bd0cca058c2a586ed00a642842db819f0e8a174438b833f0dde1bac38c84750c7a166480983e507e206ac0d983f71282125c251809b0f3a1e64454880b0fa60e4c39d8a01013a07f40f1908d0a7a06641df910b070e1b7454d409b8132026c4fb915713ad125e24b90a301ae497c87c88e88e3300cc250849b01ca142c41a87d52146001c0fe809d11c10cc62bf873b02aa15320e6c27f098e058c02985b70a961c7c0e6848b066240b44558f8105222b4a198c54b039a122c13f84c70c62058c3768053214216dc38f833115c5073613f84c70c62058c2a586ed00a642842db85b50e3e45644558f8105220734572943b15c5073613f871f00a6131c31881630dda152c2cc915911563e0414888b110e22104459882b215a199485085b70b6a0cfc37f842115f63f44838860f0c2e18640198719023621b40e684a30936)))) (q (q (ReplayFast.packedGroup 6 0xd2c72a49079caa3c5c0d28e0691e738ec74785d71d0123960ac8da4919b1cb491745e193261784465c959041e24e2464c953041e25c22f0c5e10fdf0ff43fd431987b20c62363c6650cda242235fc95312660e2c4e345e192aa016c4e444ed8e162af2274d1171f6d12c619287130cd612c225ac1a5033512c61e2912288531c54a19431984d21a0497f42e7809a012432b864f05e50b8604688f10b6223ba046c5b50b6e26c201fc045008228ec6ff8d0b007e023425a8c7d09d20b9c33a867b1fde17fc6f98e3106323814141890f12160b842eb8e290962388218cc0f129750b9e01f8a3b063219c417384291c5201146ff84e9007e0c643388fef1be612d463e8499120e26a414185d71c0a1b047184429808a37fc274803f063219c47f78df3096a31f451d84630d8e1afc2148e051c62388414185d712150c660208d0b14760c6471480f316910c6618c8e3105c21fba18cc4ed09d212d463e808d007e010468580451bfe09242f085e31c4237cc24c89070506381407883188fdf13a425a8c7d121e26b404e88e489db13a425a8c7d008a37fc51d8fef0bfe37cc71882e1137a26b42eb84ed08523882274c4b518fa00fc0228dff14761a0c33b85ff1c6213a423184ed1c520b844d644e9807e19f433b86830082342c51d84291c4213a471480f3168d13a651d80451bfe00fc33b85ff1c621a0c25a8c7d05c212644d644b5811a00fc0208d0b008a37fc51d92c909d238a43f78683055a19dc33e8df30bfe38c417084b513791fbe02080831a1513b623184611c52126471044db956e074a046c0451bfe010468582d71c0a00fc3258a3b184217fc718808d0dba19d43388fef23fa37cc63e8283121612d62eb82e79c42023e2308428811b28ec0228dff0bfe38c40208d0b05ae381401f898d0d5e38a4079846309d2148425a8e2e807f010468580451bfe28ec01f80f101e638a404682e505ce030470f85ff1c621b443fd82e1167a27141fb88f2811b0104685803f01e638a40768c7d01e2381403780451bfe28ec115807b03d618042ff8df3056a38c4368828305c2243a01fc0411a1601146ff8a3b184200fc04682dd03d6023c11542e18fde1abc702408f947601146ff85ff1c6230840208d0b007e023427684e91c52091470286d10d5e2632046c0d1011a023c7f8403f8082342c0228dff147600fc61082e105ae0b941738c2305ba381470f8659019e11d42ff84131c622d2c46586d109f6118c224860304521fec26d88cd0b92485a26dca3b09b6250446483eb26ee05d44b044db8082011c26d868f106223043b988070e4e2542465ca3b082600fc46582290ff6253401589c507d605d44b64b4b8d5e38a42e18e2e8fdf1aa40228dff0082342c16b82450fdd2d262318b4789d21482579c2c105fd2bae5708ae987e22b22571c327000e0d82566c74b0ea20f7a43ac29522a91bae2d586ea843f199c43a4131843e04c20eac1d5156f1ee417f4aaf82c24cea54dd2fd01552a361bc8ac2951703d40b6940485b303c416c931c94e30fac5644a37930e31244824a2987620f7a4eec1c52339265e4cb8bd883c7078c5ee450b96e2142c5ef49db85da102a4ebcb7107ce2d0a4d3c86911623e2a182c23d01ce0c124cdc16103b5265e57082f71559262623d847f173125de56b82f7154521ee324887a919f0f3c1e988ce92e711b409a495b8a5a48aa4abca99013a27ca2a6c6e90dda153247fcf791aae134c7b848a38a1e13c241fc48b114513ce34c804f0092120427948078d1e20fa295c69d0e5650e218dd059063514a601d88fe86ef19f4104931083ef0ddc5ec81f70a5614a22a6c04b009e15da295c5b728762eba294c95714d107de4ab837717b22eec2da8a68833b1bd49b14099a05a2e8204bc11d083a22d43e2819d012e02640cc88b1108222cc856870b0cd610845579071226e153411d845f03ee14a4295815b1f7d1d5634190668a6b10b495f850f279e020c27843778ff60ddc1ff8b6a86ef2dac3fd837714d21e144ad8b3d20961cac0c0817f076e0ec435183e517aa2f5c3aa8bbb131e262c504812f100e385458e83d30a6a2a9a3aac3b709161d3c2ca91830cb61bf437f80070eaa22c44008a092a562c724adc6a307fa14bc3968f970b7e170c0bf8573275a15b21bbc3770f0a2f5a1bbc37714d114d63a780070dfa14d4945802a86ef1fec5d78b3d07fa16cc5dd8adb0e5a02dc50483b1076e44241bb8bd5000e2c741cd83d1071634c24abc17d16d5138e2318ff50a42138c32c491f8d021db248ec3c722d523a679f8db30a823d1a13fc20704fd1a4e3488692918b1c94462463f8c7e0a3a470c66d07a61d5a468c09d277e22d245dc3eb288122960c78cba91471a8c27c4889915621649cd48858a5a4262441c3250e1a550a422c0070e9e1244a2b480f8a4a1c9437347db8cda1f6a3f8c5272295031e24680c709f11fbe078831c8fa3203c1d647198dc21b5436d86e3117511e612f847886cf0d9c4554717a05a427c83846939f8a1a4c36c923e8d27404c3698fc48c630fac90546198cbe1d5a2e9c72724f515fe306860708264c8a280c00706e20db4126918089471d9c8c286b2886f14b42d3872522810d4e389811d06a510763359126874f0f5419991bf25da441a1c6d1611f0509be1ea826e86ef1d3ca0a43658116) (ReplayFast.packedGroup 6 0xdc003831d00ce0194034806b0d1a0bdc359853d0c1e4fac430457d8a7e3e4c3c790b30eae1c044a744c38a7e00dc01d803d0cb613dc363438f807600f401b84f70ce214fc3808bd486eb1fb4459875e858f0b1c01bc31d1342264c29f802d122e0dd41c784c305ea0bdc32f89230e0e00dc01d8905056215f41df867d0eae261c458861110e2215c49c438f86ea248c1c7802d1332245c4ac89390cbe17861f391d48b3f34cc1608ec086eb0dd44c544c386ea262c29f8923005a264c48b865f0e1a00b400b80690d1a08ac49c838b0e4649dc23ec60f27d50dd6491831d134214fc23e8375130d11f6261860f0baa11f44ac86cb0d7a15f448289a7146d15f601b803b218111f6395847c89871cac016801700d2130a23ec665005a245c23e91d48a7f0e3c4cc44c3845642ba214c525121d107e32e84c2873f1d1c323438f863a1e144d0432d8d32145493f431d93261c7c1cf88c110ee00b40328069065a0c7420f8429069e1a4401d898b130e197430886b305ee24141c793d72056248c4ac83bf09950e7e1cf834e8a7b00ec01e93d10be6196c9ab432d865a1e244cc44cb864a490220fc32d13310e3e016806500d20f6c18e93d6865b1c2c1a78939071e0cb21e7c11d1cc90e461f78390873f412449c439184be1a4a1bac67106e90cb649c898b005a0cb448b4375807600f4a01434f805a245a196c34f06ea0cb44994375a092264c45e878f205a22fc400803d2a561aac46f434f869e1c9c385802d122e260c49183f5064648a21a7c34f000e1c9c385802d007200ec48b895907ea52947d088bd077e52821a7c32907d61c9c385922913050cb6131899286333ffc7d3421da01254d20fdc6890d6501fe3379068805b0d3c18c84cb0cda17844c987010e3e0af4016807f118e0cb449a83c904b652fc45988b1215a1fb4438841f03f60dd449e821d12961a2430892630e72159c0ae870e86eb17443a286cd0a964ee44a2860f20ea24fa10ec701006e00f47fe893f0dd61aac4a341fb883e21c412d871f0e8a0c940fd90d3072250fc10e8c3c865b01fc1a784cb0bc20c644c9871f006e00f413982c712423e2c0fd88b30e2e42b449e8c490c221a844a58fd51ffa251c8a4893e80ff132c18c806700ca01a4035807f119e01fc163831909960f4c4c985e104c6235203fc5e10e8a0c644c9871f09960d3c2e8839f04c61c0415e90c3116622c41e7832d211a148c292852706ea0b1c4b289672876257c347807f214225721bac3191326178438f834f0ba21d14265839f12450cb64c98389069e0c642f090c31162210445990ad0e8a1c7c26585d1073e19b43808037007a1b941908375065a4734848892f0d1e249c7fe927312490f3e4c9834f0632178486188b110e21d1438f84cb0ba20e7c2ea87010ea61ce439d937b0c1e0f3c84683210a760cb438d892921fe41d44959149124d14ee033806907410f3e0338039007a01a429e853b074236821cfcf8b079e0e2c191948c869f132c2f0831913261c0438f874500ce00f4034853f116221c42be839f0b3e2524496838b079e0d3c39d459f8afa00ec01e859f0be219c433d89230a7e22c443885e10632264c380871f0f1a232439d478d8632132c1e7806900ce15f41cf853f116620ac45885e113261c0438f8745007a15ec1a78945129624f483a893f2042234a1a7c80107160c8c93c834f0a8230da2cfc53f116221c418c89930e02178438f860f0e722324491857d8a7e22c443888b310ee0c64265866d0bc2264c380871f007600f419f8007058e167c27b85f30ce219ec30787390e6e0e242bc832d0df615f44b5895d0af61a24358896509fe4a244af457d82ba00b413188c7129615f434486b30e1f0bf4440459f9292083c4b4453f8632132c33689930e021d5c1df92d70632264c38084cb0cda1d5c033806500d201ac46744cb920a1e344c582690bc20c644c98701006e00ec01e86890cbe132c15a92ff05ea0efc30c88b310ee1acc30786110be2261a265c31913261a0c33e898715f625d218cc9930bc21c7c4cc859f0a7e1d14387892312ea241426583191306236439889588e1f26642cf85e125ae0f5c1ed89011205167e4cc853f12ea14fc2cf89930e1e168485f893924a2262a387c5d10bc2232c4d789310e1e4b5c1eb83bf12de096c26589bb0a4e253c3938a82899719fc01b803d0995232e46592d71245232e465892307ae2562465c5e104c624e22cfc429130d132e242859f099514fe29f8429130e264c210806900ce0e8403288cb1272083c473827b063e24341c5893392460b1c4ac490d806e00ec01e8ea519620a0c77148e78bc2108401b803b041e239c3449391120a0bd413486810569239e4b583191219232e3c6890511ce0b1c46548e7884201a403383a1124600ec01e81fb1d4a23261c589388d7f15047b3453f938e1c142f0871f0e8a019c01c8037007a01a44a988c9058e24cc1cf86bf11ce32c46308c150a7e150495048e7938e232416386bf00d2019c1cf8933007200f4473894d007200f479384990b923cba473c9c711920b1c35f806900ce0e7c4998951093200e447385c31b45254601c803d129b239c6d0494188f6216a1a6c38b06460d32163c333058d24061318900921f17448474285850a3a7a3fbc66b0fed242e37487809213197c3af434b9c6a)) (q (ReplayFast.packedGroup 6 0x1c8b74b579d5e3c841a48dbe96a74d4c4c54b4b81e201e25a4c36503151ab63568c6901d23172356c0e501c235e2147c09d0cc6096c23d93a310be218c41587ed20f2127c14786ad12592d1e026824900f123260ac88c895e7096caa24a19832a064c6bf42878a2e144c03c42858c961924024804f09f10a06955828505020a1c6554285850a324a48ac5a70b562862452c8a5190e398c0ca8d74914b22940c8891495d30fd44ec4ae3998a36d40c78e6c957b3d046da85411e912ade14385d78bae2a92559c0cb25852a0e1e38a828027004c992818a9507096c337839e85c70b8c272865894e31a642b644cb8786132a452c8a51b5528ee19a8214946f14bc40d49c9847a425a4e3c25f07de0eaa4e2c48f002d12be2578630937f32540c98e3e923332cc0c98e58922b35d40c98c6490fb065464148178d1a21e2407c09d023a31aa3d6c713064a203a334c6691fdd19ce52b88aa8cd31884a68463985020d14548445384d6114a2ecc2692a991756128824d0561141607c8299021b021c08644c382a2160484d806684fb184432e87030ba2246448a85d50d161e1457087450e3e130c56b847f1fda16ac4608a2320be42b443b887d02ba17642ed94ff03f6115c11b827d0a0a4b3a261c78515c217549fb8ad1263e2b542bd84c28bab17543c28ae08bab2b4c31c8ad70c2219cc56a85d527122b422eac71f0baa168449c850f1362106c95f890309e215e4a2c81bd0ae118e638f863315aa15ec4819435083624e4568450981d21cec39b88170a11163631e863929b904c63348a71158502e65d082f715a1003e2d7858c801741e449640098462003c3d680b90012002c09849bd89aa02fa25bc48b1f2e12dca4d49bb84960daa402c805117926c649c8819a57e1b1a17dc81927bd0be634688b3116221dc9f788710d620be417d87390e6e116c0ae9312935f11ec94d90f086eb19ac1e983751f1d26b617b93868907120c20c49a9805e00d466c8cb10e6a334a4d3c08503050b7e16f85ce8bbb19942ee90c2934319bc8f8449d805e00d423b866109fe12724ccc1d703b201e24c9c5b5025e451c4c9406980da01a24c9c5b51f71263639290e28bbb427c2ee48458d061d3c242859b241e25a22eec033006a1c242ee4017802e21124c5c017188d261e00b91b69307005ca9d4975802e54824b8c0172ab525be00b8faa92db005c9a3496b802e4dda456c017115925a600b93fa8a3b005c28e47b3802e1eca30ec0170c39259e00b923a92cb005c90b4961802e47b24afc01721b5257600b8c4484f3005c13c4417802e105a4acc0172089255600b903492a7005c8194951802e3f7a4a7c0171f7900ae00b802a80f3005c03c494d8ea21d3c0c3494b8d22223234bc69728c1124e049849291cf215c473889c90371d3440d494982760722164c45b05911fa634687e88fe31d1c3f8457d86fe15f2441c3c51105067637d819c8ccf199ca27428d8cba0a3231bc637200119ce3448672911b1c9444649478e162aca349c0910d250c7627f831c86071d4418143f987f22ba22bfc64f0afd251638291a0927f1c2c8b8493d8cce49b2469c70311a524e62d0938a926b1a2482e45f781b217da499c00722fd170600385c086d7001c1b54371800e0dc21b6c00706d91c6e003871a807f010c01f493183724a9a497c007188524b63a493c892571c0c9394929800e48e23f4c6630fd1249e3a39002924b19f49f849238e0e4c32490c72f2821245e0038f8c92271d0c9f1490f800e54c2486c3f92ab9241638991fa92071c0c88748958e1a2252398c7470e61240632594b691cf1c1c93548df8e0e477246cc74f0cb1235638f932891a71c7c99548cf800e495a465c661283d232611e930a801b06bc0a581050ab2003497240bb81760f4c1e88a90918f0d9c87848b787965112443c3d909752206397943890db08c48868af290c3323474584991d0520861eb84ba902f056c0ac873a8f1b1c7c92694cc8e1f38942698e288dd7069c0d18d0a8dcb013c0248e8d1a3e134c7444465a142121498f9133082a118c2328fe7099a173c34183628d8f143c87b84f11a521f62349c01704ee1872323c20f14d518d6087928f223115f615f8231001d159e1f083e307660dbe003836e886b03c488c80cf09020b4a05dd20713c100363d788210176003421a453f805e03643cb453d81961a9c1fd911e818f005c353872f088e183492a80c70452411486d813d0aed14ee018802f18b913de0b58ae2898716c4511438fa67a0b947d643818d1621dc41884ff227d0d3e43888090e460e2c42b83810c1e4f5218ec4770d16136209bc7c1026d0b1e16182c11da5079e6968d27057e351a035c023004e062a034c085272a497a033c151026500f640b90790f2622dc2c886350ebd00ee34082b1056e079c10b403986f64c0a01bcf55199a12647a8402d8e16440c9b64017858e00dc016891712b214ec49c853f002e00e401d8369077e21b48594017858e005c4b782c7005a005c489803d006e25a48bb8903007613dc338896b05ee1a3400385f30c1e14fc3808566802f00dc01e801722ee261a00bc037007600f400b84f7130d005e00b890480cb42cc8398f84802f130c29f83c9069e00b400b8069045615f4443806500ce42cc83c88b70eae1c041c789be80cf2524338894a80cb) (q (ReplayFast.packedGroup 6 0x282c4ff8a0d055e18449d98a07140a4fac3fd8377268a25a48148c8d052d11be30782af941627fc50684e914050a961be8008853727cc4ec89e1112a28320b2c7851cda4c3c0b2829b055e497c3fd877f0efa28a40038e3082cb17242df86a902ca1a0c39f93cf099a11ac1528e4b0e561fec16a857e854b133434193cf14821aa415a805780ae1d020b2c5750f0a16fc354816508e2478c3fd83b1054a45dc51442a58ff61a74395933f084e183401493151bf50a5e34e882f27d61fec999846f09e90a4e0218c8282cb1d343548165054a0a4c72586a50cb21fcc485887e831b11ac3e14165a25e05920b8c1a51ab105960b287850b7e161c0b8818d052e17b42cc887f830e1e061d887fa8bdb1bec379836f14520f7c3c0826d1c410a5e0c6874d0d3a0a5a0c6c16510fe15d43c2864b0cae0d2c2f6818d1217122c0a6418da636061c1ea821682cb39b42e581651af216fc743887f121615d43c2874d052e393c740818c82cb16fc2e58e8710fe242c2ba8e6d0f0a1d340b881651d023a1414b818c90ff11ac43f81650b0d15d603b8e60831b1e142e4874d1d1219f438d872b0ff64bd42ba84e7031a13d47144e89856a17649f54e8780c6017c2c34e858d4a1dfc3518ffa9d0305f44b48e8107be3a0e19a836e92171e143a6864b0c9e0d2c74085ed0e361cac2ba94788bdb193c32590cb0bda28a44854e8182fa25a410383de90ff172c2e48e6d0b7e11ac43f933f229a109c3e18599205e3bcc2cc90cb0cfa1e14514806b29223fea736c07100da161a6d0c7c11b421e6a651c035005e328a730c0730b0d393e0b89375269d392e2b089c10b0d38c63a687810cb212147184dfba68a37ea714d12f1c5220ba71fc2a5216d35e6352877f0d464cbc7fd4c899af206546444db7939a331e52d83cb14d931be6378cc7031e36da634c191032631a271dca0b25b2278271bc4812659359e63d818f1acd2d2e1258b4a858f0b1c0f34e3587860f445b74cdb831e336a100c0a701520802718c4e7076253ba714d3eb089200a41154e259d2a33a40c98f4c9b5b3a547a681911bb1360672486af1ccd3236325918a8c931924a694c6b98d632346be4c6ba776064c0c88c6a991b47246464c9187fe0722155ce6f1b020654648414da25e1d020a5c14d02950a5e14b82aa8e831d349f5882f1b5a3fc239fc68309911b4e39f86d30e8131660c78c589c43192415a4e19a65e072265eccbd1551382e13e8ad89c0b0fc48544cbd952e083c54c47e3997a2aa21bfc6a505d90ab67038f0f06fe3afa050c2ad01410d2e32587e2868b0d2c6b68d71068a35ca692c165265d0d261a48d789a333a3468c84d71d0d0d2672c83491c753346023804500823492633c031006a00bc63340e181c23812641c0471905052e0a58d5b029e35c2651ccd11945377602280431bb937d60228df481c3039c0704e0581c203ac0718c889bff392c72981b11bbd37ee01193ca9a5328f417b8a34994b32946944d959b2a08e41208eb49bf337e478e8e1906fa3b426fccdf91c160de46fd4df986f60dfc7614df386f60dfc71f4d7f9afe34626e2c031006a371224bc64d092d33ee0218cfa9b43010c6d04deb89ae3caa695c0e71a5536d66da8d7885a70b4c18b4d2f86f23772658ccb11a55075607381d4829b054c0a64ca5994a34bc0d48e0499b308dc11e8e34996303ac6584cd199b21abc6684c5198a2115422e8f029bd308e41208ea09b6b35bc3578d809b67391c3578e609b5b104c2244da38a7e1eac9244da1808e01146fc4cfb808a010467d4d959d4e08ec79b48e580862392026c04d048a01e21a5c34b068e0d2471b4d859a66068c67f4cfd80823422652cd2f19f923960208cf8872f09041cb4685970623920c6c08b038e0632150c2a10d09052e0aa8153029637825a5c0491695314678484591dfd1f5e7ee87d70805038662880e101d23292628cc8101ca393a06ccc511a1e036464040db81b6361407280df1899361664480d91a31036e07080e901b6315a6bfcde9035e3a32697c1a1034a34ba0a6c159029a35726bac401039135a602480ed00f134ae910921f1a55358e52d83eb14dd34b6125825106dd2e1e2aa8b869a53343c6ef81af1ca5314607080db18a1349e535861114cd0cde19a83370f6625ac20c4cf3800e3f3a669c0b9153932f617b8adc997735e46b181a119e5311e0a98c46996709d486f82ec9963037468c4c95992a2a7427f8a9e992b1aa417b80b909fe2b4a649c04f08c201e2641c0411a0931f606e80e3189931960d481a11c6131860d481a11ad131260d08c7c988f055c0a58dea988b05340ad8d64872f117c1cb4c43838a412a61ec13115c130de61b8ee7046e3a9a61bc239047a3a723e0c7c1186e08fc1188ec4986f1f0475b82351dd51f061198241047a3af21c9c24128a10b5e16b8245045500e60a5837b00721f041c949938e4a264a0cec33b033930ce27f8c1480130b04004400d89ae00320e0c1c124093096118823d1be918e66d18daf1b0a18e46ca4a2f84c628ba40bc25f102d30861078a0a982b230424dc66110ee20ac24d93c10d6130164a9901697db09a45f5c67d0cb1174e7d48f8106520fac2e94be98d423fe25c6c24b053a0c7a5c3c45f04821cd40ef4b8382ae056c0ae8d7096f7298c53785a714c92dde082932096b7) (ReplayFast.packedGroup 6 0x63c65549fb9ace37b24f5c9fb145e27aa62acbd5167a0e2c58e487f90fe3472323ca4d0c8e296a519c1e316ce2ce41318bc68f7332746c7818f1c890c1618280e70f710cbe1978a328fab1cbc3ea4c4f98aa0afc1618c4e98ab326462a435186a233c2724c6b92719391e3618658811f46240474e338d3213e2718cb3507162c52714cbcd08422e82710c049009e13c2700c31307c50c3e186830f00f10c4e188831300f137f61f88b6e8fef1fdc45e4dfb8d324f142774de987620722060c69b0182472a6edc3eb1669226681c8759115621647c088989bb31c2c4d58b389b972dac1f78ada9b770084a8b4905864624126d9c6a128f1287e26a84d11a2d0b4616882db0cb128769d8861f1c5e06846ab42f18cbe0bc448442d3862e0b4c7d649f78262265a19bc33721fd279e50f8a1d13ee098c4f34c3d84aa4d3a4ebc13113ae30f26c0c959280108ee11d82410f820dcc74c4d7f89023bca6bcd09d09e135d638090909adf043c9004d59a46e4ed23f7c1750fdd1b0612290288d0b054c34242a18d820a824dec5ad2375037e06f89bc935b198c4d644658b36119229fc0410a7d354611e8de8988b054c62240158d32005231ac1c30c69257633092688f2319bc3c8473d8cf21cf22eec3b712b9128e38a84a2812f177404b48398e8a20e2695c21126b121b6022886c95d71c0c8eb49838e5e260a4bac00712e90fe61fc93b10356069470e461f834a06a468443f98c3e3a4a1f6caeb07f20fb45b84d2583924da4087802a8f630f6c0414017809e159400b40bf81ba02fc17fc7b105fd34363a583d927fd33c685a84f08ad315a40e44cdf8ea246e2000c00125a9336e1bd83791bf932661608c9899b31f0495c8de89997195c0f88958908f134426a8cf08bb7211c2ed4a2b9ef2339c24c8f668473336471982391c8d289e317806f0492288673b80d09437336c6e54915944e245450d85b11441289e5138a2b0b4a287a603cc07199616ac2d38bf499972fec2d88c0083f7405480d81fa8f731ee40e94755a65a1d540414cbb99be1abc6744cb19d2e394c3578e8c81d332c407480e71e0d32c672980eb1d1932866d98e589727283c50285a714050c260808b92860f0c24183807883df366c6ed86af1ba107a60f4833d03de0aca641c1531b4d32067458dcf031e337a60bc18f182d31f68cd86b498ef19743318aa4913715fc10d41eb804207ac44d4c6f81e644625fecbfd24613196084818a89af135c7b54ab79e1a2adc6544c5f87c20f7c154836e912b08242fa4487912a3a520b8c17127b90b8e17188ae801b39fc00640d9890e036262cc47b0059315e42193b1034a359a006ce531c9a343c6b7800d1bbd135e26b8d50987713fc500490b997635fc0c7890a972743d403c4ab79dee3a7455b8f0094770f1c1e58aaa921731dc0d08c568fdf05e43efc339005517962f28e748bb307ac115448781ce31f2163c683056d0a6e6958cb083cf176403d82b481433c1405080dd1aa102ce1198ece8143121c7824057858e079c0508efc80474c3c2e485bf0536008c02b80b30116061c2bac183022e3e42059c6a30ada061a02bce6d0536015c3f7911880af008c35180571cda1aa414d8575063e1e142e591870ada1f7c05987fb0e56242c1d883fd000e31ac98d89d9045628444e680bb21ba3292485c6a3238644642b684f50c9612343a045e59996063c6dd429ba61e16fc2e480570ff6100401185e50b961e140b28c6b07fe071c1f286a30ada13d4325890b000e0a6a162cef7058a3942235ca3b08d6317c0c98d929477392464081951add242e351874d0f6a34940e4872b0e8117969b980830d4613d43ef848d0161008e9878d25004511365878b0b041e2c7a0b8cc6502e23432011ce6d0046113487c81c70ff5008e02b8e6d06b61aa42ba87850b9617242df860f08e218bc3fd869d0e56059463582af099a008c33d85e528d61d02226c5bf089a2364999882e91b34d14817444d80ae39b41ad86a90aea1e142e585c90b7e1d340e48c910efa059463588d90c1e11c431782af089a179426648d98b9635d42ba8e28890f389c7978ed91aa20a960a782a488d7063c0c88ca0889b133423584e70046062ca35934522e5008e2668023090e1132172cb4705ca040244acdd9031e33a23d4c7a91ca10aae63782aa91073be472481a51c0117862f089f290ff316467a47a99952063c6cc457f8afe0db239fcd811cdd15fe51d8368858b064c654416587620f820a6c9d305ee2762050c2c51d75015e98787850b7e3a1c02b857f02ca1d340a686a309024e9c87b87551c9e028402a87fb20821ea47f0825707ca21145c9829b0e7e078432f87012a6a21fc4558b1900a62c3a43fc7072a6a220c1e888b118762cc239fcb6d15ba2f6c44a8b1e829b17242df85751d0e15fc3418057014e05943a686a9029a478c395869d0ff61cfc43f84e70e8225c4242826b17d521fe2f285e709fa08023a0c74d09ce51e41ff81848e7f1a0c14a9005204e10040c3848511b105362bf86830b7e1724417814d2266125a2f6c7b306d915fe736925f00ad0a5e27e84f482d74acc01540a181420da202bc1650d5216fc2e4816b0d064f3c2668a41057211ac02b416b852e05ac897858688df2f6c5d1854b179d0a5e0b287850b9617242df8c6b08de15d47438e6d0d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a642cd8fd5115a09ac9ad403d807a2f6401e8b71007a2f0432f8b430e520ca438583a8807b00f45b5875b17750bc6087818a807b062401e8b650cbe0bc41c888bd0f1e3faa178c7250dbe1a9c9c7874f09160bc41e48b6117da2da457d8b6c85e31c2ca0d84fb1346013c344865f0c32528c45983e510ee1ad417a8eaa807b1a2401e83cb13561c9438582f0918b047401c42f18dbe506c27d89a3009e0f2c34494a307ca0bc417a8ab31076170c4b446df82623b621c8c6890dbd00f601e83cb169e3a7201ec725072253d49c786e100791fde38f872517151d5e5b3895b16d91b7e6dc8b668ba71c0439083251d62464a1c8c3cb07222b6c5e28dcb118a271a1c8c3cb0cbe1a241c894f515ad0ea61e58ea50c861f4201ec3cb0ba62f2c5d3852d135e00f436c83a88ba70f2c7758bc5173a1fdc80a43af879614b401e83aa83131b7c3c386df075e06245ef8bc9177e2fdc5d9929f110906261d781890ba62e545c78b890a163c0c5cb45d396ce2d9460d8b628313078c1e5875703122ea42e98b3683130f2c0c4895b0fff0fac59f4757875e28ca370c3eb16711b6e37086db0dc61ffc2c845d38b560ca41f58fc2875f24dc2e983af16e21d5c57c8b4d16ca2db45b18b6107ca1c9438085b10cd646d25a6c69b077e4dac1e44af996ca2d8475e8b62890b16c456243af8ba60ebc5b8848516c90ebe2e98b7116c22d941d7870b1b36231c59844858cea12142cd84650a3213249648b630b6223fa1d7c66b075e2db47678b628ba7174c5e08811966e098c5de45d383c620443ab85d2839b07345f747578d361d3c33a84850b3614647ea86dd099209c48aa805d1159174e39283cb0ba61a3c2d88757117719ac6f747578b620f2c5628ba28ba70f2c5cc866b207e22cc45888ab215a21042e9875716a238c4292892b09d225140038b4d0c1e106ca6847578e1622ec3ab946916a12b16403900923f120464088bff15fa2be41318ac497ff22e45e0493b87de323a263c4c717fd204649d8ad310222b82558cab115b924ee45c81e28dbf1b7c49bc1e117b51b7e30b86df126e2dac3f98b6d16622b24380893b116254d249dc7fb07ca1cac34e87010e4221c41a78b0f0af63edc00892630c1e2a648658b68926f1b7c64c83cb0ff60f94a8682f98ff60f9439592f50d3a197c59f893b158624dc390870104be475430c8b0b05f2001c307861102362cea781c1f90f2622d48fc4f01a9e607e277fcfa529ed3be6a7a8baa8eb72cf41f5950c8dbf1b7c3ad4eef879622623adcbc10eb62efa4d5c70b13562cda5a7c8ab0ba62cda3adcb65166e0fac3938b4e8dbf078c3ad8b6f0dbe2f6a3adc75b16d62d8c76aced520491d6e3ad83eb166a204681288bd0f1e473a3adc3cb0e4a20443ad4b4f879620462e988ab06523e6c3af475b87961c943ad8b4f0b6220423adc3cb0cbe1a2480a9091117a1b647c9878f0eb53bae39285a7232d3b8e33094b29db3405476ac8bd0f1e496a758c8ab10b222c43a1852d27e50dd629685a51d62221212cc25906e93b4689a8e649d9f16c41a14ecd8826124a711c5550aa6388a1a7c323069d3b1629685a51d8a4262765c3ef1c3d3b163c994c49d7b544481f4ebb99ce1da46624eb98d22250275bc17507f64d4495982e712a53ad638688c68fe322fc45e91a90fe1123e248848f05ce00aa759c70d086d0e0633083809d630c9438387ff8e921ffa755cab31076268c221896e9d4f0fbca7589c69d4b1d0c385852520c6473a750c701252647e274fc22912b13a360658e8c9d3b0f2c4844e9987b2247a647cc8f22393a363538307239513ce40f80f724be13cc18942d185a2101273ac0851a1a0d6a721cce11ba2063c7464ae390861da450cca1915c5387ea528c8f9f2a271a636cc6d1d26056479a4c6d9e163cd41828e9294332864647819118d909de13b833903e1368e0208da29c2f351478b8e171df23b34152c0dd054935461208038872b0e5483f423b9aa208ec75582371dd5379e3a7864b0c9e12149cc4ddd8aaa154c6f34d61988a311c6bd423b847e08ea3e1c031005e318a2eac23d047e3c621afc5d505620d7c1d1462b8c5a18ac03c446988d21f0a6aec64b0c9e1b421f6c3ed026229ba0abc15102ae05746ae4c8782a2055c6b042bf857e08c496743958c9a1944368401d9bba321c00e8de51cae39d47218e1f005e03941ca4e1f9c8608cc72b4d17808e010468b4c6198c233da624cc8f1892316a6a4cd491c3e068473d4e959fce0742632c08518c924be308892e912b19f444a4e8f81f23ae48aa82229d133cd47be87351ef5274674981911bad272e4ec89cb13a1326e3538bec98f303e492f4c4180e231024f8ccb518f20df464d439782ba0e5a4e8c9d107e627c2742c71b09cd3a0611482ec93fb091c2ec432f93fa0cbc5184e6f8e02479a730c7030e71306623d8c189ca70274727c12f18f53936552842115392a4634494f4878348241e08a909c970f0c58a442988522e7a30bc6171779391e1f589e29bdf1c2c94e4c2f820e356251dc66b0685274e05d8a0d15560f3459043c9879228ec54c83d316dd0f264f989d307922832125c24b185d366e56491f315bd359e0ba9393040e261a678cd1f035a37ba64ec6b91c8d0cde003852f066d27ae4f58bd49933238c5ea4b5d96ba083c5ca4a2f9b36) (ReplayFast.packedGroup 6 0x172c47441938b3a3e441448725091614949218add0af60bec28789391c42106c0c9890315b10bee3768ad121e62b6417d8dd3023a24444b488950412104480842fba68a3a1c9f0889512d109fe13f93da83fb0efc48f83c0839b2f1c107872116ba2c341e183250e0e1b84373400b807a1e1400541238f26230c403400b807a002c091878916d5048e0058b710016048c5488b7d171616ac77f90bc8247002c01e812316ca2d8c5b39025117e07345b6951d0ec621c4420867f28c907365b4887116da18447db4193a1421bec45688450412114c2fc9010824700f400581fd16ca16c43449025118220ac4188877039a2d8418e80470866224c24e84ff08ee19840cf849f012a50ac0c988c921923d2c0918f3483fb2df44b18b73170a2dfc292857b0b3a4d1487989691702008401286790e2a12ec9b0812907ba2c4444a811d27c2374a0e6c82b0b3a2dd423b84ff0722199c5c8400b807a1e140054039841e2f1a005c03d03c6002c01c8789177500e601c800b20f616c43c4902517aa22f41319037110a2d62005c03905f6002c0e681fd083e126a0fec6891df22ea20e6c0070d0209a41ed8e9b124a07341d48b9b176e20e45dc41cd8d122eaca7a8bf517c24e245f9403983c61e2464c82fb1022167425c81cd0d120cfc0cf85b10a4a32f41e3825b05fe19fc0fe841b204a546445f88bd1082212c4388f9307560eb436c8b3f0af615747db937b0a92186c01c42ff839a0f1c34490252a322304415902116650bee17d82fe82c7058c5d142ff8f12326217dc1e300160bfc17d83af176e4f7c2d58793118653dc5de43af8d1253d451942fb80160bfc17d8e4b075d0bee5928bf505f62fc2147c3c7051d0ea634485b1204a230445e882b206e22145ce847709fe0e443338bc285ff16740e682ff07ba0f04a8e84bb09960ea42148b9a875316c47a542ff8b160bfc85085232a3a0efc408871f0e92409445e8f9307520c94383851111210bfe0cf82ff102110a69fb8bb885ff1c7c131868104f61a2415e87490b62409446088bf105620c443b83a9064a10a438a8b330cc211dc27f889312ba137ca7f823f01ba0bfc2fb442988520a3459d458b8b3a5274265c6890e922c7c5de86db064a1c4c39290250a4a190c89044c58af650d224dcbb708fe16ac3448bbd154253dc46088bd1f2624b220fc5b1204a22f481b888514650ebe3448bb1159614b42d38db9117a40dc7c9858b162a19148b643a9963e098c585439189fe126a1bac71f0e4e2d520e6c8231761002e0e6800b15c22b4c34783ae8017002c13e81cd001641ec1f7878917aa1c7ca5288bd206e4f7c5e242fb8e3e1cc20e6c00b039a09f63c48bd8839b16740e683c30f120f9c0038b1c839b1e241ba8bd4801724d413e81cd00162b8449a83ae80170bec00583bf07863a6c0038b228017168400542fb87de0e4444682fb077e0f0c74d8007162d0e4633f8391077e0f0c74d800716310e461f7825f0eea20f444e83910e3e132c5db8b191f6e001ca328fca839b09f40e683a915ea2bf45768b09160613fc39085250b4a1c142bd88270e6244c484a8a8f158251dc58343a9926a107c1d4847b2746217c3c9882b1186131427f85ab0cce53dc24d8b04898b53c457743a996022bdc57893f70b6211dc27f8807182a2bfa0e6c9350e92097c26281cd0cc22ed45e583a908ee13fc9ef849b10bd131612f893507de131433086d507de2f1c5d585d3258e11dc61946d5a7da1b5449345d38cc20fbc2e984770dbe4b1c88e8c008dbf0fbc46088bd112e3e4c3718fd88ba72fec8628bf8898b0fbc5ce8b991736149c4c642fb9d4e0fbc12f894b05f62fd220fcae729ea2b9213ec27d03c50ea65d38bb517a613fc2e884c484fb24d413e951d077e2ac4144c3ef1d4e0a2470f872516a909f62ce83a9083e2b745688ad315aa09f423b84ff204a305456c43a98b3a0efc1e183a90976001c58d8b13163e4fdc58a441f8ba612e420f45d387de097c2e986db0e3e132c7718b128db71d245d18b1f177a14943308477064a1c4c39285b118961f9a2e9cb150f5a2ea220fc9c7102a1fb420f893b154255645cd441f9732556454f43e7877e0f1c48f8aa686eb372c38f8e1f15b5002e5ee8bb517822f2c1ba847f03f212e442f886300162ab21d7cad715a63c0456a437597822f2c591872106e90ea61df83c70976247c54e8a9f15522a2420f8aa48723301c7d142f984be0fbc92241898daa1b6a032c2711d0100f649b8189007a1e1c03282f9271e1c2c5b58b6516da54d43b588b10c1e184442093eb16d2251403d942485f31fcc032870b16d62d945988b6d16c254d457d84e911622da43078801023654ac0038b0e80cb185c03286a321ee10c49f2850f271e0ea40cf8c9900460be41078b39158614941c842f98b363032032c7f3079601941d483cb041e0be464c43a995ba2cfc1f3950c80cb2ef459b8ad500ca2e6a01ec03d03c50e4612f857b0ba61c841e583af23f224fc4588849113e21042af937b1f6e3544732403d831200f428a83a90722506c30c43918c321c2c3fb819f065a0e442188b6121e222c44558841109621c47c08b650a4a2db4564937b0af613a473294a5048223142af46198eae2d921d4c189007a145430c941b0751186645c8ab087532044519895b0ffe3baa1c8c5151c42)) (q (ReplayFast.packedGroup 6 0xf5c0038e9b0ea209b434084b9129e05d42e182071c42259a044c1f9011200f221eccad235639521e6d2dd18d50b9e1d890ce82d74acc4ac40898f121a7c0be875103c605ac2298317079a0c6c04482e6879b1a7c33f85a10a1e4e9c7f18083148102260f1869101120bfc1e68bbb086725045d043cd873610f417b8b3316262e6c5d1838b0b4e3ba2173c31706ea1d141cd841d16322f145518bb716722f1c53c892306461c1c1e68977117e22f47e5873d18563ba42a8889082d7078c3c4869f02fa0f64136868120823f94244848d260e10cc18d817507f60b9c0b5443383e61a7c3408fe508ea41043c4817d057a1a4403d84cb0a22216c21987fc8a23216c5de8b17166e0c8c383952e89972c645e28b39178e248c3078fcb21f64cfc304443d85ee1d1c04e8c13195614442d383cd162d0d765d383f516650c6e5708adb15aa2b5c60c8ad085ff2ab45508941153907e601e83cf002b00f40fc82ff06ba001c3c585151c42132c1d58015063605f45ef8bbf15562e945e4809d0b4e14b466790e10786217c3c9900f270a1fb446182f5077e18fc6dc431b97be0dd429a401587561a6428a84810cea00547fe8443087a10ac8c49365063514d61fd83e5177e2f6c56f869102fa2f242d3852d0ef622fc45e884b206e43845d2801508620e1a288c09d08f61fa21d5c699010643340444367978a2f0c80f8bc686bb00f40fc878b0a2a38841b3803d03f20bfc0f1878b0a2a388426583ab06ba2b744ad8ad486bb0dd43488511177a2a8459b870106b914462d3895b0f2a13ae1e98aa887571e2c28a8e2109960dd41d5869102fa0f1c59c8aa3178e0fd43368d7488a70fec065900f08a614f224ed0150939132e34c875104da0f5433b90411acd114e7bf82451872386217fc2ff03f200f4265878b0a2a05f4229839b0e8a2efc5908bdb16822f2456f838b0a5a169c8248c3f11be22fa265c2ff17bd114e7108366883b2c6459c838b178d0dd63928374863713d47f2831a8783222420e43af888600aa1d5c17d15ad0bfe0fc803d0f16145471082ff06cf05d429e8e9f20b10bfe01e81f905fe078c1d583670782114c3ac43678d3e41041b38b3687571c043868b2a86cf2b5458b8eb517350bfe0f1875d075e0d9c0be82ff11563e04265904915ad0d9e34f817d20820eac1b384cb94f22b1a1b3cad7178e0d9c8fc449d967a412456d449b8d521e2a229c8ab08673e04214cb3720922b5220fd049166d10461e88b2283f307e41f3c03d079f0ffc3fd43c787a62a8a1e1cadf07ea2d021e0c3d107a62a4a1c2c38521790ea61e88b16872345645e142ff85fe464c8808a9483f30e441e18391007a0ea41e08bb5178207e43c988b522b22f4c1d391f715590f061c8803d07520f1c1e78a9f17520f4c1e043cf88fe226434783d310b62a821e3d15707ca0fec1d685ab209e415a1d6cba912962b4a1c8c03d075a00f41c8817d17950e4601e83c707220f3c0be8bb6879f409445e878f02fa47dc55143c7875200f40be915707ca0e9c5db8bab17861c942d886650e1246d21e0d1010a5a1c942d38672875300f41e083a907872f7c5df8c1b17650f0601e83a907820f4458a8b23162e40e421b43c1807a0ea41e08bb516463b145e043c191322c547598ba887530ea41d683af87a205f458c43a987520eb60be8bc8875305f41c88bcb02fa0ea445e878f23f2464c59743ab917a1e3c81f8b9c875340945db439182fa2eaa192c66b17310bfe1e983d115290bee35082ee84ff4cb492f819380da386201ec03d0f0a05ee0bd8b6502f62dc401e8789001605ec17d819305fe0c943c4859d1f221bec379827e85ff00f4005817b05f6064c3c4832505f6064c3c482ff0b3a4bec18b8a9915922dac5b082f712ae32a2192cb6b16ce30645b040e581ca4e0a17dc2ff064a4e3c353808915322c3c5b083cd12ae0bec75d85a716cd0c963c4832485f7167417d8f90864b0c5c1ee8b6d15322b245878b6b0af60f3408e82f71dea0c9c6c942ff96ca0bfc3c48b710d02169c5b58b6d29ee15ec45f8a23108221c44508b6885ff0bfc921848b16cd0bfe5b887890fee32640989015064a0bfc25c4325917e21045b683cf161d0bc617894d485ff16745b3417b807a1e140bd403980722ce20bdc1e3007a1e2401e800b102205eca7a86891931062623d8a83078e0622144c1fd15b505ee3c4828902f62f12144c17b0f122f642ce8f910dda1e241f3848b17aa1c7c765828905f616747c886ed0f122f541f3871f1d961bcc37d827f15b50a269218ada8327001c33f84810b42143c49c93cf1d361ec474a88a282f7064c51986a90b3a3e4425c86fb0de60bfc0bd827f17822b541ba832482f7167425c82ff25f605ec7c886f30df61aa413f86a90b3a12e418b8537268a0a244cb8aad27022e9a144c4b90e4a0c94144427f8d4e268c027827f12d10c961f794a51d9623041df83c7215a12ec5548e4d24a62a9217fc59d09724d1433f850f12724f3ca8e8535084a1ec40e8428983fa246c33c936083fb382c56e419383262edc2ce848b1f221bb40fe82fb24862f041448ad4839b3eec5e14193832614940e641938b3a3e4437681fd25ba122c292874905f61a04921819317ba2c8c57087210af60c9408e92c515d6204ca728bd285f74b742ce83dd2a3a12ec97d84eb18d6) (ReplayFast.packedGroup 6 0x1e2c3b4857125f60d941fd925f01ee40ac03d92e300de01c41f2808525ba170c0cf857312ca148c1bb862f03c6111c0f781fd0b560d9c0fd8bc483fb2eb45d88bab175e4e245cc41ef83c607f470b81ef04fe2cf460890e287272ed413e84ff174d0d96975833d8e5e0b460428728846b152409c80890b8e1e2c2df85c30ed20b4411a804b027a3ecc24681c5038605e4959895f067a51d44b58ff2867b04e43c592b302f234945718089067a4cfc7f984f122160c5c2358997082216ac1b2433da56625ac7f984190cae0ef211ad2dd0a9204e43c585bf011215c416887650ed2170c2e38ae3091a05d40bc833d07f6071c1dc84330e5e0ae403d8cfb04f6036c1cd814b011215c499f8c6702721e2c571804f033e25941bb92db0556117411a879b0f9a074c22387090aa204741c98d770932317211ac241046a26fc21e457d97ca2f8c3bc8be688670c5c2358997082216ac2238365992a2eba19ec571256625aa168c1390f161d843b4874b0b86171c04482d1027a3ecc57181c503861e84452833d0ad613c40f18a330b5610ca168c1390f161d843b287690b7e171c2be81390f1602243a5872f0f4215c402785730e5251e420b836505a219222bed2dd02721e2c3b087650ed21d2c2e380890e1a1cbc6d9454982721b7a0efc1df1cb5115668786af1a41077e0aa81591af5028e22a845d1ec9007603d90b12019001613d81390112153c0cf82b501c239e403d82091ff64afc9718c6702961d6400286db13e200740e9818f0f9a36f46cb8d8d0afa3592002c14b0a92077c4288045008600143d180a318e11d666fc86da83bf052c22d854903be213c3dd823184621d646c882331b0d1d664478c73031e377a118c23d184a08c44478d888eaf115c22f8f608ccf199c77a4747806200d46e441ef83de0644658473d82f205d49b492b322c600ac398c4451fe519ce3398e688e531e844b2813d03151c362028317114a27dc2354709962a2c8c2d58b188dcf275c452448382ea4da49598d2512be25ac24146e38086010468046df8b421e2a36dcb4116722cd444c8b428a7701140208d22803b00746f98d2f1bc112362468c6919110e4e29d86d9068e0e4c62e8ceb0f4a525236cc87d1ae11b566af818f18e9199e7898e131a820a94764448d9b5e199c24646b382422ab2339cdb1031e3302333c18f197d1976351933d1f2e122c0e385c309e9190e4e88f4a827304e4044869d290a113231fce5f031e32e209cc785027118263b68c6b0dde17e604283bd0315176e5b6838b166104e609c81c50ff5174e5d1838b1665162e72d8da5031e32d22a8c39b0112153c0cf8a19087a036c08e8d7319de36c46d7868509aa116c71888528a7b38c45d841398a7a022439687fb07fe0f7c71a8139038e1544042858b0b7e4e822c5c72d0ae623343f045518e5a04e471a83df073631ac50c843d0b7e170c2b988cd023a148c20e89371ae633bc6318db11b5e0f0422d87f8827304ac09483270271152622d85808a7b1fec1ff844d0ff60ffc3c283df1c6a4b7c2e393a08a6b0374436452d84da1a043248c8d0cb114467188b28899703dc43a84c0891b3a2c3b48e6689131a6c9b54453824642f2044c3e7011110ce6ed8b6288531a4456943c387862f7a208c97717890ebe1fa8b38875b38d458783cb16410dd632e85da86bb01240278e3285ff10445ef41cd839a2e7213fcbaf162a2ec47c38bac83fb2c645e28bc71f0e2f0a0e6caa3039a2c620fdcbab09fe2e720c9c35d15a1048654b83f51511022601e81f90112064c090817d0f12078c0fd827f097610a434481fb02420dd43b988bf117a21c481b81fd07f6442c3778e9b05fe2c645e38b391f96215a0fec8bd206e230443b8429097631dc34481fb03fa0eb435991c51f950eb617b83ad12ed09fe2d085c725f64b7450c419383f21e2401e8089024205f40f1819307620ed40dc876903f609fc78583171872091435082f284ff0bd417d84290d1207ec1ba8773117a40dc45f88710fc625dc1d790bd1c6107ee13f81fa88532eec5e28c1b175d09fe2d585a71751064e01e83b103f20224090827f0106064c1ad43af875a0bdc9bd8ad4875b42f454f427f83c607e401e808902fa1da496e827e85ff26247c1427f87360b14571827f180d0b166d38e5d031e32da13fce310b561072090c3d902fa078c96e820b02420fec88586ef1d3609fc50c88a503f616ac3b894f5175104861ec826d25ba05f410581e30f1204841ba83d91d361bbca3a83e5058a10a4a5287770b622b4a162c8bf117a21c481b82c5217a0eb2090c1210635082e1ec85c70376247c377947482431a44340939303e60dd4105827f07ca529445f880110e20484162c41d176e4dec5e3420b8d220dd434082b7143227049978c2707ca529445f8801024207eea738baa824326242884089807a07e4044817d07ae4e1422981e303f61e240038e9b06361a4421982ff024107ee2e381bb0965048601e81f907ae4e14487807b02f20dd43c48317000e3a6c97d817d08d60b1495d92ed24c2170c02f80e103f63fdc95986510cae048427741fb8292017c03980750d2210cc26783e5038e529467d84f103a2230445e812110ee40dc105862f18ee314465187c103f61ad47e593a32705048609083ae85ff25dc17b82fe88672eec2198bc488a7))) (q (q (ReplayFast.packedGroup 6 0x2ae0dd81b7015615ca0c5c6e90dda15ca091c1bb0fde458a01bc18b006e000409c878b097602242e58123257e06dc2b841238316000409c80890b9617340e981231c42410c22380c7225615c473984f083a7022483a812387363c9c0268dd70d7e3dea08fc4cd12a60802081c1390112153c0cf841d03c614f40268f791bae3dec71790bd020a116c09184c281d32b0c9688adc806f00042e58089036e15c42238001036e022407485cb0ae22b342e6818b02721e2c3b18767023e082c01b933f0fb247d201bc00102721e2c08f820b00d61d9c3b180e9037206ec56685cd03161334249810305ea0a742fa803717d2275a01bc4cd006e3d546a38f59174e13542be4103800204e43c5820b00d617340c584cd092606dc04485cb0ae20e6c09c878b000206dc0dc81bb031602240cf872f17d251e44eb86010205047e00081390f161d9c3b181b7011203a42e58571037206ec56681d903ae17340c583dd02ea0ed40bc80bf023e0bec61c8253048a558a099c71f13f1048620e81e3070a14f208fc317023d02fe027933f08c21034649842b12e2189405f411f811215c40cf84cd023e25ac01484931fe1047e1cd805702063c9c66d8ac281d30224000813903b203a2081cefd1a8e3c8470e82a51da503a63c587630e5e39d2026c1330839000696e804d000217240c5808918d603a4a03801b067903a604480010b9201340c58c6b18f203a40e2872f0ae61bb474d84c681d30004026818b18d64dcc2e4873d0111013696e8089009a0ec451487670ec62b3409c872f1b661012026c0010b9202240c5813926d201341ee83df07360cf48678843058a275c20e81e30b5614f4065c2f10126490a026c1390766032c0c5808901d2210c1da8acd0002172409c83e30ece0e6c162841d03c616ac29e851328b2145c02684e30ae101361f187670ec64da41d98175159a04e4044813b038615ac43f8103171a0b4c0268cca8207433c3d4900f05861acc55f880f15a103a61d9800102724dcc065d4750f1502fe102811e81571bec29985f881431a0433f92fa8003062c09c80890b9e0c9c2c18585000231ac42180a120d60b143c58acd0ece02ac1ec80bd080a0b6c183801b29dd02f609c8c6b0f160f649b490cf060e275a055c78b0ec62b341ee83170766107409980cb06a102860c580890b9e000419388430b0a160c050839b058a31ac1d881c70202004c11683dd04f61ea409c819f083a11340f18405023a16ac15e80bf19e90286044818b0b9e000426385850b0604e41cd8327219e4da44218c6b058a02841ec841d13ae078c74685ab0a79028619390cf0f520b14640884318d60f7420e8c5503c61abc2d584870a7a030c8078b4702421ee417b8a8c804b159485a40018112062c2e78327027200042e785830b0a03dc026881f0846497c14a82a7053e1e2c48f84bb0dd21bbc2a68ef103e200943048953038a080495f8b5e804b009c97c834480030e6c01281c70536071408184c70112062c09c80bd097602ac48f8b5f08aa02242e78327091a0a6c0a5854f033e0dcc96d87c1014236b422e81d300861f2c3e687bb00021e6a055c0890b9e0c9c24680430976052c2a7819f25f60d6c0558e9b18822d7c6d68d95257e360c0e987cb0f9a1eec3cd888f08ba18e205ec025038e02240c585cf064e131c3a581390ec60ec405e835101d1086621984d681d3078c519844d04fe16aca944025831602242e783270206021426385850b0604e40cf829909760864013802502ea04f497c8d251466052c3aa8d69045a03a210cc4bb280e086481592fb06b63a6c33f806f18821bbc304910b0ca217648cc4299831602242e783270206131c2c285830272067c1a381c90296020c9968d6905520f641168a33089a03a49c789d716ad03a6041827b03c64b2413f82bd0b5603a426d8f0a8433501c95984bb04320a643408608868f1d8c28341338a7a16ac0f14103868e131c0c5813902060e6c04481c5038e04cc1a48455a05613f43e78ff908090d2625d819f06e611621a2d38d0c0d04ce2e783271d2612ec97d80ab1d360d145af92bf12721c22081c347038e071404284c70e9602240c585cf064e04e43b183b1017a0d44a0383dd020609ec1548d0d08aa15941cd840504720af40998d190692144472c41338736052c472829b0112153c0cf8c990266140c13f4347898e062c291839b0112173c1938e93097602142c185490392020c996891f0dde2d7ca3a92bf089a326449c8497144e0d1a2a4c0890b9e04f493381c309e2106429e8e5c8a47131c3b180850112062c2e785070392020c3978d0c8a0f04f40a1856319be501a263c1390f151236a2a8e1488b334747228ded1cba0a947284455806200cc6b6443389a213546a74419943e34621a3c73f19420d1c6da40ab913608640378021015505466238d6102a2356a051c0a30eae3ddc22c8f5c877b31fc0c78d6a86cf32c406f845486cb141c051c45b01450ba68e590b105d10a5e6298ced031e34420efc6851706077a099c797259e1e6c3dd87cd0266074c6ef42358f9e0a5a0fec6d51bc507be2638b88831704e40448549046a4cb42e3878b0b7e1da40f7813d03fa0714042818b256651d43988d2484ff2d8c5d8820f166907f62a492fb046907be044872f011208d42a492eb027216fc99685c70392) (ReplayFast.packedGroup 6 0x4e483a80de814f090405940098002001436286bb011203dc92f85bf0b36029c0258008814f001407b925f0112000435d86c50b3616fc2b8804f0013082c07b8008809b0ab41bd83791bed00262659398800b00043c4800501120024803817d092205dc1d683df009a0f3496f81b70b9617340eb81d90ae2062c05f88e8809b0f7c3258f6f25f64bac48081e906ee007e38d90fe8013001400080890012007c96f81b9036e01341f183df076a19dc15a817502f2172c2e681d703b20e6c2b8818b0a52270c08180bf1e4d013600f81b725be00240028001011201342e585cd073615c478a8103279a10ec22088e8809b0eb44e9826d2991007e0048005000204e404492dd108631ac56683e314520f7c1da8677056a4da40ba839b058a013434c8515130e173c06186d1040616142c1898a801300140008089010a02a40db8363269203d42e585cd03ae15c40c5804f00120f7c1d983b5055205d405380bf03e239242ff810a801302a40db80892692172c2b8804f0316075c2e680f506c606ec002800902ea4acc0534009800202a41b181b703724d2486685cd01ea06ec840815107364b7c2e58005033e0eb4a03801f0206199c75f81dd055a34c47038157001102a600280010d5204e4044819f021a1d4408f8131077e0f8c51483b5055209ec05485150f4e173c9968d7881530e6c0548c3703c61b6c636804d1dce397479080e707ea136a098c089000a04e4000811f021a04c4090c39b0c86013409041318756403c33b933100f6410a090cda71cba064478a411f82560c9c036925f0a32173a086c005000204e4044819f075a0f7c6329407003e04f41cd83df075a3c540a586a91cd63d2c182804d04f60eaa080cdd7032a339a054c0a902b2320a054ce5d02aa35f2053c0a7017e047a047c0f902190016054859d011204e405492dd02fa0f7c047800500021a6425b852f0b8e20b485d81c70dcd023e054859d011204e405492dd033e0004002817d075a04041ef85bf0736171c2e180d903c614f4347808f114a1b9c845844d0912474408e85d30bb632f44598c1d2a09023e23586730f86067c0e281c70ae21b8c047860b08ae15044648d7282030f7c2cb874f0d524bec92f934904f61b7403692e3025604842df81df0201048620289d71e1d040620281e30262398c1828eec81bf0e6c50c804d01b310f49cb82008153001400087890b45001600086a9027202240cf84950cea081435b86c901520014025813d02763ecc0e181c5036e4b3406c8101219a18ac3c4931f0b7e1c6c0ef822d077e2b341f183df07660ed413d8fe5180a0c242b582b5095207942258cd118ce0484026829701be3b0c2f282bf1dc9037e28684d510661eac06f9339189e327a090c12103c61b6c58f8bc717b61c9c8cf422d845a2862002c001040a1b2405486b70cea125435481390112153c0cf8239077e1da41f18a2907be0ed47f2904102fa05d425485c70b7e4da41cd92dd01c200dc2b88c0518ce17fc0028759024201342c5845b0a1a20d43de82310f3630c46fa41218736078c38f8121047718fc6d44239840a02a42e385bf25ba02242b8804f006e286400086c901c24c7c33a84950d5204e40cf839b02e608b4061947f0c564afa116c39b009a162c21e89190402116c53a42018db23952054c001040a1adc33a8089095a12f4042931f0b8e02a409e81c3038a501c03784828153022400082050d6e16fc0c5931f0ae2013c105820106b64b742e380a884171d4437882d081530e6c0b98467009e02a43148078840319d402e84c10e5e0804a3c420580021a540854201877609e20f6c5bf0ae107ae7a78ead1e820a042eb415182a21a5441241dd81ba03ac69f4151a25601ec0f540bd992e362c0c78e4080df1d44a444037988a0542006c6730e6a10f2000c089000214bc00685cb036e4972006c001011208040be813925ba003401b83df0ec60f740bb90070c9e4d147cb931f108601bc2c185850b924f8464081dd017a41ac14e81c7058a45d477881ed0a7a10642688a1a83bb0004044820102fa04e496e800d006e0f74803864f0cae0d2c0ee8049038e25a486781e505d6275a0eec00d00020224100817d02724b7401b83dd200e0d2c3d48f9707be4c7c03785c919020e4c9a293e10b0a160c32786570c96081424381dd0d5e433c8e58dca840b220418441dda1f60dccab2840480df0004044820102fa04e496e800d200e193c32b852f24ba012c0e181c512d2433c4eb822905e500de803864b18d6172c0db92850f15003600080890402401c32786570c964c7c97592fb1bce25a4038806f001a4e4c1bb83730c5e4662006c13901120004100931f269231e42e7878b200e379c036806f07464bac4b481dd268a4f8407b80d700e24bec13d932d25ba05dc327817d0b12153c0cf82a90ec6360c44a862f047607b410281c5080a052c15e800d006e136c62840378526052c11d92bc801b0a4c0a58d831cfe003401b8797060223cc3d58366840b02240008201268a05f4803864f02ee4c7c9a4932d18f2173c6f3807102721e2c3b1806f25d625a49f092fb112a18bc0f685690c0907b63a78565004a07b43034201800204e42ce878a83ff083c0fb4037853639fc68b82390f3a1e6443287d303fe38f420c85b88003000496f803683a713349c68755274d)) (q (ReplayFast.packedGroup 6 0x60c190808b0ff60f943bf840329c613d432d93eb05aa02f41f083c9014d02f62e090cb126e0b9438589091166448c8568b6d16c250245b4400d8f161fec1cd81df0b4602443c5804d119a153c14f83df075a07c482882ab001a036403680bc809b1e2c02687fa81ef03dc0d881a31d2d013604885a3060e0134003878b0e9e1df42018595209636ec1cc84e70056269c04582a302e2242c3578ca505aa4faa154c3e107923562151c007198e0aa453591770be60f841ab800d055501361ef839b075a0d148258dbb05460ad46ac82ab014e0b5c006804d167d0d1682582a3056a356416c80a6860f168c3c58307067b1fec184c333000e1e2c3a7877d0b2a1bf2183c0910f160a7c3fd4305823a2c7a14fc5a30b2e16543c5874f0efe1df41db8a2907fa1bf438d900b13a64bec18b80a7814e0a7c15543018ede1e2a17cc48b28990bc61e58b6a817b029c357846b05b21b0405e42e587962d8c5b4861316c102f606d80bc855f47ac0fb429f8d5e11aa048c5a30c1e0244172829f055d0b9697b82a58a5e497214fc0910b461d3c3c592dd000e0a948bb82e50d46122c1f384f519aa168c14f92dc85cb168c172817d00150b962d192dd25ee183c2ca926100da43e439587fb0b8205941e48d5914be29ac53184e914d90a969fe872b06c1082e2ca85c08123168c048817d04160a844ba80008417168c0be860f007a0aba048c5a3041614bc3a7878b285e23342ff82a50ff61dfc201810f20a2060ca7193fd0122022c33e8f7f06fd0a962cb82a50ff50b6e5a08adf17662c8405b811d071633b2169d01d281905de0d581b302ed0b465c284ff16f10b3e53984ff14ed0afe38f861482ef05dc68942b5a65a07c46ac42ad9a923f8406f42a78e3e1c9453e420b8c1e082c15742a58e9e1dfc3be83b723060a9437e42a194160a6e4f1820f13e5082e3c585a301620a9c10585950ff6412c01b8399000e1e2c3a7877f0efa100c37e84e705360af43d989a729c6022c63380db055a0da406c824f0542178c235857f0c5e4b6c11e827b08960a4c96742ad9432001c90c8357246611248ba83c91ab2182c33980a70a82211c530420b854e001c058878b0b461d3c1f0827b22ee31049fe872b0d3a1fec99a803708060af413485950b2e497c14d8fcf1c7e319c87c835501c20bb42ff820b0526112c1548ca51c1e08f496742a9926e29ac64c8a6715f6297a153c0b10f16168c3a783df075a165c82582a31ab2022c7f081831432182c33982a7114a15040d881ab1ab50a9e3be87d709ce0a962ef871a85470e6c0988f111e2615046ce40b18f16168c058829f8666165467940b18f16168c3a7829f204e06041cd85950b2e02c450c80d905461a8c27a911918821fec9a583b70bbe3f3a151c1312096442429e8d590b660ea45df40b18162497c1368c410d3a2faa14fc7810f150a76535857b14c50a6e3a784e703060244045887b02190a666d58f390a823cea14bc9cd07ee278a05ecc670c1619cc05e853b0466512214ac9cd0b6a280a06fc0df199d0a0e2ca8cde85033ee44f1427d94da0f44525425387de27ca0e9c50f03a5091634882f8848338846c042398f0a09f2060c30b0181005e2978016840308f410040658d420192118c4a508d108b61588ab684170b5417242058b4226c2101c63b0b19005e209801684030e2466c40a181421db20f8c10f134d07a600d805f024905ae53b816b14a10776909893282ef33ac0ca8c4c82e746741b7416b94ba098c53d415780f63a0c8954137826e3f6a0a8c6f9022a53ba09ecd2914d104e632482b1191a402c10b4131949629ac1c58a4c8247048c3918727150d048e52a871f14b1048635b86bd00dd047e161887e803f462400f410d8e9e122c90141038e3e49c439d40f7877a37c206fcdc1031e39ea061c13303c502fe2e98b1281670fec139907e81573d0c26a8d4281532f6c590838b1681013602682ad1c220df476340a79b5e32fc0c78e668113027465340099d5e3bf41418ccc800b0e6c00080890012172c0db92df0ae2029c0028f6f02fa4cfc3c483df075a23a2002c089000a00242e581b7000215c402780a90f12075c05f40a9814e00240db8089000a172c2b8804f0316000436286bb0eda02a41d689d3274a048a054c0890002001400485cb036e029c05492df0ae21b3c35d8f1502064f3421d813511d102a604480050012172c0db92df014e00040c581bb037203ec367881f24be0a54151891f219a02ac37a9163075a040c78a40a78b8e00260048001000a1b3c04480a7079a1e242e78a290b0616149b48e00814f002400080050d9e04e404480f7103e497c1518f6f0b9e4b742c1858509e60482004c001000a1b1436586cf0d7602242a780090f1216fc0548fb30386077c06d80b30e9e05f42cb83ad07be19643e1867301b20aac1678735014e14eca2d40b3811202a409d804b00021e2400280b3017f10fc70040b3815207140e18fb3011204f402580010012001436786bb0272229406f80c709ea05ac4eb40a98b7e02242b880010f12002400286c50d961b3c35d854f25ba052c0b980b301b20aac05482410e9e05f42cb931f075a196499f87c30ce6003416780a30c16160405e854110aa0114356879c8167013c56683df1c020f8c6f4843b061630b2054d2dd0112000400480050d96) (q (ReplayFast.packedGroup 6 0x50433b826d1fd21b7434b80d51fee2c544868abe82832a7c54e8a970b6e19ac1fb8e6e812f05fc1e88303163e19dc1368fe90d2e455a03fc07f14da168c03f803f000214bc52f86950e5e4a34222864711d61d3c2e085970d26292c04b86590ce2299a03fc03f0002078c2d18141174a50ec5ed871f176611dca6688c1105601fc0cc893680ff19dc3388aab00fe2f420cccbb30b6e165c82d910915be243405b83b11a89050601f85a323a222ac7c088b11002078c0a0871f299a14bc2c4854f28761cbc13f85c10b2654ac58a4141a3a222d43e288ab1f0222cc4188ba30e1619ac0a0819903360c1404a809d190a2aa459f83d515722db20a0c52f0e5e4a249468bb1086216dc3478477186a069c27040f78b5e1c7c3808f890b1d00fe00085a3007e03dc0a08a6f03d608ee33b8db704fa455c34b826e828303dc01f80010476050416a871f05462ea45cd8291177d0a8e2da871f0b460a8c5d994cd0af622fcaab8e9085470f44380871f0e9e165c36e910905ca533445e878f21e20a8c56842e597322c54366917717590b565de8725055b2ec45d18bdb0523200ca664141800200fc07b823b02820ab414885b717510a462d1874f0b2e1b741488bbe855b168c3a785970dba44242da829117662b7c151c57b29050a46562842905c908ee33b8bb517be2e9c5ee870121e211dc4598bc10b6608ec1df82ff0a1645dc136939d17a508ee5d38bdf0e0243c44558fa90b460a443a7859724be1b74951823b15790a465ef85a30e9e165c36e9109174e1c0487888ab1f520a8c11dc2d507aa0c0207bc03f01ee29bc14181eb94c229b4531848514d503de01f80010b46165c97d830707c20f2414881eb01ee0ab42da8ac51e8a3d0411d8cc4860f0b5c88490f920b601b4338926105220c1c1df80e10b6a2862183c1eb055a1c7c2db94cd158a230445f8bbf174a2f44856884110e21494495937a85af0b5c07083bf052216d450c92f7017615ec181c4eb17b50a461488bdc85af07ac14882ad0b6e2b1416b42ad953e2e645d4809d024316d40904291976a2e9c5568bc10af602742d98ce483d72f740a0cbb1177a2e8c5ed85b70d1e1c9445d403f8002168c3a7848b0d3220b41968141007e00042d1882d05064cb42d1848b011607ac1f0818302120a743394283946a0f4c53641eba65a1a640f58a6a847f183c27441eb946a29b452f8a63013a1b342bd8a67198219c403741218af6339201fc0010b460cb4416869909161d3c090803f028319dc82a854329c61b4431085fb1d0900fe045932d007e0f840c18109143216d407bcb651542277c5df403f8b460504996848b0e9e05fc0f583bf13a6233c003803f0b6a038655083d3177d00fe26786a901ee286415e830325ee21ac93086c50d7a19a401f89a90292038405187c11152428c78341eb8b46050438f848b03d616d45cd8aa1177e474404e88b3115622d44158f810f8a0a440cd8ad503560c0c80986710c7a01fc5dc41eb8b4605fc0a0932d0d32122c267874f01ee0c0c32d86c50ce21af438d81eb177e2e945e8857b1f5d07ae1398e6f07ca0bac7f781eb0c060a0a0a0c08b265a2ef42da814107c2060c0848a188283122c3a7817f265a133c07b83030ce22e8c5548bcf013a108466b4121865a10c4245874f17be2e9c5ee870121e222ac7d4812120aa1b74285830082432f7438090f1116a1f14458884b155a2f04090809d0e4214942bd855f07a612d2090c387178103de3549119101a01b406b926102821d1c50c80371c8600fc0b28121055a028c07b90a3047e28bc6ff430195c211e45b842e586862b1419242d5974e2f0416a8b2285af2ecc5df904716810b5608e8ed1207d0ad660485a9181d0abe53f85a7150102460488b7a854730bc50c429f8796186211dc4991749035699680d51f9a5322105d2891401078659b872b0ff617041f2834f162d05de50289ff1282280a096cc61275d02662d78c02812316bc2da8bb68003024450480910002168c97b81190f16282c50688cd24b622c44208e6514050246000809106022f5497b81190b462f644668bd7013222c44208e651775024600092f70b4602440be812d0079024600092f70b460244096c8cd0f150246000809114da4bdc2d18bdb25ba07845a08bbf061204bc2bd8e1b29f638b2048c09100024bdc08c85a30b2a042496e92ed025a05dc10581830116383c0b88735017702ec68d81a9034a341a105c78b03bf001c1998fce82ef04b459f817724b622ac7d488b716d905de2d1830922ae1c2c5d18aa92a6a0f4c468412d94d6496c45888410223399453140bba2f63a42000c00101761e2c2d1833d054102ee0008a09000202ec15040bd841e278a05dc00101221e2c506925b11622024505839b03be028c2d1817d139a02ec46692e7025a27644f089e307160c8c39183f3070502ee2d1878b02fa412c3fd85a30b2e16543c5817d07361d3c3bf877d07620ff41db91830dfa273438d900b0bd64bec05d83171b06038439f888311b6175484b400d8af63752000c001001a1e2c3fd878b17aa168c3be820b11c500362d1800514d200341cd8c5504760abc06c400da65a497c036921320a2315470740018b4600340be800112ea00f2026c177143100362d180910e9e1e2c026852f119a1cb40068007138a170440d811103e2) (ReplayFast.packedGroup 6 0x2d9a016c02d079e0134000859b1792013401680010b362ce4532859b0f0e1c2c06c88b110e22004420874d178e2f14a958b19000e0ccc0298bb70e5a4b9c13c8ad707e61a7400884c115460f5469592ac80a72f1c4a28fb70836183ca148fca809b00b40268053126e0f3c5364053805a000405b8099007a1e1c03f88ab10b21fec8d883e500a64f7c5b140b7805a0f3c04cc04d005a00043c38a6914d6496c4558859013246c49ef8a608133496c458887110820444531811d1f6e2514525860f235a349a026c02d0002013449b8bdb168241845df92e715be02649d591b1176502661f9885f10c620c43e491b1176616b405b89bd036a10c4a1b404d805a0134000407fa4b60bc48e8404d80fe01343c38c9924b622ac42c93ab236209fa026c07f0f0e185c64c804d04b901fe03f8787013216b406d40998f0e1c2c29380992a6a22ac42c859108ea0386973872d0d3a1fec8d8901707ca2b4c0088a9e81b71c2ca9b91c50f2622d48ac91932a6a2c745e683a7154d01fe2cd807f27561e4c45a878701b6496c32040dba7561e4c45a870b2a6a2cf48308bd480ff01fc2d48ba90d464104070819f177a47e4458853903c101fe3c3807f17521a8c9f2904101b6038455a94bd0ebd01fe12e807f0f261a8c9f288b5208213b406dc74d1afe19ec16e83b90ff501fe12e885d10962cd48d18bb0809b1e4c45a925a805b00b4000859b1792013401681e3000201fc45e9037236242f45d9407f809a00b40f1800123622ecc5a087271fd900b60f180010b3600b403f80010b36078c016804d01b61b7c07b8bc70e3e166c5d58a650d1e00140949013117a1e3c8ac91f917860e9c1e3412987ca029c0ba935112a64f1c3658e7c81ef2f1c38f8bab0b6e533456288bd07a20f1c3c78b19074e0e42016c00103c6036c36f802d01ee1c7c8a4827e81ef2ec47778b6c805b03dc09487010266001401688bd206e1e3c8ac88e1217a2eb41d38a9e805b001438f8fed166a412456983fb1d6e4d448ab83bf08ea2a7c336802c826704cc45e878f22b2464c8fc8a67149604fe1d3828282671c7c7f68a6082532ec4099914881ef16bc07b904f23be2cfa06dc04d2362000206cd53522b2464c4708c0b165a0e9c55d407f80fe37645b340b1a362298204cd1b1175d01fe1e58b6680ef4c6c494404d8002166c00a878b009a01dc5e486a9092a01fc54282a711f223dc53f82af0a4e15ec3828c1b14ae3dd4748889d0a1101fe04c8bdb177e1c7c60d94f50c7a1a441c68adf1bfa0a2c5d940778d5201dc5328bb70e162f1c38f84950b6a26044c2857b1eea3a4403f88b1115621c47c088070a1101fe8ac91f923262f0c1df829f078e436458c407780ee01fc4ad8a6280ff1d7453e407781ee1d745de404d802a29bc5e08bdf17ba1c2c02688ab10b209745e5404d91c245648fc8aad17a6142c1d382fe803f1fc47dc40018002106c00f80770b464cfca178a0d0f0e282c0268feb116221044a28a0280ef007c1508001267e168c00f807700fe4a342b88ff30e3a05f450685a30f161c2c058859720a2416c03a8671085d02c614b89d90816529445e878f23a243c48d383bf22c6275203fc5a302fa01dc00f82bf0002106c03f8a251462273c2bd89450b6a3a4441e8f81106e1ddc0d1855c80ff007c03f8077803e283a026c65f0cd6284a01bc9e504c62852013c71f0e4e27b200fc001003e168c99f942f004e05f401e4027803e168c3c38001267e165c2ca8ef3004e02c41cc842700e201d4236925f21f2414406d80370526013403b83df075a4b8450c82ab01b219cc3e18b8703f901361f083c90552013453440b18002007c2d18595267e50bc3c38027016220ba013c14103be009a06ac1b11bc1007e2d1801f000a25d400a401f80024cfc2d1801f0e5e4a3200fc001003e168c537933f0f160cb406a81ea81bf1a6c8e040a7875e2b5a04bc09d134101de1cc93d30859013697d8399084e01c403b846d063e029a00fc5a30f16000499f832d0e9e067c2cb8097003e0e64213842d00e201d492f90f920a20aa436e93d308120f7c026401f80021e2c2d185970e9e007c33b826d0d2a196200fc5a30b2e4cfc196819f25f6037c82d86c50ce210bc03890f905ae067400f40dfa5f6168c0bf80970b2e4cfc196819f22120b5c946857108161c7409f9113009a01d42b383bf085e07cc338806f0d0e037c0f185b7033e06645cc8a9f04b22b4a06fc19f0816037c0f18193078628ec15640978b464cfc196819f25ee050496e92610ae201d4036842f24be43e41d382d68123067c0488bcb0b522f02026c04d1149009e094812b004e025a04cc099056905061cc9261012f01d4213403f834e3822000c03f0f0e000201fc03f0b46025c50781410417282c0cdc17d05350506506814113fe40b44558f8114162734500871f29990506267852f0415025e2d1803f141e283403f809713fe280c81688ab1f0240945004097a83627fc15f902d11563e044ec94a502fa094a03fc295057e27fc385866b052e46d201fc03f000a00544ba85a2807f000401f807f0b46025c06ac23b0505025e04b89370b2e0efc0c08bdb0e9e0cdc96e89d30736415436e80d505b5025e1df83cb03c6025c1e4870b16c2101c5988489118e2b2204bc1810b2e025c1df817f03020f441e9874f2876))))) (q (q (q (ReplayFast.packedGroup 6 0x7a4421826b0b7a37343728e43031e33742698c5a850302343c381e70ea6237400a88ec84bb09743c381e70ea62374140801505c10a06027852f009609e6397857684d723bc4d9894302fa083c4b1425f80ba379c975805f00c6166c8038519097d023612e8049009628742cb835d011907b6092812c811b017402780190096166c05681e9025a07b4046412d91ba006c00c819f030601240258c49025a28640c783b1255109763c389a481971e1c0f3875311ba017c02e8049009601840318005002a4c7c0f480131bd2032a12cc1a51a29094e0f48c6a8433017c02e801b00320124025806100c60614648801283cf1e244ce415788b6428a08ac68918f903c62e4817681db017c02e81da818b04543ef818280f3086447f40098e5e15e434f904320ea50e4124860f08e243dc2c28253050e01e43c394ab217213bc9a980c501da03c43258653124201ec0f387890b7e1bb437d934f001213dc0ab4009881600241df896117f90026061846f1d422aac1e1800884a741d4238904304921cbc34f943921ee16148f1828716a601e427784f112e6192c062892100f61bb42fa404d941601345ed40f9800a2822057c0f9015d08ee7308389122d07f60fe83cf1931080e00387b30df907f60fe820318420f3c49b865f0ff60f9439592f503fa07e41e5865d2362025c01c81210d1a097c38c839e840707f45a08b3f0e02080ca37933d15860f9412f90e913c5080e1f389e283fb080c11d81fc84830f9c4f9423b879e2db439592f515921fec1f287010d4627cc0fc94b1236200440148b6115324f4c57d8b6884070f3c5b741fd879e00144f941e1962e2cdc1c58bbc83470eb450683ad034607820fdc26b0a361a6c92381eb8cee0c2cab281e5056507861d689e083bf143c0a040e5893203920acc15901ce27220eecbcf16360e2c59d41cf8116356200fc7130a4e1c9c191801e80df01bca7141cd8cd631620dbc44f039d06d622d815d0f3d056e0ad845f039d029e0538bca834f043c0db917883470f144f9419d833a34ec79884d31e5906760ce8d3509a234da0cec4d51bd506663878d0a832f00144f0419380ae27620bfc40b0d2e0bb20bdcd6307ee0fa45b841778096434200fc203003d058e49792c6828300042e74133917e477a094c00513b1048e3809294812302445bd402d805a299208cc8a3199243da044c80901110446003921a81ef19dc7f240d98a6608a412040b98dc22d9a04bcac91586083c56e40898e4647a2000c0010f0a00360008789012e00042ce8a050002167404b8a33001a001404b80010b4216741eb93850eca036497d8089000a4e145e58b9d178a2f1c05390c502222f0a044c317173a2f1c5518411176e15ec044409780021e1404b4037806e27d204bc097001a00042d0859d0b861e245078a0914161a2403f81770232280204bc0010f0a003400280010b42025c05c8789024203661ed874b270a036429680f724bd02e604b80010b4202e4090c16316c102e604b800d000a00042d0878907ae02e45d3411182f205d49b085310e5e50c2065c3a1126502e60029385062e4bec5d08a9d174602e403f846b17324bdc5488b9b088e15c204bc0010f12003404b8001022216740f18c9901861a24a5685ab04fe4e8c3c988c3202a0f9406589d68223003404b817b0b86044465e8c9901860a3c34494ad0b562d8c08cc44709e2070c2b8411196e22f641478aac812f000400687890b42167400283d7270a243c9d181f30f2624f44618121012e08448ab8bcd29da2f4a04bc00507ae4e149d18793118604840cf83d725f60c5c38293a310ba210443881110f26230c43187c710be20ac293847b03c6030c03f8123025219bc04e8097093e106c08c893308d60e2439c860f0d5e43ec71441198e0a04642a3819705924b1c1f282ca82532a9c35992c68247107c18d412195ba420c5ee411182224dec7328389023224ca088cbd515222f7207bd2a303b903664e0886701b502f605e8a0a801b00043c2800d0f120002006c001001a16740c3400d801a00042d080d913fe16744e68a09140a16bc3448fa70f26230c14040d9941e0036000800d0b3a16845d38b9d0b42297c5d085af0d1247143c988c31f722cca006c0010b4216740f187610eca170c3b480d914ca2f145e380f702422c6496e811d001a2edc0888bab03f616dc6e8400d8b6a0032090c26d22ae0e9c1f291e5178503de98d8aa3013a03dc09481cc81ef2f1c5e28a6525f604845db81230ae2111c5d581fb0b6e338206cc7690eca1d8406c847b01ee29a4535868900fe216c5308a630223111c3a584f11fe63f84a3a82d90a59036e930893281b34c6c0888a6914d6036c03f8b7b14c2111c2b8812301b204a681792ae8247467488a8932822311ec07bc5af1f0603863c988c323be2cf4a7b8b3e81b71a2409194ac81b3299c51a8fbb149500062e18000816f022c3db409981e643e2026c3cb16d900b652f903d14c10006000802d009a166c502404d805a283401682a1009a00b40008099079e27343c18a010cbe16b44a34099899e120404c83cf1399026650587010f06278c92d88b5109a46340708a02809b00b40268a0c80ff16ac229404d800200b4026852700fe282c50085ab22bd01fe3ae91af1405014e57489e2809b283c016c0010b36013401680398072) (ReplayFast.packedGroup 6 0x32341ff82a913ba4454828810f028e24cc0399007263604e2154c64905c209b4a6483ff05624a1c813807b05524df4040862f27d50ade03e89fe8553192415682e104da074c1589287191a0b1c1ff83e5204e01ec0f982b70ea20aa416d84f7028213ec63782dd08fa389412782ba85bb27344ec80bb1c1e1e0c5058a070d1a1ccc39a837485b7074c81381f312660afc4f082db26364ad216dc9cd03a6401c50582dd0716383c88c8c6f1cda0502154c64905c2074c1ff83e5204e484c1549119057e0b6a170d3e722c50b764f489ef0e2e279201bc037142d0b6e50e89cc85af4df41f189d311d240bc213421384263822021c04319f90ae633b82b885ab1d1439388051f710b4e30693230c0d034e0698699115d047e15f811f0f510b2e3a4881683d71a6c0f542c987d612ba15fc2e718d50ad64a694e285671c1c1a642af8ede0fb213ec00504f90ab63a8852c8407195410142ab8de6470a154c16906bd0a9e2828e8e8547022c21a429f9eae36fc2a08f50853701f401b42958d061d343c393e5052a07f47f0429583a64f3a05cc5ab01710a4e59c8b350b562d0a148c6f10dee15ca147c471168d06f607781bd13350a3697181da82b3011c2288158848b005448a42278e5e161a10fcf3d1c2206bc69e42139e4606bc699414d8c1e508208ac14d1411027e3a6800722ae1ed43a0407d940201f404f8213141a0454507421380fa283450082131416200c38f94cd04162732109c09f141d066e2e08406822b40f4502409f83a6027a05ac66105a640b204fca0b140201f404f87050cc21a745068a05128e21cc2d68a0313c62734107948513e5027e500807d0e0a30ec04f84770d1619849a28a0d21e222cc41588771196127c35886b50836025430782f5140e1cac3fd93eb105e02d4803852f0c96046451485f1191a4ae205ac023140611242bd84631ee5027e308870308ee087a03eca0b00fa28040e984bb013d01f603e8a0114161c5404fd3f7140d01f63b48c3b14020efc3c28a0b141e01f42d585b7140a066c4e6407d9416283c38f84770d161984403811511820bd4122882b106221dc15e84df09b20a34a7f80b50862281c307861b0cf240444ae807d1df6019404f8227054209ec5ad8212848b05344ec8e99048a27ca145ce4713e50a1e29b8012850b1a8c82040f1a68603c2134c30b04d2533a140d31b042d003600685ce84f30024944401f8b5e007a080c1011e95006e39587870f0a4bd452d86a516da24dc5b5902d116622c4455885904f22c3c00381d3050a006c140827e850b2cc43a6802316ca544caa9401b8012410c2239289071e08a4299801a8503001c1c093a90b662d9ca0e8b6484f32cc45b692cb069d0606297900713b20464002405d83020172137c2e710fe06cc421426b9492098c523425fa20a2e8212ecbc50b5e29a2129c0f305c508be0e984b884330af42054009888e0022101c6510c9a03cc45741ed9042074e2e185c70b7e0502062c81903a5002e00580c483d3002c10141df8016077a0a0c00b02810036005800c8003002c00041e7801626620ccc00b061d063e005831282ef002c2f6412d80163012092c00b050d031e00580c68233002c4e2410d801625a2078c00b04dd03b60058974815b002c4b8408d801625ba031c00b12d90186005851c80bf002c3d9405d80161872027c00b2631012e005895e8093002c2ee402b8016105a00dc00b12b100660058954802700ac005c08d0f0a002c009897e8017002c024804f003213c44be400b803626940769025118220c4024804f009600642d8819911ba0014003808d09e2004c00580ad07ae08bc74d8557063a25e200dc049009e006427880130036017c02e806100c623f417080190036013c02488f5015a15ec11740ad80263a1a046c049009e006427880130036237402f805d00c2018c076852b002a23c447788fb1daa23f2009c04f009615c400d8013011a23bc00c804f009216fc03c408d80323882009c1770b96012c0f4804f00be0174030806307420234009852f04f1023646e80050092012c6f489328033043400c85cd26d100660868119011a237402f805d00c2018c0028007024a004c10c83b10032148474d80f1002900662e1801911ba01740278049114602b41294125811a237402e806302fa00f40bb931f0a5e16f47c885208233017c02e9404821b006c47640ed811a263a00dc01b01da3884027819f00ba006408c80ad03d21734096401b81da013c024819f00360064086883f0309043602780ed050a01243ee804b024a15c40c789b90b5e04344db418f809e03b471081250096063c2e28e231eda1564715418f824a013c024804b017637742a9855503523412076c05f00ba006c00c80ed015a063c0f381ec831f013c02581250ae214ac0c740ed833e006400d8185033e166c025804901da2872092c12504ba017c031931f0b0d063e0cf818e84bb067c8634125824a079e02f805d08e5049602f801b024a237400c804b0092017405685bf18ad063e17089b50b6626e2046c08d00be01740ed808d0f0e079c3a988dd009e012c00a85cb0ae1032e27b836c811b017402f806111ba018c04680130032006c0c281e70ea6012402580cb1bd202b42d18252811b023402780490d32122c27c408d811a237402780490096097c12e82810ae2)) (q (ReplayFast.packedGroup 6 0x2bec534805d0c1e1a540378a6f00761c7c878871714c622cc45581f30e5e41d421f882b1f021814530802d082a11dc34788790942404c12b8637012a28d413482b919be0aba037c05514ce29ac0278a6d0022297c57d826080bb013c536805514ce00442a58a5e80ab191c02e804f14da1c2c0088a5f074e273451a828311c222cc41587ed00aa28f4aac879114d10156003805514ca0ccc03790ff14c501be0278a6d0e1600ec1558fce80bb00440278a6d14be1c2c87888b1100229ac52589cd2a56293202ac04f139a017402a813f04f901760278db700ab013c5368011039a297a027c01114be013c434805514ce3f44693805c80ab191c0f689cd0c8e29ac382804f100201bc53285271082292c08e85470af201542e3800080ab2734027880100a901be2ce81ed00ab12ec5268a4b02620efc482404f809e0154533404f80ba004452f842110ba20a402788cb14c218cc9d18a6480ab004452f805514ca149c42e939a80ab273402788290022297c2ce863309761e245308a6920420154323404f8022297c4e6874b14c61494535829d0e42013c3c2859d14de1e2453490f314ce19e438a84bb09ba1fac45f9015204a298424590ed00fe14dc353806e80ff0efc51e83ed2ab201561ec8a34809f29ac14e8a630022297c532804f1f4e446c42e8a67108221c4207404f8f0a0242008c055009e29bc0518a6d03a61e1c5358a69149a083c52d869d0e561fec8e183e5147a004498f934508ca4d0c169882f029a28d2008c72b0d3a083c52d870b2a6a00444588a35069e1a0c04f8a4a80ab013c5378a6b149a083c52d8787009e29bc534850f1afe1a8c3a6828500fe008c0ef80a504e6074c1b18055099902960ef893127c901fe2878d7f27ca120421d92e703a64c0421c404f814629b4385804f14ca10dc53180b100fe29aa051ca6b0f0a29bc02780a314ca01fc05840a394d619fc0278a6514c6028c38a878914d253c426e88be81470a74027876f012229ac5338a2300bb1e24534404fa63e01740278a61040a019e98f806480bb29b43b7870b263e00ec531404f94c616c433f8a6b053a1e245348a2329ee299c45f871509b900ee535857b14de29b44ad8a650e4a153c02e804f0b6229840328a5f21e213a4458860f108200ec3c5406589161d3c2cd867b2142419c363850f09924d140428117084a044c05681d104e24c0202eca6b0af6299c33286cd22b2048c52f88b11a4e2104534880b1289013e0278a6f0e4a153c5368a6b12b6299402e894508361aac52f829d047e00ee29285451cca106ca6880070076292a02ec83d10823e044589144809f29bc5368a69043a267a021c06f237a123c0f2906e807704744e6403584ea32cc61182ee806300142e380a503b64df4040804f03224dc40188f3525be072c002942b0b8e172c7bd845b02ba339c785823d01de355c29f87ab020245947ac82c30bee06b40d38e2e806300142e385cb03b603f407780d703224dc401a92df0076069c018403b800a4dc40c8937d0102013c0ed80d701de03f42e585c7006a4b7c01d81a70a9e010402181311b4e3cbc65b8ee7111e1efc3d78d3909aa0b0c92440439c1a380c63d8d091c4e38ac0aa823d05860ab201dc005028a00c401d8041836606c4684403b8076369c7978d39196e3ccc70684d5267204142aa8f9f00cd00ee00281308063010c6df8e1d1eae3c846a38f55190e3bf40188105035e155422d823d21f900d600280a503b64df4040804f03224dc400285c70b9603f4077808126fa4b7c46c9165008200d43c4828d015500d6267878b097600ec620842b043608b401a89970b6e04f201ac065080e017401a40418082369c65b81951e29010600288d901ae055405186a90f120a343e18ef71e86350c7a3823d0082055a051c1550f1612ec01d8c4104020b6c21581bf014608646d140a5800a076c07e80ef01ae4df4040804f03224dc42e585c70f0a4b7c46c82c102aa1fec514828d02023bdc6618f431a863d1c3e1823d0082135422d80e52706029479f42db9952338c6748cbb25e50b1e0d9813085830aec51487fa85770a3478a42ad88b613546d1428d93a604e41d64281978a29a45ec801f163905560ae81551ba506fe6a98cf50a82352a0c8c0050519062e7ac81af1a8d05be0c3832b011615d207ad2dd0b4603d46b78a1d02de28e45218a45147e149c1e0416f942205bc0c88d1d1c8a0b04728416f9b32363c1608cf481eb168c4e68d6f143901663218f0b1dba4bbc6ab4003855a04e407a81bb0006102c9a4826d264e2a2c0b389330b8e1a842e68fd7050212ec8c4878a80070ab40dd81390b8e23642e680f503b605bc0a48a8b02ce24cc9be93490d0612540df826d264e1d4402c808504f6409c142877f0efa01ec25593430e820a042f3818b024e00d415d80031e150aee67b8d550a82353201ac2b11e4d000e06e82bb006200d400187471b8a371c40e8dc2857703740518da1106a14d415d836509a6135476b42bb9db63b0c158c1310a7a16b420e42ad82721d4402c80f504da4c9c1749157010a4d248b186fb06760ab400289d9003a171c02b42ada1420612154c16712650a06040828082b33dc47498f7b1e16056479a425d978e24bc5e1414797b207dc12e413984da532409c82ad0f1504e632482e10efa01ce32482e103a6) (q (ReplayFast.packedGroup 6 0x401c297804d800a1cbc08c4023a63e3e5c0d385e905be4142010c3352682081c1b582470221006e02e878703a61e1400d802104fe07f40088023167e2db41f480cf00723e5c83e861718864a92011c05d004209fc351801b0f0a24dc01180390dae212402683190241013687b8431070e46c430b402380ba008413f81d31f2e02ea010c01b00ba1e1449b87871932074c01184770242008402e8785126e1e1c64c865f004619143858b3f16da0ca402687d0804701743c289370f0e326432f801b128e00e438581d30046004404b8b3f16da1f6c1f48aa9013604847b7948f0c2e412c201905281371c2c3ed868b0cbe40b427f80b5189622cc4558913105621dc7d482cb04ca127c44988b7249d025e02e8785126e1e1c64c801b099e074c010812109fe025c7bc92190fc9008632f894700723dbc010409789fe02d47bc860f0b923a22011c9371932197c4a38039012e00140cb8a0b00461cb4a3781810bc2278a04bc9371932197c4a38039021a001c19a8a37007a282c011cc990043008c30b857b1ef5006e02e8785126e1e1c64c865f0e16074c3a680cb04fe1a2c00d8011004200e42d295350c2e22cc45888ab0e5a51bc43b88711f52025c3fd83e5017a026c5988723069e113400380d316d25504308832128a638e411d40d38236183c311862503ce514a04dc70b0ff60f94a9a809b115502f659f8b6d009a42ca010c7fb03a601743c28937019609fc00d80110f0e32641f2840100422db459880bd024240b430980b511622da4307834f0236001c22640bd9ede0902010c05d03a61e1449b80cb04fe006c0088401012e1df41f2810d00424d143c38c990cbe1d348ea844d03d214bc1f380bc8037067c2d985ad0c2e00e439694d9200e4c7c29783e50806048408c801b09621132065c05d0f0a1e1c0e981fd01964cf47cb83e5080600e4067801b23620482067c05d0f0a24dc3c385270e163264a9a88ab10b23ea4067820f2746222c0908295152d033e59f8b6d06524b4a065c05d0f0a24dc3c381fd0022074c30b85a9007241f41f280bb167e2db4a868a0a8177074c7c8811720fa310c02e87870f0a07f42018c990046185c008857b19160be42e680ba816f173c498856c8163001471d40ab866605ca01fcd85034200fa02ec05d0ff501ce199850080bb074c1ff80ab0f0a1e1c3bf877d00220edc1d883ff07fa0f943a680b700ba4c0440691190c6a31bc09c92130282045406589d3110501761d883b907fe0ff43a6805d00e644542f49051126605044e08e3b016204e4069407387620ffc1fe874d019e036c1cd8073000e139c06b40db9c1e24cc71d405d876e0ec41dc83ff07fa1d3427b919d0212050405880cf01ae01cc09c8e0f0ac227041668e3b00ba049206bd343263604b2067c317022a329205bc0b7143a01a6825919d021e414403482be816f4c0463782bf09ee0502058c22318f102ae3c383fd07fe4e7c05880ab038202048c0937d0b9a074c3c292df0762000c1b180b7019d034e08a89d31dbd02de06982c1016d034e71d853d020201e420a82b0819f0ffc3c383fd273e0ec40018363034e074c46c80b101560704040918126fa172c2e6877d0ae6112406780790a79033e0e987850576067450040b187fe02048c0877d0e9a001c05840ab8efa02ac1ff8007010246043a680b19c720ec449940ab87fe02048c083fd0f0e074c058803126e238ec05580b7822a3b9a058c3ff25be172c2e6877f03a61e14058856d274e02ac16b40b187fa01b41ff911881574b7c1ff937d0f0a0a543bf85cd026a172c3c3877d00e6074c05580ad9c763c9a055c7870f0a0a541fe877f006227041ff83fd0762000c09c932d18f215b411a807b01e901ce1fe839b2426219c1ea925f00e5023696e884280a720ec4d184430119013e029804f13d5028e1bd814f026d012e025856e813f07b4094407d95c201f45618727093a404c3478ad30a2a002456a85b5002227643c480148013111c00494b109e215c4739814080fb47bc56e405990c206ac51540018b9a1b0c36486cf0f0e01bc2e4833f00b224cc000810700fe004470780bb02e2329439a8bdd132a26445de83970b6a039c03e407f8ea21394079905b01a5000628a85c900b21d4403785cd12664e1405b92bb03920ee464e800100de173402c817d013e1b0c36787870b922d6c28c80151d9a01fa04fc78700de1e2412240598f0e01bc3c48515013e05f400a8915013e170c28a85cd0d9e4e1405b92ed121e01ec02c409f8b8614542e691150132025650e801080fb037468f406f8f0e1ae4364806f270a0254487406f8ea2027c36186cf0d720ccc7fb807d04a6018403789da813f027c139840b014502960009006814701f405183a101b5028e04f808100fa027c82885c9002209cc101800107f1027e03e817500c2036c12688ce80ff235c0ac407d80da0ccc00387510d721b3c36486c300fa05a41b8851500fe1ed404a9385019e0bb40f2804b2365025603d919880ff09cc4fe919880fb1b0c35c85c90666001c3a8893306d6057c153807d0d721b24367810a80fb1b2436786b9027215c499f8669233101be123824306d5017612889ba80ab03fc3fa4053853627aa027c07d142d00ee1458a0e805b014c50740118022297c0278a6d0cd61c2c3a1805514ce17442108a6b0e36) (ReplayFast.packedGroup 6 0x1400885b51f0d0136585801b03c61e2459e801f166e2cfc33c871513c6001400885b529ee22fc08e94e4803f005c00d80c303c61e24005801f167a2cfc59c8689009a278c0029539002101360e9803d845e0f5c259833303da31dc1f281631675007e0058017074a006c06181e30f12074c00f803d000e08bc1eb84b316b63a6c1f2865b00a62f145e68aa71742174423d839d05120fec02640538036030c3c481d3002e00f425983e503c6405445e903707ae007c0058b5b0cb60ccc12e80071d3608bc03b93a3270a2e7c5d18cd30ef101365e2814704bd00f600f800b001d007e00580170036078c3c481d30cf21c54410888709760efc00f83f707ea004404f80b1032e00143898a091416281439780c70d4228048f085ab0c1e417a00fc0c303c600f4008801f0502010e34490152a7222fc20e8b191002241200fc9e1003e281201ec0b1032e00143898a091416235480a860f117e17bc40081f30565005e00d803d009a004400b878903a612ec1df804303c6098c029886f16c9014e026800b030d013600d80170cf21e240e984bb077e010c471804d197a00f402988c110ee078c131806f00f24fa44d680c7159101e600d800b146609fc00b86790f12074c25d83bf0086238c01e8053117a40dc85e81e280a7078c13194f7258e275c0bd805304fe409405c800b16c9014e0f18053018e28cc2d38b64807b006c3c481d3002e12ec1df804311c6013465e81e30d122cc4150807929ee4b1c1f889d7002200f40058a33052606249c78b3280f32cc412d81e30d12230445e90371f263e64008803d001628cc48e88a7125a275c599847f271e09fa026c4bb077e078c25c80790542004470292c7117e22f44008f93009a2c2c9848b30809b078c1318b0f07162412021c1e316da2cfc5ea83eb0c621a2445e95191f26010a00bc01b03c61e240e9801716da2cfc5ea83eb0c6222f47c98af300872aa425c8b1f26120a8200bc01b21ce1e2447181e3002e004470292c7118242b4929841b203e13ec13384070c22074c86283410a8204842268f5b1b7e13341178c4127fa2a6a00bc7890036238c87380c303a601e465e8043002e09fc026938f0c2e131409040178f12006c47180c303c60a8401e8017070a28ca03cc4b900bd01be01e82a0809b031c021c7891932006c0f1828913ae5382007c78900861d140078197000a28145048a071416149c2e8861111ce278a021c01b03c5003e3c48011001e2f1458c8bc3178e0d0456792c6801f004429385af01c2003a01dc01b0f1500de37990a080472f745e786890b6a14942e882d48017002c2e185c90b9a0a9401b80230d9e029498f8231222a4674272810f0126193c32b864b00361d3c63c82b5007601bc05583b1003a010c0268069032501364e5826f002100ee88a919d015a21fc42182c5058e01a201bc037263e002c2e18c790b92173415281c502fa006c00b803b0f1203b41cd80b107be068c787403b82fa27ac97b90ce806f002c2e485cd0b860a940e281c3027605f4297810f00c602943278657003600ec4eb8005044a0bbc0309367045e1e2a005d31f0a5e002c00d81d3200e3e5c0be80790f12078c026832f006e00ec01389e72a1640b203cc00b02fa005c64c405f800a0a82005c00b034e016e2f48140801714bc005805983a63e42005c05900b6002c0a08579002e2f5459e872307ca006c2df878b080e083c803823903ee192c8b291ef16b61db445f8c550dfe464202dc00b07ca4c7c3c38407081601640a085830b0a06642df8789200e00646ae930f22ca499449981fb25f60afc4e689d31c76241a005c059002e05042c2800b269e4ba412a92130022016c2df90071f2e357486a8b3d17aa07fc6a4405b802e006c2df90071aba2cf45ea83f700b5002e0a085bf0015013e7048e57034a3c8a005d4d902821d3c987800b009e004450e8fe1011a433c02ec1b113f5013e5078e3b052e3c82005d00701264d14005800721fd005e00b864b03a6401a00bc017009e016629785cb24b9005e027931f0a9e074c8038f97054a4c3c2e4818d00ba005c0e9801b0b1201645d3874f09fe07bc0be807914f501666408e271ef23a2c6e7932d16ee187c2dd40178036074c7cb804f268a0a9402e9007263e06342e4930f01261d3c04b809b00b2017c03c801702d501e650e8fe110c2210c0d289fa802f13fc6408f791b9e4cb42db811d00f2005c135405f800a001c02f90fe80b3074c00d874f02fa02d405d8a1d1fc2016415f40bb8d52294427f93f71902294c97d88870f1502d60be81d30e9e02f4008409b812e074c7cb804f054a01742e4930f200e193c23a931f016a026c0be874f01760b3c05ec3f7143a3f8415f40bb9902373c97d811d01e22c7a05acf9716a213fc6e78c81023a4cb458f801700f1026e354801b0f16074c04d83eb16d9026e3938661202a2304415809b05a2548c640409b8e4e405445e8f9305924c241df84a7163d025e98f8ba3263e013c0e98f97054a0174803818d261e15e43828097168a026c0be8019149e16dc3c688431446183c97d94171675026e98f8120812f4c7c02782a50af2025c09081d30036126c5ad80be812f1a24382826302060fdc5b0817d0021017698f82b6809f1aa402781d30045013e354931f03a6401c7cb817d0c9e07148be804f03a6)))) (q (q (ReplayFast.packedGroup 6 0x38408980350096245479a401380020e6c007800501ee09b407a8013025e00640598175025a4cb200cd12b01ae00b4770859f1c6e4b22009c24f0055000e07b81d301c2000413687510246041c04382a7020a093c0019163019e4acc092822b00260064996902f000a064a001c26d0246041c3a880e1054e041430781f3007608240f28003001a15e401e8fe1026500f61f28001000a0fec01080b1141e009ca5288c1117e42b443886d3010a4d34516403b8ea20384083826d02460a9c082824f000200ae08a8216800309b43a883d51fee038400080770246454c01e806f1fc201f407b81050056019c0cd85fd007501f613683d5022e3fda037c0e107aa01dc8a9803d020e0834037407784da0f547fb80b501b6019c1ff806f817a4d3c987893280cf09b41ea8ff70036102a032c6eb19e1017e1d88000806300c402f80a88083031c0208d57035a38ba011caaf021e008a018c06525be0a8402f8399030e01dc04f937d0b96006c0188067084e42ac14c403180ee0a84032805f013e00c40b0801b00220cac855821e80cb01dc02f894d0542004404f806503e23f846ac40658542019403b81d318d50196150809f00ee017c0088fb3021201ba031c0ab035606cc67c403782c200c2007c01b001e01f40f1803700c614f201bc137163d003e061807d03c6003c38581390a7a002c03281e10a4a40942bd85b1117e22f442588710f1e156c39b902d0862183c05f8037227104e6031807d83c6003c20e80c3292e01f209bc00f0016078481288bd0f1e464c71d403b92f600ea004c0090075010e021803a826b0e5401d4049809200ea06fc0df007504ce0bf803a80ff01fc01d4131a8da00ea097d4cf007504a6134803a81ef03dc01d40c5818a00ea059c0b300750496244803a8247532401d4121993a00ea060c0c1007504760c7803a823737ec01d4119865a00ea08bc69700750146028803a8217042c01d4115a31200ea089cb270075044682d803a821b20b401d406180c200ea083d33700750416412803a8207420401d41018c4200ea07fc62d007503f6313803a81f31b2c01d40f58d9200ea079c6c5007503c6361803a81df1af401d40ed8d7600ea074c6b90075039e34d803a81cb1a5401d40e18cee00ea06ec6750075036e185803a81b31b3c01d40d38a3200ea064c515007502e628f803a816b0c4401d40a7861a00ea044c6d100750196032801b00c50196058853d01d204c400d81e30816442448640638016078c058806303a600ec05a808b1059018e0988065001607842da86a709161d3c0e9803b0a2a0cb441686dd257e03249ae8063145602fa032c48b00161d3c0328c9b03a600ec2cc93450ce21bb441d92ae80fb02c4098402181a62764044803b0ede008403e817d002a1acc05383d311320024569407d80422764044876f15ba2a2438088e1201201f2010c76f13b20014199800700761d441ea80ad004202e400a80250fa9035e8ab812881a7006c57040138672004a067d2b322c60cec09640cd837205ba055c1b10155031613881ea808f011c0db40678b36019c06240cb85b204e2025c1e50e5e25ac02540c78316387205ec3d5015a02e205dc00b002902e60068001800200ea05bc01b141d002628a8008816b145434c8a71016e39b406640438a2a0032004c043001102be2bc8102815b06ec8ab40ab835e0962054c01b080d003e00780a8814b003c0fc40a1801e24da04fc00f075900560078014813b003c4e9409b801e317a04bc00f02c9024e0078a288123003c2b3403b801e00ea046c00f07c102260078ade810b003c5184079801e283203bc00f07bd004e19d801280df073c0c14063a3fa02bc2b64053847a08dc754404d801e0f8a024c6bb0d8a1ed2021c2792086111c06c403f810a0d6c9098176807b001c0249156804714bc031401f807e378468881ad1cad005e1438f90801f1e240e9801b03c6005c00f803d001e2f545dd80230086001c11783d709663a6c5538c4317422824050809d1c9e00449c2817d05123ae45e24043874a2c7407c8011028e0fdc8ef812f011222fa011c3a50cf21c5441084bb14122c741df8005004600440a38132801f00f400f801b0186078c0e98689009a003c33c871509760efc029806f0ee622fc03c801107ee010c03b89e080f3065c00280778046282a037c091000a2e4a029c01b03c600f400b80c300a640540be83f70021014e0e9800f09760efc00b88870e2a19e4026801b03c61a2401e801f0186230445f8877100220240298991132a2c7c5de8aa914160c8c331800500220fdc097906d070608cc18285250e260d4c4c981f503e617bc251860f05fa0bdca7f82210369014e45f8023032e2c5c4378010804721c4400885726f20aca007c04d003e003c45f802310e22f3c0ee937b1771003e026801b03c600f400b80c3202a0fdc008817d001d008e026803d003e006c0f188bf10e2014c002801107ee01bc58f8023177901be46982670af60782029c9e10e22282a026c03d003e005c00d80c303c6074c003822f07ae12cc19981ed1d3631dc62183e5202a014c4978aa917462ef460c8bc702fa4bec0268a0a80a72a945dc8b9f18322f0c0be92fb140e01367298010807b005c00d80c303c61e240e98b3d167e00f400d81e30f122cf400f8b37167e013459d8b0b13c6) (ReplayFast.packedGroup 5 0x25c003808306b64dcc0368039002241440014039814a05d40e485cf0286158c66f401f876a0b14211808306b6007417d806d003e015c010401f8022414400f40358736003c026809d1e2900ae00b8013006a034c0648c79005631aa01ac01300d600e405285cf0b06161401a40398062023401f8c6a806b00c4070811d01ca02240a88035187a0db46148c1f0136305a01ac0e10062001c1139478806734b418a402f8b060502015c3bf0055009e1378c6a80330174421400980f2282c00c80b70012256c501401980162812004c019016e009c2d580091401009e05b802722a100a603080a70165008e00591fe802f002c0c3400d801e3c52005c1d30036004c00685cd001a002c06e90a102624dbc29b83630002060a005c017001a006c0058dbb00460cac2038028801700340b3937d268a109c00585cb1fa6003c793400b802e00340058aaf02ce0cac01483b100e500a60208010801b002c00d80130052005c87c809900e201b42c3800c8053006c00980110052074c50e4029a096006c00940178036004c005810d005e01b488c8017107603bc03a8029023208a409386f300b1005e086808b03a64d1400b402f821a046406481d31ce23e5c96085ce802702ec10540038026000a016cf171e1e06c4703402b84fe00e40f188990141004e03180ab1a0606a46f2400380ca3522000c02b0036000c0008005005e004c016402f800600041cd800f0075004e06d80e7002500ae00180010736003c0158751006600d4017403b83a63c82017c00f073600440178fe112621734094811301be04041b94037a096043c0058184806b00ac000800f0736000c01981bd01c201fc02d4033802200cc0d38035278634ca01ac1b303563442019c213036606c467f402f809e06ac06a401980162812001c003038e0062001c001012600cc0dd83fb004200bc1f2801b0002278400780b70d2200dc00180d9006900de05b869101d200d650581410e0e02ba019c0010126006c20580db018a045c01d402f83a60004002801107ca0e6c007802b005e34e40d78e0d006e01a2017c001000a0062015c001001e0e6c0e98f3480330ec43a88fe10195004e000800503a605f413d800f0736006407a8013005609dc01782bd201e02cc06081c303720034193828f0296161448a8e5f1dd2014c0ea402f849200140cf802d01fa17fc78e8ee11d46079c78d80eb006608dc72b80470292054c0958d9e805709b40f28e77005a3c8200cc0010736003c0e9817d000a067c07b80e104da1d44044810b0b921734064808f025e006403d802d0f8232bc7608ee11e4a3c7c72b802f01c601140ad4019a1ae)) (q (ReplayFast.packedGroup 4 0x24412584270546010200ac01502ce069c003801700220204000800f00160ccc98d836f022a085200bc167000e00140dc80b300420ccc0e9836f003a015a00ac00702da49947388135002600840e98057048e4602009c0812301001e00d80030b96000c0b38003034e00c400381d3002e033400a81bb03ae07642b892150a02023408189d7053e4afc649821101fe0142001c01b03a6000a007c04d0736003c04e802c8007000c08480190026029498780430b9e02e406980e901e2008c00f81c3011603445a485711d9a0442011c005038a017c14894ee803f006400192f70391006600181090046000c8ce8094800700ac000800324260d6c15f801f0022445400c401f8056000401a800324260d6c6358359076a025c90c8333000e1d4400980a502ea05e400f8025276e0cc40738277130500960528027028216140128c3d12a2046c51040278386029406980c90f6e039c17589510b0a15c47668120803f0294000921306b631ac04b8035000e252401c92e9005200da001c02b000200d419980071266024404b801f00060afc01380a5005e252401c802900aa00de08f8020805f02942a7819f067e070ca0980370f5234b45a58061005d00de05189fa804f00ac00182bf0022009c04580370031009e0138010800700ac00080351266) (q (ReplayFast.packedGroup 2 0xec400980010552002a000c001000d002e00281bb000e004c1d8809d0b8e0032002c0050b9a0052002c00502da4ba2002c0ed000e1d4402485cb01f6059c0058005015a05d40dc8333126600cc1b783b505e6012c052400b81e603e40b381a7000e1d44008937126fa00040e993bd001e002c46c93552636) (ReplayFast.packedGroup 0 0x12000c00380050376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32917 : (runProg 6 (evenMask 217) (s32917,get4 s32917 0) p32917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h77 h78 h91 h96 h106 h111 h112 h115 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s32917 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z888,(R (R (R Z4827 u32 32) u78 78) u96 96),Z888,Z888⟩,⟨Z1599,(R Z5793 u124 124),Z1599,Z1599⟩,⟨(R u115 Z2658 115),Z7228,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u1 Z182 1),Z3809,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1087,Z5034,Z1087,Z1087⟩,⟨(R u117 Z1900 117),Z6781,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2788 117),Z7462,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z384,(R Z4130 u91 91),Z384,Z384⟩,⟨Z1205,(R Z5289 u124 124),Z1205,Z1205⟩,⟨Z2034,Z6907,Z2034,Z2034⟩,⟨(R u57 Z2947 57),(R Z7663 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4437 u32 32) u96 96),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1363,Z5536,Z1363,Z1363⟩,⟨(R Z2267 u48 48),Z7080,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u51 51),(R Z4868 u78 78),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u42 Z1729 42),(R Z6224 u111 111),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u115 Z2693 115),(R Z7269 u111 111),(R u115 Z2693 115),(R u115 Z2693 115)⟩⟩,⟨⟨Z250,Z3860,Z250,Z250⟩,⟨Z1115,(R (R Z5118 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z1949 u46 46),Z6819,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u115 Z2845 115) 117),Z7510,(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨Z469,(R Z4254 u91 91),Z469,Z469⟩,⟨Z1235,(R (R Z5350 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2079,Z6944,Z2079,Z2079⟩,⟨(R u57 Z3002 57),(R Z7701 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z710,(R (R Z4466 u32 32) u96 96),Z710,Z710⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5594 u32 32) u96 96),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2388 112),Z7120,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3710,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z4926,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1802,Z6549,Z1802,Z1802⟩,⟨(R u53 Z2731 53),Z7413,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z315,Z3884,Z315,Z315⟩,⟨Z1135,Z5207,Z1135,Z1135⟩,⟨Z1970,Z6843,Z1970,Z1970⟩,⟨Z2898,Z7579,Z2898,Z2898⟩⟩,⟨⟨Z541,(R Z4327 u91 91),Z541,Z541⟩,⟨Z1290,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1290,Z1290⟩,⟨(R u42 Z2151 42),Z6996,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3078 u64 64),(R Z7745 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z739,Z4690,Z739,Z739⟩,⟨Z1505,(R (R Z5624 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u112 Z2493 112),(R Z7142 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1039 53),(R (R Z4980 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1848 68),Z6737,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z7442,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4007 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1167,(R (R Z5246 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2003,(R Z6871 u111 111),Z2003,Z2003⟩,⟨(R u57 Z2926 57),Z7634,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4379,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1329,(R (R Z5509 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2217,Z7044,Z2217,Z2217⟩,⟨(R u128 Z3196 128),Z7806,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5654,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2598,Z7191,Z2598,Z2598⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R (R Z4834 u32 32) u78 78) u96 96),Z897,Z897⟩,⟨(R Z1603 u96 96),Z5816,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u115 (R Z2662 u113 113) 115),Z7239,(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩⟩,⟨⟨(R u65 Z208 65),Z3828,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1095,(R (R Z5060 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u117 Z1909 117),Z6787,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2808 53),(R Z7471 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4166,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1211,(R Z5311 u124 124),Z1211,Z1211⟩,⟨Z2053,(R Z6913 u46 46),Z2053,Z2053⟩,⟨(R u57 Z2951 57),Z7676,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z4453 u32 32) u96 96),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1394,Z5541,Z1394,Z1394⟩,⟨Z2295,Z7096,Z2295,Z2295⟩,(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z956 115),(R Z4877 u78 78),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1761,(R Z6336 u46 46),Z1761,Z1761⟩,⟨(R u115 Z2699 115),(R Z7280 u111 111),(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1119,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1119,Z1119⟩,⟨Z1955,(R Z6825 u46 46),Z1955,Z1955⟩,⟨Z2859,(R Z7519 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4278,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1248 57),(R Z5370 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6972,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z3015 57),(R Z7709 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z714,Z4491,Z714,Z714⟩,⟨(R Z1470 u13 13),(R (R Z5599 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2414,(R Z7125 u111 111),Z2414,Z2414⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3718,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4938,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1813,(R Z6673 u46 46),Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z7424,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z323,Z3931,Z323,Z323⟩,⟨Z1153,(R (R Z5222 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1974,Z6848,Z1974,Z1974⟩,⟨(R u128 Z2902 128),Z7592,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z546,(R Z4346 u91 91),Z546,Z546⟩,⟨Z1302,(R Z5453 u91 91),Z1302,Z1302⟩,⟨(R u42 Z2160 42),(R Z7006 u111 111),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7760 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4726 u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1509,(R (R Z5630 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7149 u111 111),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3467⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3757,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),(R (R Z4987 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),Z6742,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),Z7448,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4070 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1176,Z5252,Z1176,Z1176⟩,⟨Z2010,(R Z6879 u46 46),Z2010,Z2010⟩,⟨(R u121 Z2930 121),(R Z7640 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4398,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1335,(R (R Z5515 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2225,(R Z7050 u111 111),Z2225,Z2225⟩,⟨(R u128 Z3200 128),(R Z7815 u111 111),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4807 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1565,Z5661,Z1565,Z1565⟩,⟨Z2602,Z7196,Z2602,Z2602⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R Z4843 u78 78),Z908,Z908⟩,⟨(R u65 Z1694 65),(R Z5870 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,Z7248,Z2677,Z2677⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3835,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1101,(R (R Z5075 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u117 Z1917 117),Z6791,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),(R Z7480 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4192,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1221,Z5329,Z1221,Z1221⟩,⟨Z2059,Z6935,Z2059,Z2059⟩,⟨(R u57 Z2955 57),Z7689,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z664,(R (R (R Z4457 u32 32) u96 96) u124 124),Z664,Z664⟩,⟨Z1410,Z5560,Z1410,Z1410⟩,⟨(R (R Z2320 u13 13) u46 46),Z7107,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3333⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4901 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,Z6456,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z7290 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3876,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1123,Z5140,Z1123,Z1123⟩,⟨Z1962,Z6831,Z1962,Z1962⟩,⟨(R Z2880 u64 64),(R Z7558 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z514,(R Z4302 u124 124),Z514,Z514⟩,⟨(R u57 Z1254 57),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),Z6982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3062,(R Z7720 u111 111),Z3062,Z3062⟩⟩,⟨⟨Z724,Z4520,Z724,Z724⟩,⟨(R u77 Z1476 77),(R (R (R Z5605 u32 32) u96 96) u124 124),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2418,Z7132,Z2418,Z2418⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z4955 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6719,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z7430 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z330,(R Z3988 u78 78),Z330,Z330⟩,⟨Z1157,(R (R Z5235 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1982,Z6857,Z1982,Z1982⟩,⟨Z2908,Z7599,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4359 u91 91) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1312,(R (R Z5461 u91 91) u124 124),Z1312,Z1312⟩,⟨Z2190,(R Z7023 u46 46),Z2190,Z2190⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7772 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z780 u48 48),(R Z4750 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1519,(R (R Z5641 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7160 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3778,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),Z4991,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),Z6751,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2780 117),Z7453,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4088,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1180,Z5260,Z1180,Z1180⟩,⟨(R Z2025 u111 111),Z6894,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2935 121),Z7645,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4414,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1339,(R (R Z5520 u32 32) u96 96),Z1339,Z1339⟩,⟨(R Z2237 u111 111),Z7071,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3231,(R (R Z7827 u46 46) u111 111),Z3231,Z3231⟩⟩,⟨⟨(R Z859 u113 113),(R (R Z4812 u78 78) u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1569,Z5717,Z1569,Z1569⟩,⟨(R Z2609 u113 113),Z7200,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z915,(R Z4850 u78 78),Z915,Z915⟩,⟨(R Z1706 u113 113),Z6125,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2681,Z7259,Z2681,Z2681⟩⟩,⟨⟨Z243,Z3841,Z243,Z243⟩,⟨Z1108,(R (R Z5102 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1937,Z6809,Z1937,Z1937⟩,⟨(R u117 Z2835 117),Z7501,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z440,(R (R Z4203 u32 32) u96 96),Z440,Z440⟩,⟨Z1231,(R (R Z5344 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u112 Z2070 112),Z6940,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2981 121),Z7695,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4462 u32 32) u96 96),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5587 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2342 u111 111),(R Z7114 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3694,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z4921,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1790 u51 51),Z6513,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u53 Z2726 53),Z7402,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z302,Z3880,Z302,Z302⟩,⟨Z1127,Z5166,Z1127,Z1127⟩,⟨Z1966,(R Z6836 u111 111),Z1966,Z1966⟩,⟨(R u128 Z2893 128),Z7568,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z523,(R (R (R Z4318 u32 32) u91 91) u96 96),Z523,Z523⟩,⟨(R u121 Z1279 121),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),(R Z6988 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3074 u64 64),Z7733,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u77 Z733 77),Z4620,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u77 Z1487 77),(R (R Z5619 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2423 u48 48),Z7137,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3733,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R Z4965 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z6727 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7438,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,(R (R Z5241 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1998,Z6861,Z1998,Z1998⟩,⟨(R u57 Z2918 57),(R Z7619 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4370 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1325,(R Z5484 u91 91),Z1325,Z1325⟩,⟨Z2207,(R Z7034 u111 111),Z2207,Z2207⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7791 u46 46) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u112 Z793 112),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1535,(R (R Z5649 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2581,(R Z7168 u46 46),Z2581,Z2581⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3801,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),Z5010,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1877 53),Z6759,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2784 117),(R Z7457 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4115,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1189,(R Z5282 u124 124),Z1189,Z1189⟩,⟨(R Z2029 u111 111),Z6902,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2941 121),(R Z7649 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4424 u32 32) u96 96),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1346,(R Z5529 u124 124),Z1346,Z1346⟩,⟨Z2242,Z7076,Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R (R Z7837 u46 46) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z877,(R Z4820 u78 78),Z877,Z877⟩,⟨Z1573,Z5726,Z1573,Z1573⟩,⟨(R u115 Z2646 115),Z7220,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z891,(R (R (R Z4829 u32 32) u78 78) u96 96),Z891,Z891⟩,⟨(R (R Z1600 u91 91) u96 96),Z5794,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u115 Z2659 115),(R Z7234 u46 46),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,Z5043,Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z6782,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),(R Z7464 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,Z4134,Z387,Z387⟩,⟨(R Z1207 u32 32),Z5291,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2036,Z6908,Z2036,Z2036⟩,⟨(R u57 Z2948 57),Z7665,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4438 u32 32) u96 96),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1364,Z5538,Z1364,Z1364⟩,⟨(R u112 Z2273 112),Z7087,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u51 51),(R (R Z4873 u78 78) u124 124),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1744,Z6316,Z1744,Z1744⟩,⟨(R u115 Z2695 115),(R Z7274 u46 46),(R u115 Z2695 115),(R u115 Z2695 115)⟩⟩,⟨⟨Z251,Z3861,Z251,Z251⟩,⟨Z1116,(R (R Z5119 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z1950 u46 46),Z6821,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2846 117),Z7513,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4262 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z5351 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6961,Z2083,Z2083⟩,⟨(R u57 Z3003 57),(R Z7702 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z711,(R (R Z4467 u32 32) u96 96),Z711,Z711⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5595 u32 32) u96 96) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7122,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3712,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z4929,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u115 Z1803 115),(R Z6553 u46 46),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u53 Z2732 53),Z7414,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z316,Z3885,Z316,Z316⟩,⟨Z1137,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1137,Z1137⟩,⟨Z1971,(R Z6844 u46 46),Z1971,Z1971⟩,⟨(R u128 Z2899 128),Z7582,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4328 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1296,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1296,Z1296⟩,⟨(R u42 Z2152 42),(R Z6997 u46 46),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7755 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u77 Z742 77),Z4692,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1506,(R (R Z5626 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u128 (R u112 Z2494 112) 128),Z7145,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),(R (R Z4982 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),Z6738,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z7444,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4015 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1169,Z5247,Z1169,Z1169⟩,⟨Z2004,(R Z6874 u46 46),Z2004,Z2004⟩,⟨(R u57 Z2927 57),Z7635,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4380,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1330,(R (R Z5510 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2219,Z7047,Z2219,Z2219⟩,⟨(R u128 Z3197 128),(R Z7809 u111 111),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5657,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2599,Z7192,Z2599,Z2599⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),Z899,Z899⟩,⟨(R (R Z1604 u91 91) u96 96),Z5824,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u115 (R Z2663 u113 113) 115),Z7242,(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3829,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1098,Z5062,Z1098,Z1098⟩,⟨(R u117 Z1911 117),Z6788,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2809 53),(R Z7475 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4167,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1212,Z1212⟩,⟨(R Z2055 u48 48),(R Z6914 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7682 u46 46) u111 111),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z4454 u32 32) u96 96),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1398,(R Z5556 u124 124),Z1398,Z1398⟩,⟨(R Z2316 u46 46),Z7097,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),(R Z4882 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1762 u106 106),Z6449,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2704,(R Z7283 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R Z275 u78 78),Z3873,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1120,(R (R Z5125 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1957,(R Z6826 u111 111),Z1957,Z1957⟩,⟨Z2865,Z7520,Z2865,Z2865⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4282,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1250 57),(R Z5387 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6976,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 (R u115 Z3036 115) 121),Z7712,(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨Z715,Z4492,Z715,Z715⟩,⟨(R Z1471 u13 13),(R (R Z5600 u32 32) u96 96),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2415,Z7128,Z2415,Z2415⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3719,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4939 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,(R (R Z6689 u46 46) u111 111),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z7425,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z327,Z3959,Z327,Z327⟩,⟨Z1154,Z5224,Z1154,Z1154⟩,⟨Z1975,Z6850,Z1975,Z1975⟩,⟨(R u128 Z2903 128),(R Z7593 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4354 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1305,(R Z5456 u91 91),Z1305,Z1305⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z7012 u46 46),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7763 u46 46) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z758,(R (R Z4736 u78 78) u91 91),Z758,Z758⟩,⟨Z1510,(R (R Z5631 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7154 u46 46),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3763,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),(R Z6744 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),(R Z7449 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4071 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,Z5256,Z1177,Z1177⟩,⟨Z2016,Z6886,Z2016,Z2016⟩,⟨(R u121 Z2931 121),Z7641,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4406,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1336,(R (R Z5517 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2230,Z7051,Z2230,Z2230⟩,⟨Z3203,(R Z7819 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4809 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1566,Z5678,Z1566,Z1566⟩,⟨Z2604,Z7197,Z2604,Z2604⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z911,(R Z4845 u78 78),Z911,Z911⟩,⟨(R u65 Z1698 65),Z5981,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2678,Z7252,Z2678,Z2678⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3837,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1104,Z5079,Z1104,Z1104⟩,⟨Z1919,(R Z6803 u111 111),Z1919,Z1919⟩,⟨(R u53 Z2822 53),(R (R Z7483 u46 46) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4198,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5340 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u112 Z2061 112),Z6936,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7692,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z666,(R (R (R Z4458 u32 32) u96 96) u124 124),Z666,Z666⟩,⟨(R Z1415 u32 32),Z5564,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2321 u13 13),Z7108,(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3689,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4903 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1770,(R Z6477 u46 46),Z1770,Z1770⟩,⟨(R u53 Z2722 53),Z7399,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3877,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1124,Z5142,Z1124,Z1124⟩,⟨Z1963,Z6833,Z1963,Z1963⟩,⟨(R Z2881 u64 64),(R (R Z7561 u46 46) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z515,Z4306,Z515,Z515⟩,⟨(R u121 Z1268 121),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6983,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3068,(R Z7723 u46 46),Z3068,Z3068⟩⟩,⟨⟨Z725,(R Z4544 u124 124),Z725,Z725⟩,⟨(R u77 Z1479 77),(R (R Z5606 u32 32) u96 96),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2419,(R Z7133 u46 46),Z2419,Z2419⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R Z4960 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z6720,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R Z7431 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z332,(R (R Z3990 u78 78) u91 91),Z332,Z332⟩,⟨Z1158,(R (R Z5236 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1984,Z6858,Z1984,Z1984⟩,⟨(R u57 Z2914 57),(R Z7601 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4362 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1313,(R Z5463 u91 91),Z1313,Z1313⟩,⟨Z2194,(R Z7027 u46 46),Z2194,Z2194⟩,⟨Z3158,(R Z7773 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R (R Z4755 u32 32) u78 78) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1520,(R (R Z5642 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7163 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3780,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R Z4999 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1865,Z6752,Z1865,Z1865⟩,⟨(R u117 Z2781 117),Z7454,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4107,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1181,Z5266,Z1181,Z1181⟩,⟨Z2026,Z6895,Z2026,Z2026⟩,⟨(R u121 Z2937 121),Z7646,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z595,(R (R Z4421 u32 32) u96 96),Z595,Z595⟩,⟨Z1340,Z5521,Z1340,Z1340⟩,⟨(R Z2238 u111 111),Z7072,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3232 u64 64),(R Z7833 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z864,(R (R (R Z4813 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨Z1570,Z5719,Z1570,Z1570⟩,⟨(R Z2610 u113 113),(R Z7212 u111 111),(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,(R Z4851 u78 78),Z916,Z916⟩,⟨Z1712,Z6127,Z1712,Z1712⟩,⟨Z2684,Z7260,Z2684,Z2684⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1110,Z5104,Z1110,Z1110⟩,⟨(R Z1945 u46 46),Z6813,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2836 117),Z7502,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u42 Z453 42),(R (R Z4204 u32 32) u96 96),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R Z1232 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2071 112),Z6941,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7698,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z4463 u32 32) u96 96),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5589 u32 32) u96 96),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2376 112),(R Z7115 u111 111),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3696,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4922 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1796,(R Z6517 u46 46),Z1796,Z1796⟩,⟨(R u53 Z2727 53),Z7405,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z303,Z3881,Z303,Z303⟩,⟨Z1128,Z5168,Z1128,Z1128⟩,⟨Z1967,Z6839,Z1967,Z1967⟩,⟨(R u128 Z2894 128),(R Z7574 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z526,(R (R (R Z4319 u32 32) u91 91) u96 96),Z526,Z526⟩,⟨(R u121 Z1280 121),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2138 42),(R Z6989 u111 111),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3075 u64 64),Z7736,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u77 Z734 77),(R Z4638 u124 124),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u77 Z1490 77),(R (R Z5621 u32 32) u96 96),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R Z2424 u48 48),Z7139,(R Z2424 u48 48),(R Z2424 u48 48)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3735,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R Z4966 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R Z6728 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7439,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1164,(R (R Z5243 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1999,(R Z6865 u46 46),Z1999,Z1999⟩,⟨(R u57 Z2920 57),(R Z7620 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4371 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1326,(R Z5486 u91 91),Z1326,Z1326⟩,⟨Z2210,Z7038,Z2210,Z2210⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7792 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4773 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1544,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1544,Z1544⟩,⟨Z2582,(R Z7170 u111 111),Z2582,Z2582⟩,Z3496⟩⟩,⟨⟨⟨Z175,Z3803,Z175,Z175⟩,⟨Z1076,Z5011,Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R Z6760 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z7458 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4116,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1192,Z5283,Z1192,Z1192⟩,⟨Z2030,Z6904,Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z7650,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 Z640 77),(R (R Z4426 u32 32) u96 96),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1347,Z5530,Z1347,Z1347⟩,⟨(R u42 Z2245 42),Z7077,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3237,(R (R Z7843 u46 46) u111 111),Z3237,Z3237⟩⟩,⟨⟨Z882,(R Z4822 u78 78),Z882,Z882⟩,⟨Z1593,(R Z5729 u124 124),Z1593,Z1593⟩,⟨(R u115 Z2647 115),Z7221,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,(R (R (R Z4830 u32 32) u78 78) u96 96),Z894,Z894⟩,⟨(R (R Z1601 u91 91) u96 96),Z5803,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z7235 u111 111),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3826,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1090,(R Z5054 u124 124),Z1090,Z1090⟩,⟨(R u117 Z1905 117),Z6783,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2805,(R Z7465 u111 111),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4138 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R Z5300 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2040,Z6910,Z2040,Z2040⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7674 u46 46),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z4439 u32 32) u96 96),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1366,(R Z5539 u124 124),Z1366,Z1366⟩,⟨(R u112 Z2275 112),Z7089,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z944,(R Z4874 u78 78),Z944,Z944⟩,⟨Z1750,Z6329,Z1750,Z1750⟩,⟨(R u115 Z2696 115),(R Z7275 u111 111),(R u115 Z2696 115),(R u115 Z2696 115)⟩⟩,⟨⟨Z254,Z3862,Z254,Z254⟩,⟨Z1117,(R (R Z5121 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1951,Z6823,Z1951,Z1951⟩,⟨(R u117 Z2847 117),Z7514,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4266,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1242 57),Z5364,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6964,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3011 57),Z7703,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z712,(R (R Z4468 u32 32) u96 96),Z712,Z712⟩,⟨Z1447,(R (R Z5596 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2412,Z7123,Z2412,Z2412⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3713,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4935,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u115 Z1805 115),Z6653,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u53 Z2735 53),(R Z7419 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,Z3886,Z317,Z317⟩,⟨Z1146,(R Z5213 u91 91),Z1146,Z1146⟩,⟨Z1972,(R Z6845 u111 111),Z1972,Z1972⟩,⟨(R u128 Z2900 128),Z7586,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4334 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1299,(R Z5443 u91 91),Z1299,Z1299⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6998 u111 111),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7756 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u77 Z743 77),Z4719,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1507,(R (R Z5628 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u112 Z2495 112),Z7146,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3754,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R (R Z4983 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),Z6739,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),Z7445,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4035 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1172,Z5249,Z1172,Z1172⟩,⟨Z2007,(R Z6875 u111 111),Z2007,Z2007⟩,⟨(R u57 Z2928 57),Z7637,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4386,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1332,(R (R Z5512 u32 32) u96 96),Z1332,Z1332⟩,⟨Z2223,Z7048,Z2223,Z2223⟩,⟨(R u128 Z3198 128),Z7810,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4801 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5659,Z1553,Z1553⟩,⟨Z2600,Z7193,Z2600,Z2600⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z901,(R (R (R Z4836 u32 32) u78 78) u96 96),Z901,Z901⟩,⟨(R u65 Z1689 65),(R Z5836 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z7244 u46 46),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩⟩,⟨⟨(R u65 Z213 65),Z3830,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1099,Z5064,Z1099,Z1099⟩,⟨(R u117 Z1913 117),(R Z6789 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2810 53),(R Z7476 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4174,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1215,(R Z5319 u91 91),Z1215,Z1215⟩,⟨(R Z2056 u48 48),Z6915,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2953 57),(R Z7683 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z651 77),(R (R Z4455 u32 32) u96 96),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1403,Z5557,Z1403,Z1403⟩,⟨(R (R Z2318 u13 13) u46 46),Z7102,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,Z3317⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨Z970,(R (R Z4891 u78 78) u124 124),Z970,Z970⟩,⟨(R Z1763 u106 106),Z6453,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2705,(R Z7284 u111 111),Z2705,Z2705⟩⟩,⟨⟨(R Z276 u78 78),Z3874,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1121,(R (R Z5126 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1959,Z6829,Z1959,Z1959⟩,⟨Z2869,(R Z7528 u111 111),Z2869,Z2869⟩⟩,⟨⟨Z493,Z4290,Z493,Z493⟩,⟨(R u57 Z1251 57),Z5393,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2095 57),(R Z6978 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3037 121),(R Z7715 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z722,Z4499,Z722,Z722⟩,⟨(R Z1472 u13 13),(R (R Z5602 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2416,Z7129,Z2416,Z2416⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z6716,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z7427,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z328,Z3971,Z328,Z328⟩,⟨Z1155,Z5226,Z1155,Z1155⟩,⟨Z1976,(R Z6852 u46 46),Z1976,Z1976⟩,⟨Z2904,(R Z7594 u111 111),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),(R Z4355 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,(R Z5458 u91 91),Z1310,Z1310⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z7013 u111 111),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7764 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z760,(R (R (R Z4738 u32 32) u78 78) u96 96),Z760,Z760⟩,⟨Z1517,(R (R Z5639 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z7155 u111 111),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3775,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R (R Z4989 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),(R Z6745 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),(R Z7450 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4072 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1178,Z5257,Z1178,Z1178⟩,⟨Z2022,Z6890,Z2022,Z2022⟩,⟨(R u121 Z2933 121),Z7643,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4407,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1337,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1337,Z1337⟩,⟨Z2235,Z7068,Z2235,Z2235⟩,⟨Z3209,(R Z7823 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1567,Z5694,Z1567,Z1567⟩,⟨(R Z2607 u113 113),(R Z7198 u46 46),(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,(R (R Z4846 u78 78) u124 124),Z913,Z913⟩,⟨(R u65 Z1700 65),Z5985,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,(R Z7253 u46 46),Z2679,Z2679⟩⟩,⟨⟨Z228,Z3839,Z228,Z228⟩,⟨Z1105,Z5080,Z1105,Z1105⟩,⟨Z1924,Z6807,Z1924,Z1924⟩,⟨(R u117 (R u115 Z2833 115) 117),(R Z7484 u46 46),(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4201 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1229 u96 96),(R (R Z5341 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2064 112),Z6937,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2977 121),(R Z7693 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,(R (R (R Z4459 u32 32) u96 96) u124 124),Z669,Z669⟩,⟨(R Z1419 u32 32),Z5565,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u77 Z2328 77),Z7112,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4908 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,Z6493,Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z7400,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1125,Z5159,Z1125,Z1125⟩,⟨Z1964,Z6834,Z1964,Z1964⟩,⟨(R Z2883 u64 64),(R Z7562 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z517,(R Z4314 u91 91),Z517,Z517⟩,⟨(R u121 Z1270 121),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6985,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3072,(R (R Z7727 u46 46) u111 111),Z3072,Z3072⟩⟩,⟨⟨(R Z731 u13 13),Z4552,(R Z731 u13 13),(R Z731 u13 13)⟩,⟨(R u77 Z1481 77),(R (R Z5607 u32 32) u96 96),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2420,(R Z7134 u111 111),Z2420,Z2420⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3729,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R (R Z4963 u91 91) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z6722,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z7434,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z333,(R Z3994 u78 78),Z333,Z333⟩,⟨Z1160,(R (R Z5238 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1986,(R Z6859 u46 46),Z1986,Z1986⟩,⟨(R u57 Z2916 57),(R Z7609 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4366 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1315,(R (R Z5478 u91 91) u124 124),Z1315,Z1315⟩,⟨Z2196,(R Z7028 u111 111),Z2196,Z2196⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7783 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4756 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1531,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1531,Z1531⟩,⟨Z2560,(R Z7164 u111 111),Z2560,Z2560⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3782,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),Z5000,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z6754,Z1871,Z1871⟩,⟨(R u117 Z2782 117),Z7455,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4112 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1182,Z5267,Z1182,Z1182⟩,⟨(R Z2027 u111 111),(R Z6897 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2938 121),Z7647,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4422 u32 32) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1342,Z5524,Z1342,Z1342⟩,⟨(R Z2240 u111 111),Z7073,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3233 u64 64),(R Z7834 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z869,(R Z4814 u78 78),Z869,Z869⟩,⟨Z1571,(R Z5722 u124 124),Z1571,Z1571⟩,⟨(R Z2611 u113 113),Z7216,(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4856 u78 78) u124 124),Z917,Z917⟩,⟨(R u42 Z1720 42),Z6129,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2690 u51 51),(R Z7261 u46 46),(R Z2690 u51 51),(R Z2690 u51 51)⟩⟩,⟨⟨Z248,Z3858,Z248,Z248⟩,⟨Z1113,(R (R Z5115 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1947,(R Z6814 u46 46),Z1947,Z1947⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z7508 u46 46),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R u42 Z459 42),Z4211,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R Z1233 u96 96),(R (R Z5348 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2073 112),(R Z6942 u46 46),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,Z7699,Z2999,Z2999⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4464 u32 32) u96 96),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5590 u32 32) u96 96),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2377 112),Z7118,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3707,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4924 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u115 Z1797 115),(R Z6519 u46 46),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u53 Z2728 53),(R Z7408 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z304,Z3882,Z304,Z304⟩,⟨Z1129,Z5179,Z1129,Z1129⟩,⟨Z1968,Z6840,Z1968,Z1968⟩,⟨(R u128 Z2896 128),Z7576,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z532,(R Z4322 u91 91),Z532,Z532⟩,⟨(R Z1282 u91 91),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u42 Z2140 42),Z6992,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3076,(R Z7738 u111 111),Z3076,Z3076⟩⟩,⟨⟨Z736,Z4679,Z736,Z736⟩,⟨Z1495,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1495,Z1495⟩,⟨(R u112 Z2491 112),Z7140,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),Z4968,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1837 4),Z6733,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),(R Z7440 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1165,Z1165⟩,⟨Z2000,(R Z6866 u111 111),Z2000,Z2000⟩,⟨(R u57 Z2921 57),(R (R Z7627 u46 46) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4374,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1327,(R Z5487 u91 91),Z1327,Z1327⟩,⟨Z2212,Z7042,Z2212,Z2212⟩,⟨(R Z3183 u46 46),Z7803,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z811,(R Z4775 u78 78),Z811,Z811⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5651 u32 32) u96 96) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2585,Z7189,Z2585,Z2585⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3806,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1077,(R Z5026 u124 124),Z1077,Z1077⟩,⟨(R u53 Z1881 53),(R Z6761 u111 111),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2786 117),Z7459,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4118,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1198,Z5284,Z1198,Z1198⟩,⟨Z2031,Z6905,Z2031,Z2031⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7656 u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z4428 u32 32) u96 96),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1349,Z5533,Z1349,Z1349⟩,⟨(R u42 Z2256 42),(R Z7078 u46 46),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u128 Z3244 128),(R (R Z7849 u46 46) u111 111),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z885,(R Z4824 u78 78),Z885,Z885⟩,⟨Z1594,Z5730,Z1594,Z1594⟩,⟨(R u115 Z2648 115),(R Z7223 u46 46),(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z895,(R (R (R Z4832 u32 32) u78 78) u96 96),Z895,Z895⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5815 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u115 (R Z2661 u113 113) 115),Z7238,(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩⟩,⟨⟨(R u65 Z207 65),Z3827,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1093,(R Z5055 u124 124),Z1093,Z1093⟩,⟨(R u117 Z1907 117),Z6784,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z7468,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),Z4143,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1209,Z5302,Z1209,Z1209⟩,⟨(R Z2052 u48 48),Z6912,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2950 57),(R Z7675 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z4446 u32 32) u96 96),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1367,Z5540,Z1367,Z1367⟩,⟨(R (R Z2292 u106 106) u124 124),Z7095,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z950 115),(R Z4875 u78 78),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R Z1760 u106 106),(R Z6333 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u115 Z2698 115),(R Z7279 u46 46),(R u115 Z2698 115),(R u115 Z2698 115)⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z1118,(R (R Z5123 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1954,Z6824,Z1954,Z1954⟩,⟨(R u117 Z2848 117),(R Z7518 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4270,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1244 57),Z5369,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6967 u46 46),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z3012 57),(R Z7708 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z713,Z4490,Z713,Z713⟩,⟨Z1469,(R (R Z5597 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2413,(R Z7124 u46 46),Z2413,Z2413⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3716,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4937 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u115 Z1808 115),(R Z6657 u46 46),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u53 Z2736 53),Z7423,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z322,(R Z3915 u91 91),Z322,Z322⟩,⟨Z1151,(R Z5214 u91 91),Z1151,Z1151⟩,⟨Z1973,Z6846,Z1973,Z1973⟩,⟨Z2901,Z7588,Z2901,Z2901⟩⟩,⟨⟨(R Z545 u91 91),(R Z4338 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1300,(R Z5452 u91 91),Z1300,Z1300⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z7005 u46 46),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7759 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u77 Z745 77),(R Z4722 u124 124),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1508,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1508,Z1508⟩,⟨(R u128 (R u112 Z2496 112) 128),Z7147,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3458⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3756,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1044,(R (R Z4985 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u68 Z1854 68),Z6740,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),Z7447,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4042 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1174,Z5250,Z1174,Z1174⟩,⟨Z2009,(R (R Z6878 u46 46) u111 111),Z2009,Z2009⟩,⟨(R u57 Z2929 57),(R Z7639 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4390,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1334,(R (R Z5513 u32 32) u96 96),Z1334,Z1334⟩,⟨Z2224,(R Z7049 u46 46),Z2224,Z2224⟩,⟨(R u128 Z3199 128),(R (R Z7812 u46 46) u111 111),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4802 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,(R Z5660 u124 124),Z1564,Z1564⟩,⟨Z2601,Z7195,Z2601,Z2601⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,(R (R (R Z4837 u32 32) u78 78) u96 96),Z905,Z905⟩,⟨(R u65 Z1692 65),Z5837,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z7245 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z214 65),Z3833,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1100,Z5072,Z1100,Z1100⟩,⟨(R u117 Z1914 117),(R Z6790 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),Z7477,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4175,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1218,(R (R Z5327 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u112 Z2058 112),Z6934,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7688,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z663,(R (R Z4456 u32 32) u96 96),Z663,Z663⟩,⟨Z1404,Z5558,Z1404,Z1404⟩,⟨(R (R Z2319 u13 13) u46 46),(R Z7103 u46 46),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3682,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4900 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),Z6455,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2718 u124 124),(R (R Z7287 u46 46) u111 111),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1122,Z5132,Z1122,Z1122⟩,⟨Z1961,Z6830,Z1961,Z1961⟩,⟨Z2878,(R Z7535 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4298,Z512,Z512⟩,⟨(R u57 Z1253 57),(R Z5394 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2121 121),(R Z6979 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u115 Z3039 115) 121),(R Z7719 u46 46),(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨Z723,(R Z4502 u124 124),Z723,Z723⟩,⟨(R Z1473 u13 13),(R (R Z5604 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2417,Z7131,Z2417,Z2417⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4954 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z6718,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z7428,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z329,(R Z3986 u78 78),Z329,Z329⟩,⟨Z1156,Z5233,Z1156,Z1156⟩,⟨Z1977,(R Z6853 u111 111),Z1977,Z1977⟩,⟨(R u128 Z2905 128),Z7595,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4358 u91 91) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1311,(R Z5460 u91 91),Z1311,Z1311⟩,⟨Z2189,(R Z7018 u46 46),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7766 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4749 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1518,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1518,Z1518⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z7159 u46 46),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3776,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R (R Z4990 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),Z6746,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z7451,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4080,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1179,Z5259,Z1179,Z1179⟩,⟨(R Z2024 u111 111),Z6891,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2934 121),Z7644,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4410 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1338,(R (R Z5519 u32 32) u96 96),Z1338,Z1338⟩,⟨(R Z2236 u111 111),Z7070,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3211,(R Z7824 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4811 u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1568,(R Z5706 u124 124),Z1568,Z1568⟩,⟨(R Z2608 u113 113),(R Z7199 u111 111),(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,(R Z4848 u78 78),Z914,Z914⟩,⟨(R u65 Z1703 65),(R Z6016 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,(R Z7254 u111 111),Z2680,Z2680⟩⟩,⟨⟨Z237,Z3840,Z237,Z237⟩,⟨Z1107,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1107,Z1107⟩,⟨Z1928,Z6808,Z1928,Z1928⟩,⟨(R u117 Z2834 117),(R Z7486 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4202 u32 32) u96 96),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R Z1230 u96 96),(R (R Z5343 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2065 112),Z6939,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2979 121),(R Z7694 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R (R Z4461 u32 32) u96 96),(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨(R Z1420 u32 32),(R Z5585 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u77 Z2330 77),Z7113,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3692,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z4919,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1789 u51 51),Z6501,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u53 Z2725 53),Z7401,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z301,Z3879,Z301,Z301⟩,⟨Z1126,Z5163,Z1126,Z1126⟩,⟨Z1965,(R Z6835 u46 46),Z1965,Z1965⟩,⟨(R u128 Z2890 128),Z7567,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z518,(R (R (R Z4317 u32 32) u91 91) u96 96),Z518,Z518⟩,⟨(R u121 Z1271 121),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3073 u64 64),(R Z7728 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u77 Z732 77),Z4592,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u77 Z1485 77),(R (R Z5617 u32 32) u96 96),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2421,Z7135,Z2421,Z2421⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3732,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,(R Z4964 u91 91),Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z6725,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z7435,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R (R (R Z3997 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1161,(R (R Z5239 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1995,(R Z6860 u111 111),Z1995,Z1995⟩,⟨(R u57 Z2917 57),(R Z7615 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4369 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1316,(R Z5479 u91 91),Z1316,Z1316⟩,⟨Z2198,(R (R Z7031 u46 46) u111 111),Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7787 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u112 Z791 112),(R Z4757 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1533,(R (R Z5648 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2576,(R (R Z7167 u46 46) u111 111),Z2576,Z2576⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3799,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z5009 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),Z6758,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2783 117),Z7456,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4113,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1186,Z5277,Z1186,Z1186⟩,⟨(R Z2028 u111 111),(R Z6898 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2940 121),(R Z7648 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z4423 u32 32) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1343,Z5526,Z1343,Z1343⟩,⟨(R Z2241 u111 111),Z7074,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3234 u64 64),Z7835,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z873,(R Z4815 u78 78),Z873,Z873⟩,⟨Z1572,Z5723,Z1572,Z1572⟩,⟨(R u115 Z2645 115),Z7217,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R Z4858 u78 78),Z938,Z938⟩,⟨(R u42 Z1726 42),(R Z6156 u46 46),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2691 u51 51),(R Z7262 u111 111),(R Z2691 u51 51),(R Z2691 u51 51)⟩⟩,⟨⟨Z249,Z3859,Z249,Z249⟩,⟨Z1114,(R (R Z5116 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1948 u46 46),Z6818,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 (R u115 Z2844 115) 117),(R Z7509 u111 111),(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨Z461,Z4219,Z461,Z461⟩,⟨(R Z1234 u96 96),(R (R (R Z5349 u32 32) u96 96) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2076 112),(R Z6943 u111 111),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3000 57),Z7700,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z705,(R (R Z4465 u32 32) u96 96),Z705,Z705⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5592 u32 32) u96 96),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2382,Z7119,Z2382,Z2382⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨(R u4 Z989 4),Z4925,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u115 Z1799 115),(R Z6521 u111 111),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u53 Z2729 53),Z7412,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z306,Z3883,Z306,Z306⟩,⟨Z1134,(R (R Z5195 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1969,Z6842,Z1969,Z1969⟩,⟨Z2897,Z7578,Z2897,Z2897⟩⟩,⟨⟨(R Z540 u91 91),(R Z4326 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1288,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1288,Z1288⟩,⟨(R u42 Z2145 42),Z6995,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3077 u64 64),(R Z7744 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z737,(R Z4682 u124 124),Z737,Z737⟩,⟨Z1500,(R (R Z5623 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z7141 u46 46),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R Z4979 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),Z6736,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),(R Z7441 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4002 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1166,(R (R Z5245 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2001,(R Z6870 u46 46),Z2001,Z2001⟩,⟨(R u57 Z2922 57),Z7633,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4378,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1328,(R Z5498 u91 91),Z1328,Z1328⟩,⟨Z2213,Z7043,Z2213,Z2213⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7805 u111 111),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4778 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5652 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2597,Z7190,Z2597,Z2597⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3808,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1082,Z5027,Z1082,Z1082⟩,⟨(R u53 Z1885 53),Z6762,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),Z7461,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4120,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),Z5286,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2033,Z6906,Z2033,Z2033⟩,⟨Z2946,Z7661,Z2946,Z2946⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4436 u32 32) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1358,Z5534,Z1358,Z1358⟩,⟨(R u42 Z2258 42),(R Z7079 u111 111),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u128 Z3246 128)⟩,⟨⟨Z887,(R (R (R Z4826 u32 32) u78 78) u96 96),Z887,Z887⟩,⟨Z1595,(R Z5751 u124 124),Z1595,Z1595⟩,⟨(R u115 Z2649 115),(R Z7224 u111 111),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32917 ok32917)
