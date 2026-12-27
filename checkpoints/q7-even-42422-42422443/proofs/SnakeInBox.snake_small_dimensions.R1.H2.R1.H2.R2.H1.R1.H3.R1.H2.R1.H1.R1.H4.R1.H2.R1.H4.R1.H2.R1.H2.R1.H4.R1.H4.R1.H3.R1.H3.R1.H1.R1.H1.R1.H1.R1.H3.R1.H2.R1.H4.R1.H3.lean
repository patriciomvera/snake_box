import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s25772 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102265185058846) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 9150548944137946316878) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 8560136014899087638560) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 679987)) (node (node (lf 112159850864778) (lf 9371927868729675431980) (lf 112159850864778) (lf 112159850864778)) (node (lf 8707709976289488437388) (lf 7674539165976971395084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 1153030368069730352) (lf 6107619411) (lf 6107619411)) (lf 3547567)) (node (node (lf 2214797335) (lf 786486) (lf 2214797335) (lf 2214797335)) (node (lf 11437260579666835947542) (lf 8117288046444081840142) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6510272543) (lf 3547567)) (node (node (lf 4228112399) (lf 138552290541646) (lf 4228112399) (lf 4228112399)) (node (lf 1144019321196232862) (lf 1153042460952985622) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1049465172316979368) (lf 3473785))) (node (node (node (lf 873787397950750854) (lf 8412634118803669221406) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11879653541) (lf 981902374027870294) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 1153035864554209312) (lf 114912724033677) (lf 114912724033677)) (lf 66528305946681)) (node (node (lf 7600842263877932630150) (lf 117659421818926) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 8117315066942334484492) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441649815) (lf 1153035866164822072) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 1269787) (lf 1135026961187029046) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 1153049057485979662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510321753) (lf 3244369)) (node (node (lf 855771350710796430) (lf 15301640288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026932878649893058) (lf 6789194537325686030362) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1663147) (lf 10604306462))) (node (node (node (lf 1187975) (lf 86868935573534) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 1135032458745249888) (lf 11745452171) (lf 11745452171)) (node (lf 5436465167) (lf 1153049058962374692) (lf 5436465167) (lf 5436465167)) (lf 1007707)) (node (node (lf 11879456911) (lf 981880382721572910) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 1153024868095590412) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 1153042463503122492) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 2214813709) (lf 7600977394952135344186) (lf 2214813709) (lf 2214813709)) (node (lf 4094124077) (lf 7010483406417541988374) (lf 4094124077) (lf 4094124077)) (lf 107598678076771388835266596) (lf 3342687)) (node (node (lf 11476967587) (lf 16912449648) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 8117459189826991996954) (lf 4899528773) (lf 4899528773)) (lf 16980484301) (lf 14630469637))) (node (node (node (lf 10403029131) (lf 113261241024556) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 6493893502061884063756) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 1153042462026727462) (lf 62127843434573) (lf 62127843434573)) (lf 2089087)) (node (node (lf 1482905) (lf 12080513076) (lf 1482905) (lf 1482905)) (node (lf 3959857203) (lf 6936651389728249266190) (lf 3959857203) (lf 3959857203)) (node (lf 8389369947) (lf 1153042464174211142) (lf 8389369947) (lf 8389369947)) (lf 3359031)) (node (node (lf 2214846491) (lf 1144016568390123578) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148511) (lf 8560117995003019984918) (lf 34638576148511) (lf 34638576148511)) (lf 1908841) (lf 3285391)) (node (node (lf 1026915284316102818) (lf 981896876469731404) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15638012101) (lf 7010555469509138186272) (lf 15638012101) (lf 15638012101)) (lf 16040911023) (lf 117656804786262)))) (node (node (node (node (lf 286731) (lf 113260301500446) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 981897975981359182) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 8560145022098342395936) (lf 51132727140365) (lf 51132727140365)) (lf 8121131061)) (node (node (lf 1171471) (lf 7527082325669036064814) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 1153006176397639692) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777861) (lf 1153035865627951152) (lf 1777861) (lf 1777861)) (lf 3227913)) (node (node (lf 5972959257) (lf 16643981366) (lf 5972959257) (lf 5972959257)) (node (lf 66524279136281) (lf 1153012773601722382) (lf 66524279136281) (lf 66524279136281)) (lf 6107619407) (lf 3260741)) (node (node (lf 88521357582479) (lf 126458199326806) (lf 88521357582479) (lf 88521357582479)) (node (lf 4765294659) (lf 6789122479731647971354) (lf 4765294659) (lf 4765294659)) (lf 892971) (lf 3391869))) (node (node (node (lf 122887) (lf 9371873817837565493278) (lf 122887) (lf 122887)) (node (lf 15637815465) (lf 1135024762163822678) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 1153042461624074272) (lf 121509793800333) (lf 121509793800333)) (lf 1693419988130136120)) (node (node (lf 1140973581) (lf 126455514972206) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 6936768482219049484300) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777753) (lf 1153049060304551992) (lf 1777753) (lf 1777753)) (lf 3293463)) (node (node (lf 102815008776339) (lf 139646433230902) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124557991190806554) (lf 6789095455934860443670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6510288929) (lf 3227993)) (node (node (lf 6509830169) (lf 16912449632) (lf 6509830169) (lf 6509830169)) (node (lf 98531217785703672605851654) (lf 6936804518712649908250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389533805) (lf 86870479208478))) (node (node (node (lf 1253521) (lf 9298185920734395400222) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 139646433362016) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1153018272770555942) (lf 114912858267791) (lf 114912858267791)) (lf 14020088513050675347516)) (node (node (lf 14026940557) (lf 1135002771931267118) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 8117459182130410602508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733373595) (lf 8560226103384309628990) (lf 121510733373595) (lf 121510733373595)) (lf 3457325)) (node (node (lf 6241345549) (lf 8043708259921224646714) (lf 6241345549) (lf 6241345549)) (node (lf 8389107765) (lf 7969714098252183502870) (lf 8389107765) (lf 8389107765)) (lf 127558718357668) (lf 3424613)) (node (node (lf 55528894341157) (lf 139654889193596) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 1153040262198132762) (lf 5436416069) (lf 5436416069)) (lf 1957999) (lf 917509))) (node (node (node (lf 11476787339) (lf 125355869110316) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 5903633720499123699724) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 8560118009296671146032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141304358887615)) (node (node (lf 47832447049751) (lf 7600977391653600460852) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363716799950966136882) (lf 5903651735997144842254) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389369933) (lf 8560280156475442823248) (lf 8389369933) (lf 8389369933)) (lf 3211577)) (node (node (lf 34636831121423) (lf 13690994764) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216705567) (lf 8117414151631694954518) (lf 69823216705567) (lf 69823216705567)) (lf 62129454243881) (lf 3457393)) (node (node (lf 1368103) (lf 1135019264605683788) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8560081971703559094304) (lf 1663051) (lf 1663051)) (lf 1144045712428351662) (lf 95668115193886)))) (node (node (node (node (lf 1204359) (lf 125354929586206) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 1026933971449806926) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 8117450185926272122912) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2089209)) (node (node (lf 96216999387275) (lf 981880382318624814) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 7674566187574735667212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973401683) (lf 1153049059767681072) (lf 5973401683) (lf 5973401683)) (lf 3178765)) (node (node (lf 12416393367) (lf 112157702848566) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 7010591488410552565774) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6107553823) (lf 3211591)) (node (node (lf 105014032031895) (lf 139652339056726) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 7969714100451206758426) (lf 1613893) (lf 1613893)) (lf 811051) (lf 3506557))) (node (node (node (lf 1171591) (lf 9150548917749667250206) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 119854284406874) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 1153018272636338212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16712016089)) (node (node (lf 2214731789) (lf 139649654702126) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 6936804511016068513804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900403601495359512) (lf 1153029269363392572) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3244321)) (node (node (lf 120409073901723) (lf 117660227125306) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466222637226) (lf 8117261029244364079126) (lf 104466222637226) (lf 104466222637226)) (lf 53332555735073) (lf 3359067)) (node (node (lf 88521290481808) (lf 136354743648356) (lf 88521290481808) (lf 88521290481808)) (node (lf 118211393151171) (lf 7231970438291049119770) (lf 118211393151171) (lf 118211393151171)) (lf 7315693645) (lf 95666571755566))) (node (node (node (lf 1646745) (lf 9372062969021915398174) (lf 1646745) (lf 1646745)) (node (lf 33538124849165) (lf 9298276032309361573990) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416656582) (lf 7969849215037097885734) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 141304224653533)) (node (node (lf 1204243) (lf 837768493180338228) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 1153040261258608652) (lf 97318524526737) (lf 97318524526737)) (node (lf 120960977551514) (lf 1153042463637340222) (lf 120960977551514) (lf 120960977551514)) (lf 3211569)) (node (node (lf 6241624097) (lf 981886979791339578) (lf 6241624097) (lf 6241624097)) (node (lf 139100906021037) (lf 8117315072439892623382) (lf 139100906021037) (lf 139100906021037)) (lf 13208364209916567371846) (lf 3424615)) (node (node (lf 88255274414894044227608580) (lf 8412643151291691417676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047094345) (lf 7231862355198526914592) (lf 7047094345) (lf 7047094345)) (lf 7584210991) (lf 17046683653))) (node (node (node (lf 7453250302387237781643) (lf 138550008840236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 7010438364923710062604) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858317001) (lf 7969849220534656024624) (lf 114912858317001) (lf 114912858317001)) (lf 141304291885304)) (node (node (lf 84023517546408279848181766) (lf 1144013269855109172) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685058213) (lf 8117261024846317568014) (lf 12685058213) (lf 12685058213)) (node (lf 16980353229) (lf 1153049062452035672) (lf 16980353229) (lf 16980353229)) (lf 3359035)) (node (node (lf 34636696870935) (lf 138552156323916) (lf 34636696870935) (lf 34636696870935)) (node (lf 11732696719070564040734) (lf 1153025968278323222) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 62129454227529) (lf 3424627)) (node (node (lf 88859811084653856798556166) (lf 9150621000632472748108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 7674674284960909033504) (lf 13758980291) (lf 13758980291)) (lf 13577312605488510992432) (lf 9297942726354516951070)))) (node (node (node (node (lf 1597579) (lf 138549069316126) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 1144027563506270286) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 1153030366995988512) (lf 112713566560397) (lf 112713566560397)) (lf 2089175)) (node (node (lf 113811198697611) (lf 102266258800686) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155303) (lf 1153009474932572172) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106488855) (lf 8117423177522647384120) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 1777817) (lf 113256140750902) (lf 1777817) (lf 1777817)) (node (lf 1116994424494424216) (lf 1153025967741452302) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8523538463) (lf 3391821)) (node (node (lf 720663361889681550) (lf 14630649946) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13758931139) (lf 8117306067439661121562) (lf 13758931139) (lf 13758931139)) (lf 1941707) (lf 3441023))) (node (node (node (lf 204817) (lf 981871587702292510) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 9298276025712291807322) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 1153025969217847332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136904835801273)) (node (node (lf 5436088337) (lf 927837187193028654) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 7674692288364302270476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384921) (lf 8117504244514963456060) (lf 14564384921) (lf 14564384921)) (lf 3227941)) (node (node (lf 981871590588432522) (lf 12483166266) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 104466155389082) (lf 6125039690877872898070) (lf 104466155389082) (lf 104466155389082)) (lf 1876069) (lf 3539291)) (node (node (lf 10805772432) (lf 136354877866086) (lf 10805772432) (lf 10805772432)) (node (lf 8486430125394151096454) (lf 8560136011600552755226) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315497005) (lf 12483354682))) (node (node (node (lf 1006739467) (lf 102266124582956) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 972878681226281016) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071971074416623758) (lf 1153030367398641702) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 140754468831452)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 5682272792713718054926) (lf 97318457409680) (lf 97318457409680)) (node (lf 68725987057755) (lf 1153042464039993412) (lf 68725987057755) (lf 68725987057755)) (lf 3375413)) (node (node (lf 1302559) (lf 102262098362426) (lf 1302559) (lf 1302559)) (node (lf 138551150198956) (lf 1153018271696814102) (lf 138551150198956) (lf 138551150198956)) (lf 15638257863) (lf 3359083)) (node (node (lf 99517413531813) (lf 963882476886474828) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 8117315077937450762272) (lf 14564270279) (lf 14564270279)) (lf 8523735119) (lf 113258758275150))) (node (node (node (lf 112709673787531) (lf 927836087681400876) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488486564) (lf 5903651734897633214476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 7674728336952530599984) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249059064)) (node (node (lf 963853893275631750) (lf 13690830902) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930775) (lf 6789122473134578204686) (lf 34638441930775) (lf 34638441930775)) (lf 8523620443) (lf 3506491)) (node (node (lf 4228112411) (lf 13825212494) (lf 4228112411) (lf 4228112411)) (node (lf 140200551768223) (lf 8117504223624242528278) (lf 140200551768223) (lf 140200551768223)) (lf 136904835899593) (lf 3375481)) (node (node (lf 783718705347707014) (lf 9372081008709192351820) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698537163) (lf 1153022670414479392) (lf 14698537163) (lf 14698537163)) (lf 958547) (lf 9371756724247253647390))))) (node (node (node (node (node (lf 548869) (lf 837756398552432670) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 9298122896727891165262) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1153024869437767712) (lf 1679437) (lf 1679437)) (lf 13651140117477859147826)) (node (node (lf 918828891648401546) (lf 1135001672419639340) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1433647) (lf 7969687071156861091852) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 7969930285327948841008) (lf 6107586627) (lf 6107586627)) (lf 3383707)) (node (node (lf 3825410071) (lf 15301640246) (lf 3825410071) (lf 3825410071)) (node (lf 11437260579116744491030) (lf 8560009904213916385294) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8523620431) (lf 3178821)) (node (node (lf 88521357615255) (lf 139651802185806) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650795946142) (lf 1153049058022850582) (lf 139650795946142) (lf 139650795946142)) (lf 1117020816129196200) (lf 3187075))) (node (node (node (lf 106501) (lf 8043708244528061857822) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 9371927891819419615318) (lf 12416524453) (lf 12416524453)) (node (lf 130306960662733) (lf 8117540257918819696672) (lf 130306960662733) (lf 130306960662733)) (lf 66527500640313)) (node (node (lf 7600842271574581174406) (lf 119858445107246) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221903) (lf 8560036924712169029644) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564384919) (lf 1153040264211398712) (lf 14564384919) (lf 14564384919)) (lf 3211543)) (node (node (lf 3959676955) (lf 126450683084854) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665754) (lf 5903651740395191353366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510321745) (lf 3260753)) (node (node (lf 1318945) (lf 15435874400) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 6936768489915630878746) (lf 1630279) (lf 1630279)) (lf 130857723052202) (lf 927828393717252126))) (node (node (node (lf 1253511) (lf 1144001175227203614) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 126451354222688) (lf 12550758563) (lf 12550758563)) (node (lf 5302181903) (lf 6936768496512700645414) (lf 5302181903) (lf 5302181903)) (lf 1007675)) (node (node (lf 14026940559) (lf 9150566940944269787182) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688721) (lf 8117423153333391573004) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241869851) (lf 1153049060572987452) (lf 6241869851) (lf 6241869851)) (lf 3260711)) (node (node (lf 4093911067) (lf 918836585008037946) (lf 4093911067) (lf 4093911067)) (node (lf 68723570860077) (lf 7231844335302459260950) (lf 68723570860077) (lf 68723570860077)) (lf 128108474179749) (lf 3514795)) (node (node (lf 11476983971) (lf 17046683760) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 8117504225823265783834) (lf 5436416071) (lf 5436416071)) (lf 16980484269) (lf 14630469639))) (node (node (node (lf 11476770955) (lf 117659287601196) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 7674485122781442850828) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 1153049059096592422) (lf 62128917192783) (lf 62128917192783)) (lf 1720444884832075838)) (node (node (lf 12080840850) (lf 136351522422836) (lf 12080840850) (lf 12080840850)) (node (lf 3959873587) (lf 7010438366023221690382) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057741) (lf 1153049061244076102) (lf 68725987057741) (lf 68725987057741)) (lf 3424567)) (node (node (lf 18144022421519) (lf 113263388508236) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216705591) (lf 1153022669743390742) (lf 69823216705591) (lf 69823216705591)) (lf 62129454243941) (lf 3375473)) (node (node (lf 1026919682362613922) (lf 9150566957436944203852) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14564335817) (lf 7674638256163890004000) (lf 14564335817) (lf 14564335817)) (lf 17114718415) (lf 1144031962157006934)))) (node (node (node (node (lf 286739) (lf 117658348077086) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 9150566958536455831630) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 1153025968949411872) (lf 51132458639373) (lf 51132458639373)) (lf 8389566565)) (node (node (lf 81604190059559036492267526) (lf 8043591159733843034158) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61027123601455) (lf 6493974566855176880140) (lf 61027123601455) (lf 61027123601455)) (node (lf 1810629) (lf 8117540266714912718896) (lf 1810629) (lf 1810629)) (lf 3260681)) (node (node (lf 5973155865) (lf 16912449590) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 8117360104038119899150) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8523571287) (lf 3293509)) (node (node (lf 105014166282391) (lf 14362214486) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 6936696432321592819738) (lf 13356277955) (lf 13356277955)) (lf 909411) (lf 3416479))) (node (node (node (lf 188423) (lf 8043744273325080887326) (lf 188423) (lf 188423)) (node (lf 15637881001) (lf 1144031961552781398) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 1153049058693939232) (lf 130305886822541) (lf 130305886822541)) (lf 17249018089)) (node (node (lf 2214731791) (lf 11677859886) (lf 2214731791) (lf 2214731791)) (node (lf 131403384938639) (lf 7674638245168773726220) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769431) (lf 8117423179721670639676) (lf 66526963769431) (lf 66526963769431)) (lf 3326231)) (node (node (lf 120407194820755) (lf 139646433361974) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559963) (lf 6936669408524805292054) (lf 105016045559963) (lf 105016045559963)) (lf 6510223393) (lf 3277145)) (node (node (lf 6509830161) (lf 17046683744) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768226848774) (lf 7969822186842263846938) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7584194637) (lf 1116979578067157022))) (node (node (node (lf 1384593) (lf 9150620975343705309214) (lf 1384593) (lf 1384593)) (node (lf 26941055131685) (lf 1144052852273938528) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 8117396146029278461990) (lf 131405666967695) (lf 131405666967695)) (lf 14020088513050675216444)) (node (node (lf 11879587985) (lf 1144009971320225838) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 8117504218126684389388) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14765744330) (lf 1153035866567475262) (lf 14765744330) (lf 14765744330)) (lf 3408175)) (node (node (lf 6241624091) (lf 927843784262795322) (lf 6241624091) (lf 6241624091)) (node (lf 8389107757) (lf 8117288050842128351254) (lf 8389107757) (lf 8389107757)) (lf 129757741613220) (lf 3457381)) (node (node (lf 88253503491431971867082756) (lf 7896134317226884448332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 8560280126788628873242) (lf 5973286981) (lf 5973286981)) (lf 7584211047) (lf 917511))) (node (node (node (lf 13624270987) (lf 126455380754476) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 6124994649384040972300) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553901283135817486237712) (lf 1153022671488221232) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17114718399)) (node (node (lf 84022336846697872777953286) (lf 8043744285419708792884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 6493947546356924235790) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853197) (lf 1153042464845299792) (lf 14832853197) (lf 14832853197)) (lf 3227961)) (node (node (lf 2214846479) (lf 125358016593996) (lf 2214846479) (lf 2214846479)) (node (lf 34638307647519) (lf 1153024868766679062) (lf 34638307647519) (lf 34638307647519)) (lf 66527500755017) (lf 3482023)) (node (node (lf 56628003282983) (lf 1144026463994642508) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302231115) (lf 1153018272367902752) (lf 5302231115) (lf 5302231115)) (lf 62129856716849) (lf 783713203023888414)))) (node (node (node (node (lf 1335431) (lf 126454441230366) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 1035941170838765646) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114897932) (lf 1153029267484344352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2040039)) (node (node (lf 96217938927759) (lf 95663954509870) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 7969714092754625363980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106587207) (lf 7969840217733447778360) (lf 48934106587207) (lf 48934106587207)) (lf 3195149)) (node (node (lf 14563877015) (lf 1135019264605519926) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 1153022669206519822) (lf 101716906541208) (lf 101716906541208)) (lf 8523571231) (lf 3227975)) (node (node (lf 105014032031887) (lf 14630518874) (lf 105014032031887) (lf 105014032031887)) (node (lf 55530505183301) (lf 8117288053041151606810) (lf 55530505183301) (lf 55530505183301)) (lf 614443) (lf 3359103))) (node (node (node (lf 1237127) (lf 9371909846634584522782) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 1135026961187078234) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 8117396144929766834212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712016057)) (node (node (lf 3288473613) (lf 7600977388355065577518) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 7969822179145682452492) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900407449987383320) (lf 7969885255928744820796) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277089)) (node (node (lf 120409073868947) (lf 119859250413626) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466222637210) (lf 8559982887014198624278) (lf 104466222637210) (lf 104466222637210)) (lf 53332287299617) (lf 3440987)) (node (node (lf 10805821592) (lf 138553766936676) (lf 10805821592) (lf 10805821592)) (node (lf 127007486173379) (lf 7674692296060883664922) (lf 127007486173379) (lf 127007486173379)) (lf 7315693613) (lf 11677319173))) (node (node (node (lf 1646761) (lf 95669054717996) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 828739303894351884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936862535504150670) (lf 8117423167627042734118) (lf 936862535504150670) (lf 936862535504150670)) (lf 141304224653501)) (node (node (lf 1812127763) (lf 837768494254080052) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 8560280119092047478796) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698496154) (lf 1153049060707205182) (lf 14698496154) (lf 14698496154)) (lf 3244337)) (node (node (lf 6241624077) (lf 981886980865081402) (lf 6241624077) (lf 6241624077)) (node (lf 139100905971885) (lf 1153012774138593302) (lf 139100905971885) (lf 139100905971885)) (lf 13208364209916567371814) (lf 3457383)) (node (node (lf 99517413499043) (lf 9150512914241415659596) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159881) (lf 8117306070738196004896) (lf 7047159881) (lf 7047159881)) (lf 8523735143) (lf 17046683655))) (node (node (node (lf 5167521805) (lf 139649520484396) (lf 5167521805) (lf 5167521805)) (node (lf 130303739076749) (lf 7969669056758351577100) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858316945) (lf 8117423173124600873008) (lf 114912858316945) (lf 114912858316945)) (lf 141304291885304)) (node (node (lf 118208171548823) (lf 1135006070466281524) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524836) (lf 8559982882616152113166) (lf 103366442524836) (lf 103366442524836)) (node (lf 138553297944780) (lf 1153049062720471132) (lf 138553297944780) (lf 138553297944780)) (lf 3391803)) (node (node (lf 2080595991) (lf 139651667968076) (lf 2080595991) (lf 2080595991)) (node (lf 105015911243935) (lf 8117450180428713984022) (lf 105015911243935) (lf 105015911243935)) (lf 108807751488355205353373736) (lf 3473779)) (node (node (lf 88859811120682653817520134) (lf 1135019264605814860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698520779) (lf 7969822190140798730272) (lf 14698520779) (lf 14698520779)) (lf 13577312605488242360368) (lf 98966650126366)))) (node (node (node (node (lf 1335443) (lf 139648580960286) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1026933972255146062) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 7969930276531855818784) (lf 121509793849485) (lf 121509793849485)) (lf 1892567)) (node (node (lf 113811198828687) (lf 837765194645454894) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 7231862344203410636812) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151127) (lf 1153025970560024632) (lf 5839151127) (lf 5839151127)) (lf 3260687)) (node (node (lf 12416458905) (lf 117654187327542) (lf 12416458905) (lf 12416458905)) (node (lf 136351858360472) (lf 1153030365788028942) (lf 136351858360472) (lf 136351858360472)) (lf 8523472927) (lf 3457357)) (node (node (lf 855771900802187414) (lf 136354072559706) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15369543875) (lf 1153011674895384602) (lf 15369543875) (lf 15369543875)) (lf 1941675) (lf 3473791))) (node (node (node (lf 598033) (lf 9371927861033094037534) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 9372081016405773746266) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 8117450188125295378468) (lf 1695823) (lf 1695823)) (lf 1153058409375531192)) (node (node (lf 5436219409) (lf 9150512897748741242926) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 7969840193544191967244) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 1153035866433257532) (lf 16711885001) (lf 16711885001)) (lf 3260709)) (node (node (lf 981886983952621714) (lf 136351925076026) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548349) (lf 6493974572352735019030) (lf 1548349) (lf 1548349)) (lf 57731139018789) (lf 3244383)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1153024869035114522) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484325) (lf 102263641866298))) (node (node (node (lf 1812045835) (lf 8043618180232095678508) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 972878682836893752) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071970524325265550) (lf 8117504232420335550502) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 140754468831420)) (node (node (lf 12147957907) (lf 119858847760436) (lf 12147957907) (lf 12147957907)) (node (lf 97318457376912) (lf 5903633721598635327502) (lf 97318457376912) (lf 97318457376912)) (node (lf 6510321755) (lf 1153049061109858372) (lf 6510321755) (lf 6510321755)) (lf 3391797)) (node (node (lf 18144022454295) (lf 1135009369001033786) (lf 18144022454295) (lf 18144022454295)) (node (lf 138551150149804) (lf 7010591492808599076886) (lf 138551150149804) (lf 138551150149804)) (lf 15638257831) (lf 3391851)) (node (node (lf 125905692598437) (lf 963882477960216652) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 1153012774809681952) (lf 15638012103) (lf 15638012103)) (lf 8523735087) (lf 1135020364855738446))) (node (node (node (lf 112711552835723) (lf 8043744281021662281772) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 6493947545257412608012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912791199888) (lf 7969876242132420296752) (lf 114912791199888) (lf 114912791199888)) (lf 17249042680)) (node (node (lf 963857191877664902) (lf 13825065014) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772698647) (lf 6936696425724523053070) (lf 31339772698647) (lf 31339772698647)) (lf 6510305311) (lf 3522875)) (node (node (lf 34636696838159) (lf 126457662455886) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015844126878) (lf 8560226081394077073430) (lf 105015844126878) (lf 105015844126878)) (lf 136904835899561) (lf 3408249)) (node (node (lf 8486285992611741450374) (lf 8043744299713359953998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 7674692299359418548256) (lf 13893197963) (lf 13893197963)) (lf 958515) (lf 10603642910))))) (node (node (node (node (node (lf 286727) (lf 837756399626174494) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 9371909873022863589454) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 7969849211738563002400) (lf 51132727140421) (lf 51132727140421)) (lf 8389599349)) (node (node (lf 112161729912970) (lf 1144008871808598060) (lf 112161729912970) (lf 112161729912970)) (node (lf 34637904994343) (lf 8117261023746805940236) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832836805) (lf 8117504237917893689392) (lf 14832836805) (lf 14832836805)) (lf 3178761)) (node (node (lf 5972893719) (lf 15435874358) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 1153009475066789902) (lf 1515577) (lf 1515577)) (lf 6510207007) (lf 3195205)) (node (node (lf 88521357615247) (lf 119861129461846) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196232862) (lf 6051252716781923729434) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1117020815994978472) (lf 3219847))) (node (node (node (lf 303109) (lf 927828391100006430) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 1035945568885276758) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 1153040262600785952) (lf 121510062301325) (lf 121510062301325)) (lf 1693419988130267224)) (node (node (lf 7600842271574514024582) (lf 11677728814) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 96218744414351) (lf 1153012773467504652) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430036119) (lf 8560280143281303289912) (lf 14430036119) (lf 14430036119)) (lf 3227927)) (node (node (lf 6107160603) (lf 7516979254) (lf 6107160603) (lf 6107160603)) (node (lf 94905178124558541550600218) (lf 6125012669280108625942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510321697) (lf 3342673)) (node (node (lf 2214846489) (lf 917600) (lf 2214846489) (lf 2214846489)) (node (lf 56630687948871) (lf 8117360110635189665818) (lf 56630687948871) (lf 56630687948871)) (lf 1941613) (lf 963857190736281630))) (node (node (node (lf 1384583) (lf 8486529181489698734110) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 1135033558256894048) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 8117360117232259432486) (lf 114912858300559) (lf 114912858300559)) (lf 2072701)) (node (node (lf 10805715085) (lf 1035923578652721198) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 1153025967607234572) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107521051) (lf 8117459209618201296958) (lf 6107521051) (lf 6107521051)) (lf 3309863)) (node (node (lf 6241394715) (lf 918836586081779770) (lf 6241394715) (lf 6241394715)) (node (lf 8389107771) (lf 7305631311597431685142) (lf 8389107771) (lf 8389107771)) (lf 129757943210180) (lf 3375461)) (node (node (lf 93469629776035) (lf 138555109113976) (lf 93469629776035) (lf 93469629776035)) (node (lf 5973286983) (lf 1153035864151556122) (lf 5973286983) (lf 5973286983)) (lf 15906480301) (lf 786437))) (node (node (node (lf 13624254603) (lf 119858310889516) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 1152999579327774732) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 6936804530807277813808) (lf 62128917192781) (lf 62128917192781)) (lf 17249067247)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8117243010447808053262) (lf 1482805) (lf 1482805)) (node (lf 6510321741) (lf 8117540284307098763344) (lf 6510321741) (lf 6510321741)) (lf 3522871)) (node (node (lf 34636831121431) (lf 117661435084876) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576082975) (lf 7305757412386998288406) (lf 34638576082975) (lf 34638576082975)) (lf 66527500755045) (lf 3408241)) (node (node (lf 1026919682631049378) (lf 9298140910026889052236) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638077641) (lf 7969786161343779700768) (lf 15638077641) (lf 15638077641)) (lf 17114718383) (lf 139647037456480)))) (node (node (node (node (lf 548883) (lf 119857371365406) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 9298140911126400680014) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 7305793446681575456800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389566517)) (node (node (lf 81605370651179753903570950) (lf 8412526041208705155118) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 6789122472035066576908) (lf 34637770711055) (lf 34637770711055)) (node (lf 14765719748) (lf 1153040263674527792) (lf 14765719748) (lf 14765719748)) (lf 3293449)) (node (node (lf 1253527) (lf 17046683702) (lf 1253527) (lf 1253527)) (node (lf 94300641405253634983526424) (lf 8560081961807954444302) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 6107619359) (lf 3342661)) (node (node (lf 105014166282383) (lf 136353804124246) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624713411) (lf 7010483408616565243930) (lf 13624713411) (lf 13624713411)) (lf 909387) (lf 3441021))) (node (node (node (lf 319495) (lf 963857188119035934) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1026940568519573594) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 8117315080136474017828) (lf 130306960629901) (lf 130306960629901)) (lf 17249018073)) (node (node (lf 3288473615) (lf 136351119769646) (lf 3288473615) (lf 3288473615)) (node (lf 131404458745999) (lf 8117360102938608271372) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526963769417) (lf 1153025970828460092) (lf 66526963769417) (lf 66526963769417)) (lf 3490077)) (node (node (lf 102815008776331) (lf 112162668904506) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399583387) (lf 7010456384819777716246) (lf 103916399583387) (lf 103916399583387)) (lf 53332555800657) (lf 3293529)) (node (node (lf 10625756950164884619280) (lf 126459138850916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 113812943986883) (lf 8117396139432208695322) (lf 113812943986883) (lf 113812943986883)) (lf 7584194605) (lf 1134993976576671774))) (node (node (node (lf 1646737) (lf 1134993975838375966) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 9298194966416557129828) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 1153022670817132582) (lf 113813078204559) (lf 113813078204559)) (lf 14020088513050138345532)) (node (node (lf 14027071633) (lf 9298194936729743179822) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914660876304) (lf 1153035863212032012) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14765744282) (lf 8117540274411494113342) (lf 14765744282) (lf 14765744282)) (lf 3457327)) (node (node (lf 4093911053) (lf 8043744288718243676218) (lf 4093911053) (lf 4093911053)) (node (lf 103916399665325) (lf 8560009908611962896406) (lf 103916399665325) (lf 103916399665325)) (lf 1892455) (lf 3359079)) (node (node (lf 88255274378863047984037892) (lf 8043708269816829296716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 1153042461221421082) (lf 7047028805) (lf 7047028805)) (lf 8523751535) (lf 16643981317))) (node (node (node (lf 11476885643) (lf 11543642156) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 6493929530858903093260) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 8117414165925346115632) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140754603065534)) (node (node (lf 84023517438318590189256710) (lf 981883681256456244) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685090997) (lf 6936669404126758780942) (lf 12685090997) (lf 12685090997)) (node (lf 16980353243) (lf 1153049061915164752) (lf 16980353243) (lf 16980353243)) (lf 3277113)) (node (node (lf 4228128799) (lf 126457528238156) (lf 4228128799) (lf 4228128799)) (node (lf 69823216672815) (lf 8117423158830949711894) (lf 69823216672815) (lf 69823216672815)) (lf 66527500754985) (lf 3359091)) (node (node (lf 56628540203047) (lf 8486529206778466173004) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107537483) (lf 6936804522011184791584) (lf 6107537483) (lf 6107537483)) (lf 62129454063665) (lf 8486285987109820284958)))) (node (node (node (node (lf 1204363) (lf 10604118046) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 113257214640206) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301387) (lf 7674737335355692335136) (lf 121510062301387) (lf 121510062301387)) (lf 2040023)) (node (node (lf 113810124972175) (lf 95665028251694) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155307) (lf 8117288045344570212364) (lf 105015240155307) (lf 105015240155307)) (node (lf 5973401671) (lf 8117414170323392626744) (lf 5973401671) (lf 5973401671)) (lf 3244301)) (node (node (lf 1319065) (lf 963883575726948406) (lf 1319065) (lf 1319065)) (node (lf 136351858458792) (lf 1153024868229808142) (lf 136351858458792) (lf 136351858458792)) (lf 8523538511) (lf 3260743)) (node (node (lf 105014031999119) (lf 125358956118106) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953832472922519257092) (lf 8560009910810986151962) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 109412288176133264657432618) (lf 3383707))) (node (node (node (lf 1368199) (lf 981871586628550686) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 1144034160576036954) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 1153024869706203172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16711884985)) (node (node (lf 5435957261) (lf 918829987938271278) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 8117396131735627300876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384969) (lf 1153030368875036732) (lf 14564384969) (lf 14564384969)) (lf 3178789)) (node (node (lf 120409073868939) (lf 12483035194) (lf 120409073868939) (lf 120409073868939)) (node (lf 855787295844155546) (lf 1153006177068728342) (lf 855787295844155546) (lf 855787295844155546)) (lf 827491) (lf 3473755)) (node (node (lf 10805821584) (lf 139653278580836) (lf 10805821584) (lf 10805821584)) (node (lf 127008023109831) (lf 7969840201240773361690) (lf 127008023109831) (lf 127008023109831)) (lf 8389501005) (lf 11677319175))) (node (node (node (lf 900812294652559494) (lf 98967589650476) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 90673421238057828838834188) (lf 828752498033885220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 1153025969352065062) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141304224522429)) (node (node (lf 1237139) (lf 112162266251316) (lf 1237139) (lf 1237139)) (node (lf 97318457409704) (lf 1153042460281896972) (lf 97318457409704) (lf 97318457409704)) (node (lf 1810525) (lf 1153035866970128452) (lf 1810525) (lf 1810525)) (lf 3260721)) (node (node (lf 1279072875734892570) (lf 9298140900131284402234) (lf 1279072875734892570) (lf 1279072875734892570)) (node (lf 103916332548268) (lf 7010555464011580047382) (lf 103916332548268) (lf 103916332548268)) (lf 16040927463) (lf 3539303)) (node (node (lf 125905692565667) (lf 9298086866831360507980) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 1153011675298037792) (lf 13490512069) (lf 13490512069)) (lf 7449927759) (lf 963883579015348302))) (node (node (node (lf 5167751181) (lf 918828888426643500) (lf 5167751181) (lf 5167751181)) (node (lf 130304812884109) (lf 8117243009348296425484) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912791199944) (lf 8560145030894435418160) (lf 114912791199944) (lf 114912791199944)) (lf 141304291885304)) (node (node (lf 711652314142883974) (lf 12482723894) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772796967) (lf 1153006176531857422) (lf 31339772796967) (lf 31339772796967)) (lf 6510305367) (lf 3440955)) (node (node (lf 34636696870927) (lf 117661569302606) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866543) (lf 7674737329858134196246) (lf 140200551866543) (lf 140200551866543)) (lf 136904835916005) (lf 3539315)) (node (node (lf 96218610196643) (lf 1144026463994773580) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980235) (lf 8117396142730743578656) (lf 13758980235) (lf 13758980235)) (lf 13577312604388730732592) (lf 7896017198347805163550)))) (node (node (node (node (lf 1597587) (lf 7600977379558972555294) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 1135020364117442638) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 8117504229121800667168) (lf 121510062301381) (lf 121510062301381)) (lf 139654621610198)) (node (node (lf 6420178585566483398790) (lf 112161863598126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 8117306059743079727116) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839052823) (lf 1153029269094957112) (lf 5839052823) (lf 5839052823)) (lf 3293455)) (node (node (lf 14563942553) (lf 119853210615862) (lf 14563942553) (lf 14563942553)) (node (lf 1116994424494424216) (lf 1153035863346249742) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 12913153246644708950046) (lf 3178833)) (node (node (lf 855771900802187406) (lf 138553095848026) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13758963909) (lf 7010510430214329516058) (lf 13758963909) (lf 13758963909)) (lf 1958091) (lf 3539327))) (node (node (node (lf 598057) (lf 1026907583170740254) (lf 598057) (lf 598057)) (node (lf 11745452195) (lf 1035953265466703968) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 8117504231320823922724) (lf 5436465223) (lf 5436465223)) (lf 1024123)) (node (node (lf 9731956877) (lf 8043744282121173909550) (lf 9731956877) (lf 9731956877)) (node (lf 26941189365801) (lf 8117414146134136815628) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711884953) (lf 1153040264479834172) (lf 16711884953) (lf 16711884953)) (lf 3309861)) (node (node (lf 981886983952621706) (lf 138550948364346) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094124085) (lf 6789122477532624715798) (lf 4094124085) (lf 4094124085)) (lf 107598678076773038304280644) (lf 3277151)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 8117423161029972967450) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15906676941) (lf 13825531982))) (node (node (node (lf 1812062219) (lf 837764095133827116) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059301) (lf 936852083230507068) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 1153035864956862502) (lf 1712209) (lf 1712209)) (lf 140754468700348)) (node (node (lf 1253523) (lf 12080382004) (lf 1253523) (lf 1253523)) (node (lf 97318323159184) (lf 6493929531958414721038) (lf 97318323159184) (lf 97318323159184)) (node (lf 68725718605901) (lf 1153035867104346182) (lf 68725718605901) (lf 68725718605901)) (lf 3424565)) (node (node (lf 18144022454287) (lf 1144016568389992506) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 7969822184643240591382) (lf 1564735) (lf 1564735)) (lf 128108608413863) (lf 3457387)) (node (node (lf 125906229502117) (lf 981896875395989580) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 6789194540624220913696) (lf 14027399365) (lf 14027399365)) (lf 7449731119) (lf 1144027564110495822))) (node (node (node (lf 112711552868493) (lf 9371909854331165917228) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 6789095450437302304780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912791167120) (lf 8117450194722365145136) (lf 114912791167120) (lf 114912791167120)) (lf 3416479)) (node (node (lf 963857191810515078) (lf 14362001462) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 7010483402019495477262) (lf 34638307581975) (lf 34638307581975)) (lf 6510272591) (lf 3277119)) (node (node (lf 2080563215) (lf 13825343566) (lf 2080563215) (lf 2080563215)) (node (lf 139650796044462) (lf 1153035863883120662) (lf 139650796044462) (lf 139650796044462)) (lf 1117020816129425608) (lf 3424633)) (node (node (lf 1035920284480454790) (lf 963883576398102606) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 7969840204539308245024) (lf 14698504387) (lf 14698504387)) (lf 811091) (lf 918821190502891550))))) (node (node (node (node (node (lf 155659) (lf 112160789856286) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 981897974907617358) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 8117423164328507850784) (lf 44535388872717) (lf 44535388872717)) (lf 8121131109)) (node (node (lf 112161729937549) (lf 98967723868206) (lf 112161729937549) (lf 112161729937549)) (node (lf 26941189316623) (lf 8559982881516640485388) (lf 26941189316623) (lf 26941189316623)) (node (lf 1810649) (lf 8560226095687728234544) (lf 1810649) (lf 1810649)) (lf 3211529)) (node (node (lf 3825475609) (lf 917558) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136309) (lf 8117315068041846112270) (lf 66524279136309) (lf 66524279136309)) (lf 8523620383) (lf 3227973)) (node (node (lf 105014166282395) (lf 14362083414) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 6493974574551758274586) (lf 1597507) (lf 1597507)) (lf 909421) (lf 3375485))) (node (node (node (lf 565253) (lf 927828392173748254) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 117655261151318) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 8560280130087163756576) (lf 130306155323533) (lf 130306155323533)) (lf 1693419988130267192)) (node (node (lf 1187857) (lf 125356003328046) (lf 1187857) (lf 1187857)) (node (lf 105015105904783) (lf 6789194529629104635916) (lf 105015105904783) (lf 105015105904783)) (node (lf 118761685827734) (lf 1153042463234687032) (lf 118761685827734) (lf 118761685827734)) (lf 3277079)) (node (node (lf 6107389979) (lf 138546787385398) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 6493947550754970746902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6510288977) (lf 3178841)) (node (node (lf 6509830175) (lf 16643981408) (lf 6509830175) (lf 6509830175)) (node (lf 98530627489893313900199942) (lf 1153018271965249562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584194661) (lf 1035914784774340638))) (node (node (node (lf 1646727) (lf 9150611968144450551838) (lf 1646727) (lf 1646727)) (node (lf 6862972516324592599178) (lf 138546787516512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405666967751) (lf 8560081975002093977638) (lf 131405666967751) (lf 131405666967751)) (lf 14020088513050675347548)) (node (node (lf 11879456909) (lf 95665028595758) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 1153029266142167052) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584816600607743361050) (lf 8117504245614475083838) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375405)) (node (node (lf 4093861901) (lf 7896134307331279798330) (lf 4093861901) (lf 4093861901)) (node (lf 4094074925) (lf 7674566193072293806102) (lf 4094074925) (lf 4094074925)) (lf 129757943210148) (lf 3391845)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 8117540254620284813338) (lf 7047028807) (lf 7047028807)) (lf 1135037413527748780) (lf 1106016))) (node (node (node (lf 10403045515) (lf 11543511084) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 5682272791614206427148) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 8117396151526836600880) (lf 62128917192777) (lf 62128917192777)) (lf 17249067199)) (node (node (lf 47832447000599) (lf 139650057355316) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593337380) (lf 1153003977508569102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402717) (lf 1153040265822011472) (lf 8389402717) (lf 8389402717)) (lf 3178809)) (node (node (lf 2214846487) (lf 119860458373196) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705583) (lf 7969840199041750106134) (lf 69823216705583) (lf 69823216705583)) (lf 66528037642343) (lf 3441009)) (node (node (lf 1026919682631073957) (lf 112157703012428) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15638143177) (lf 8117360113933724549152) (lf 15638143177) (lf 15638143177)) (lf 16040714415) (lf 94568603549726)))) (node (node (node (node (lf 1138823) (lf 10603986974) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 9371927887421373104206) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 7674728328156437577760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7852564533)) (node (node (lf 81605370723245044590043142) (lf 11677384750) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169894) (lf 6936696424625011425292) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 1153042462697816112) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 10805780631) (lf 112156629106742) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289750265880) (lf 1153018271159943182) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 8523571279) (lf 3162439)) (node (node (lf 87421577519247) (lf 138552827412566) (lf 87421577519247) (lf 87421577519247)) (node (lf 111063963566275) (lf 7674566195271317061658) (lf 111063963566275) (lf 111063963566275)) (lf 909355) (lf 3473789))) (node (node (node (lf 581639) (lf 963857189192777758) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 1035947767908532314) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 8117360116132747804708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17249018041)) (node (node (lf 5435957263) (lf 138550143057966) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 1153018271025725452) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12691792317210438467608) (lf 8117450201319434911804) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178785)) (node (node (lf 120407194820747) (lf 113262180548666) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015911211163) (lf 7674539171474529533974) (lf 105015911211163) (lf 105015911211163)) (lf 53332555800609) (lf 3342681)) (node (node (lf 88521290481808) (lf 15301738596) (lf 88521290481808) (lf 88521290481808)) (node (lf 118211393167559) (lf 1153022670011826202) (lf 118211393167559) (lf 118211393167559)) (lf 8389501029) (lf 1144001175831429150))) (node (node (node (lf 1384601) (lf 1144001175227334686) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 9298276031209849946212) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405532684431) (lf 1153024869840420902) (lf 131405532684431) (lf 131405532684431)) (lf 114852565098911132447113276)) (node (node (lf 14027202705) (lf 102266661453876) (lf 14027202705) (lf 14027202705)) (node (lf 97318524526761) (lf 8117540246923703418892) (lf 97318524526761) (lf 97318524526761)) (node (lf 120960977551514) (lf 1153040264614051902) (lf 120960977551514) (lf 120960977551514)) (lf 3522863)) (node (node (lf 6241394701) (lf 963872581281824826) (lf 6241394701) (lf 6241394701)) (node (lf 139100906021045) (lf 1153009475603660822) (lf 139100906021045) (lf 139100906021045)) (lf 57731273252903) (lf 3408231)) (node (node (lf 88255274414891845003001860) (lf 927853679867445324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 1153049058291286042) (lf 5973352521) (lf 5973352521)) (lf 7584211023) (lf 16643981319))) (node (node (node (lf 13624369291) (lf 136350985551916) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 6789077436038792790028) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461164236816) (lf 1153024870511509552) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 141304359002361)) (node (node (lf 84023517546404981246148614) (lf 9298140896832749518900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622757) (lf 7010456380421731205134) (lf 12416622757) (lf 12416622757)) (node (lf 139103053766861) (lf 1153042465382170712) (lf 139103053766861) (lf 139103053766861)) (lf 3309881)) (node (node (lf 17044242358287) (lf 13691125836) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216672799) (lf 8560145016600784257046) (lf 69823216672799) (lf 69823216672799)) (lf 66528037642341) (lf 3391859)) (node (node (lf 88858040197222780681601030) (lf 9150611993433217990732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 7010591498306157215776) (lf 13893214411) (lf 13893214411)) (lf 13577312605488510992464) (lf 9150368773764572102686)))) (node (node (node (node (lf 1335435) (lf 136350046027806) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 1135020364117311566) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 8117459193125526880288) (lf 114912724082829) (lf 114912724082829)) (lf 2089191)) (node (node (lf 113810124955787) (lf 1144009971319881774) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510351) (lf 8560009903114404757516) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973401623) (lf 1153024871048380472) (lf 5973401623) (lf 5973401623)) (lf 3162383)) (node (node (lf 1515673) (lf 981897974504865846) (lf 1515673) (lf 1515673)) (node (lf 136351858458776) (lf 8117423154432903200782) (lf 136351858458776) (lf 136351858458776)) (lf 5839118367) (lf 3342663)) (node (node (lf 7010483411371519295630) (lf 126458467762266) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926681079912863791333380) (lf 1153009475872096282) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958125) (lf 3408255))) (node (node (node (lf 1630343) (lf 8412697169198452523038) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 1144034160576168026) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 8117423166527531106340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303956185305)) (node (node (lf 3288604689) (lf 7896134300734210031662) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1153022669072302092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711885015) (lf 7969930291925018607676) (lf 16711885015) (lf 16711885015)) (lf 3195173)) (node (node (lf 837756402512576650) (lf 126456320278586) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103366643761306) (lf 6051252714582900473878) (lf 103366643761306) (lf 103366643761306)) (lf 843875) (lf 3490139)) (node (node (lf 88521290481808) (lf 15435956326) (lf 88521290481808) (lf 88521290481808)) (node (lf 7896134315035445444742) (lf 8117414153830718210074) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389500973) (lf 117653515976709))) (node (node (node (lf 1138699) (lf 11543167020) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 828759095103651888) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656526) (lf 8117450189224807006246) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 139104127525053)) (node (node (lf 1269907) (lf 113261777895476) (lf 1269907) (lf 1269907)) (node (lf 797232803100295312) (lf 1153049057351761932) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332555817037) (lf 1153040265016705092) (lf 53332555817037) (lf 53332555817037)) (lf 3309873)) (node (node (lf 10478164998020239933452) (lf 1026922976333529146) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 138551150198964) (lf 8117360108436166410262) (lf 138551150198964) (lf 138551150198964)) (lf 131407277777063) (lf 3309929)) (node (node (lf 125906229436579) (lf 9371873843126332932172) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 7010510433512864399392) (lf 14027399367) (lf 14027399367)) (lf 7449927727) (lf 113258758144078))) (node (node (node (lf 81000834017446539126980612) (lf 918828889500385324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1153003977374351372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 1153025970023153712) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249059068)) (node (node (lf 7895918115861830975622) (lf 102261024309302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930791) (lf 6493974567954688507918) (lf 34638441930791) (lf 34638441930791)) (lf 6510305359) (lf 3473723)) (node (node (lf 2080595983) (lf 119860592590926) (lf 2080595983) (lf 2080595983)) (node (lf 140200551866527) (lf 1153030366324899862) (lf 140200551866527) (lf 140200551866527)) (lf 128108608659657) (lf 3252619)) (node (node (lf 127005338427555) (lf 9298276018015710412876) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 8560118000500578123808) (lf 13893198019) (lf 13893198019)) (lf 958563) (lf 8043591150937750011934)))) (node (node (node (node (lf 1597603) (lf 918821191845249054) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 981902372954128470) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323589) (lf 8560226086891635212320) (lf 130306155323589) (lf 130306155323589)) (lf 2039929)) (node (node (lf 7600770206283894702214) (lf 113261375242286) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 7010510422517748121612) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564384967) (lf 8560226100085774745656) (lf 14564384967) (lf 14564384967)) (lf 3326223)) (node (node (lf 14564139161) (lf 119854284357686) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 1153042460416114702) (lf 1531963) (lf 1531963)) (lf 12913288357932333383710) (lf 3211601)) (node (node (lf 855771900802154638) (lf 139652607492186) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15369609413) (lf 8117315074638915878938) (lf 15369609413) (lf 15369609413)) (lf 1958059) (lf 86870478733342))) (node (node (node (lf 79791760605869320014184452) (lf 1035914782559698974) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 125351842578528) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 1153042461892509732) (lf 44535523106831) (lf 44535523106831)) (lf 1040507)) (node (node (lf 10805715087) (lf 963865984212058158) (lf 10805715087) (lf 10805715087)) (node (lf 26941189365777) (lf 8560136003903971360780) (lf 26941189365777) (lf 26941189365777)) (node (lf 1117012018962432152) (lf 8560280145480326545468) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162407)) (node (node (lf 981886983751221386) (lf 139650460008506) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860085) (lf 6936696430122569564182) (lf 68723570860085) (lf 68723570860085)) (lf 107598678076773038304280612) (lf 3318163)) (node (node (lf 11208532131) (lf 16643981424) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8117450182627737239578) (lf 1646665) (lf 1646665)) (lf 15906676909) (lf 14362402902))) (node (node (node (lf 9597722763) (lf 112161729380396) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 5903597691702104670220) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 1153040263003439142) (lf 53331750412365) (lf 53331750412365)) (lf 139104060407996)) (node (node (lf 1482899) (lf 126455917625396) (lf 1482899) (lf 1482899)) (node (lf 3691421747) (lf 6789077437138304417806) (lf 3691421747) (lf 3691421747)) (node (lf 6241869901) (lf 1153040265150922822) (lf 6241869901) (lf 6241869901)) (lf 3473717)) (node (node (lf 34636831121435) (lf 1135009369001164858) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576148527) (lf 8117396137233185439766) (lf 34638576148527) (lf 34638576148527)) (lf 15503777959) (lf 3539307)) (node (node (lf 810742502202319010) (lf 8486484170782192386124) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270277) (lf 6936768493214165762080) (lf 14564270277) (lf 14564270277)) (lf 16040911055) (lf 117656804655190))) (node (node (node (lf 94567664820362) (lf 981879283209945132) (lf 94567664820362) (lf 94567664820362)) (node (lf 8707709974640019669132) (lf 6936669403027247153164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912656949392) (lf 1153029268558086192) (lf 114912656949392) (lf 114912656949392)) (lf 3514795)) (node (node (lf 1253401) (lf 14630469686) (lf 1253401) (lf 1253401)) (node (lf 11437260579666835947558) (lf 7674566188674247294990) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8523620439) (lf 3350935)) (node (node (lf 4228112407) (lf 136353267253326) (lf 4228112407) (lf 4228112407)) (node (lf 139650796044446) (lf 1153040261929697302) (lf 139650796044446) (lf 139650796044446)) (lf 1117020816129425576) (lf 3449251)) (node (node (lf 1035923583082487942) (lf 963883577471844430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 8117414157129253093408) (lf 14698504331) (lf 14698504331)) (lf 811059) (lf 86867861487646))))))
set_option maxRecDepth 524288 in
private def p25772 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc36246bd8e7e1af2382c7850e091afe3c186be8c071dd4301475f8ee6180a347c76d0c0516563af8594807f1a3c01f468d8d1a00fa343c687007d1a16342803e8643190c19043298c860ca2191c64306450c9e32183268c8f18f4323464f8c7a193a326c63d0c9933e631e8cf8898f1904263453f8a6a14fa2a0c5350a8137360198dcc9b5b00c46d646c78bca1b1a14ec21b0539356610c8d589ab700d46ad4d51818e35422abc0370aad35fe11c8d7e9acf179c6b342d980660b626a5c2191a9534e610f8d389a5f045c69741f9806a07e20fdc03503f507f601a81fc840300d410043bb806e0eea1dcc03707710ede01b83b6877b00dc1de41ff806a07fa050c0310141029601880a481ef00cc07b40f9806603e207ec03301f903ee01980fa814700c4051409d8062027204fc031013d03d601980f49bfb00c46fe4dfb8c7a37ea704c09d00d2381e03585a29c0b3244646862318d5380e4e088af058221c2700cc03197614cc65e4401803a00542004dff8ba6154a6fec0c3088a01ac04f4dfb8c82190c4aa4df9806e129a6fbcb19050e3152514ca290a0613fc5014a29942e14545144df5974e37ce0a08aae919b176c2e988cc9b8f00641fd8dc69be304740dc4def87de115a6f6c00f002204e26f5c819034e26a26cec63d1b391e4e29b85d703da154a378c63d0f251a0e34186f09bd3182c2d786498c7a1922364c76b0d91192e31e864a9a0b08cc6824d5d84b2168a3c9c6491aba1e4a6cecd9d0de11b3e31e86cf0c911d2e321823306be0c8236fc2e70e961dac36f4de78d9a1bda6ebcdd7007d37963b5874a9bc720041b788f48d131ddc344803e9b7311b46dc803e9b7f00fc6df81ca9bc31d243bf878c9bbf044402a4ddd8942067a6edc7270d431e0c350476f8f161dbc3014dd9807e1a243bb86d30595370e6e186a49baf1a4c343469d8dae1cfc34e49fd93fa13d427b84f9140927f64fe8a190a1228aa4fec50b0a1e27f26eaca070a2a287a6e9ca2309fa283a4fdc4ff0a0627ea6e8c9ab1b9f264c28589869b9b044c07a4dcb94963726519850b1451371e1dd845a8dc71dfc37147718efe1dc430146db85ce1e2c36d4dc58d321ca63bb87288d2f1e0c34b4dc38eee1ac26e0c7530ded1c7e38f86938f0a1a4a6dfc6b70d0d36f606681b88d1700fc345872a9b7336e4344446f879e042429984b308de36ee3948db98eee1c8235cc7770d7104f60618054827704f400a813a9b6f08340e54db589da19626b9c0cb036d1d662ca85ef1ae61d62691c643024e137c69146fb8e021bea3a9c76b0ea5358632183631ac11e4e3c98d6c9b6711ec3c34db1819e11fc6d7c05305b936b6060809e9b570e942a84da9891a369e1cc80209a3313942dc80751a3136962bf82270639368e1f7842e9b430fcc27584d09b3f1a2c01f46eb8eee1baa3c4c2250b051cb639686ef8e7e1bba363c3750cd91a0e34186c68ebb1d742ca467d8cfa1e226cec6830f0e19226cdc23f0b45366611f83750671365e04d84569b2b0e7c2174d93847e0dd419847318f2a1cc26c8c04d00a206c26abc03f1aae0c4216cc0d901f90b5616c804b05a9363e09884d28cc7176c31f836d0cc536361fd83f70041362e31f86470d9f1b3c6c4c63f0ba6198a3adc3ef1ae11cde34187590b291b2e2ca828f0eb61e2c365467f8cfe1cda6c2c3ff1b09361e03781331b0b0ff40104d8387ea0fc40104d81803a04e26bfc3510b8609e26bec7510f311c6e3b5871a9af716b423083eb00ea103a6bcc5f11aef1e243c587649aeb06d43b14d738f2a1d8a6b8c5c51a9135be2e68d6d8c7e198a6b5c5bd0b4535a62dd85469acf026c11f83730569359611f82b48d9f35743c946818d021b3a3a8c77f0ea10c5e18b85949ac7165439a876b0eb9358617183209abf08cc17183289abb1e543c346cd8ed61b326adc1f90bc207f26acc03503f217846934d578dda1a2e3b0868a8aaf0e2c1dc429d806a155c14e81fa9aab08640df81e29aa7032c0dc4299806a086c14c81f89aa309a403f4d4f9a9e2f7410b8be89a9f084c10a8bf69a9b045c02a4d398aba0f6c69c4d4b837e0782606cc0d07860f046074c0d982a0f246064d498472168a6a3c5df07de168a69bc2351a6d34e601a8d389a8b00d410e80549a87035c0714d4184260c2a69fc0d71a7b045c07146d18da20b2269dc04d0096010469cc1fd003e0eea69bc5e1056534d601b83db00a934ce61585ed184134c6137807e9a5f035c17780e29a5b01fc04085c504f134ae19581369a5303140d746d18da21ade3c286b69a4f086401a81bf03f9349601f83a70d0a1c3e3c1870e9a470c9c30084c69a4316ec32d4d1f87ca015268ec5e708b504be095812f0041346e67e84d307fa0ee223dc7950de111d623a804d08f5346622f83eb081d345e1d8802084ab16e412a4d1583360a7c0cc4d138d4a1ddc34c4d1187e61342687c64d0b120c82686c3f90995342e0ee8d09873e152a680c3230bf63402683c7970de71e2c379425580ea0952682c2e10641340e18a8bf89a030c942c4864899ff0f842c1471d8d2e1e0c38e4cfd87f2134a67dc63f0bb608bc33185950f2e0c5e3c5875a862b0c5c027831499f318142da864899ef0b8c19341b58f2a1e4a0d9c1b3009206d267ac4ed099515fe024804f05b915f62be80530afd) (q (ReplayFast.packedGroup 6 0x17342b786e51ad90e661cc838e9e431e6c3cc8e299bca1d2429f8627038e38a2271c4e311493af61cf85bd05e2152a685c1dd0b7e09e2271c5a909c6139c323860511591d0e3a18764916f3af43cc488d8ade14fc44486268a7b15bc29e48898e861dea319c11d1a09138e4448dc70b52138c326860d0c16221c1a5833b114e214c0ee85bf05e618cc2a3457b8b7a10bc21b8545019215ec2bc80549117139c1a2864c911322dc2d48d0b09ce191c305860d111a222470a84f91115342e2d48d0b0b52139c1a586470c16227445388bd10a535d6306833f0c91342e273864c916f12dc24388b6917b171468548b789fe140c27c88b71a1a22f243bc5bf10ed1b966ba85ee86071e4c0f687550dca0c0a78fc47508fe030c22d4f1d80be02f403f80811d96027478dc3ef0bce3bca38bc7170d3d10e62cb859d086510c621c8599086110b6216841b0b453c6612183369e2f0aac77941f18a9e07c278ac5bf0a8d3c4e01180b50d0918e61f2847e88b30f9c31c445388a61162788c5831e1f013c25f4f0d819e11fa785c049097d3c26064847c9d33013c74c4f0781d6002c0f74f05823606e2781c22705b53c061ed83bc9c130fcc7044eff831a115a6f7c5e31bdd3bf608e8eef1df701340dc4ef98bca0de43364ef78b2e167421a4ef58a4e3222779c5c51d053bc624e8b7e9ddf047425f4eed80a6012c23e4dcd81b23732775c0cb05b6013c0dc4ee9818a37c2761c5a91d853b9e067847d1dcb014c16d4ee38b86197a770c417084e168a76fc20f004a00ac0818d9e9dbb184c25f475f8ea61d7a76dc44908f93b6610c81f89daf128407c46398c72160a76ac04b0b013b4e06184788e7b1a6c39e4ed180c20202767c3b70c360ee235ac6bf0d693b3602484769d97017c05e809e9d9317fc763cd6d1d8b341c1904ec39af2191a752cd8d1d493b060b181011d6e034c34c86a501d900366cf803f0d4e1c5c077800d074d3afe1be809b06fd3af63a486269d7732dc2958bfc9d73045c176831c9d6f01740464c7b879e0f2463d4e7185520e0a39fce71011d15ce346873f0ae53ad6028805306353ace025804906350a4611982908e9f0f543a74eb1837a072a757c33d068e2162756c96f08be25f2725c3371c960cca755c23906693aa606280869d4f02fc0514ea58bbe168a751c06102713a8605e80869d3f05bc57e4e9d869e196c2cd833693b7117c4ed4e9b8c0a192a74cc04905b510461f684109d2b367c74a44b19bb612c274bc5db118d3a5639584b09d27170c748c3510cb51c7e38f807681ef036407b4e8f8b3e0ce2746c5c30cb53a2e1f385849d130724307853e8ed70cfc3b54e87846a09f2742c23505693a0e11a85a28b6f16d42db4e818da61bac1884e699cd219b273fc5b513cd39f608680f490ef07742a345b78b6e21da73dcd7d0f2539e629b87709cef091419a4e75869218343254e738d1e1e1a738c6890d3139be2d0827c9cdb0b8c191495f822603ea479c0c50865234e46988f3067a257a469c349068a234a735c21d03fd39a62cf83309ccf01340db4e6582360c6a731c39909193986024847e9cbf048c1914e5d865604ea72dc2710b45396608780f49caf077472ac5bf0a95394e1a7865e9ca308c41924e4f8bce168a726c32b06fd392e11f83829c931e5c33e86469c8f16bc30586469c8b08e41984e4380c601fa720c1d304f138fe35681568aeb15d46af4e3d99ea16646da4e3b8366302a71cc38b076d38de3248db3064502461208091056938d610f81f89c67045c189470d872a1c3401f4e318b761962717cdab0c4a38b639187789c5708fc15c4e29860a0bca713c5bb0a893896033809c9c4719f43bd4111822203d2710c6070aca189a70fc22b0b05387615a82b7047a07f270dc067014938666158c250c462fe270bc1dd05e538562758e13873e1232708c6a10d0936562de8d949c1f170432c4dad80ce36b2706c067013d382e06c81369c1313ac2654dff8bca19b26e3c4e31b6f16d43234d5f8b7a0e7c2a24d2b84660d143278db30649348e06180a29a37170432d4d0f8b8213c432c4d05819a06c2680cb0502ca2b9a67bc0d901e90b3634686d705991e5605f80548f1708a42c147858182028a229c59d08a51d3e1c583ba862f0c5c3a747838c7a343a3bfc0311c111df60078dc68eef0fb469147758c7a3402237c0b908dd1dce01b8d1a8edb14dc6ff476b8c8634123b4c0251b6d1d861af8d5e8e9b018469543258c860c9229ec5350a79154629b8550839b00940e641cf804a073a0e5c02503950e5e0138396872b009c1ca4077804601da077c02b01dd03b601580ec81e300ac07840eb805603aa045c02901150236014808c811f00a404741f1805a07c20f9c02d03e507be01681ee83a300940e847478c8633da1d4c02f07510e9e01783a6875700bc1d545538a6e154a38cc78b0e311d0e3c587468d1f1e5434747238f2a1d32370c7950dc11c263b087088d871d8436146bb8ec21aea36ac7610da91a6e3b0869a8e2b1d8439147138ec21c52383c7770e0d1b063bb86c08d4b1ddc35247018eee1c4a372c7010dc91ab63a186ac8ebb1dac3ae47578ed61da23a4c77f0ef91b763bf86dc8e831dfc3a446ff8dfe1d02386c6ff0e191cbe37f872e8e4b1bfc39247178dfe1c5a39fc73f0ead1b5e39f86d68d8b) (ReplayFast.packedGroup 6 0x41c280dc3c520d91c261e587089fcf05a480d4fc3841e3f0a7eec3c11fcd000e01780029f8305bc7ee4f7182023f0228fc05d0a3d25367b8894c9cfb035473e445984561162788c3e71e213b261ee84768b17162c7644fe185c641fa077c10501dd12ce1e984b29fbf02bc7ef4fcb81663f2a7e6c0af1fc10ea61e683a89a0b04147e6420b822a34120f8c20b03e141d60899074a0c30894830503d869e40f2840c11d1fdd3f8e1f08fe29d630814758453d8b4e14f26d5c5d51b5516de2d485b68ec3190c3b04fd780be3f5a7ddc0c11f753d960148f649f3f02f47cf4f378b823cda71cc3d51c7135660df8d588aaf0f542ab42b98bce026c15c4f3586c63cd46b0507f84620d8c1904e499c9235b283ec3530cb541ee11a82b08b13161c2c48ec6a0f30fcc26550778452161283ac4a301f141ce0648086a0e33fa4246849f056d03be24c80d301dd41be0c78e0c9edb1254293906f1eda12ba837c495087a0e9a836c02f09320036006800300021a9c077506b8056041434450698a8a0782833c053009a0b720e6c20b0a7606f40e64e07818202847dd8e06a0cb166422b50638bce1152830c54303c5417e08586888967042c31184b2a0bb031c81a505b8182389282cc71d08d1415e2cf85a108b5415606484251da11b5636a86b2a0a703346f850518186028268fc2291a3d413e037806d0b454136066847ea0430324810504b819e11da76cc1bf1db14126269813300411c263848394a08f0a5c822c0c10efd410e2f285a2a08304540d7501b81563d8a7eecfdd01a6406a785c6970d42023400380ea856f013478542af856e167c157503f8b76197a81ec3312077166c32f50398f2e1bcc7365031a06210ba2a0c78f1bca150281bc0c5206b018403f5033847601c2514ca29149540c62e2807f086140be0c384ce9ffb0f241c4843d1ff940b62be8d098b7a34227bbc04f1eed40ae12f85a2a0230e24808451d8a46130c28e5029837a07ba813c0270792367a812c1411745408e1ec80549fbf01747ef4a3f947e26da810c4210101407e1e686889f4f03247d347058e0a0e52140c48f1f2509de13b859b05014076172830aa037344c0755019823a1c7a384c709095d405e6e181aca02b0f9c25f501383be3dac0f1473d818a020228fc0af0882148c261808d0e7a147a808c3c3074d403e1158054a01b0474805c0bf036d0c3e081821701d60c3c804c6ef0d51401e2cc845a81ef060c07b500580b202a4046500387b20eda800c0d901f13ffe02f80bd01013ff624e83a69ff7089469a4ff981aa3b5a7fbc0d501f13fd66898fdc9fe71ebc02a4ff18bc619b27f7c3e3097d34b60308d2c9fdb004402a4feb801e01521c6c38d07413fa630a861307753f9e01783890e193f961768d3c9a7f0bb469f406380c601942d1472d89661cb41884fe38a860e827f0c44102d602327afc2191ebd3f7e21f808c9fbb05bc75b43a98712153c1d44fdb832638927ecc26b05a93f5e05e807e8e3f031402a446b879202bc20380590e3e11aa7eac4450896168a7e9c3e308fd1c461e08389074e0e5438287109f5f114c1f784511dee179c7d74fd186a63b8a7bdc5e31ef619b27e7c44d089e168a14bc2970546168a7e6c49901d93f2e12680768767007c1d981fa9f93013c028855d0b053f1e0168fc58d1a3f0e377830a9f83083c17c830a9ddf00640504e67823a399c7774fbf840a06f40e74fbd8456088c2a340038e26367c00183a69f0702dc7c14fbb80d20a5c0504d1f819e347a7dcc0270796367a7dbc27904fe031c0404ec181563b026f1cde3127e24341b0881a9bc7378c1b183690ff53ed649a8fb386c624027d8c567135927c62b189f08017002c0e54faf80be027277dc0511df53eb60658f789f57045406281b89f53030c02f8fa7884a02026dfc1bd1b7d3e9608b831a9f47030414f82da9f43003c02080809f3f017c0504f9d8eba1bdc19346e58b4e1b927cdc0ed1bb7376c2574f998ac626e27b4c10d1ed128fe2b28567147d3e5e18389009f2b00540404f93820203b208fc11f06393e4605b82cc9f1f025422b4f8d834e20526a6c22b1a993e2e1f18f0b08f93e261ee80c9084211fa7c3c7970de60c8a7c2c1fd05613e0e3448f629aab35541584f81819211da7bfc4251efb032423f4dd58cc227f46ea4f7b8326116a7bcc11503713dde02581b89eeb0f947b9c0cf08f93dc628584f9129d25364a684ff12a13d960158f6515cd1a2e34584ae9edf165c2cd82b49edb1c4c3954f6b8b7e151276bc1131dad3da606a80e29ecb00bc58d80d5021a3d92384c7090e553d9e1fc84569ecb129407c4f638d6206b27b0c0d5021a03e27afc1bf03bd3d76063807e9eb7090c1984f598a9608942a24f5788ca118c4594f558b8a09fa7a9c1191a8514f6303853c91e703344794f51806600c40d04f4d9e9a0cda7a7c3391e9b16842694f4b819637c27a4c34f0cb536ae29b8daa9e8f13642558f458c8e388e71186249e87006c0fc4e2f8b9e14dc2b38e2e9e831c8c3c34f3f8f1e1d5c2f740f5809203d279ec5bf04f93cee6c781310b420ce279cc56f0c493cde278865e9e6b1bec3ce8d6c9e6704c467e4f318b623c82797c6251c5a1542796cd6d0b1e0c82795c6271e531d243b34f27844a079a347c2df0d1d3c962d585ee9e47158415d85f08dcb))) (q (q (ReplayFast.packedGroup 6 0x361617188e5060e18246c2438b87160e827cdc6470f0e134c0da847b1ada04848994f23820a3e6a6dac8771e46342a1cec48d073a36d26c2c7990dba0cf417444d184f209f40e980211b0a01842685061837e41822e9c3450ba53ce63a48f38a0fb167421b50718c1241c27c3c48b1cad20e609188389e7314f471d83910952123271dc6071e712746231846513a136d607080548a7f181c2d8853e9b57170c83e479d8bce3e1a2c5c58b1b6a13e46d5458b8c3e162c33086750676174c1b1831f0f3a0dfc466cdeb1c751e768a983f906760d8c1718db50ba6162c67e812106461bec3ce8d6f1ada362427f898f119a026c68e83b5136d454e6da85030676174c2c589809e6b179c74248cd8c3623326dac58b0676174c4d44dab8676174c2c5899c8e6f186c2ab45d38c0a163a2c5c3630cc2187c171858b0c0e18242e986791b560d4c39b915510d136ae30f86610cf2174c2c5860906c60b8c39b88550b8636d250dc5671b55174e2c586070676198430f82311e6a17342e985d922a626dc27f84f90cf2286c301861b1441286e50d8a0922ab13b47185153867608c479a85cd134939b60938e6c9f0f026c15946e589da1332301c4ed1a19162e19d836305c6180c36e858b060e0ba22c5c36305c6162c372873786761cdc1a9886d1f0e219239bc33b11c23e1c46d46e589da162c1b186610c3e1cdc33c8d0f1b6a38c42e1886910da1b9442f47378b1623741a988668b170cec1188f350ba61cdc2c584ff09f2265c30d89848b170cec1b182e30b16264c4d184810c36261a39bc4ed04620cec26583f91e6a1764124873709fe454a39bc2310e6e3cd27c3c1271f0e35ba372c4650dc9434e86984c6a16f049c26f90b6a2a721844ba82311e6a174c30d897a9ac308c48a9458f85c60d8c2c486490b1e3582558cab117da05045d451538b9a3cd271fce3f0df1095e12b82670b4545460a38a988ebf14dc3af87929e7b08e479e4d618b121bc22c7c7870b1e11ec6b0514f8466193a8a6c5e71d05452e26a91388c9f0c846d9864e8e8715bc3a151498b52191a8a3c3b1071d3f861a08fe0a28b08c479a46e383da1bd437182fea287006c09b51418ace1d443a4855305ee189a049c04b0126387289fc78f0f1a1d4c3a490e705ee154a89ec56722771d846e0879288ef0f9423b51398b9a39221f5c23307d544de1a783310b363d2289ac3f309de132a899c58f065144c610f81fea25f07b42a9512da09e04fa867c341046216b48674d079a0e35ba39ec0610e7918fe2e0863e9d8f0d9c2ed82331d8d44ae2d685ab10e944a604d85e7224f365c2d082b48e6f17644bc43eb8bba0fac39b51258136067a891c59f04f94236845908d09954486285882c9ce708cc1934a3d8ade28f26bac2e11ce635d288fc5a70eb94476042909900ca134288dc131099944660e382e68d9714dc2eb81ed0d95445e33c865ca22b146450f511382621dda31fc4ef0cbd162e31f858a8c071bd4889458b8b16180c3b886fb22271e64796458b8b22162a887d10f2226146c2898a06a22728d42888a18a223067c0cd80670141443e42188350a1e2092886c059015201da885c3db094d44267cf819885a7086c1694d9b8bca366a883c357192d3b960268ee4a20b2c540be8b6aa2070ddc79d510187de10ca87fce1101d943f61a78d92a1f73acc78250f986a239120dbc11d036d3a0e2e18e82a1ef16ec2a550f587e610d2867d0cf064d43ce2de8432a1e3179c22b50ef870642ea876c23f06e60cd2875c5a104f51b0e0f786c30d4d17c62e585f0a1d31e3432545538b96159c2a9458d8b1a103a873c5670c4d3e560248f94a1cb0fe426750e387f2365a870c4c70b260c9286fc5e707f2168a86ec061027d436e0c381aea1b3169c2b785eea1af11842f747438a7a1d0c2f750d58ac221da869c6430e661ce43b886fb0b220ca2842c237210943461f78434a19f17fc3ae50cd82d62fba865cfd70339094e03a85b904a543260638082a18f2e1c0b98b3a95f72bec0be8b3ea18b2c040be8b4a95c3059c0b58ae0a187430c59e817d15f1430e0b3816b15bd43065c48173167942fe52f817d14d142f611c834d066d42ee1a68e44974307b47164a5194a22f722f8c5670be129460b08ba0885715bc5284419883210ac2d150b9975a2fd40a08ab4911b169c44650b787da131a85ac063010109fe7db806104fd42ce0638086885f165c2ce842ea07740ec19b50b18ba217c2392c72517bd360600c8d80a15f0dcc84b5025970e051c5454725a04a2aa201fc03f0e4a11a26b1cd63098d42b60649034a1571c8c3b150a9806600c40cf50a787b6428a852c0cf05b9428e7ac85830a8938b62e585670aa638b431350a19b0610d284fc54719fe152a84ec54b1eb2077a6cbc5e71b2d1dde11f8373067116561f685950eba1bec39a8776a1372b045dd909980c20212720c2371c81425e11f8330a12b0254229509382623d32848c10d01f5423e2d7860b0a7d42361ff8020a1170ff426550898b8a10da843cfa505e542160e981c4a10741fc78c48b78ade22dc6b74f9d8c863e7283fc017003604e2795c63f0bb608cc1b3875d0dee1cd41948601098d222679585f08c1f16cc307856f20e22224744476b9aea36cc3b55071860e189a396c10b0e590036015800c9c9316a4724506d809a) (ReplayFast.packedGroup 6 0x25562b790d6924325542c5892086cb0d9419246ed82763b4411c827c8d771aec376484b8ac6212a68cc1312179293e2d485671e8926f62d485531e82191a4dac6ed061522266bb8de88f27159c2b18a4e8ee3178c228475d80ce382a3a2c3d907751d0603381368e67032c16e472387ca403a37cc6890d32016237ac3f91e511b7e049847e8dbb026c2f380cd0196449a1d7c3af08a510e677b848508711b6e19d8f368d83005c00d813e8cff08146df46278d4a1b04783405980b2022a2d8c26920b916361318f5e8a8f030416d453f8c2a03ea29ec3511dc510461f685b900ea103c1e48410882704546a14309893e114a12ac0c705b9092e12a89c902ae24fc125899f08261dc447382df09da187c18489b50cf238c2209c4ed069e1762125c2551392055c49f861f049626d42dd841311ce19e47a44317862e1e4a29cc0852132091419b4413849626d412a89c905be0c1c30484131e6e357c684833b0ac2071c36d86268827104c4d54483802a012407144138c3e0b9418a830704aa27240ab893f12e6187c4e1867908ca3a4c650887320e601d455b424b84aa27240ab893f04961dc447382df0613181c29c861f1fc20c2443986791d250c261a386de85cf01d4439424b82ae24fc12a89c90c3e092c09086791d39092e12a89c902ae24fc1a78f3712e616c429c8fe105ce270c1f684df0c0e14d432084c7090612044c8861b137a172c184888d0c4e22240e3878105761d746bf824b10e50c262e585b10c0e0c1418482f3038e14fc3a287411bca1c8c3b387810aa217bc31283c51ed90b9e30387351c521cca12ac60502ae24fc4e185a904aa104c43982390b8a14f432382e70f1e260c3a98d47137a44bc78d88b08a7b139c4d542e7938616a430286470f1a1b743c787571386104c43985a905ce454c4d544138696104a238c23f1c9d104e4e185a90c0a19243c687490f1e1d5c3a98de504aa100c20990710c4a239c2548471136a14f42a384eb1356267c8a98f4713221c4430d89bd0b9615422a3c78d13861e3c6f28f3888e326ac70a899f073e16f47ac8d091abe104c4e185a90c0a19243c787570c8a187c33991531e8e260c4c8861b0b060384178804d08e206e470044138ac2357c7f04255938616a4302897309d236dc3c7871b0d921d5c4d584650a8e21cc1a58075081e104c2c68593072215847f08255038e15222a3c54712e516362c685ee8a8f18142748db70f1a1d2436e878f1bca055c49f82e720e2189c4738305069a0bcc70b81c70a7e26d2173c6050ac23f8417385bf0ee2239c2a382df06924462325c2f51cf117e68478de11c8d055e2c589ab0bf2187c0ab86750b1627241a2831f0ee2441a2fcc58b02ae27244e185a9068a1814273864b0f1e1d5c30f8675063e17e40908127133e368467e897308ea260c2328cbb22a60b9c1ac45f98b16055c4e489c3068a1814273864b0f0e11ec3c6874905c61d1c1918231228221cc4de82e70c4a12ac8b642e78ac221dc7f041578b1626ac1738873068208c42fc84ed09e2267c4b981270b7201d43a386f70df21c6c35681568bf3162c1738873068226ac2fc86f70df21c6c356867f12e616e403a8d191306055c686899e82af13940938e890a56055a33fc61f0cf2343a2fcc58b05ce21cc11883410e8e048409386e5133d0b9e2c589ab05c6457471686f50df21b743a4867f22d213b4278899f12e613d485b89910bf245bc3b888e70c4e0b9c2b081c70c3635a44de8e21136945be30f916aa2d338b437a86dd22ba162c1718fd10ee2239c30482e89c5b45742c582e30c3e397c3a5881b116245a427684f1133e049c191835d22d60c543b888e70c1225cc4cf82351356187c4e1867908ca328423a82b903d238b427a89bd22db186c4c8516b8cf236aa8b4c5c30c3e19e432c515d8b16191430f867922b9104626f8410a20f0c5488351679e460004345451f82ee147a8b2cd3500aa00c42294f218c0e3c827e3c0251f8d458e025847ea2c3012c2c24e8987da135c20746df8b663a240e486de8db71b6c3bd515fa22203040cf4dc18e96370489746e385c61b8c3a5515d867a0d0447389c91b5621ca3b8c30711cd164639987390ee21bec2c88326a2b7070c10043ffa13202141ff84d29e53026c68e4e3b8ade38ec7949152a2b3069c60551579b661d2a72fc2e306c2397a8a9c5cf08c617ba88bc5cb0bdd43661c885611c4d221e4708887058221523a5c2e30e953f864da856f13850c8611983208f33173c23190d88b17162c1b187991ade3ef64d284f913313e6e4bb84f912f1176667a85d38b32197a2c5c5d30b16198430f84ed222d174e7de84d506c61e646b78fe11ada161c17191530ba613e48ab83f91f3627022e9c3630f3235b42ec85d31301455e2e9899c9f7b1e648a984f906c635bc7de8d0d1331454e2e989a89fc318144e04fbd86c61e646b685d91ade25f23ccc61f0f3219842c591171f7a1e5c37984ed1fc22194899c4f910cd3ef62c587990b86187c3308f318cf2196a3ccc5d30f31361611b81f88f331e644ce84f913511e666c287970de63f84438858b0c3e1e6430389b30b7e385c7de8fa48f3336143cb86f31fc221c43cc858b06c644cc1828e171366454c79851558c3615f2798ce091e6225c28a9c56f138144ce3a486270ac221dc4d988b71381)) (q (ReplayFast.packedGroup 6 0x26722fcc4e90bf147a613e823b047204da838d07123d21de28f6c2b71fa53406680817b02d22d3a8a7c10301d51c76220852302fa11a438e9004a0bf0b848a7464f805e417a303c0250c9d0e9630383a493cb136c4f2518d8cc2463276bc60d1dad1ae61f786b88823137c20849bd8c0a26f2371c35f0dc522de30388b6a3a7030c8e951a187824682038c3fb00e140a6102902880b302a402c51eb822e046431d50cf8c86433a7e3c20d1f8d47a6304868e911b181c446501b820a406a7eec0271fb91636178858c9f07084c7c151e7830639f28f2c26520b9478e8f18c0b03022c128f1c16d02d62c628f0d1e1103614144c151e18a0e140c4044e5f86960d2442a47e5868a397a3d1c031006e114c3d1436582460d923e3cb81163e058c61447af970205bc58f47a38f461f943d785050fb91e8e3e391e10a0e1e8a8f0c5030f8d36de2748db681eb036407a8e24a3bf030c23e51dd8876463488784f71075476e0ad80ec93ef2adc56b862315a1278e4f18a3909be27da4f1c4e913c5476601180b50d19475e1e480270172041c34351d5804602a434251d38892027a8e8c0d903221d328e7c04d0096160a8e6c57f1a3d38ae04d85e706e638aa71dc5a7095638ea8e5c80b09fa203a8e4c0670ef92c5e80480f096170a241438c52960f2c2c5838285162d471e27484e51495471600c801d027d470e1a682f29bbf019c3ffce09027d090642187ff06c6200a04cc10501d901c6120809900e131d623284611295311e0198dde93c713844f14b0d961a31d41468c46a29f183419f914ea383168421951bf8b5246f61af876aa37705a40bd8b3aa37318245d051b78902131a8dac6590b860d521f5c5a707d50a3e119828ea36719545fa45958c82165263cc40918f146c6264813e9bcf0d9c1198de69c9317341b78e48a35f03e40cf4dc78c16371a8d6c5a90c9946ae0b98ada9d3f2e3474f8b40a353171413d51a78136415c15c51a587de3b128d1d1a30f4a14543d151a38a32146c3ea4f2381863c8a36ac6d503590e2e1ea838a9db7030c76d519f82521dda76dc3d71db5151e14d821b0a8d3c8e1eb844908f13bbe06183d708923bbc1dc4dd98bda0f446ec4a2d89c228b201dc49701a605cc7914039807200ec8cf80eca3430e241d346c38d8603aa8cfc6a70e260e9a35dc0c10d7546761e2868aa33712642574dbb879e11a46dd84aea33305747ef46d58daa0b228cbc4990d15465605f81b8a327034c7915191844a16028c7c0cd08f91d0e2d38742a31b10ec281910ea0bf0f1482f518b818a4102367c5af0c161b3a6eac043037128365068a0709c2285a506c4e709b628324e6cdd513aa13844e64dd589be13a450649fb93f6375207bc10f01ed1ec617e87b09fdf04647f749e989c2136c26f89e8a313109483949e589ca139c4f25187822a36f2835c18703653f6e1f285808d770a7c7ed430da0d61a620e5c30d0d76072a8c2c0231f89460e1378fd6a3030d8c44c517f81be00828bec18d035d45ee05f9040a2f3035c010517786561d028bac32b06ad45ce13482d4a2bb45744e145418b5e182c2a08e469fc3045c7f051718496271a8b7c93f068a27228b6c93f06be24328b4cfeb00fd07ee10f81fa9dab013476a42dd84360b728aec8b1058221ca893c4f5133d447e1f1847ca233441c5cb81491531441e0a2814f151104f61f1813ca1e32f4c5f3824d1529435e45182c110c911ae6758cf3191e30fc66c8ad5163e11042f6824d08d54196614852b19d5408e6148cef0a6633aa807cf6f04f5401e2cb90648a5f14c42978ce69fc30bb41894f3f8b6a18142b38f3f1b6d3e4609d8137002e42327c7c597200d3db658e844319b9293e3028a4e9e0f0fe47834f478bc60fbc22d4f4587b20f8c2284ec59b2e3b147944f41a11604bc2664ed7869235fa50ec3d91dae128400e83b6909b213427f850b1461213651384f9144121067a089391e8a270c420813119fa1b9452385031439210642083f919ea21342838a4690833d1c4208503104d3d1e283851b14293d167a08f451e8e20544e185070a36285468684d50c36185448389b7137e0dbc3028d8b1c1239fa7a3cf451e82270c4c5851910293d167a089c3127204c44d2850319fa25f27a0cf411e8a0ddc49c4f45902a2694280861913153d067a086191e8a20be41788150a2e289a417c50509fa20ba7a2cf471e8a209c28089fe9e8f28547a2c5e31a1a19b430884ed0cf53d0688189389e7300dc8114e3f868201d471f85d69ca3084c7c845d786823942147c5d7051d379e2ed8de69e5f0c5464d4f078bc6116a6bec3ef21e11db66c48d7d0ed93b161eb83ba9d1319ec77c4e4f8a6a447a6cec7870c990c9e6ce832686cb08cc1b24de78de235b42fd8ec49ba70d8c6b74d7f8b521922147c35f0e9607b46f3828e92ab018c6a8476396d6058c58a41e5a0fe0792369c19b00ce067a35cc4731f1d19fe4fe8dd2864336cc19045658ade15944db4005841a0b2436986b90d1200140e5464f805a19fa2eac34509ce193a1f5c53507d61d8c4aa43a5874a17546bf4e2d8afa330a4aac5cf12a90fae32183ea9c53012c04e4e2198fe14ec6184de1984a053456842d381820a6c169424b84962432507c505141d36fe1b7890a9a8f0d9c6a34949922e162c4a44d7f8aca3cba6a3c36d11e9) (ReplayFast.packedGroup 6 0x1fa416087e6910305840b38b329097480c4408af3109317b4597484788a60f64911481d903a1fac60f484595ba230a41bc89d12e223e449691bf11a9209627a88a09043118c232896282f72c0c0bd8b4c8fd71fac4238567108905ee0bd8c0889b3136441e481f85f20bf462544d99092211c41b884509b2293a0bacadb02e91fae2b7884a87d7269c40f88030fd620941f5883c903b31d43a3881d1042269c40f83eb10493e662b78f9895e705ac5794b2f82c22cba01cc49d01a600e283dc0bd00be3b2c050837920f52f4608190271dbe2f4256cc16b15b1489e2c1857d044a43da912c81d101d488e2f1922188ae3a7e22983f707752cbe0b38b2e9c3b185c2f28e1c82eb3a7c0ba8ae902f62c8a593c161164d2ca60b08b2895bb05ac56e521981764862410c82108ca20f25fbcbdd0bda2fda45dc8bb15bb059c56e521f9a022c64605816316e127464e8921d93a6269a3cac0310f29486e01a805495b705d456d816902ca2b6257fc6771557184433d4a6394c602c405c8aaa94c72a2c05a8be28beb17d457b80a91515297e5318a5f15fd207623284631039297e05a80af14bd2bfe54880a915fd298e05880b90156298a8e5cb97160a05bc5a751bb963a058c5be4dd9893a1c425aac031017a0152440d203110128f666885311995274e2b38a3c93a3274c2b789d094c320041b1881a91872bdc0be8b3a917746ec0b18b548beb02c40558a608be7472c40445878bea161c2f947ef8a623222288c8bb118614443f744dd92d213744c9485f9bb2217a7abc2c111593a062308978916b084c74082c88e8f3d5c3a388b4a43302b457f4369a4320da442f521985823764230889ea42f02b40598a5ea32f00ac8cb5211816e484290ac8690582229a909cb8302c62c82908c0ad1609483e43382c11149433e06190cea41b064416c4a3381a628ca905cd471161482608984be929313e428189491415283e27d8a0e8e2f13dc281899e887f10fc7ef87172341481e0ca8e7ca193064473e4f719526051c5c842998a4e33ba132c265219106fe0df829881d70a6c10d81f88017083c17c8f710dce1ba435086b7001603aa804d009061539de73b8020a14f16ec8538e2693a726fc232846313a52b6e5968b8d02c62bba0bad20702ea057c0b88adaa40f3a7c0ae815b15c5189e1438626a40705848d5d20302ee46aa901cae902fa2c8a753c7f3034e237266ac18d1d4d2b1e66a920315aa10145635203880e102466c4cd599aa2b342058cea99af2b442038cd6a3372c3c21f8c809637110421e8b1aa327083c1098c30a24307b44de51158afa0f6c2ab90a2a1b3360c21950cf87ba11fa7c1cafb217e054c8624d719852054c54c440d8b561d5c38d840d21b217ba391cd831ae1046e08d80cd0e453cb611a85bf0b4539ee23d81b505c60d8c79646639cf6198a7a8c0d71d4504f6018813c838307040ef4d75879e464a575c25904d63f3a2a1c06700da0ad223bc3e508f90f860678476853b06fc14e803507c2150c6a582571b060e32515c63d1ae922065758b8702c62c9a43ecbc50a562e5a402c127100921ee70e809300a611fa43cc05101c5210e42184f909fe21ea421c88109ea21f2419c01b01c50da623283688f2b030402a47398da604fa39ac82b1066210c515850d14691bee7a881a10f2a066a364c7350e721c6c36486fb081e094c2f590ce843f00d410f8054906b041c7c148339066445441a48338a2644823a3c8c708c222e2341c6830e8d0da62308878848309041b488328b03184c2c04c7598ea250c2318940a31b2e9c5e285ed179d3fae04d8f6e94470d048cd483b92320d8c50c48339fd624a2415c82b0a0e140427d8a22905720ac41d84f5106520ae27f84f910553fae1b0895c953714ac2948ce693fb009c01280231535232e4fe895d12520d7c46549fd93fa226c1b688f693fb0d9c1b188928cff27f433f4823a31a13e4283882293f73fac7f6813e8cff27ec33f8a34a33708c42dc8594a3030a9c6fe85a2a0770d3c81d5135814a028c00b804b03f140e611983670649374e81c8dd28627012418944938ea21d2473c855109261892730c129066538ee06b81388c530c1c3144d638c82358a708c4ed1fa1371e0288e609b8716ac2329116801300240454d85846a36126bdc227044609da077c02b01de0f147084799820a0f148cd476585f206b46e1914e8e33371c8c088a30e32180c44f4719a302228c6e388a50b9e118c3cc8e3b0a0a1d0c3b288a10fd20e4438c9135113a13946bd885309da1b947e8848d025612e40714dc7914a22bc6e3889f2406186430b88a1115213d425588a3149e481626a8d0ca40722c427c850711461fa41fc8d8f1132055c4474dc78f321d9433e8e471b8e136444e8e091145460645284f5114213e430c88b09a8f351c8c0888e9bb325bc160889c8d8708546ec4627840e189c34c808b000e0024361520182ca0be407851ff81a6125c8ed4e6986ee39a28fec19b1d7e06628fdc22105e50ca61718127065147e60858fc4a3ef14a46464d1381e2344c802455b8ab6349a858c2c1216145fe1cd917ea3eb0fc41c751f381c6006c0ef51f180c204da1b2c34506c907762df8239069a42f40ee88bd04fd28ce0b8810305f2453c8048d4093cb27a44f28a32a32f04148cb4c79881631e28f7c4e909be)))) (q (q (ReplayFast.packedGroup 6 0x2fa617e82fb19352f7e5b88b5305ee2d8a479cef711e52ede740896896171ebc5854b7b97c233b25a6cb1d178a05bc5be47af8f5e2f32599c29f0f092a46548815317f52cbe1f5918d028a2aa218cc3191ae2300a569cc291982050c5e64a8795a62a1c0a78bca95a705040a28ad296171fac6794b07955e2b5c2f68acc95bb3c4455ec4dd155333ac53fcc8f0bda33ca4efc269216505768e5815d15ea058c59a48499c4232420aec15d02b62b9a26bd20f21ae135c42f479396162c1c7d88c728e8f0ce41ac43eb9a662faa04fca7f07d6027c2438d0d0f26178c06b8ded20fe360409c8d8d00ce185c3a2845487d704643a3848709121e4c84883eb0c5a19ec56d8e270c2e277c5f088491f31277e04f81190c5a121c33d87930e8e185c2448e2707d6277c0d98dae951f0fbc6ca47938f2629fe3168fee94c7298c53f8151206129fe545815317cd298e6368bdf029e2aa24f1cdb311151e4e04f879313c6044c08c848701ae350c6868a630da62bfc81e813e94c7178c0c9837708ae0fec09f4a5f99d2380c42f86051c4633e24f1c6111df9277e7eb85e308ae37bc1fd80848f27309c08c8ff70cce066a2f9d08b1b01147e0818f0e874b166c8e0409f87d6027c7eb81191fee0e9484c903700c2035c7048139160604fa1d2c1191fee121c1f5809f1fae18b47c586610952185c2f987931abe199c0d081b30a3e05d462583a48be7185c08c8ff707d6027c7eb862d1f16021c75490b3239e17ca3c9c7932059235607c81a0813f18b404f8ee30c5a027c205c48911a9027e04f840a903b207418cc31914fe2af240eca8f1aae052c0a98a788633050c0a88bb6813f027c30b82f10632424406f8119090e18b41f582b71cb612fc33d8adb008e0d3c7c8881d0bca199c56e8e1c863318b418c8489090e23567f784308ecb05440a78ab88e1b278c27084e90ace277a18cc31908151bf690e84e70855102e08c862d0e8e185c24384891dfa19ec531837197c22a5a18cc66707d618b456d809f02321d1c24482f10a920bb415b8df1097e0efc72d8f390c2e121c8f681590cc23fdc88882830e1a27f45f0831911aa30242058bf7169a0dc45f44319920225e44b484611819027e31681191cb60c647b4811901c6185c3a38489090e18b47f78431165e005415b809f03660fac72d91f30a92350c2008a5f01a2199c0ba8c4b244a1bf446a8b7b19921d9464f4b2f9ed204646a1862d056e309c0cd8379165d2b76607809e82f72ccc0bd48bb91762b72875c1671655422640588090a12203277bc4851ded369e6c18da7149939de7ad8e611ced41ee60e8cb9029a2b2a818c14d155940ae1958358a02b28cc6364fb1851a31127abcf6103353c3e17d8626910300bc0158b44909322044248b2782ce2c9a6aec26b1ab93b8e278867a9cdf20040d389349cb7014c78743eb890e0faa41ec83d0fd529fe0a7814514fd212e2df90a28f2b08a43ca43eb87d6178c425862d02323fbc25f83d91e8a114c1f78ffe909704643168fef0c2e12243a38f6b1fee309c4258d430cce066c6d78be111023e626d7cbe11b5d39566ab8abd02862ede0a68a84957b2af40a08bb69aaf2a3c54a8147172527a64f4880c82e32d2c603817117252c2e5858b06997f0fbc8444c278c5a3bf2600c33d069224f24f2c07b00fa40c22f9c1990be513764f284e709b92ffe0838d5687d718b41f54b8f9522051c5c74b2f81c63da400a80a103310fae1f58e548be717cc5974a8f951e2e2c0a48bfe957f003c09b4a97952e300455f815115a530060a6814f197d2a5e54b8c0102a6309a72acee30cf5307e8188080972b16647374b3b8b2e448a581c377033d27b62b7856713d9212e7e8867a877b0f641de483f84ba396a41ec1a72439102e386840b17c50fae33d8fd1056e37c41f5826904de122408c80e31ed2395425f8d430036014c30b86650cce07f40cd907b056e447c6f8866109523c4428f884b17c20e9228fd1ab0fd62e5460f8c270a3e2c0a1f5c66707d5207615b80a3223e37c47888d690802212c5f08b3a874b235440b882d12f220fc1d2883c880346ac3f58dae87d73d5c266867b056e447c6f88fd10a7a185c78884890232038c7b48f6b086200540cd86650802027c741817518960fac46a881c9f3323544074f859d323b9425f4f578cf63f447a94daf952e309c0a48b94886b171421a45f3909617ca453d001033d21be6d7886e8e331c644534daf90ae055c42c4ce99eae21ba606cc0d199130562f282b2981f005c0348f84981b327c17c8b7a84e709cc8154bf18b3243aa5e8c5a90b4e26ca5bac89f058221825b0c2c110ae21ac6e08858961b24ec4dc8909115a0d7c1814a4d871e00823a3c63720290da615789d10e8e0da458647938c6e1e22089c113200110ae3c9842b14992bce2928aca84c7098c16a478987ce1e22531ce2707ce489a386ca6315e51bf6080810716c10dc6015821305f22f4437e837088172dd46068c15181e30745488bf1168e0e24205821302061c325bac02f00562dd2625c19902ea1faa5f0cf991f6226c25b7ceed21492b6e2bf8ada967723541f54b3382da059c5b7477181821e54167809d0146006403583bb0ee12cbe8d585f294c702dc5314af394c602ec0598a9095bb2f840bf8b3a95b70adc6d784be91ab14ac2928ce89187) (q (ReplayFast.packedGroup 6 0x2af2047c0ad011e1a741644add98ee2d6417c8c6a95b7030c88f4abf8c322a5e30a86789523128c0cf4a5f896e27c630c867893df17145f8843693a31c5c4e849eda41e457427c90d693a33e6c4c145318a62285c27489ce8c4f2fac58280ad0c4d273617c82f716a110be1f7842f08a10986130807e91e7133471e84cb02623d4c1ac82f117e1211e684821f1d160714604483791e61ae2215c42b09d21dae4f6876a90430ab415384188ee31dc45e141db83b63c52168c2d1059e01523f6c10702022d7a3beced905e51d9683d876515211dc65d285ed17951c3627a886488f320845db44598b4e16b44344401880205840b38b3088032e4c0b98b4a82f705ec5cb8173169d0c660618e2482f7058459a409fa23230a456a81411799020e0bd8487013e178c3088119010619642cc8f6c8107020c0bd809f0c220c647f787708633020c200817b090e3434244809f0bc6184430b84a908f215841f38d57239e15f422c8bf710960c64308833b06b21b1c88c8a5f191d11668e48e3a8107027c3088ef91f0a027c0bd8ff106ee3be420084871a1a12242f186111ec2185c23c83e71aae473c3c4857d08b2489c42580830e1a0d640c982f31caa47bc41b44798c223fbc23c476b93e227ba386c77d033216fe06b813e88f305ec2438d0d013e178c3088119097e3d142cc83ef0cb22af2200c17b013e3fc430881190c2e42046b9900b108d05ee386809f1ec205ec06385bf080211e47048f510c2e18443c58d5f1d96121c3b544798e1a027c7b0817b018e16fc2008ecb0912185c308878b1f622732200c7ed08f21002386c1191fee16fc2438489013e185c308817b0f163fbc205870d1ed527364e88ada8e1b3be47c245bf9e9605ea288cceb1702338466c843d1bb1100677c910882f714440bd85bf1c123d442df817b0c22027c30b8d57090e10042888ecb21221c323b5cdaf02ba1faa386c15d1b6516fe04f84870c2205ec15b81190c2e020476880871e22005426680e31b562af41f18f808a2305ec308809f1df23e7c7b08401056e0664581847980c2035c3ff8ed088033ba40bd437b9dc6327a1b8cabf1f2105ee2438611081616fc2438611013e185c4e68f1102f638c432e86591c7a165c3368e5d17c236ba0bdc09f02f6165c2438599099619b42cd89cd0b7e424424486110232185c55e83e31da60dec2008e5d06e10dee55e84790096424430b884b0a9247cc1788d27152e298c60a90891c063e0c3b1870d029a2b520bdc9cd0b7e424424384890c22046404f8617095241f42a2902d07c63b4c23c804b0082100406b8d431f221b1c0ff86172122100406b8f910d8e0dec0bd8e5d23d21daa0bdcf9902f614421bdc4cb211a1674842837b0ed510062009107161527362df86111ccd1dae54b8a6319d215bc90a45bf8c223fbc04f89cd0b2e19b42df8187090e184430b8f11205916fe04f89cd0b2e19b41bb84870912184430b85bf1aae17046af84310b8a42041ac83708b7f121c4e685990996027c7b086110c2e16fc0cc8ed30ed62b722dfc09f090e184430b90810ed640c422c85be8ed7185c718857d206116fe04f8ef9139a165c3368cd50c2242041bb835d090e16947b081590912185c1de811920620f9c8e787890afa087c2df835905e61dac3f849cd890e122430b861120fa151482589cd06ee061c8218370939b027c3088f611df2334c8258487222216742658489181a027c30b861120fa19641de9081030a2aa458d89cca097431c2438489013e185c308907d1ec23be40d0904b2061444604f866d06ee410c24486170c2241f42a28487218e061c1b850c7890e0ddc821809f0632027c30b8611091241f42439081206141f61f390a30af9410e04f86110c2e0ef4821504b81863b4c05083f5086d3b4e1f18ed2a087121c32c848906ae0d6406f82f11cae09ec5f8857d047608dc2658437027e2934023804108f240c65548b0702924632816c3eb160e053c5544f6d9e8a12fa3c5c3e70f1537fe26984f281073a843be808298bb37fc14a904295cf05ac0b38ae697ef3c743be80808ee3185c3b88ff096372c6c7b64b4d969a1fc23f6cef906ee1fb458149e9815e02ec58747f198ba2fda3f6cff11f3d1e4e5a7817d160914464f487930a221fc452787ec8ee3211c14f82d51dca3a643b84fb187c6412a7ccd1e30fd53dae7c28adb1bfe0a7c4e8cf6b13a10dee336832b06f53a3e05980b5191135ce840818d108d334e15b9110928346d41ab48e99d1e19b22faccd30be922ce08e8d728ed72b1c58d89d5116625043b588e8966b059c59a4b27964e431a7c5c341068a21c262ecb7d18ba0bec65047638ec6300a713c1c10b45274677b8f8b0fd627447134f8ba4264894676438d87160e3422a4ef7985627446104ee3a32632a2740ca99185210246104bdb815602c4532462797d62c147118b4f0c4e2f6a713d1bb1841388e5fc8b4f05f62f6a6d7cdaf19e536ce6af8b0b0fd636be5e781451855355e1f38583044a40b20e1c1c303f109862e282610b4534ce1f7906299f312242184cd3816e485a21ac5c5086a12142194cc98b8a09f264fcca9192233b46718cdb1706040c05d8fdc98972e0c5ac85ed16f9303e2f68cd2981b165c83e4c09808a369a479c59d0b2e033406288f297ef322462e8ca116fa2c7405681030c4d) (ReplayFast.packedGroup 6 0x10e40468f4b096e19ec15082550b621fac30c91e3104638242c347eb865618641bf4255887202347a584b70cf6095430c91e310461d1e24384cc84ab02347a584b70cf609544ef84d684ab10e40468f4b096e19ec25a82a1091e135c1348f5d04aa0064114861b0772128c58d87ea89af121c04f4439811a3d2c25b867b097212d415084390062030426b85b10d7641bc8af82d106b204c424384891579135e04684b9096a10e47a584b70cf60a8426b89df0e8e225e251819a8e8f030414f80a100d6134c279809e89af3eec060803109ae1d1c134843505a222261fa80a089af030414f82d522e622240504439854212dc33d808d1e96135c2d88439090e13642448ac7093e2c6c4e744399e96382421c8a9091130fd421a44398b6210e425c84b520560cac135912d0022222226bc08d1e96135a444c35905a22b623c5c78505a21d1a230c89708c2118c4eb46338b52379a2c3d1e3244a30845668487029e33aa26cd0650857148c2928c20883f16a46bc91ac854302341f18f0d0856107a14ac2950542168a20fcafd011a0f8c7b98ae70c3219dc2518f0d07de0cec26c84490896186c30a878b208e107c0b144d98c660f8c7b986190cee3c341f7845d057612a490f8b09096e38243c58d5f1f3213646158587111237aa585c29b05b52c261da85df08b52bf604683e31ee62b9c2518f0d07de2bf4225809b16112bf6829819e95cf2b9c333867695cf414c04683e31ee6186c251843b1e1a123c57e8ae7096e1e2c3f5cd5f02ba38243f58e5d170630ac5908bce95fb414c04683e31ee6128c78683ef15fa0a7c2258b099aba0b5257ec08d07de06642d884871615283e50790c495cf0a7c2258fd920892b6630c837c94bf05dc57e489788ca1182144cdf7050a0a2458448919a8e45b4905483d81863f4a41bc3c90c0d20a666991ab02ce2b62046c48701191fb60698c0e8f273774229442f912213e444b415d95ce1e4a046c08d1cfa057206cc0d91d45058e21d8403091e357c30d8be1106d057625b8a5f011a06cc0b1842f0fda12240ae8f5301ae127c1b8832b217642641b484cb0b323384816415d811a297c25b81b302c610bc3f6848f165e027c7ff815d09ba133c2cc8ce082bb05746148b8119d62f3458f922508763b023f6c42f02c602340d984b714be38c425a84890cb2186424f861b0b2e166471e8451244e3bdc6258167104510be0b1808d14be100c68784890862127c78e9079163610bc37eca0d0a21058e04681b3096e297c67186fd08ea3f4c686804b014e030c26e8eb918521fb45c08ca7191e2c7c6f581631e1e186c40989bd102d1bf683c84b70912023452f81b30dfa41fc6c0813b1ea639746f68f5101ae00841a68ebd0c363034033854322aa478c7cc88c319211bf625b8489011a297c67181b3013e109c41485450c3636bc41e86fd18512c867608b2099c7343c23a8fd3093e19640618f8e99c31224414c61b20f9208e8ee910f104620a257dc6051d852b865708afa99ab39ac3be4cd38242480a037c06f2361327e08491fe98f304049004c158b5a42c2607c10123b530262d4915297ef00a48ea4bb7816e486207ac18f01e92e6e1fb9146966b04148b34005804a0012361c0bb0d85072e10781ca95cb172c79f4461943211844f54abf951209345cd4a0f82ce05ac57248f3981e332a425c16b15e1211e8878823141d09860318260811b023417684b7062917d605f8f04882f30643888c1284eb0cac1be408d8bea3ba424485f5096e12d452f808d082e186c24f84a309ae017c05e88471fae3ffc69882751096100c288907d0dfa0dea20bc4b501923df420b8f0909ae017c2258260908f343c7ff483799c61c4466d476b935625e428789928d3b02dc05c8c848beb023426685f50d3a122455f876b158e137424f84a30a211dae04685f5157e122425b84b50c36489c818469d99f217d604683e30bea41347e980c309ad17d6244808d085612dc33d86190806133424785f515b6112421d809b197e27b463f8711190117d6046905309af128c0cc442b896e27c4687408d811a064c2158fd71ffe046406b8d432176377a215ca5f11e6023452f861900ce063c08c80d70912350c09f82f1096a12dc196834f069a186c24f836901862b6c22584451e3e026c684884713da323c37e8c9086d310c456384dd0a21023652f84b7011a343426590791c7a166423a83691da2426439e804b04de12242a5849f0c363a2c58d8ef7155210ac2988cec86d30234686907908ea297c25b84cb0b3212e42448d43158e0bc424f861b0946152c3b5857d06f50236046806101ae04fc1958ee91521023652f808d0cb2165c2cc849f08b6023452f8d0f1c6219642e184b708ea17d40c38f6f0c3615f45548b07091237c426b804b18f207fc3b58369190d17d652f808d1c62343c25b84750c3615f4816408d8972297c0ac869d0876350c178808d030e17d426e8b1f194e323c56a8cd1187e084c144824d011d17d641b8df0811b128c2fa84890972350c17889fd01ae3d9421d8159033e0cac09f805707f62c2c26e8b8118522c7c6538c8f19b204040468213093e1a6434483c119c12c2e2448c0d093e116a34eca5f09121a740c19053157b10c456384dd093e144234ec4a30972350c1788489096e297c0cf902b1cae27bc23a861b0afa))) (q (q (ReplayFast.packedGroup 6 0x47b433889a71dc628a44ec895d1296181474d8787036a3c3c230883b1add3c3e2438cea9dbb30745e1814115953b1e90789a49d8337d45f54e9788723b1a326cddf0c9a379c274894297e3173474b464d9bbe193250cc9a9068a24d22bdc39f0af5200e5608803198101b6766806c942b142450a406d80da3742508ccfd09a101b6316806d097638247868f0f090e0952277c4ef1a2113464c389ab0a2a25e2036cdd10e8e18b403684d1090e1972268c62d00da3c4471e84bb097a121c06b8659143204fa036c62d024203dc036896109a2300c6e88e092136053c74f44d180da13441ac406d80da13460988dd080db18b407b8a11090e134406b813f00da018413e8d710b8a3b02268c12b1c12422c26585990b422e547d084d11ea5284631684bb097a0cec1ab8489090e035c1788e57142204fc036806104f628662cb867f1dba4722508c4bb097a03dc7048d0d2116132c76e847520062fc483a8fff033e2c6c1ae8a29142628443678a189e230d3c7a94f0f818e1d12765cbbb1806051474fc4871981257651483451297253c4a5895c914f229c0ce4c278486071207bc0f71df91d167048ed10102019426940f78c6a03dc3a28377030e1d1c6e847459dfa3b343a24ac589ba323a3a2c0f706fa37c40269053030e06343a386131ab63a7c6cb40f7a0a603da28fcac518ee02cc58c43b3815a147a07bcdf1017e013461380f70c2e488a07bc0f71e76374207bcf0f1be202fc61390950dba0adc053804b009a3d2c78880f7076647147f443b382b23d9c2ef874507663b2a788ccfd1ba13c3e6138aff0c063742613cecd1be23d2c6138f0f056d356e4c389790a12264a048cd5b01213c3e318867f1c7a38244ec8ee3090e2aa277bc62d056d176627685d894832c6c3eb49d99452290427489d90a2a273a4a5c515129520ee41d858f0a2a246a771ca49144e145450a4ecd81062692765c8cb163331dc5b88b191936147c62a4ec388f226926c6cd8d1499174e27685d2948b13845224ec189ba330251fc9a7243a28fa479c8f318ed3af627489e69d7333445c08ca7191e28cc5e64ead9462137c4f3436d86da2402751c5990b3a0fcc85a4b3f971605cc59f4e8b892e12545a24e7f9b662e340bf8b229af314846bc4e6781523f0272fcbdb01522c1272ec4791d5939561ed8fc9043d15965f089af0aca26fa2a0c9c10a8226ba6ecc051009211f218ecd7b04ee0bbc18e4a9b953639526aacf2d046a355254dca9b1bb1395654d8c249bef14a45cb43359e320cd41228da69bbf16a473f4ddd819e18e26ecc527184136ce0b98179168128ee51d899109fa260a6d7c2f9229d36b64268a489b0301842df48838ade3c8242ec88306960d1442e488391060d044ad4a458c1644e2494c9a7097224a427089510b162472401c14f18050906120895d10060dbc47b4a41a38e27aa2b1ca47148a05c42b18a409a6b1834170832696bb04145ae4d33819236048394b5d82162cf216bc10702022d72114c2291a6a34cc16b4d819c863b826bccc8b0a522f9a6b9cacf0a522a522e9c5d3099d35c66b8814d02a22b526abc5c121e935461f983f908e934c60648ed099f301348b04c05980a14a42908c06980b33342928c0499c7040c5a44ce180fe108400b906899a70f741eb838e83ef07dc15941c3843a070a60dc533178d303e2cd82b2952328e45484c0d966613fc5cdc4f91309259e27284db12cd2cce8938990965f358447e48559d5e0d0442a4b2189ea236a584ced50c712bf64c389ab0a32203a297c52f204525364a68a2c95cf26a41a488dc95b338244b443479cbe21c41a388e4957b3e2c42c834b12792a4654885290a563392548cc230a4e3072525c0511d9928ee28184ff12e90dc606b83708a5f14bc612852d184128e629085250a46306a516cc290a5233ba4ebc675198125864d4834b10cd22ce459892b89ce24aa4a6c5210a4a3092495c4db133924a62708a34924b24944d34927929a257225cc4b912b5165626d84e70b2924964808157126924864df896102ae24aa464c939024e2662459c99309c226a244bc9bf120e0c1c470407b80f6369a3f5c95d02ae24a23cad171126623fc2c5899a897312e45254793949225642c589248f17136c27289e08a9f37a45164171924e291433188c882bf2ddc5c1854f16a5056e0b8815f02ca056c5de415f9662057c5b645b18b622f9c0598a948b6302dc0588aac8b2b28e44908a3a8b0f24e40ab890689af23ec18388d68973162c493443985c6249221ac031006e114a1b4c8c70e962492150c19f06560662131c0172285058e1198594811b18640468f4b090e058c25b82a10cf2343c26c89df04ab1224563896883b73ed44d54163811a12dc33d81db04aa0a840b185b11b9a121c244849f1a1a0da20b1c255011a12e425a85870f2a03040ed82a1093e33f425b867b011a22cc0b18faf13be027a0b1c4b70cf612140b184f284b3121c26c41db84aa0a840468f4b08721e4c8548aff0182026c04b82db04c60b546a8821b0452096430d861503b610d426b878b1a1a136426e921d19e51e2e24284f31736071409744d7811a3d2c21c8896886b0fbc21a4439811a3d2c21c85870d7612dc33d84d68b0f09541508308887309a48b9837306b1095625c84b5011a10e412a803116663eec6d6878a84ab) (ReplayFast.packedGroup 6 0x1e4c1bb83268f27184414345098a12254a3c1c4e709b623ba306cacd0caa2b2a170ceaf10aa233a15bd0d71331058e2e88162850f183414382b7173601b2143ce0905c1023e143808e8eeb3004467834511c91b7627a899885c30b8403682b71736183603684ff056d0b8630182b719fa04c4036867705c213fc46c42e186ae048460084ff1262263c4b2898b05c2139c30685b508ca33046f38e3719761cc4450835d1b8e1b740dc4719892a12745b342b7932201b489386030e320ada398cc030a521c8e2438cbc856f01b44c89127127e239c170806d1392139c8b78e750f0e11ec67e81211ce60adc458471980da3ccc59946f3810a120c04346f1954e2f740a78c668647005c19140f785aa15fc07b46cb8d961bc40a7814514f51bc65d2814115591b2e5c38be702922a2a364d0b90d92053c0a28a7c8d932e240a48a8c8603182c18088fe8d0740940a1814d14f5193630588db133223fc4cd91b9132d124e2b384928c970dcc04d8d671c5615fc10d8733114d189600f83ba8c17236c300c8ff060e266a2fdc5b512dd08be49b893b127224cc47a8859125a22645b0864107da08bc365423b8b5a08c4093823b09be0fb403a86c88be30fb451183410459173e2a888aa8b270d044324553858222822a8c719115914262c5891e845b17dc116423d98062b040a08bba83ef08f40fb44e3a38a0662268ce991a3d0e8e302862484a708c4341825283d31d4c2e585670aa615440f483a3234d131e1b188fe845b17f42ff84d1098d06d6659849716c904ae3cb867d09c501b609581b500da440c1bb864d0a12185c87c822d1ace38ac6cc857f043640043999124845b43e42c9834f066240f4199822d09aa048479b89a5130e268c4c989690c1644ac29b848107da358a2c9c9a71326237448082df0c8226944c389011346229446e8567090218243af44cf9a1e243a036c987126a1424267812b036a180c3218611134e01b44c989a51202268c24081270a6e172c2b3913d114a0de483888dd0b26219c511896909e2398c8d245938b86453478d823506a60fec15c858f9a4e3eda284c9871ab6133c32689a7134a25e44d185cf1436159c704875108f225a43b38f24899f185c0954493a25e42ac60a41b58c9a04ac0da910306ee356c193c67b1fe10bd687382f509250c8e2de858e83b71c8c27941b59352076c095864d064e0de450c89a7036a16a430285fb0c921e3c3c687530e920c8c4a7895111ee120430b89370aa6192c873432384aa269c30b85a90c0a19243c3847b0f1e1d4c3c68323099e14248a08e6c864f19340ed812b1432269c302832712b2226c2d486490f1e1d4c30b88f7225e24da193c9a7036a269c30285a90c921e3c3c387570e6211ec19386f30c020b8c09384e11126438430b89230be226f2284c4cf144a142450941db83b626a21b4d0ab0bdd076e49a812b1c12377c30889a70c2e3a240ed432392361bc448c41db868a1814324878708f60da41a286050c921e1c23d878f0eae1d4c3c6859303b6343467e84d502420c8c1718893124634ac2a985f1850a17c2191ce730646224c8a088c48b27164c3a5891b0de3286c4914593917e286c46243278de6138409386f1064e22fc2c991b68de723043a5891c8de308cc3a58327024e2472326c6110255182e2e885cb118917ee31e864312b5174e1a78f368b2304c42e9458f873e42722b1c0af20b23ada2a7ccbd092e2daa095cdd1025604c450844d18c861642267ca1f145e286c50344b9947e38b211dc481216d08de4a0865c825726ac6e7812b0c0613420edc8b90e9624620b8c60b134104ae4d5812b06ba05c44ac87bb12b617342d48d6d0f361e5c3ab867d1dae23440ed91ad1c8e0cec42e89571b6a395c11b823b22fd076e27484e1128638244a84171935226941a2812b06ba17342d48d6f0de21e5c2fd860d0de619f419191ad0242049c26a817121ca163c2a781db11d905c61ae83450b5235bc3cb86f30b9a1bc42fd83230cfa46b409084d5099a19fa095c12b02e21fac4d3443986ce341c81c42b79c1233f48718dc71a8504ae0b889a70f2605c44d3843912b6181415b895b12ba249c0958d0d1196452a15bc95b00da1dd415b443982e2269c25c8171134e01b43028345099e10e409582b683b722f426e41718c2626ac33b8a1903b632b41ac83570ac637240b88a2907f2179c04d8d5d1d09158e03682b70ac617342d48d6f0de21e5c2fd86f30cfa19343bac9270256252a326c7750f06048409384d509d213344ee8f1b0cfd158e771812b1b591246248860d145505c62b190d502e1163e48e914510fd133e2c7891b0a162472095c09b1c1233f437a90e30256371c1eb904d235d10e62e685a910761bc215bc2b712b23a5c46342b797e2232c6b687970cfa37a42d484e3235a379c32684e112ae38544a8425595fe3fc2036cecd00d906d66fd8a27148e25645188605068a138421c84810c2e290c73c90e881ef467c071406d84aa01b40da82b701ee19e46878487013e19642e1808684ab37440da806d056e180c276911f0cf2343c12a41b581ee01b415b8671036a37440988487099d06d64ec81b500da269c25c8345124d06d603689a713b236b46e589270c0a35fc3c381b50fd63ecc6b742559da20952267c09f1d46133a4ecce0913b2121c68649d980da)) (q (ReplayFast.packedGroup 6 0x129c30d8aeb1dde381c24584330b3a363c279492b917e1dd4495895d1ea613324aecc0312ba325a4b1cbf9192e0544653492b86ae1dd44eb8c03029e05145608d81177523163f889e911721a965d78b630d4a2c4a3a3c2391c851b5619b8187066110e6157889080cb07a430a81e90c320194209843906b60d5c03288bf03d20db45d78c6b0dba3bec2478159031606345b18b13015a1a94650832720a6463c462875a8d4b034c2208eb70d321a7c35286ff013214746518487194d10e60328413139a019445f8c9708260db647b917109f2140c3058cfd09ad01960f4861900ca22fc0f4843906ae45d409891710ed6359c4878bf919363ef40468ca30a520db221cc8bf0872325c3a388f68873019421c8131117e2b9c49586d517f2329c0a6852b156e415465046d595ce27448b84439917e019409081590eea325c6378c030426041c05b8747134a26ac49a89a911ba10e42d48d3504621b523a3cc030a4a14a439189d680cb07a430c896306ae01948b888f70e8e274627c860a8e8f23dc45f8da11e6611d43a38a9a80cb22fc0f4848f02b22fe45d78141028a2adc65380651ed2121c6508b63153635d4651496392c627363ba8347139708e419b4963917e325c6018bbb028a275c243895d997a14a447b495b97b6397c54c4959999e149c66549578a4e25462f68cf0887f10fc64448899ede22224a7cb6b162a325c1d98c4e906707fc100804f1065252e22385e885130a2463b8c49051a2c3a129c34104a510fe6408b0f18fe10fc5d3494182822b3a494cb8118c2329c64783b3163d249e5e4814115a1248e68786f2923f247c0a6814314cd247e5348147164524760138025187507ee2ae81fa865b3da406b8f53033e1b4c253813f065a3f3c39bc48d0e6e129a1b6c36d1149246e30584db11ed207e40f89cd16bd16562ca8928923332545d681471569244e05b86d4861f0be4311830e921f182c8b884f911ef269c7cb88dc91df13e449248e7880e36ea3b9c4a70c361dca472c8e711ca2a32473c143029a29f2472c147171101967d3842500ca37fa3bdc77b1d75237e75184d291af33a44df44c7946a131c4a848d1886a345c22948cf8a4e1e0a465c4311b062792444c235111209ea463c02b166922e645c860a918b111c25348c1980e050456148bf8e622a5c0f448b989ae143c8b8489b8a4e2f92449ce550aba473a444ce851ab20aba43fc10916b91eee5fe87bb1769217600f801b10f20ee2219d101111210ca0abc92f12fe055c47d4855a2ba27b47de476b93a21daa41dc8ff11f6143c48647eb91ba0cf449a47bb82822aea3c9cb8b0a662ed231fc63f171e050c0a68a808c7f2ae45d981410c7d1e2e72e8ec28f070f3c34544d789ae25fa3bdc5290a4e2fea3bccf5b0d811dbe3c58eac8e6318640f446e18472170c59d8b950b451b7e08781a08c5318a42908bf28dbb3da408a919503410c4e02583128c9b3c9c11285bd1c4d192e3258a390c7d192e22e8a910caa149c5fe463f983a19545fd4629a3662fb2277c4e709ca244a24dc0411ba90c9e6e38dbc850f13b411b41e980da0c9c0f48287130a13dc4ba42cf9a1e11d2143c06d09de0c9c167898d0bb2126c337828689df187c193898b059e07a427685d9093619e470480830dca11d42098a90893713b437281311281124624889cb08ca27fa248c46313b50c9e03684fd064d11e609884ee864f01b40f482ff00da07a4193897f09560a1c16784ed1c1233d44b18d5112fa3974272808319c90c9e14381e900da0b3c17f866f1c790b3e167832711b10d262b391491aee3022193c06d09fa07a446b82cf83d20b3c4ba806d08f20b3c4c78327131a0d24143910306ae23f418a87ba88f313dc4c243278c220a1a180ce0908e90b3e03684fd03d226041a481e900da0a1c1678e0905ff13d44bb42cf92c616d427a897722060d5c497897d010611e423a8cb714ba1242143c1e9147601b20f4c06d064e07a446c8603164107a614383270f2601b42f181e9059e135417f809b0c2e34344b383ef0b821ae47a38f3704c21d3c21b42ff850e1e4c193806d03d2185c32641e991fa2634183860905fe22841bc86171312262c0f490e685ff182447e83070c2e26245d0898a859f0a1c3c98327062a01b42f1873109560b3c17f86170602192c1aa8eaf0c52126c18386dd192518a637a90e30c7e0f5c6d886de86030a1c30b806d0f2618a4301832685ff0b3c1438793064e1cc4036835d06ee0d54757860309361fac2438300859f0a1c3c983270e620c5403685c305fe3fc430b864d0136453411a8f1b1e6a0fe41fd82b9059e126c69383071f6e427c32a85650afa3292326c6030c5313d432688a285ff0a1c193860900da12ac3c9835d06f21dbc301849b05be0c1c31483010ef2020c37082ff136e07b4455476f8c2e0a1a36ec0830db9126e27a88fe86031824255831505be0c1c3148a5b14b21dec3bc84f50ede1b8424d83008e6301b430184f513350c9e03683270f061cc446c478389aa34343c14731850e01b43c9832711c62394255861711be293c47041e983d21e02193c793062a0c9c1ab8c010e62263447e87bb860e19ec64b4731864e30041ab8793050e01b4398867b062a1eec64b47eb862a32543ddc4f50c151cc66008357240a33f433d8ff11982061c3984327850e) (ReplayFast.packedGroup 6 0x24fe24b80f08ac70b94032440989f224fa203d1e7174e043c2048c8f090e122c6468e7d18fe05640c483cb161e06e48c380c519122abc22084070a4e158a204d1e7174e03540878e591ec206e48c38159031212940628c89161e320458d8aaf0a4610241e1856294b3053c5f54a47880610245234a4b891631fa523c73d155d1fbe0cd81991f3e0a9c1568ee08e9b3ffc5874531817202ac644813d161d053e6478a4302a205140a78c6f174e2abc69f80d70a6239f43a68add0ff514c6647815118de05145d3814f155e068c69f8c6b148e2c3c0558f65020e035c521806505e230c48c980250a622d64864810d0a4a06b43588689114e12946409075078a3232298cc8f028a2e9c0a88c6f1a7e31ac03282f1232630c4172814f155e291c58780ab0fde0cac6c084cb1a1a41e42cc8d310cb2322422085308fdf0394635810714862b7463b830b00161bac12486b1215a1fbc0d64a479e3a460c7eb8065031e064c618824905ca2d640058c769487290c0b38b589487056473e484781ae018481b873d09d642ec09f4823908e208a1b7ca990a522b421b4c5d10ace0da4897436194c20dbc1b0893e947f00cc6fc4a3988b6433c2284a358c3201b2434cd211d1a21a23acc8831add16260c390bc8adf162473d8d9c8a6b14d42b78758945f054c0a890be814306640cd8379014128b603382b294572fe40b38b62943f287c0bd49e59816059c5b841f793ca07da2dcc5ab0b7221b2514c2c11131289619d865a8ddb012c11086ec900b0494402471980ce41420dac7190369288e40987fb03da1fa250fce2502b9286e69182ad2301286618c815c85cf0b9c4b94a138186383218bc53704660c5a16ec3731c56359c85d82dc928b0d1449d480183da31422e6c97f0926227a284c509137d107e2e6841e8be305fc59e4483824e17c21e9c39b03c1048e091848310010c361e9830c83d33d6c0f4458b9222162c4a245098a1228da31eceb51c3d0bd630291490f1a1d2431e85cb0ace0bd44de4a1194d22d1c2038b428123021c859804b0121281e1a289388aa7154c4314161967e058487541f783ee39fc0b38b2c84d709ac14a40919ffe021404382af002e02424f2c16d1cfd05ae0b5817902da0604574416b82d6297c5c6416b82c205ac57749dda17a14e247cc26d2165227647c889d0cc625b24edcfff105203ec7ca80fc82eb0dfc0ba423b868208ea38ec4a91af1002e080800a816b102405a41e780fa079a0fbc1611b6505962f081f68017059400540ef820a03ba05ac0b50e3927661e29196872b0efc1ca49d780a6458a4e8c1891cf9273603281b2939701944b1c6150e6909ee175827a92bb01940d74951808e010423f46c19aae1b048504123824a048c499494b9296205a392c7250ff5252e40784ab1015250647d8463120d0d263028348865b2f7c17c832c92570be45c04927820e042c5f2491b924e3092487c141154123be58b8d4091cb33ac610814f159922e646188148e4b1c9417c82f714d62c940a08b388e4b22e417d8a9f17ae05045ce46838d061c92151c2a3175523164728ab0917f1fcc40b83070ff522e65a08a7102822cb2401cd71100521fe3118cf28907049c40640a598aa2fa45b840a3814a120c05146a58d4a2f1c42ec94118450b5e43f82d719c62fca419c0d723e11eee04680828f5f032c820473195ae30ac0a08bce8e131eec7b8814d02862a0a151cbf302822aca11ec2a304791b4e3d789288d4b1a94541814f17211a960a281491525079e2e2847321a2122c88041c1838235ac0f345579aaa3d7a0f4ce77025a0082032c1e90c2a0192226c95119cd019618a8064886706ac0d490fe87730f441e48cda850f083c10b8c4080cb07a430a8065082607a41dc8cfd00ca3ddc45f8619091e05647b48115230e10cc30d80e31aa606e40c6801b014e07f43f8890f0d49019639888bf03d20ee414380651c7a3da47a98d4301ae186c253804f00860ec42ab86d3033e449409f8021089e113441982430b4607142dd81e68aaf01240288d0f0326155c32d847f200d155e1958354877307a430a83b9117e01940f48f77091e05647b48413022a461c2198e3d01c6354c0c6861b003618640fe88c4877307a430a88bf03d2155c14380650e123da41dc47099ed2066a2abc73103220a1c03288bf03d218541dccd0f2132123c7a98d43094e014407f8a4b0c362a6c1dc855711ee0e1c55b8ca11946327420387088e6322fc0f48615050e01947b489230332027c15180f7090e257447b861b1536129c1aa87771ddd1b762938ca08867104c36e428780ca170c45f8e910866019445f8286886707a430c861522e223bc3ca432d85fa3132151c2a322a22e5a151c143029a2a2207bcbf9175e050455b40659ed201947d680f683b702e481340f783d2019407b835706b60a84134826b01820a8c21981db06e64492151c357117e07a488d809f22ea0cb20edc0c10062121c21984a70c36444c151919f10ba076a07bc1e90c2a019445f87310c3222e4686892b12c603dc48d88f71ea628b245cc1e90c2a22fc39886190c36121c253895d0eea0d1c57390931c8a2a6c279837312961d6a398c1e90c2a22fc4e587311256258c88d88b8939707a430a8065117e121c4ae8775068e2b9c7228a9b06e63b9a07bc9cb01ed10ce1358269090e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b02130c1fb161e063c5d3808117d637cc64681fb161e02045f58529031e01b47eb8f690c32185485e892483f707ec5d3808117d602ac0148159029e01941308b59032231dc02e8c8d021214a4036848f051a322482a8aaf14b605346358c6f091606b41788c7f0d66464c7dc428d8a5204241e784af0e523f9a02ec08100b909860408beb029e29ac0fd8ba701022fac0a7826118d6296c82a8c89007214cc03686151f4909860408beb02020194172814f03f62e9c0558029040a121c646822b19124154557814d18de0bc48c989b51f72292a115c10102b214cc1e7806d091e376c0784205860a039417d8c4901022fac0a78487191a14a40368615094e269c4498e0483f702045f580ab0052053c0fd822b040a121c2458c3118d601b4646892718fe0094107848f07961a2a115c08117d601940a182ed18dd084606a9074840b02045f5848723ed07ee0408beb00ca050c1788c6e823b0f6c0fd855d0c4902062038b5900720204646811d040a2e9c1088b0f006202fc09e8f3900aa322464083df093a31fc7fe87010e760e5c11542118102323408e840716b200e4108848f093a320479c80cd00da3224291822a842302241028081191a056410883e307be0f6421f4211840a2e9c0408c8d0072084480c8aaf029208ae2438c8e842308142038b59174e034c0ac80370082320422182110d4e0ea47828c6a84231a6c38990051fbe468452f8aae840b0204646811d080e2d6401c8185161e08146448441090e323c2448a470a4631fc03683c9091e12d405a8711155e320401b871e840b061c63b8185161e0204646811d080e2d6401c80cd07c6486c02a8c49055e0a343d84081822a3bec24d8205174e101c5ac8497020a00ac01c808103721c7c8c380a7155e322401188ce840b101c5ac81590236461c644411b892e149c6ba4081807a061c2038b59092e04140ac808115ba03c4355872f230e3bd425740818952101c6978c31042208146488c49006a046c644852700da129c30a8892807302046468039174e080c0ac822b030e06440c98beb16b2053c58784970a52122c0558c7f0796231a115c081191a00e45d3804f18ee3ddc5f5814f0916350c63f83cb0a520b940408c8d04560c14101804f0096014c3968e051202087c17b8c488103013c02581b900bb2fac243814e80731a1c040805d007210940a7403980723d941158107010201741018c8904c214ac644426180da123c0a7842903b6121c3958c8d18f612ba01cc08100ba00e40258fd70b8a3b6c37782ad1f3e113c130814318dd0ab61568c888ddf106c0a742ad813608ac7798f17055a312463b82f7128224020edc425085232240ed8c7e810304847bb8ec080bb048401c822b00a605643778f65161e3ddc02e8f7d1d8101765f580ab020e0484101804b00a632243818ec100ba10ec75b86990d12009c525814e80bb32245f5810700ba021c0408019076e123c3828b590942323454d8fcd1b8a12ba382c0ab01a63e4c35381431dbe31bc1378c308e070f241e78c7f191a0e2c2428e31099a2b12377c04f00961bbc0dc8bea8ddf3ffc6f9403980721a1e7bb8bea8753101c5ac810302b212740764039875237d40a780390dde1a1c27946ef8752012c46f46878072012c0438dab00c90ea601c8c8104560c141d48b5902061a1c52c8b5902b21cf40c28187155e2c3c56e8443093a344a343c3a9007232040258ed1155e1a1c5f58703078a0f04646848518fd1a1e55780b100462d64115820302b212743778193161e110c34346ef84562d640818305040631dc56e8c790d520194377901c875300e4640822b0406012c0ac8407031e2fac58780ab08860ea47688aaf00461a1e80286990c9e29aa1d4c40714b100e601c8f7714b10e5e0ac83a90a3900e6640802f0456080c0ac8039155e008c3438beb080e2d64081839719123a3c1e18d9f0d0a1c0c3538697174e3f7c0698b0f1b5e063463b439784561a1c5f5840716b2040c01c8aaf080632040ac841d18fe0f041c48703174e034c1cb80a9161e063463b8daf0e0a1a8a381c22b080e2d640818305040605640c28187161e2b740548bf708863c2a343c039155e100c640822b0406041c0588687191210747ee8c7e8d0f02c40118c81005e0f0c1d4852b007d00e62018c81045610942148c8918fe00e45f5810701720e5a01ccc81071208ac0ac840716b2040c1d4839713d2061401c8ba6875310f4640439784063f72115c04f0096014c6358d45044608ac6248c31192206f47bb8beb14ba29845338c890d0e32043a68403029e10a463f884907120e5c38587030d8a1c3c0f883a9050610ec7cf919a8e9b32241158a61044630c40258053009e3514624814f0406012c7688ba70e9a0424535c48719191d3605c8025005a1a1434b91990e991a1e6358f7717d6299c64480b9045629745308223186200940258053009e3514624802d040629ac34386b7029e29ec2458c91186231fc0e68249010d29ee6358f7717d6088c1158a5d029e324453d84291c4129ee635822b14ba29841118c31004a012c029804f1a8a31240168f7717d6299c64480b9040629ac34386b70ac63efa535c10102122d647fc8c8c94cf29740298f7717d63dfc0a74a6199220f441e68a5f99123e2463f4a5d98d63ddc52dcaaf17d63b040a68d3f18dd) (q (ReplayFast.packedGroup 6 0x134e0198031033112ae28087d488f3141430c84fd0f49114673e817a888b43040b38b2887ef0b548ae805c877725144e2406f80de098219fc34f00c90b0e1488f3704c10a461618291067e01be301806e85230b0c1dd848300de0fe426981210c0625c4129887080df186403789a5052226621ddc2bb07760de404d8e1d13ae44a21ddc61904c2180c0378ec7056e0a4627a898a851f09843018f6101c2037c1178efb064e06e405f9222845f1ce40cd406f8c3201ba04bc71d191614945f2406f8c2e0a3c2f1806f06f2026c04b8db110f5025e04d83792252419c911406f80de020c147809700da08bc1fb829115223bec1dd90951ef10a4614783271b8e111433388a6845f0a3c03780830bc608bc2464097810609842f1866d0cb216640368247129901be147809707f20fdc036826105aa1844032829100de0cec32a834f0a62017415b8b61104901be03285a10b32196c33383311ec2037c037819a85233bec19383bb212a03840dc4247864e3bfa04bc083051e098430884830bc601b411780970b4a19442dd866d0aa2091c22b818d1535091e16a845d00ba33a4160836910d508be3a78a38812f098430185e30b4601b42568261010618447b0822f08ae114404b90a705220eec00f824706ee3fc432a8333030a15f416a856508b20d0c64344598aa60eb627a82b685233bec1d68a9b0cce19540cd877922f108be7b0828f095a098430884830bc60c9c23c8cd307ae0f9422d854501121164255819b06ba0ddc3338a250aa208bc2e8874b0dee1b341488b6119d112ae2f1845b1ef6064c06b865503d244b223cc47f1e3e030c1dd8b0309c50a3e13086110c32185c041828f07de13c42468e63073e3b142a8428f8906098414786190c2e1574255835f0b6a11e451a85b7131213d44cb45b789261c3443145b590b2124c49b455d85060b5430b85c106ee199c02e8a2516c112ae24182610bc60a3c14185c107de168c30b915b0c32020c51a828305aa12ac638852109e231ca255c2830aa60b04255880110d50a3e14786110c2e26e2147c2610db6098430885e30d7217041f785a31c861534241828f00ca24ec2ae834f05aa456c45688d703da310a147c5e30d7209842e083ef0b46390c308854d0906157445688d7051d157613085c107de186404d8d1d0e9e13c421b448384c2180c47f890109ea186447e43438a56226a161c64504c3185c24181eb1272241c2ae88ab06be08cc17189c1136e184430c89bf1316181416185d50ac215946af85b50b6e21b41a182608bab0b8c321875f227612040908cfd13310b0e48388e1112e0b0a2dac9c1117a25bc03685b50ba9157657f8ef8851b0fbc14644ad806200dc21a8f4712a107ae30881ea851b17142d14255868a455c44541eb946a12b412a83790c2e1864146890b111e24240f58904851b19ec30c80830c2e09541bc828d115e27144c789bb03da159c2558c5f226233c2146c67b0c3209541bc835d095a120c27382e30c2e15744dc828d115115762ae898d224222822aec5a905c6020c30b82f5115a46f40f688e30a6215742b2857d161a125c678455d90ee395c2b091310e9e2c3424e8c588a63235c1f144ad890612b430886170c3224f447a893b0a6224dc17a89308a63120c273893c895b120c49a433f890624f2161c33f0dc50a162de90a283d7159c2e885a90c0a139c4de914915f6293c016828503d61e3416184ab095a417c3a487b723f2439a254c0d72259120e1bb8254860f236447e8307131911a622d80311499113e6fb8487179110fe3058d028853018c038440780ce2b821f1c2d500b90f7e28989aa875339f44144397840a203c4c9850d072b18644c343219d26199c85d42a3901e0c840d982a3072a364c79b88f7062a0e5c33390f8872f0b547638a5117ba319484c814d154d0e56151865306420d4432a81b3040a23dc18a83950bca36648278e3a872b203c16a8ec70de23d4452842a3864206cc4078d0f1d261b1c47b8315072a0a8c7f8861911d20b5476382d91c3622ea151c1b3101e0cac30c89db0d9239f424390c105462ca424b8986872b185c69082d51d8e15f42b28c6886e3128c4af4321840a04ec40781b30fd60c8473e81610caa05ea190c1b3040a04ec11b880f0cce0c1673e81f6840b38f433c880f0bb206cc27684cb07f21334102834f11ee0c5430c82d91a86430c0248e0c855b12dc041428d8b5218141a2826186421922115c4df0905081627683710dc907ee55586c683b7380c02e414f879e3c4a040c041008e11fc3d1405d80ba2fac01c81b280bb053c5358a43007200f6294880e807307ec587803919123b6c02e8c8d04c202045f58529094e01b201cc05d191a02045f5803904c22d6452d822b040a31aa01cc30503f62c3c7ff80390d561cbc353805d191a02045f5826116b20404015814f03b614a401e84ae807307ec58780bd00ba32341308b5901022fac01c8159051a0ab404c87ed18ee2b7417e80d1174e31247f28d2f1a5a36147eb430584c22d6402e849719190ab602e8c8d01022fac1308b590202056449f428d80ba32341308b5903f62c3c0408beb0326327c5d3426183f62c3c0408beb007204341308531027a32242958487191e0a3405e8b551e720efc1ef8c8118fe10f41c4840508d21c843838394851b07ec587818f0102) (ReplayFast.packedGroup 6 0x6b40a280b90156330465d8fa916290a7602090f2842f325c1048213042e313c637829d19850c8e1778e32835f0c0c0d78ddd1e363dd214ed06101be0a72114c3e508e600e203cc3250b7a0e7c7ac8d5f00f20f942c18d091abe0f942de839f1eb211cc01c80e1045213ac4e5422987de178c3264079864a121c27885bd073e3d646af8d0922020c8c8f982f10452473c308839f064a121c68485bd1eb2440419191f301be075c6af84f105e208a403c82ff00420ec406380c51fae19dc17782f10ac2156c7b0805d06ce2af42168e0308e20d2c429886b0cc6215a1b3c763129d08a67eb83ef22d2390c81a8ffb045215e419b906308aa178c338805d00662af47008ec686470124070832300fd0c962de839f1eb2357c1f784371b46032403f83e522d2005c070909c803f007c1e942bf895e1ca47b142bd87ba033c6234291879a2ffa11dc80f0c221854119c9870a3226aa118c17d162105ce4078e7d03ee410405f823102ee05cc571423195de05f4596422d9cfa1112115cad91325069627e898482c7049c26f85b907da058c1a08853034a457479583670bfa17dc2ff90d2834b058c1a0886d10a60c7c55e833b046621a476384fb118613dc009416382c608ac0d285d10476172c2a9861b115106960b1822b046201d41f685b909be100c09387cb0f9222ac2ed82bd057e1774145915d12fa0c9471f82910dee3e3440a871b034a103c2088db882c7137c1f68127045a16e4436816310a508ce11985d107da049c3218e4f0dee1d8442b449b857208d42e28cc904f201f40ec8038892702e421e80028907178c3ad44799cc2003a238c67707ed07be0f786c523b10cfe18a88bf0de61b2213fc27f067e43b478c8f3700ca42f41998e9d2076277416a83770ca219e4317862b05e64574341848b1eee41a213fc0650cc20d3c85e8e9d207642bc79b8f1905aa194426a86790a7218ac31786150916184c179806d20d2014c0258f7708fe213413f84650c7d09fe341863f0bda22720f1c23904fe420c37681e2886b0d3c33c8d20885b0fbc238442b89f2144c407441980ca1cd2206c48b21ed04d6337839680ab04d402a43fb9332144c40a43e98f76195404b43e397da1eec314439d8b3e19a41984343856e0f8a19ad0bb1e5d07a62cf859b01861dfa007c00f03d10ca600786c0862f003c4654303801e134217fc00f1b190bf6007857a85a3003c19a42c3801e36a203dc00f00f50ae600782d08527003c526428f801e369a0d7c00f2399057e0078d4c825f003c7a04089801e0e72040c00f025d01560079048808f003c38f4045801e3a92021c00f1b0d01060078d828043003c0104039801e015201bc52b190500d6007848b01be4362009caab0c2e004a019cf771df6160a018c34317c5004e018866f0026019401a892f126a24ec03784831fa2170c1a9803711320de4019914c806f159c89787510ece13c46e1892c806b00d424188fa806b00c42e585370cde019401a803706a633540208039008615f431e8e16808719bc32185cb10ee26c45f085a722760c5c09383e919ea266a020cfd11f0e173a01cc56705c6172c11981ed06be44bc89e8dc106061d54090814701ca1a04149808903323ddc77d85831f562a8a01bc06f0b9a218201ac2e300ca0de42f28619095600d4037886112ea16b41a08231006e3e741f48cf505fd00de09081270dca25da01ac5c306a63a0c01989750bb20bfa019c23505723c6c1fd858e806319bc009806500623f441a984d500660de430c897b1e360a3a019c8a9002624dc32185d1046625ec241835f134626e479b85d912da265c23285ab07da0ca429a86f7081a26b2018c06f12f5004e032910306ee43f41a78a3521760b0c30c897b113e2184009891509ea245a009c493140213d4505400f801e0204255800f0f7e00c401b803908a613f43de4011947a302a007c6150c3219e401c80370022003c00980310066234451f808d16361f62019c49b006a00cc01c842a806b00e4018803708a62902019c039006200dc21a845300662c6c3ed4033806628fc3dc8487068a3302019c4350102010c0208037006a00cc02280470c36160c30c81af0f521eb440787ab0f4e1e7c7f985a909ce18140af89bd05fa362a0d7c6190c36126c01c8037006200cc2299093215e17a420c81af1005106601c8041006e00c40198fa10e8e100c216841916361bf221ac0370cba00cc0d7c487094d00e604087a10072010c02081b9215100e60218041006e00c40228047086a11e423e895107de06bc0328f29095a415c22d8e0913f60cac16d84d30cee00e4271905516760fdc2aecec70aa313e415b44e38102010401a80310066200c69682ef116624a2269c041008a25440238435008638244fd832b1e6d06be4a881af086911e621a80430082436a21ac49b09a50206040843502b2010c0208031006606c44a88829035f38246f64081806e00cc04084a702b2010c0208031036220a46f684e3035e11e43ef41af8a2e14043eb4081810238240d744e382b2138a0d7c15900860104008800f006200cc09c81af105102062a88043008e12fc30c80808aa315444a884348aa3185404082ad0fc2145c3ec408182b20202271d1a30fba145c3f144d3806200cc26984e2895701b4407447982b200dc0188f0708f212aa271c8290f41))) (q (q (ReplayFast.packedGroup 6 0x3c8c397812f094e1e644b2894d1ae601d4333867710863f4420c411b816a100408d414f800a02e404f81458cce18b433c412f982e050456440f99f861aa2077c44b230207a47ea40b9800a02fc08a917c8157201441c8952801f0f9c1129164800b02e44e8800f01723da417682f105ca02ac0a288c1025e042436480250422217407c810b1ec2123c252848d0c2a305c1c880ef005e0f1436585b121e21a343458e95000a0b3435e852705161d0c0e840f9828202e473e8159001e3da41788109004a0bb43648145015604bc42e8d7301f203bc08fc61500d903e608385b1035a1ac4394864f09662b2454384a51a7103be7b480f91fa20b4a05cc00f0156043c0ad80b501a6230408f885d020a053c36480ef1b5e2a5435086af061e2a1c6b981ad0b6202e414d83031db9053e10e8fe0825f080c0978fe10d91047e0a280ab001e043c316811f0d9204bc0a7411f85da087408f414f828a02ac007810f016a23042a385b10d960464069815b0d9236bc51986a90d4e0b9436b806501c6053c14182ab054a0b2c164824906b63d7c329810921e2168c4078edf049a37f42338af2829f00547148f4281df02ac007810f0d9204bc05a80d302b623046d786a1020600ac0a78edd018603bc10d8b0a81df02ac007810f016a00ac364810301a6056c4608daf0d4e1a8c349812f00b60504350814f1dba05bc084802305f21b2c2d88fcb01de100c7918c1682df030c178858d1ebe16c4124825d04e23ee403b8fd51822100c764412f841e084c084858d0d9500ee1e786a70d42367c0a780b91529003e40e80bf022a27444ae82e5007602ac007829b0ef900ee2fa881c801f246401d800f028e405465540e581ca314a055c0ab021f04548ca40e5903e2db417d8c98815704bc40e810f05da1b2405582f7118102ae055810f025e20741788109037a0bb4364820f05ca051407280b5099a05247b084a30c322174085830b0dce1ba435f86b7205207cc7588fbf050614dc2d980f911fe45c41a784c51a8e33ea0a4c6151ec103e608680d50cea186407c40e581ca066a055c12f103a0bb436482f10212083c1728e7d02b602d40558148825f04bc7b4814502de18bc18a416f82b6019439286c882932b0c0a0917b180d051604f8ad5028e000c09782e505da27445c0811501ca354c75c412f822a02fc4ae410f921e2f62084cbd302822a7205aca7502822d2a01dc03b14e902be1f3821e8157034c17c8103201236ba01dc14716d1003e53a8aad150a2b0c5198ab4800f14ac4074003800202ac000800f000e2eec05380bf162a00ec65e800316d605bc069854f08823fd404c403b8002003c0628ac1000e2eec0a48e9e801f3de40004007801e33040008007022a000c291803b015e153c41681b1017e4412057c001007602a4560800f1982000c5b5848919620f2405a900d162902a606287451ea100ee0078cc10a46001c036400f800e121c65e800f0a4e01b2007c4870006153c0008115036202fc58a848b1962462c560800316d6121c65e81050151001e00081b3000200ec003800f091a02bc560800316d632f40828cb1091e061458a80ab015302a4293844111cd02be20981151a52061c423403b800e32c40078cbd0796000c5b58bbb0076003c65e80010a4e02aa007c001001e2eec0578b15017e06140db40af890e33040038cb1015e32ec202848f08821c4424f8cb4815f461c000400f890e0484660865d000e000400780aba30e32ea007c487099a137422e8ee90861001e244848b0006129c65e8cc10cba148430a8737076a343426e839f09710006601810f00062dac60181670002203c24484870cba32c46608ecb00da019440180d700c2123c24f8cb5000e137409f840323ea003c388819304c9001e26587451c120ffc0978599018e3902000c0030a9e32f45b58c0302ce0404407806d094e00040038cbb07ae122c7bf8cb115820f2c05882be800f000c5b58167197a153c08080b9079e0afa000cc03197a000c5b58167020200ac6608803028a2eec030848d20420f5465d80b9079e12bc393872b0d2e1a8404c8001000e367c7e6820303e22c5408b8b548007000c0c4806d2121000e12d80af1806128c65e81090a52123c10b83c5095e1c9c38791a1196209b465d80ab000618544d340ab88421074401400384da32ec24784a3197a0f1410b80af1806042429484af0e4e1c3c1d38387234232c41d5872b057a000c05b80b1015631bc56081cd16290af6101856d03e20af4661805d1fc6083461a426d891e085c2518cbd078a02bc60181090a5212bc393870f075615348d08cb10e561c5405c849308da080c2b48cc30c2a33fa132c4431629085e21d80d51cfa06241328487198201b42508217196a2c5421e8195031e32ec65686191776133476984c305a2131a132cf61091e32f412d8189015e300c0848e7d02b20f1422184af162a1ca40c786b117760c9411e4189815e300c087c5250a521c8c66040afa30e32ec057844113a22c52057ce7d23ce2eec8c38cbb021e123c0ac8189162a02bc75b86990d3e1c0437f851d1982122c658901104b7129465a410f821e3fda10bc43b0886287465a41f1992e083c10b8c34839b3a84124805f017a099412d826d186a3f547cf83e105060a6c6618ec91e46313c6588cb5037a073435a81f0864b) (ReplayFast.packedGroup 6 0x3fac3c540bb8cb2165c33640b9848205ca05ac185036502c62a9898a8027056400940af944a2af202ac3631ba5010e0218054814b413c21440a387e20e62050c18f0eb902662e083288113032467040718c962a6a02fc1170639014e25d84bd007100fe14c8cea807733444958ca6805b0cb40524017903e0392005cca710fe33ba003c61901f500160028f1d0016001400b80071fae019485d805f017a3ffc06a8f610946186404482c3112207d4842400b800a3ffc00b8d111fae002c03289d1000e42ec1349183180e30dc63980b705da00941068c99020e3d8420186150946129430c848d22e21e546028ccd198a1084287802f078a00fc6634017800e005c0cd400b800a002c78e4017800a02f47bc400b800a02f47bc800b00ca00147eb80071d56005c603400b80ca00147eb80071d56068c005801783363f5c05e8fff1ec2043400b849b0c32224200bc053096a0222005cbbd028632aa003c0051fae017c05e8f1d00ca06340ca8fd1217a002c1be80051ffe02f402f80071e3a06347eb80651fa206540058d1102b2171404d82a9053e0a9c41087ef210a0c5c00b827905de076406d8fed077e00ec016802b00e22f62016c02d00e22fd417d883a80e3050c6368caf197214ac64a8027106900ee5b481431695005e00280071e3a06347ff819501361fbc410829f05520a0c03281591fae09248c1891d002e00b401d8b4b16f22dcc5ab852b079220d41768b5e80770194172803b17ce304460e8bd3079202ec303810305da2fd201dc06505ca1a74080803b185e321441b8c7c807700b448e806505ca056410386d11d6230f461d852b07920bb441a8c32802f30b46228b5117b2315c62d820d016e00ac08090270a561a9c036848f0fd9003624484a6800f00147eb805f017a3c74032818d032a3f44003800b84c20282003c0051e3a06345c98195166204040158fd700ca42f40ac8fff06fa47f468a82a910421fbc5d2869d173e42145df83171786081c068852b204e01b43538280800b002c003800d000a481c598802b06ba043c5c98065103a0bb45d6810705e22e641078a8501620b940ac8023035a1ac4375868906160c4417d806d0c32186c4d589a30ad61db2006c0050016481c598802b000e043c5c98065103a0bb45d6810705e22e641078a850162008c294852b178e2f0c04f84891db6199c2668bbf17821c5c1c4849d07823492005c005021e2e4c0038065103a0bb45d6810705e22e641078a8501620b940ac8023177a002c18586eb0d6206b45c98529033608445e3400b820e0be45988f61094a08442478bc1178e00bc294919c800f45ec0028e7d16622a145c9881d000e0b9417882ed17322eb4038800d002e1b2c126800b177a0aa489a401785361e12006c071000a207400382ed175a0bc45cc820f05ca2e4c73e8b31150a00345e1809900762f1c0518ba501820a6c04e801701d5028e10780b1020200ac011824d1f8a002c1e183d1177a2f045e582a9093e047204cc005001a2f0c038881d000e0bb45d682f11732083c1728a85172602c473e8b31020200ac01182f9177a0aa405180170376027406086cb049a02643b48bc70d6e12248eb8bbe814700145e18b93150a008c0758e350d962f2c3b8824d07a23942006c071000a207400382ed175a0bc45cc820f1cfa2cc406190e5001a0be45de82a9013a005c100861b0c2e1cd2006cb3108922f0424e80c308762a145c980b1020200ec0068bc7078e04640578bca80e3001440e800705da2eb41788b9905ca2a145c98e7d166204040158b9f05f6028c5e38071016a2f0c22484011782127407c80f0816b02d41e48489177d02d610780b1230901c60de8b3105f6083c5c980b1020200ac56d8bc300e20f0c1e48bc1177e127c71c40a396622e7c17d820f150a2e4c05881010056008c01d80a31786348c14190290d7e1a141df91de814706f410783cf00e307bc7e382830f0a2e9201dca85172602c459881010056008c21d901b178211245e18401007624fa003c005150a2e4c058881d1cfa2cc401180070032005469e80e3175a014408c8bc7016a01c45cf82fb017239f459881010056477c5e185330f06276424783b7178101c6002881d000e005469e8bad016a038c08c8bc7009e01440358017150a2e4c73e8b31020203ac365807101460a0c15482ab02b6155c5cc824d122614cc8ef8bc280e3005c03881f8817310ec04c901b178611245e040b58412083c1098b9f173216345d24007800a2a145c980b11cfa2cc401180071a7a038c5d68049023202745e380b50412084c5cf829b174902d604c8bc323a62f0429489d88133040401583cf0a66125c345400781a200145428b93016239f42008099179a00142448bbf01a239f45988b9300562a14011862d000e203c2958bc31db63fbc5e0848f078210ca003c00502322e4c101813d000e2f0a04cc40116622e4c0808bc70a52125c80b8098800b001405c881d240e02d41768065062a18d4317894d0802203a05ac0b9029e2174002920702363b7405a8edb094d02d605c8005240e02d406986c9029e2174085881d092e100407686a30d2604bc20184cd095625346b9866700b61cd420c867f01360bc408486771f963f4416a86ca825f02e40029207016a034c364814f10ba042c20084cd0236125c0768edd0d56)) (q (ReplayFast.packedGroup 6 0x13c21586191035013e0418734807b0464406811b007a184440b403d836600f430f867b101e0434027878f0eae20642d48a9b0c2e11744098567222d043640c86050b52046440684e10c8d013e40d81190856203201ec11d009e04640868123021e201c2788119101a203c0d984db172600f45e3410f82320434091804f101a137c0878bc7036600f45c9410f82320434091804f101a203c0d984f5101627c4227410d809e043c6878e931d3a043440781b315360c5445f918901ed043e08c880d101e19e427a86191015043629e903b03660cfa027c119101a0474027811b02323cdc40385ab102e04ec6c987e90ff6203c2328369021d013e08e881702323d4483f813b101a190419d8d3f069e0d443f98d430fce1824027857f03be043440d861910161fec45f848105be0ba436c868f14aa295c1268a52821b046409d8351069e41fc6a1804f03be01443f387f3023a205c086880b0ff6186c30785831ad2204208ec1190c2a184439a411b8856206a08cc1190c22046430c8119102a020c08d8d0d1012203c4a584631c12201c23a84e519c9046e40a84ed09d6201c26a81190c22203c2328819102e2b9408741198232478440741198232203c40d861509fe202a08cc815101e206c40b86031032343426a84eb021a201c405846515ca186c409410f8c2e204a086c4ff101d041e79b83a081530d1c0078774812b165c607408f84720cdc047800f030e02a2047c00f01f23aaa02fc6dd1945003e0838487172a132c0838119020e017c08682390dc2046c66482770492043c33b805d02b2137465382130ed610ec6b38ed918c2023c58f883d012a33ac6f8800f14fe13644d2411b8472332437084f280bf04344b1805e820f08e413b81071a5e0cda083c05f021a1b8408d8239020e391408e810d04ee071c66486e11e7a158433b8a9b135226842fc8968823b08e48358336823719dc31d410780be041c08d863b021a1b8433b411b821e09da083c05f1e7a09dc11283e50b01017e086805f04720cc419b811d024a046c1ae827d0b4a09dc0e38cc90dc22e5479e867300ba041c0d9812f0ce60c7c09991711ade144c28387970cfa04f42658487184a269c11589a90c4236da09ec99b11062652099c9c310820fea083c213049202dc083813313821f244b789af0f960b341c984e90a8104ce11c833106ba04cc6b7917082671e5c33e8133136625ac4d886051b6d04ce3cd8de505ca220c3e789c50f9a2ffc2b8908e825f206c40888150eb2205a08dc6e104ee05640c881870326046c339800100ba04cc097814d14c904ce5a781030c4d04be097814d154904be1d9814d14ed049602f8239066e0cc408686e1024a061c339800117f2053455b412580be08e4198835d021a1b845ca8b3b1e7a39f4339805d16c6049451591711022205445b8816824b410410580bf19f2115c6508b13195211040be85ed104d047608682390dc219cc00183371992104c7a98d4300a2012423f8a9b15cd046e8578ed8821b3914333810c822f283c5178ae0821f35ec191410d84ee364c76c82391e7a0cc473486170c2218640d9857d066e48342b28c2b1706318c0b38a228113109c0444109833a05ac40741019eb6098a07dc0fb141213d44ff40fb89fa13dc51040f98826035c81b873d00c242ec3ff40f184622d6a076c671000503ae6af839f0b7a365421b83e51e110396699843681b70d8c171856e81ab15d403c40d187e60bf425e8e14817b0b540ed40bb852a0b52048c0910b861962048c00d124602440d1809f080602440d1865d017600340328d431ea60144024880f08fe14ba05dc00d124602ec04881a7001a0194718886711ba268403a81c9017a264c26f8125153a079454240bd801a019471882050dca04cc6a18879009e16048f540bb801a0d52048c0bb00ea02440068923153102ee05d84e510cd02ee6148091801a2732008ca35072d003600680110cba0d3c04880bb00da18441bf40bb8c2a0032048c00d002219642cc85970cba0d3c7078fd101220dfc05d902f048e185433f40bb89b2166423a90731d7e027c2658f8f129a47141ec8fe881231844006c0110cb2166c2cc85970cba0d3c7078fd11c6202441bf837d001a02ec06a806c8177132c492894d011a248427c8508801b40bc7bb8ea9048e0c9c77d8733031a062c2c282b31a9619fc006876f011a1cda006c46b07160032048c0110cb216647078fd10c2e1864265809101aa06cc7bb8e650e6606340c581591df207fc4b38928812301b41cb40118cb2166432e833b069e383c7e880bb01220aec2bf82d51b62277c6a988e5013e04840088e81158e122429789a5120202f41298055110902f663a8d971cdd00467e880910afe354c32e8e0f13be027c09080bb06760d3c00884cf13ce27ac02a894280233f44048857f1aa619747078db101760d3c068852f017a00441b88d0106c21ff2048c0bb0cba0d3c7078fd100ba02444488ec719a2139442f40918cb2166c2cc85970cba0d3c7078fd101220ad406d81b31eee3bec4e880b5022a1bea06dc09f0a86035c265813e817b383c05e894d107a136205ec0bd036503564a691ed09b1034605e84d90cba383c32c80bb1fa20d3c6d884751fd6180c448896719a102f67e886591c1e02ec32e834f1eee1ccc19385990996259c6688ceb1122) (ReplayFast.packedGroup 6 0x71c032807505aa42cc7ae85c107ea02946cd882283df01940d981e5038e01d417083550276073e0918b8a831306240f74177838e3f5c03281b303ca01d457b884502ee03645c341898312184410e41898406019403a8189039e0a8c40788ed0a2623c20e7c1c7043a078c0e7421d80ca077a0f1c189038e1b1c0f1421980ea12a210bc4871535083603a8d8083bf01d40ef803c841737dc48d401f869e007a0ddc1c70cf20fda01bc2d5037500c60188529006d08260e3906681df03bc50d41f780ea37420e3c1c703ee01d439a8207981a01b2102d0bb00c90806032813a8393066c0d641c78c2207dc03a81c700da004439a41c7840a01d406f81c9040e071c10081f71ec208ba0e4c207038e08040e48075040a0d4c0fb85c31df63ddc104811501be354c0dc8b3b017e44b446a42099ffe1cf436f8046840f08146d5866722d5071e0e38204840301d40fb803d09f614044c241c983ee080479b8353039201d479b835303ee004420c41c980ca01d410381c911d614043fb420780ca13ec27a883103121fd2102c1f700ea013c46d81ef09ea2362101c04f11c508060fb8f3709e234241cf826f081612320fbc61903ed07fe02788e083ef07dc032861503ee07940d9831500ea19e47498bf902760db20fbc6190c2a45aa0f9c0750ed50766278847480eb180c0f980750cc228ec0ec41f5a28a24020ecc1d900da07ce03a8661152e38f20f7c04f11b901d60ec8075146a26ac03ace0903b2019430181ef0f1611d471e86e51c2217640d190990c3201d427e896480eb139430684fd00ea218a0f8c97d09fa262a0f7c1d900ca180c4c1897308be13942768e1105ce447423a8aca83b3180c0ec91e103b226ac30189790a3600f20ecc611040a00f430191e10a0214140ec40b986fe02e20f4c7f9031221420f2c04f1d4d078e16a888700b905be0b78c2a83c3333c2948c0a83b7045c45c41d38cf201720e8c92f113e0d7c47d40d189d603420dbc66f036d013e0c4804f03a6269c0e889c6809f074c1728065007a076c02781df89f6141c4cf404f89da076c17280650366013c31684cb1aa22a420edc1d305ca019430a8afc83a30b9403281d0812308cc28085071321013e1728065007a074c687804f135625a404884ed0a26264a027cd0f00ca00f4027850712e5013e032803d012213b4283804e83a718440e98563007a06244d386030a0a25fa0e9c18903a618444d341d38ac600f40c484fb0c22266a0c4c2e500ca187c0c4820503a6187c33c818903b606cc30f82e5039a10fa0edc1d3085626aa0e9c61f0022062601e85010a0a13ec0c481a70366187c17281d3062a076c5fa84ed0c3226120edc60b0c06135a0ecc61912e9062627284db034e06cc17281d30a0a14040ec81db031224ca0edce090c3225920ecc4e509b6135430f82e50a7a07642ec903f0391076630f82e5062a0c7c19d81db03b22fe20edc33b063e187c0ed87bb00e218046a88cf483b721044cc41d985ca0f8c4208a0903922784510861b00f1074e12581d18a0e00f20e4c1d1132624cc0e488650b860d44032801f101a074c4cf83150c1608b428281e3090625da0e9c065101a141c4c941c9932a07244cd860b111a26620c4c31f13262664032833d039a06cc09d8123101a2e5c5c586550f7606242908b9083a30c7c18a860b00ca07340d9813b02462e220e7c35505c2000a0e6c03d034e264a0e3c32122d5043655e810c838b05fc0d0c16d169d059e5ad816717dd02be1f280cd007100fe0e281cd00ca0714057803f0cf219ec1a9806e807f0fbc1fc8453076a01940e280af200e186401f81cf038e068201fc34d1b561654279803e839f0a0c01983ef07f216742d08f771df605643998ea90f3a01746b38d2712ce0d646b4838d039e18346738ced163a05bc5be41cf92ae149c4df892119ae162a0e6d0070c3601946cb84570bc619e40e38cfd03430684775867900ba0df47a490bd0aa211c20e3ceeb00ba00cc7bb8159030e43ec0ff87f1005a0a244ab8894815f185405741c5894a114a057d007015e0714686865f09ba00fe33d803e815f3ddc1d7900707de35f46f784571dd619e42cf80030daa02bc13e8115008d07167bb8453076a401c0ac90fb038a33f487190930c32061c39e8eeb03fe224433c851e838b13cc30c8f30837702c402e41b7801a08da0bac13b1e3a3aa40ba41b1a10a074c179821d210d06b60fb803c8347004c4be419585d639ac0e24191800a2c020c4c00510962e4a012c59f0b2e09ec13e40098052009434686890d7a1a6400481ce82fb2a4426a8a9b0e12149c31f417382e60ddc33c815902fa1854255417d82e60ddc33c90930c2a30320b9c37700ca42bc8498dab05aa0fdc2ae805c803f06cc0328173003e3a740c3913682e740f40c3903a803f06cc00f81870279007e0d980651eee3d6c85d801f0266078431782f2803f06cc0328331217616847ad84791eee1944206839b20d2007c3158559006505be10a802301660c3402c415b85f2040c477414f81d608a46ca40a58bce02920a1c8b11b1222a445284ff0c36228209ec59104fd04ce0f09086825f019c8e984a6803f007c1c741258b4209141218292823b087410c82f28237089c8fd4119953601b2087c0c5216904361ac8002809f267c4d584fb007b205401e8119101a)))) (q (q (ReplayFast.packedGroup 6 0x633c8001038e01d43ca886f22e20d0427c89348013071c00482d5002e006404285e500e2031c0314071802e207427880170012082400c881d090e02140388010810b19e432d8d1b11f208f200cc009002e02142438018810b071c40e865f0b8242ca00cc009002e184400c81c704123cdc85980719e1a05f200cc61503ed005e00480170032184408f80b88033082402781c70022269c33c8d0f001a42cc243865709160bc4176891b0a9603dc31190770e61005e00480190c22071c16a85e5009e0bb4104857f03c639f4038800d0ca6255400b8619097d005e10481c715220b5c3528db1214a3dcc290852907de086c21d8a95172606445a580bb002e399a038c1c705aa195424386571536317420a8db08033013c00481c7003219e40068487153613c46d84019838e185416a80751ec2345441540098012017403881d30032195431680970012017400c807103a619540e386cb1fae185403683a909550066004868300ba01c40e98089003213c40e380750c2a01b42558f6102e900660e3865f207e165c2e08063010a013400c81070c5a1232044c00900e21a0c0e981c700ea303425b808a80e3002402e807101121a0c0568619010502b63378011038e022e04b91890061022633783e9002101c60388087838e01fe49c834110d901c6004805d00ea23244cc89a51746136c32a8ba48013021c0048075119226644d284db00e22e4c7c6804f001a269403a899909f2068c4e1407180ea24e40e388c91fae462403884f102c501c60e3886d0682269443e82830f921f2c4d2865517662e2c3c98f8d03521b0c5dc863707ce19e40cc86192411002603a8009024601c409381ce80e3071c043800900e201d40918fd7126605a40e380750b2605dc4324071838e01d415b8127005328a442c4009838e021c7eb807102b207340c4813509b62bc45c980ad035200240f4885311321ecc16280290a562f0a014c5ad038e3f5c57880291726117469980c91f12172403f8bbf0222015c37b808b0eae1a6480f85ee80132e4c0d481c71fae2bc4056804f001a0564172828302d6077c699907301923e242f3847d177e11dc77683bf01122f2c5cc82150a7600220efc771178618dc60d4189839a021c03881c71fae46240ef81350caa07bc0e781e5031218641a080830f262eca0f2c2830caa056427c8bb7038e21cc3e887d303c9073e09a8409038e01bc0e741ef826a2edc0ac81c703d2214c44c87b30f6a0796162834103c907a609a81c700ea0b040c489ec83bf071c043918900e22f142f581c710fa219c49a8a35068207d44d541cd810e01c40ac81c71fae01d415b88650f861f044c989330b260a0c16282c7039a46240f28655172e2bd40ef8bc483cb2e2c5d98aed03bf06a423184670e7d07360e380750b2621947eb804f001a05ac337817682d7013c00681690cf101c60e3807502d6079415b89930b2607345c581df0bca1eec699807083cb00f427d83df0c2200420b5c03d00ea24d427d893282d30de40ce4111824e071c7eb85d706ba05a40ce803c810f07940b58087038e01d40f488c9022221b20f4c23d038e07a4093811110ce07bc43987bb041507be0e3913283d308f419d81c700ea0d0c43281e302ef05dc4cf4163838e01d415b816310bd07960e38859010e01d449c82c1113224cc49a840903c718641bc8f5682d7021c0e38075026a05ac432818909f221ca0c4c1c700ea219403784f710c105ae0438135031205aa0e7c4f7125d06260c481a3838e01bc27b81a28313071c037807512ee18640d2416b838e01d40b58933133e26642c981779ac223fa0b5c177068205aa0bbc409026905ae09a816b09f2270a0b5c135152e05ac2858b2e82d713d44c84135838e01d451a8867126a26944c989ab0682049c02a8900810f01d404381cd007a069c0b5813507bd05ae0e38087007a069c433807502460446027823d05e22afa043c0750246013c53c8087022209341788b848223021c03a8123172e19545c981c700ea044426d88648223071c4334087838e01d40918a791716093c433824f007a13ec0e380750b26216a027c1c700ea01940f281b302ee013c1708355039d013e7b48111010e05dc03281b3038e05ac33c8d99062a08740278b2682d704440bb80650366079403a816b08a207a4215843e82d70624088c6110221021e04386110222021e0e382d51b4a05ac0bb808700ca06cc0e38d9905c20d544628f6902c222fa0bbc1c702ee15fc6a1417783c605dc0328611002201d483f813b036607940f7823f0bca0dd46c98d650562186430b833b0ca607f472d8d9b1bfa01c20f7c1c7009e078c0bb80650c2200440d981ef07d207fa0f7c17700ca184400881b31ea6350c79b8dc70061078e0bb80650c2201d409d8189838e1b1c0f1853082ef04440b5c67900ca06cc0f28075087e10ac8b8411180ea272a043c06500ea3d440b581c71fae01940d9831300fe0054088808682d706240bb867900ca05ac03180490a7e071c7eb81b3010f20a401e4063838e021c03f85c100c505de10181ef0312071c3378d99043a013c0bb421d80ca06cc0f281c7043d05ae1018189038e3f5c03281b303ca087433785e50cd205ac10fc8bf11722f7210ec06500ea087410f85e71045087e0328382809f013c443421d8b3e0ce40f7420383de) (q (ReplayFast.packedGroup 6 0x1e5c33e8ed721de238a074c9c701cf001c05e40e38246000a05ec8ad0196013c49d85a9007a02f44d340cb915a013c065816501c616a449d890904aa269a065c06502ca032c68c81dd21760d748b8804f133629144d840cb927605f44e38633009d02f64f1836480932b4c0a58151172d005650c817a800f186407384ab02b2039c30c81b3017a032c00380fd05b2012400a8d99013a0422065c61101ce02f4065890101d205640d9812303422dc205ec0cb01ce24040748617134605640d980bd0c32199c1ba88a503da3d8424a8a1f16a634ec5bb40bd81f6032c28680e70c2e268c30880e7134e032c05e899300c6240468684d505ea269205ec61101ce269c06580bd0c0a25e471789a4817b032c07d80e70a2e02f207dc0e70c3212aa073c0e701f6032a073c0cb0c22039c8818191024613d41a14165824614c207dc0e301cf140401e40e386ee0812065c39501961864308898d0c2e262447e81911142262c066c5670b5244bc1b481ed0ea626f43c0852d0745032e30c80b8806f048c01b4045808a059400140c58c0a452489f9138812f162485d409389f62922048c67f010603ca00dcf791dee006a00ec6110109006e7bc804d022a12fc2438f79018a033424480bf0196012c08a86350c62184c10880930826038c00e801b20da07f4809843100ba2b1c3698b4d06f617b404884e713cd024e7bc80cb019a18c410886130c2218d430f8487018a122421882e5012e2b1c4b280930242039c818891081cf048405f80cb019a3d940628431014e039c266813c81cf2b1c02e843115aa2aa45c08ceb19e6329c01189b7012227d451980e7077208540a386cf0ae5024e06580cd01262aa44b7409380da04f468684cb077a167404984e70121024e05f80cb019a46340c381311636024c0e888f2812f033430880c5086202fc07d85f320da114c58d8ac7012e273c273851081f7133439a40f381f628c450a8a2681db03b407989a700c6269430291390c32092a079c0ed134e018c48089a50c0a186c8a4913f134503b60798cef129a149c6de8cea8003000407640a9800202a20dbc00115cd06a60008470834b00046ff41a3800207aa0c8c00103f506260008dbe82fb00041dd4177800213ba0bac0010ee905ce00088b282d700044b041698002234a0b2c001068d058e0008bd0827b000426e413b8002283209ac00122dd04ce00088cc824f00046f54123800219ea08fc0010ce1047600089b2822300041ac410d8002242a083c001115d03260008a02818f000449e40bd8002285a05dc001130102e6000898e816300044e440ad800227e204cc0011381025e00089d4812300044f9408b8002171a044c00106ad021e2038136810b000433b407582b20c12038c00109e501be0008abc80c700044d4404f80022712022c00106b500fe0828782806300044ce401f9ea235c200cc0010219005e0008931068a263a009c00104c1003630a800d0026444c048803c8027185400983831e9d004e0368cfd1475004600086770179003630a820712c500060278001069e003474e8333027a199c725400d802200340278001069e05cc1c18001009e0d3c0088173001a01d439a8001009e0d3c03a8011038e05cc841832f001a185421a8f310266165c71d811b023a28b2008c04f000201d41a78331226e003433c82450c2a081c71d400d809e00040e3834f002e004c6c9861905aa00342cd8e530c22004400c806f08ea007c2438030803f071c03a83ad01610066000800d00ea091471d400d838e0004027834f1b260b5400b86190a72004c198920d06ee0064033800d073a413c32881db14c50036000804f069e01d419883772106005c00981c7001a34842438611002204cc4eb8a9a8033000403a83771c75005e02785d30001004e027801f0003004c30c8017000206cc022818d0026006403181f3007e2492031c04f002e19e4243800c808b004c0008f77038e1ccc02280630c2a074a031c6190025011600c80011eee071c39981b300ea0114037912910a90116009861903e5005e30a80138026184400b4013808a018c33c8001036601b403a80fb002613dc0d24063808a00040d9806d1eee071c399807500e23be407d806300b901c602280750cfd011600081b300da00647bb81c70e663bec027806f00e2026c2f38d97200e48842d0816501be0112038c679038e01d40384019a30e000200bc0010366006403640098872147a000c1c700ea002409d8001002e06dc03781d9001201d40008017027628d40db866f042d005e00b80010c2a006200bc075001204d409d4001802e19e4027800d090e000402780170cf2003432b80750012071c6878925153611d410c85e700e306ec27c8342803301d46064017800201d4004813b038e004403780170caa00641678a9a8033121c00bc0010012013c00686530cca0862000c075001204ec0e3820d000201bc00c801705aa2dbc2f280710eca035c04c878a80e300243288218802f01d4004813b038e00040378011041a005c531848700623cdc23a40179e6e005a031c1c700ea0adc27b8b74802f01d4004813b000200441068017010e071c03784750ef61e2c2438764802f000430c8075001204ec0e38001002211642f280170b7d006603a80090276071c000806f0022013c0068d1b08ea085a00bc3790a85) (ReplayFast.packedGroup 6 0xcc485e811b0d7606c484391e504ce022c1b9813105b6033c01a8070811700f4864815c80870d34021811b217a421c8f2880280870d3400981dd04720cc485e800f0362013c1b9803d0be63c7402180d902b9013e003835d0706013c098917102c61d644ca80e9023901fe0918041066901ee156812280cf0c0433f4045801e3a1c1be40258026011401e8029004a3ad4759847e804b0c540d180251e360df2012c5c508e60fbc1b98d49069a42f47818447004a06c4094807a808b01fc0ac815d02f6005422580c300ce0a9c75a847f051a382402280df0271022605980b71531021e5a7852916fd01fe317812280a701940d9805280f3035c3a04075810a000a029c17501120194029803d1ed2035c043407387ca030c045847e80a702244e68065007a05d47b48160805300f4029807500f201cc16a8085035201749078029004e0b0442b807f09fe218a03fc61b0c2a21ac066816480530b54014805c80e700f41b9805300e501e603a803d00f20dcc063407980a6004203ac053063e01ce042801880a7184400381230031014624a8ef08083010447b80510a0218641834051a2e2019445f850711ed010603288be804f009c00388b11e76228c27c88a4804f001c009835d004e041c0958142804f001c45840219aa2105403840138026008427d89a4802700f401380130042269427b897c804f00842608fbd138500864cc8e0900a200f40138099004201044df86050c8e1e1c23d8999120e1f944204021804217ec04c4021813216bc01089ae808318440298041138614644c54053807a014602889990082262c0988cfd2206270c28a897c80a301044c58051007a14044d2405180a20104036805312720264273890701b6270a029c04100da004c0f84051940e0262020c9990c3201042c38615137d010618f8840804f02642738ebc8043008403a8d091abe08941cf85bd0806010402880730c3e034406a81e700a600e408a8027220209bc03f807902d201940558b8b176a11bc5d9407f80ca3d42013c04100e60354068802100ea009c100807989061062013c04100e603546848d5f044a079c0298e13084a014401c80dd022a03fc0af81d501a200847b483ef073e01e43ad80650156009a03cc447089640cc17f402782d20224124870917622e2c5958ba9004e0f2c01582571ca22e8a039c0411abe342411280510b06177c1f7802103821d6c0b48617107e0002028c04100420e7c6af8d090b7a01441f285790aee2a3c88080791a8609bc20d827304be0cdc0b4800100ca19ac6c88072808301d470480f2806f34240eb8d5f044a037c0708041029d008645e839f0b7a00dc2cf85a1004203946ca4021806e008445e8d0900fe0bc40498d0905e2075c45e839f1abe16f40008617050a473c1f28e43006900de68481d7006e037c02040379a1216f42d182f11abe155445e807901d6008445e807f1abe155403a80791e02121c04980010bca3d840da80368127357c3158002804334240eb88bd00ea357c1cf80930aea035478080a301be008409282f1066e04b4417897c8127357c049855901be16f4684839f1abe075c0498041024a15542d140939a12075c6af8225073e160c1f283db013901d66848d5f044a0e7c2de8075012622f40eb861b0c2a01e42c1911507ca027606f8125051e0bc414e8061066d024e30a8d091abe08940498f690c36442c2c140939a12357c30d878880eb01d4704861900ca024a03ac615117a3424178861900fe0002039c075007901ae1f28a9a80d306fc71140239cfa45ec03981ad02023c7419d80730046030414f8fa3013a0884034806b034a3d5416a408b884603ba011cf1d067601cc8bd8101090e1c24011808b00de2e5459d81a51de60e0424b80a98c32005a045cf1d1e9a01c419b848b0b3603bc1d2407382020cec78e806701ae38ec09b84c900e60c6450991d3091608fc7ea838f0846008419886bb055202a40078c2703ae022a039c10122f63c740a28073090e2a6c03380d7026e001c042407380ce035c09b833b038e019c06b833b00e604da0a2c06701ae04dc0a28007070505168bd8f1d0d760cec03380d7026e003c0808487032205ac0428a9a820345ec19d8f1d103a17cc401806701ae008409b81010d76003c0a68145152205aa0a6d17b06763c7440e806701ae04e46fe84ca804745ec19d8e7d1e3a247c03380d7026e008c534815114ea121c5398529101e05b453886bb00e7003c0b540239e3a39f448f806701ae04e409b833b029a054c5a5848709922d240118d2f166e3824245800704a201cc5a38a110a4e21d472281cd8d76003a039c067026e0c6450991d30896425c2348e71184d008e0a68e7d1e3a247c0a98b4b090e2d2403380d70272008c09b82d7039e030c18c8a1323a6122c097823f21be10ec4408b451d162d0c21183c512ca468431c80730e1e073434241cf923e05340a98b4b090e2d2403380d702722d1c2938e09091628444b441cd9e3a247c19d81cd1a9e0534536821314dd073603381370d76071e84b905a838b14a467841bb99ee37346e38a9a81270fec51b8093109d068687d814b896e006a084c12300b903f6111832281f7139c1a280da81d31814270913881cf07144f240cba41e017205ec349126d013e0b280cb007a22b405e890906d6039c02780e91ade))) (q (q (ReplayFast.packedGroup 6 0x6c0068005003e00dc008802b00f201b409882a113e205cc076402b805600de002801f00360234059806d1fde02aa008c00d0036063c008803b08ea2a4401b403b801a006c0c78193000a068c8928679129a01e400782d501950046006801b031e064c002801f0676019401d81a3224a19e44a682f100f2269c0368d09001e04c430d89ab13a600449078173083d00ee006801b031e00ac01bc73700d900ae00280238246253200fc0050115006e0068005007a006c00f880301ae39f433c80070e82045a00fc03d001a007473e815d01ce035c8bb401d800a048a00dc00d007a001478e801b0246478c8e8815c8037003478e803d000a006c0018093003e003c84c8e7d0106417485683f30f8e01340258d9502a216141f5401b801a001433c8007106500360208005001a048c04f400d800a00340918049000500360328005001a0d34091807909b203044a6400d82b200a486540058c2a184401d80650056008c03682ed000a021400d81150c76184c00e804321ca011409e8037001901166778527230e33aa021c03b00ca008c308808505da006c309863b1ec201b4780811500461844042803b00ca0bb431d804502b200ac30f80430c22021401584630a4e33bc266813a803b00ec03280230c22001404282ed0036184c31d81151ec201b4015861f003a3c04022804f008e19fa027c159008733745be8bc519ce034c021404789d6124427f8460808b3bb4057401d807601940118611000a0214176801b0c26045431d82f1005633f40388d09001b3b540dc40059ec200ec308802b003a0114002800d00323c6c1be819a800b0114002802300760194036801d0c2602ac17682f1083a108c776854b1fb6121c31d4045800a00ec00e802b00e233f4243847502310016308802300760564032801d1ec200ac04f800500520d340cc809f00da3ffc75f8d1101222532002c1971ffe00146888172807700ac020403188a60272015c0230056001c042832b0076011427384db016200c401e818902650116011802b000e021430a80448077008c0158007010a185419d803b008b01b40d9807e8077001c01d91ad016213fc05c4031826200c201dc00702421e443568155034e01a401e402b8056008c69f861f00a60b941788111049200ec308808504ea22440a4863b199e326c61c8613021644c40168c55037a072a01dc6110046044411a8d3f00a600ac17880850c2a18ec309803b008a04540c380f9016a354c807404582220214036894d00a60bc402281af0231011611a80530232415424591a91cae2c2201dc1b3008900ae0118d3f096e3d4c089848705ca0bc4023803b0046122448e84b700361eec30f804f170230a46538cd9008a00ac318828700da33cc0d582908077011c0118f5305e2121c25b8113091234fc195862d0c6200ec66c8c3f19e6152429d8902808f008c25d84b70036044c3dd804f008e028c01e404780da011c0988172808f3d4c178848709121eec090833b0222015402380611b0201f46868ea3223e307a02ac4e709ca05dc49680550159011e4f78cbf1ee610c2013c4eb08e9008e0138047000e021403a86151ec20034011806f00d9008e011803c80df001c034c1311819011e023861100e9011e023862f0c22009c09a806f0089011e308807500d204d4023806f8c2a01b427f801680d3011c03281590c2202140a490af05e63b64034802d0052185468c820680d3184403a804700ca04341a588570c2a346447e890d0a1623fa023c611010a052403a80270c3e00f40228047169e2fe4034806f1c460be4605838305520572037c03d0a0e2432034c16b036e092485d91c305ca0e0c480828317f22d3c08180691c46017415492111169011e01e8127034e05440b581b7135624040ee81711c91011601e8de306fe456411d40278c22009c0648115037202fc77d8f77008e06cc0ac89cd1aa602140a4806f0052011404b809506f901be01682af0512223a013c0c9022a06e405f8efb1eee011c0d981591aa603f4308827700ea0214014806f05120abc01340c99df604547bb8047036605646a980c901fa09dc014861100ea01bc19890af0385032630889cd010a052c31d855b05e5008e011815c818f15f45f081c4818302347f740b78026017462588f3089a125c0ad40b38f7619e203cc9250c3228d4255804100f228d40d98a350082186416c812302b902ae12c8a9a81473934073409d928e032448a80fb140902661628866812720cc401408fa31a051c583408b8246200a041c833001e40d2028c05116ee125c66f407f807a010472680e70c2a0b62027c0830109010e0828d05078a126425840419cfa00f40d98041024605ea020c041036618441bf81c8808300f40d98007010a05ea01ac08516362dd402e400f801e019401a800f062a010401e804f0366010a027c239001e010418a8035009e00f44e8807f02f205b45c480f50322047c5fc407f801e00d403f404f807a013c045808f219a2c42047c18102da2be2045d1e70671013e078818102fe2b7a021c16702da17c201ac00f062a01047b48043007a013c8bd80350889013e021803d001e3da418a80410366430a021c00f00c900d61958f1d0399003e091800f012e1ebc1a6808f001f0d34009803503ba08e419890bd009e0dcc0078f1d011500d6021834d0472) (ReplayFast.packedGroup 5 0x1e487d805f02223ddc0068065000a002c0c3818305ca056433c84cb022a122c6a980391cae33e405b401ba38a3b3a00ac005001643ec03c8015000a01e4006800b030a061c0c1806505ca19e47d6805f02b244a405b8893051200b42174015801a002c0c2800521c63d9c2cf85df002a0ec430e401580163bac0068187030601941728159000a19e4040819500be00cc05b400d8366002e002800d001e001c33c80150016010400d832b02d6000a00dc00b007a001400680070cf239f4073400b800a00544d3800d000e002c26a806d0c36240403189ab018a268a00ac015000a0034003803d0a0e45c200ac00d00ca002c0028007001e05640148f3b00e200443b582dd0bce1ae2008c0070cf2003c1a184f9035100360028123000a01e4055800d00820564002807900a6002c01081a5080610742118425047a0bc406082ed13fa0dbc48d80f71bee042c0a0805b18262f541e5820f0022005476d80c31832125420b8fdd0876022423e8ee500b900560ac8f65160a256c0ce868900521a54124910c80230a0c0088f65160a256c37c40119db60a5c60c805d005e02246eb8fca801b001403c800b003a003401e81a70a02085c00f801102ba039c509812f00e6009470c898c8023001400e800d001601e410b801119ee06ec7058dd908460292008c03d063200548f182d90c320e12006c01d000a01e400881930036007c54d81e1001a224200dc011003a002c77c809b090e028400e800500f22a6c76d84a700cd00460ac801d000a01e4029800b0022132400f8a9b20aa122c015819f003600a46128de11cae000c01180c704d6178469b80270abe116a015c00b000a01e400e8011003e2a6c8648f6103c2186401384a50dea224200dc00b000a01e400e8011003e2a6c245905509920564029819f0052395c00d8ef90045006e005800500f22a6c245805302b2067c0148e57010e0dbc013837d050608d478d8d1d1b8e0f5c15c847f00ba1e7467c855f018e05bc58240118016121c00e802b0506002c002807900e2006c201815900a62a6c06f9055084604fc896895b06de015c2f080110032092403b86910d2e01640638b048057002c0028079003a01c400d80530032395c00f8023804622441be81e08047185c063857d17c230aa00fc4870015006e242841d1535004614285bd0a9615143c4806a801b0c640d187188017006c002800b001a01e40368a35001e02340b58000801b00140118011003e0032011c07b0cf1007e26c90ad1a62035c007907921b9002e00280230022006c032800d000a01e44d3806d146a003c098861b0cf240d4070804b239e0c6c0b9800a8023)) (q (ReplayFast.packedGroup 4 0x1e42738345017900060009187001500060058fad00163bec004800f000a19e400c800d00ca00441be8235002a3bf4774808d000209dc685808f0c36464200ac00d001600440c68009001e0df40028679003208d400b818b1df601e400a9170802f0014004800d0cf2002c80384531afa438c2f3879d1126043c0389030802b252427f85030ee60272008c0050012003c03c800d0022224489481570a0645c2008c00b0012003c002867900f223cc4ac80330c363bf2007c00d02b2001433c800b001e1ddc0148eeb1e9e27b402e4009801a001400581850012003c0088efd1e960c2424f808d215e00d2008c00b000a002400790370cf200340c28f65030e060c03282e502b200444d387c500da123c30d803321f63ddc4fb87331d1e017405b8c4b0132113401f8ca0802300340048131000a003c0058185030e060c03282e502b219e487d8f7700be1ccc05b8033002217846b240098016005477d8008802b00340058185030e060c0328159000a19e477e81a11e96023400c8f771dd237c444481b1014e22440fc8b188013001403c800d001606140c186790012005458d84a700a200c2004c00500f200340058185030e060c03281590cf2000487d813509fe005c17981150c3603e46938d53001100560058015000a19e400d8ecf07fa) (ReplayFast.packedGroup 2 0x4c002800b0002001c03c80030f76001c02981b302463bec7bb811103463be430b918f1dd6160c084887712ae2dea001c001000e0014004812302fa000a004c00501c60004005800d000a00040038079001202ec27e8001000e02a2004c001000e0d1449780010c2e0022006c1a3036500260028001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25772 : (runProg 6 (evenMask 217) (s25772,get4 s25772 0) p25772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h91 h96 h106 h111 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s25772 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4966 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),Z5722,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1919,Z7451,Z1919,Z1919⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z5171,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1128,Z6773,Z1128,Z1128⟩,⟨(R u57 Z2095 57),(R Z7672 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3339⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1364 u59 59),Z6942,(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R u47 Z2408 47),Z3620⟩,⟨⟨(R u47 Z725 47),(R (R Z5606 u32 32) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R Z1603 u96 96),(R Z7289 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R Z2715 u120 120),Z3862⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4996,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u68 Z1008 68),(R Z5792 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,(R Z7478 u64 64),Z1963,Z1963⟩,Z3068⟩,⟨⟨Z330,(R (R Z5238 u32 32) u96 96),Z330,Z330⟩,⟨Z1164,Z6814,Z1164,Z1164⟩,⟨Z2224,(R Z7722 u64 64),Z2224,Z2224⟩,Z3422⟩,⟨⟨Z599,(R Z5486 u91 91),Z599,Z599⟩,⟨Z1469,(R Z7036 u64 64),Z1469,Z1469⟩,(R u47 Z2455 47),Z3691⟩,⟨⟨(R Z757 u111 111),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1761 u66 66),Z7332,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2751 117),(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5038 u112 112) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R Z5841 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1986 47),(R Z7566 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z366 68),(R Z5285 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1186,(R Z6847 u64 64),Z1186,Z1186⟩,⟨Z2295,(R Z7765 u64 64),Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u14 Z654 14),Z5521,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u14 Z1508 14),Z7193,(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2585,Z3757⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),Z7379,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2787 117),(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5116 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1110,Z6719,Z1110,Z1110⟩,⟨Z2033,(R Z7629 u64 64),Z2033,Z2033⟩,Z3211⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u57 Z1242 57),Z6907,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u14 Z2358 14),(R Z7829 u64 64),(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3572⟩,⟨⟨(R u47 Z709 47),(R Z5583 u120 120),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1565,Z7246,Z1565,Z1565⟩,Z2666,Z3823⟩,⟨⟨(R Z913 u66 66),(R Z5683 u120 120),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1860 68),Z7425,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2845 117),(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4980 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z5728 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,Z7459,Z1939,Z1939⟩,(R u57 Z2950 57)⟩,⟨⟨Z281,Z5196,Z281,Z281⟩,⟨Z1137,(R Z6778 u64 64),Z1137,Z1137⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z7677 u64 64),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,Z3353⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1404,(R Z6970 u64 64),Z1404,Z1404⟩,(R u47 Z2412 47),Z3637⟩,⟨⟨Z736,(R (R Z5620 u32 32) u96 96),Z736,Z736⟩,⟨(R u1 Z1663 1),Z7296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2725 53),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5011,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5800 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,(R Z7485 u64 64),Z1968,Z1968⟩,(R (R Z3075 u59 59) u64 64)⟩,⟨⟨(R u4 Z335 4),(R (R Z5242 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1172,Z6819,Z1172,Z1172⟩,⟨Z2242,(R Z7732 u64 64),Z2242,Z2242⟩,Z3428⟩,⟨⟨Z637,(R (R Z5493 u91 91) u112 112),Z637,Z637⟩,⟨Z1473,Z7177,Z1473,Z1473⟩,(R u47 Z2461 47),Z3727⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1788,Z7343,Z1788,Z1788⟩,(R u53 Z2755 53),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5045,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,(R (R Z5849 u112 112) u120 120),Z1076,Z1076⟩,⟨Z2010,(R Z7577 u64 64),Z2010,Z2010⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z5296 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),Z6865,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2330,Z7785,Z2330,Z2330⟩,Z3531⟩,⟨⟨(R u14 Z661 14),Z5534,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u14 Z1519 14),Z7197,(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R (R Z2610 u113 113) u122 122),Z3778⟩,⟨⟨Z882,(R (R Z5652 u32 32) u96 96),Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z7391 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2806,(R (R (R Z4453 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5121 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1116,Z6749,Z1116,Z1116⟩,⟨Z2052,Z7641,Z2052,Z2052⟩,Z3246⟩,⟨⟨Z512,Z5352,Z512,Z512⟩,⟨(R Z1311 u10 10),Z6917,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u14 Z2368 14),Z7838,(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3582⟩,⟨⟨Z713,(R (R (R Z5591 u32 32) u96 96) u112 112),Z713,Z713⟩,⟨Z1569,Z7253,Z1569,Z1569⟩,Z2673,Z3829⟩,⟨⟨Z917,(R Z5691 u112 112),Z917,Z917⟩,⟨Z1871,Z7432,Z1871,Z1871⟩,(R Z2857 u120 120),(R (R Z4924 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4985 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z5732 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,Z7464,Z1949,Z1949⟩,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z310,(R Z5214 u91 91),Z310,Z310⟩,⟨Z1153,Z6787,Z1153,Z1153⟩,⟨(R u47 Z2190 47),(R Z7687 u64 64),(R u47 Z2190 47),(R u47 Z2190 47)⟩,Z3372⟩,⟨⟨(R u68 Z580 68),(R (R Z5450 u91 91) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),Z6983,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u47 Z2416 47),Z3644⟩,⟨⟨Z743,(R (R Z5624 u32 32) u96 96),Z743,Z743⟩,⟨Z1712,Z7302,Z1712,Z1712⟩,(R u53 Z2732 53),Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5026,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5819 u112 112) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,(R Z7511 u64 64),Z1972,Z1972⟩,(R u123 Z3086 123)⟩,⟨⟨(R u4 Z345 4),(R (R Z5246 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,Z6829,Z1177,Z1177⟩,⟨(R Z2266 u42 42),(R Z7747 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3471⟩,⟨⟨Z641,(R (R Z5512 u32 32) u96 96),Z641,Z641⟩,⟨(R (R Z1495 u89 89) u125 125),Z7184,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2469,Z3733⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5640 u32 32) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1802,Z7354,Z1802,Z1802⟩,(R u53 Z2759 53),(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5055,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1093,Z5866,Z1093,Z1093⟩,⟨(R Z2024 u111 111),Z7600,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3198⟩,⟨⟨Z387,(R Z5333 u112 112),Z387,Z387⟩,⟨Z1211,(R Z6877 u64 64),Z1211,Z1211⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7793 u64 64),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3546⟩,⟨⟨(R u14 Z668 14),(R Z5559 u112 112),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1535,Z7223,Z1535,Z1535⟩,(R Z2634 u59 59),Z3787⟩,⟨⟨Z890,Z5657,Z890,Z890⟩,⟨(R u4 Z1837 4),Z7403,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2810 53),(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R (R Z5125 u32 32) u96 96),Z225,Z225⟩,⟨Z1120,Z6755,Z1120,Z1120⟩,⟨Z2057,Z7655,Z2057,Z2057⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z518,(R Z5402 u112 112),Z518,Z518⟩,⟨(R u74 Z1331 74),Z6928,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u106 Z2391 106),(R Z7848 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3589⟩,⟨⟨Z717,(R (R Z5596 u32 32) u96 96),Z717,Z717⟩,⟨(R Z1578 u32 32),(R Z7264 u64 64),(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2678,Z3837⟩,⟨⟨Z940,Z5699,Z940,Z940⟩,⟨(R u117 Z1903 117),Z7438,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2881 u64 64),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4989 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z5737 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,(R Z7473 u64 64),Z1957,Z1957⟩,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z323,(R (R Z5222 u32 32) u96 96),Z323,Z323⟩,⟨Z1160,(R Z6792 u64 64),Z1160,Z1160⟩,⟨Z2198,Z7701,Z2198,Z2198⟩,Z3385⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z5457 u91 91) u112 112),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R Z1444 u91 91),(R Z7008 u64 64),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u47 Z2420 47),Z3672⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5628 u32 32) u96 96) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u106 Z1743 106),Z7316,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u117 Z2740 117),Z3883⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5032 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),Z5835,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,(R Z7538 u64 64),Z1976,Z1976⟩,Z3098⟩,⟨⟨(R u4 Z352 4),(R Z5261 u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,Z6842,Z1181,Z1181⟩,⟨(R u106 Z2272 106),Z7755,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3491⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5517 u32 32) u96 96) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7189,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2560,Z3741⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5644 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1814,Z7360,Z1814,Z1814⟩,(R u53 Z2763 53),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5102 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1104,Z6513,Z1104,Z1104⟩,⟨(R Z2028 u111 111),(R Z7617 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R Z5343 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6901,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2351,(R Z7814 u64 64),Z2351,Z2351⟩,Z3563⟩,⟨⟨Z705,(R (R Z5568 u112 112) u120 120),Z705,Z705⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7237 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u123 Z2647 123),Z3801⟩,⟨⟨Z901,(R Z5673 u112 112),Z901,Z901⟩,⟨(R u68 Z1853 68),Z7419,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2820 53),(R Z4540 u120 120)⟩⟩,⟨⟨⟨Z258,(R Z5141 u112 112),Z258,Z258⟩,⟨Z1124,Z6764,Z1124,Z1124⟩,⟨(R Z2079 u120 120),Z7661,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5431 u32 32) u91 91) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1347,Z6935,Z1347,Z1347⟩,(R u47 Z2404 47),Z3595⟩,⟨⟨(R u47 Z721 47),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1599,Z7279,Z1599,Z1599⟩,Z2706,Z3858⟩,⟨⟨(R Z964 u91 91),Z5707,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1911 117),(R Z7443 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2917 57),Z4951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4972 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,Z5723,Z970,Z970⟩,⟨Z1924,(R Z7452 u64 64),Z1924,Z1924⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z277 u66 66),(R Z5176 u112 112),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1129,Z6774,Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z7673,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3341⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1367 u59 59),Z6944,(R Z1367 u59 59),(R Z1367 u59 59)⟩,(R u47 Z2409 47),Z3632⟩,⟨⟨Z732,(R (R Z5607 u32 32) u96 96),Z732,Z732⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7292 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R Z2717 u120 120),Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5004,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z5795,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1964,Z7479,Z1964,Z1964⟩,Z3072⟩,⟨⟨Z332,(R (R Z5239 u32 32) u96 96),Z332,Z332⟩,⟨Z1165,Z6816,Z1165,Z1165⟩,⟨(R u123 Z2225 123),(R Z7726 u64 64),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3424⟩,⟨⟨(R u14 Z602 14),(R (R Z5489 u91 91) u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1470,Z7173,Z1470,Z1470⟩,(R u47 Z2456 47),Z3692⟩,⟨⟨Z758,(R (R (R Z5633 u32 32) u96 96) u112 112),Z758,Z758⟩,⟨Z1765,Z7333,Z1765,Z1765⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4080⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5041 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z5843 u112 112) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1995 47),Z7568,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z367 68),Z5289,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1192,Z6852,Z1192,Z1192⟩,⟨(R u47 Z2299 47),(R Z7768 u64 64),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3503⟩,⟨⟨(R u14 Z655 14),(R Z5525 u112 112),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1509,Z7194,Z1509,Z1509⟩,Z2602,Z3763⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z7384,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2788 117),(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5118 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1113,Z6725,Z1113,Z1113⟩,⟨Z2038,(R Z7632 u64 64),Z2038,Z2038⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R Z5349 u32 32) u96 96),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u57 Z1248 57),Z6908,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2362,(R Z7832 u64 64),Z2362,Z2362⟩,Z3575⟩,⟨⟨Z710,(R (R Z5587 u32 32) u96 96),Z710,Z710⟩,⟨Z1566,(R Z7247 u64 64),Z1566,Z1566⟩,Z2667,Z3826⟩,⟨⟨(R Z914 u66 66),Z5684,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u68 Z1862 68),Z7428,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2846 117),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4982 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z5729,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,(R Z7460 u64 64),Z1942,Z1942⟩,(R u57 Z2951 57)⟩,⟨⟨Z302,Z5200,Z302,Z302⟩,⟨Z1138,Z6781,Z1138,Z1138⟩,⟨(R u106 (R u74 Z2180 74) 106),Z7678,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,Z3355⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1415 u32 32),Z6978,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u47 Z2413 47),Z3639⟩,⟨⟨Z737,(R (R (R Z5621 u32 32) u96 96) u120 120),Z737,Z737⟩,⟨(R u65 Z1689 65),Z7297,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2726 53),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5021,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5801 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,(R Z7488 u64 64),Z1969,Z1969⟩,(R u123 Z3083 123)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1174,Z6823,Z1174,Z1174⟩,⟨Z2248,Z7737,Z2248,Z2248⟩,Z3430⟩,⟨⟨Z638,(R (R Z5505 u91 91) u120 120),Z638,Z638⟩,⟨Z1476,Z7178,Z1476,Z1476⟩,(R u47 Z2463 47),Z3729⟩,⟨⟨(R u14 Z773 14),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1790,Z7348,Z1790,Z1790⟩,(R u53 Z2756 53),Z4112⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5048,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1077,(R Z5852 u112 112),Z1077,Z1077⟩,⟨Z2013,Z7584,Z2013,Z2013⟩,(R Z3181 u64 64)⟩,⟨⟨(R u68 Z377 68),(R Z5297 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),Z6870,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R Z7786 u64 64),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3538⟩,⟨⟨(R u14 Z662 14),(R Z5535 u112 112),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u14 Z1520 14),Z7198,(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R (R Z2611 u113 113) u122 122),Z3780⟩,⟨⟨Z885,Z5654,Z885,Z885⟩,⟨(R u4 Z1833 4),Z7393,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2807 53),(R (R (R Z4455 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5122 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1117,Z6751,Z1117,Z1117⟩,⟨Z2053,(R Z7642 u64 64),Z2053,Z2053⟩,(R u123 Z3255 123)⟩,⟨⟨Z514,Z5382,Z514,Z514⟩,⟨Z1325,Z6920,Z1325,Z1325⟩,⟨(R u106 Z2379 106),(R Z7839 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3583⟩,⟨⟨(R u47 Z714 47),(R (R Z5592 u32 32) u96 96),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1570,(R Z7256 u64 64),Z1570,Z1570⟩,Z2674,Z3830⟩,⟨⟨Z924,(R Z5692 u112 112),Z924,Z924⟩,⟨(R u53 Z1874 53),(R Z7433 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2869,(R Z4930 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4986 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z5733 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1950,(R Z7467 u64 64),Z1950,Z1950⟩,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z315,(R (R Z5215 u91 91) u112 112),Z315,Z315⟩,⟨Z1155,Z6788,Z1155,Z1155⟩,⟨Z2191,Z7692,Z2191,Z2191⟩,Z3373⟩,⟨⟨(R u68 Z581 68),(R Z5452 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6991 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u47 Z2417 47),Z3645⟩,⟨⟨Z745,(R (R (R Z5625 u32 32) u96 96) u112 112),Z745,Z745⟩,⟨Z1724,Z7303,Z1724,Z1724⟩,(R u53 Z2735 53),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5028,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5821 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1973,Z7518,Z1973,Z1973⟩,(R u123 Z3087 123)⟩,⟨⟨(R u4 Z346 4),Z5247,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,Z6834,Z1178,Z1178⟩,⟨(R Z2268 u42 42),Z7749,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3472⟩,⟨⟨Z644,(R (R Z5513 u32 32) u96 96),Z644,Z644⟩,⟨(R (R Z1496 u89 89) u125 125),Z7186,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2472,Z3737⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5641 u32 32) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1803,Z7356,Z1803,Z1803⟩,(R u53 Z2760 53),(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5060 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1100,Z5985,Z1100,Z1100⟩,⟨(R Z2025 u111 111),Z7601,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3199⟩,⟨⟨(R u1 Z398 1),(R Z5336 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),Z6879,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R Z7796 u64 64),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3547⟩,⟨⟨(R u14 Z672 14),(R Z5562 u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1544,(R Z7226 u64 64),Z1544,Z1544⟩,(R Z2635 u59 59),Z3789⟩,⟨⟨Z895,Z5660,Z895,Z895⟩,⟨(R u4 Z1838 4),Z7407,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2817 53),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u14 Z243 14),(R (R Z5126 u32 32) u96 96),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1121,Z6759,Z1121,Z1121⟩,⟨Z2060,Z7656,Z2060,Z2060⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z526,(R Z5413 u120 120),Z526,Z526⟩,⟨(R (R Z1336 u89 89) u122 122),Z6930,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z7851 u64 64),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3591⟩,⟨⟨(R u47 Z718 47),(R (R Z5597 u32 32) u96 96),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1593,Z7268,Z1593,Z1593⟩,Z2692,Z3839⟩,⟨⟨Z941,(R Z5703 u120 120),Z941,Z941⟩,⟨(R u117 Z1905 117),Z7439,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z2884 u64 64),(R (R Z4939 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4990 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z5739 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,Z7474,Z1959,Z1959⟩,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z327,(R Z5228 u112 112),Z327,Z327⟩,⟨Z1161,Z6798,Z1161,Z1161⟩,⟨(R u47 Z2202 47),(R Z7704 u64 64),(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3386⟩,⟨⟨(R u68 Z589 68),(R (R Z5474 u91 91) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7021 u64 64),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u47 Z2421 47),Z3675⟩,⟨⟨(R Z754 u111 111),(R (R Z5629 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u106 Z1746 106),(R Z7319 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2741 117),Z3884⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5035,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z5837,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,Z7542,Z1977,Z1977⟩,(R Z3104 u122 122)⟩,⟨⟨(R u4 Z353 4),Z5265,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,Z6843,Z1182,Z1182⟩,⟨(R u106 Z2282 106),(R Z7758 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3493⟩,⟨⟨(R Z648 u78 78),(R (R Z5518 u32 32) u96 96),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1500,Z7190,Z1500,Z1500⟩,Z2576,Z3753⟩,⟨⟨Z811,(R (R Z5645 u32 32) u96 96),Z811,Z811⟩,⟨Z1815,(R Z7361 u64 64),Z1815,Z1815⟩,(R u117 Z2784 117),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5107,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,Z6515,Z1105,Z1105⟩,⟨(R Z2029 u111 111),Z7619,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u74 Z469 74),(R (R Z5344 u32 32) u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6902,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u14 Z2352 14),(R Z7817 u64 64),(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3564⟩,⟨⟨Z706,(R Z5570 u112 112),Z706,Z706⟩,⟨(R (R Z1552 u78 78) u96 96),Z7239,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u123 Z2648 123),Z3803⟩,⟨⟨Z903,(R Z5676 u120 120),Z903,Z903⟩,⟨(R u68 Z1854 68),(R Z7422 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2821 53),Z4548⟩⟩,⟨⟨⟨Z264,Z5157,Z264,Z264⟩,⟨Z1125,Z6767,Z1125,Z1125⟩,⟨(R (R Z2080 u112 112) u120 120),Z7662,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1349,Z6936,Z1349,Z1349⟩,(R u47 Z2405 47),Z3596⟩,⟨⟨Z722,(R (R Z5603 u32 32) u96 96),Z722,Z722⟩,⟨(R (R Z1600 u91 91) u96 96),Z7281,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2707,Z3859⟩,⟨⟨Z966,Z5717,Z966,Z966⟩,⟨(R u117 Z1913 117),Z7447,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2918 57),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4975 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),Z5724,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,Z7456,Z1935,Z1935⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R Z5177 u112 112),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1134,Z6775,Z1134,Z1134⟩,⟨(R u106 Z2173 106),Z7674,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3351⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,(R Z6945 u64 64),Z1394,Z1394⟩,(R u47 Z2410 47),Z3633⟩,⟨⟨Z733,(R (R Z5617 u32 32) u96 96),Z733,Z733⟩,⟨(R Z1605 u91 91),Z7293,(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R Z2718 u120 120),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5005 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5797 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,(R Z7482 u64 64),Z1965,Z1965⟩,(R (R Z3073 u59 59) u64 64)⟩,⟨⟨Z333,(R (R (R Z5240 u32 32) u96 96) u112 112),Z333,Z333⟩,⟨Z1167,(R Z6817 u64 64),Z1167,Z1167⟩,⟨(R u123 Z2235 123),Z7728,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3425⟩,⟨⟨(R u14 Z603 14),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1471,Z7175,Z1471,Z1471⟩,(R u47 Z2458 47),Z3696⟩,⟨⟨(R u14 Z759 14),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1782,Z7339,Z1782,Z1782⟩,Z2753,Z4088⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5042,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z5845 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2007,Z7574,Z2007,Z2007⟩,Z3158⟩,⟨⟨(R u68 Z371 68),(R Z5293 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1195,(R Z6855 u64 64),Z1195,Z1195⟩,⟨(R u47 Z2310 47),Z7778,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3505⟩,⟨⟨(R u14 Z656 14),(R Z5528 u120 120),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u14 Z1510 14),Z7195,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R (R Z2607 u113 113) u122 122),Z3775⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5650 u32 32) u96 96),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u4 Z1827 4),(R Z7387 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2789 117),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5119 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,(R Z6730 u64 64),Z1114,Z1114⟩,⟨Z2044,Z7633,Z2044,Z2044⟩,(R u123 Z3242 123)⟩,⟨⟨Z493,(R (R Z5350 u32 32) u96 96),Z493,Z493⟩,⟨Z1288,Z6913,Z1288,Z1288⟩,⟨(R u14 Z2363 14),Z7833,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3579⟩,⟨⟨Z711,(R (R Z5589 u32 32) u96 96),Z711,Z711⟩,⟨Z1567,Z7250,Z1567,Z1567⟩,Z2668,Z3827⟩,⟨⟨(R Z915 u66 66),Z5685,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u68 Z1863 68),Z7429,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2847 117),(R Z4672 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4983 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),Z5730,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,Z7461,Z1945,Z1945⟩,(R u57 Z2953 57)⟩,⟨⟨Z303,Z5202,Z303,Z303⟩,⟨Z1146,Z6782,Z1146,Z1146⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z7681 u64 64),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,Z3357⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1418,Z6980,Z1418,Z1418⟩,(R u47 Z2414 47),Z3641⟩,⟨⟨Z739,(R (R Z5622 u32 32) u96 96),Z739,Z739⟩,⟨(R u65 Z1692 65),Z7298,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2728 53),Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5022 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z5817 u112 112),Z1023,Z1023⟩,⟨Z1970,Z7497,Z1970,Z1970⟩,(R u123 Z3084 123)⟩,⟨⟨(R u4 Z340 4),(R (R Z5244 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1175,Z6825,Z1175,Z1175⟩,⟨Z2259,(R Z7740 u64 64),Z2259,Z2259⟩,Z3456⟩,⟨⟨Z639,(R (R Z5509 u32 32) u96 96),Z639,Z639⟩,⟨Z1481,Z7179,Z1481,Z1481⟩,Z2465,Z3730⟩,⟨⟨(R Z783 u32 32),(R (R Z5638 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1792,Z7349,Z1792,Z1792⟩,(R u53 Z2757 53),Z4116⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5052 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,Z5855,Z1088,Z1088⟩,⟨Z2016,(R Z7587 u64 64),Z2016,Z2016⟩,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z378 68),Z5305,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1208 u32 32),(R Z6873 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z7787,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3540⟩,⟨⟨(R u14 Z666 14),Z5551,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1531,Z7200,Z1531,Z1531⟩,Z2613,Z3784⟩,⟨⟨Z887,Z5655,Z887,Z887⟩,⟨(R u4 Z1834 4),(R Z7394 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2808 53),(R (R Z4457 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,Z6752,Z1118,Z1118⟩,⟨Z2055,Z7648,Z2055,Z2055⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z515,(R Z5390 u112 112),Z515,Z515⟩,⟨(R u74 Z1326 74),Z6922,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u106 Z2380 106),(R Z7842 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3585⟩,⟨⟨(R u47 Z715 47),(R (R Z5593 u32 32) u96 96),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1571,Z7261,Z1571,Z1571⟩,Z2675,Z3833⟩,⟨⟨Z935,Z5693,Z935,Z935⟩,⟨(R u53 Z1879 53),Z7434,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2878,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z5734 u112 112) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1952,Z7468,Z1952,Z1952⟩,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z316,(R (R Z5218 u91 91) u120 120),Z316,Z316⟩,⟨Z1157,Z6789,Z1157,Z1157⟩,⟨(R u47 Z2194 47),Z7693,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3375⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R Z5455 u91 91),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7000 u64 64),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u47 Z2418 47),Z3647⟩,⟨⟨Z748,(R (R Z5626 u32 32) u96 96),Z748,Z748⟩,⟨(R Z1734 u42 42),Z7305,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2736 53),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5029 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5822 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1974,(R Z7530 u64 64),Z1974,Z1974⟩,(R u123 Z3088 123)⟩,⟨⟨(R u4 Z347 4),(R Z5251 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,Z6835,Z1179,Z1179⟩,⟨(R u106 Z2270 106),(R Z7753 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3488⟩,⟨⟨Z645,(R (R (R Z5514 u32 32) u96 96) u112 112),Z645,Z645⟩,⟨(R Z1497 u125 125),(R Z7187 u64 64),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u57 (R u53 Z2512 53) 57),Z3738⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5642 u32 32) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1808,Z7357,Z1808,Z1808⟩,(R u53 Z2761 53),(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z5075 u32 32) u96 96),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1101,Z6357,Z1101,Z1101⟩,⟨Z2026,(R Z7604 u64 64),Z2026,Z2026⟩,Z3200⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5340 u32 32) u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6880 u64 64),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2348,(R Z7807 u64 64),Z2348,Z2348⟩,Z3548⟩,⟨⟨(R u14 (R Z675 u10 10) 14),Z5564,(R u14 (R Z675 u10 10) 14),(R u14 (R Z675 u10 10) 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7229,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u123 Z2644 123),Z3792⟩,⟨⟨Z897,Z5661,Z897,Z897⟩,⟨(R u68 Z1848 68),(R Z7410 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2818 53),Z4520⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z5131 u112 112),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1122,Z6760,Z1122,Z1122⟩,⟨(R (R Z2077 u112 112) u120 120),Z7658,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1343,(R Z6931 u64 64),Z1343,Z1343⟩,(R u47 Z2402 47),Z3593⟩,⟨⟨Z719,(R (R Z5599 u32 32) u96 96),Z719,Z719⟩,⟨Z1594,Z7272,Z1594,Z1594⟩,Z2694,Z3841⟩,⟨⟨Z944,(R Z5704 u120 120),Z944,Z944⟩,⟨(R u117 Z1907 117),Z7440,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2885 u64 64),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4991,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z5748 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,Z7475,Z1961,Z1961⟩,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z328,(R (R Z5235 u32 32) u96 96),Z328,Z328⟩,⟨Z1162,Z6802,Z1162,Z1162⟩,⟨(R u47 Z2207 47),(R Z7711 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3388⟩,⟨⟨(R u68 Z590 68),(R (R Z5481 u91 91) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1446 u96 96),(R Z7026 u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u47 Z2423 47),Z3689⟩,⟨⟨(R Z755 u111 111),(R (R Z5630 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u106 Z1749 106),Z7323,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2744 117),Z3886⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5036 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z5838 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z1982 47),Z7553,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z361 68),Z5277,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1183,Z6844,Z1183,Z1183⟩,⟨(R u106 Z2284 106),(R Z7762 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3495⟩,⟨⟨(R Z649 u78 78),(R (R Z5519 u32 32) u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u14 Z1506 14),Z7191,(R u14 Z1506 14),(R u14 Z1506 14)⟩,Z2581,Z3754⟩,⟨⟨(R u1 Z814 1),(R (R Z5646 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,Z7366,Z1816,Z1816⟩,(R u117 Z2785 117),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5108 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1107,Z6545,Z1107,Z1107⟩,⟨Z2030,(R Z7622 u64 64),Z2030,Z2030⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6905,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2356,(R Z7822 u64 64),Z2356,Z2356⟩,Z3566⟩,⟨⟨Z707,(R Z5571 u112 112),Z707,Z707⟩,⟨Z1553,Z7243,Z1553,Z1553⟩,Z2649,Z3806⟩,⟨⟨Z908,(R Z5680 u112 112),Z908,Z908⟩,⟨(R u68 Z1857 68),Z7423,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2822 53),Z4552⟩⟩,⟨⟨⟨Z270,Z5164,Z270,Z270⟩,⟨Z1126,Z6768,Z1126,Z1126⟩,⟨(R (R Z2081 u112 112) u120 120),Z7663,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3331⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1358,Z6937,Z1358,Z1358⟩,(R u47 Z2406 47),Z3610⟩,⟨⟨(R u47 Z723 47),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7282 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R Z2713 u120 120),Z3860⟩,⟨⟨(R Z967 u91 91),(R Z5718 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1914 117),Z7448,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2926 57),(R Z4954 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4979 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z5725 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z7457,Z1937,Z1937⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z5195 u32 32) u96 96),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1135,Z6777,Z1135,Z1135⟩,⟨(R u106 (R u74 Z2175 74) 106),Z7676,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,Z3352⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1398,Z6967,Z1398,Z1398⟩,(R u47 Z2411 47),Z3635⟩,⟨⟨Z734,(R (R (R Z5618 u32 32) u96 96) u112 112),Z734,Z734⟩,⟨Z1659,Z7295,Z1659,Z1659⟩,(R u53 Z2721 53),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5008 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5798 u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,Z7484,Z1966,Z1966⟩,(R (R Z3074 u59 59) u64 64)⟩,⟨⟨Z334,(R (R Z5241 u32 32) u96 96),Z334,Z334⟩,⟨Z1169,Z6818,Z1169,Z1169⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z7729 u64 64),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3427⟩,⟨⟨(R u14 Z609 14),(R (R Z5492 u91 91) u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1472,Z7176,Z1472,Z1472⟩,(R u47 Z2459 47),Z3725⟩,⟨⟨(R u14 Z762 14),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1787,(R Z7342 u64 64),Z1787,Z1787⟩,(R u53 Z2754 53),Z4104⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5044,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1070,(R (R Z5848 u112 112) u120 120),Z1070,Z1070⟩,⟨Z2009,Z7576,Z2009,Z2009⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R Z5294 u112 112) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1198,(R Z6862 u64 64),Z1198,Z1198⟩,⟨Z2320,Z7783,Z2320,Z2320⟩,Z3527⟩,⟨⟨(R u14 Z660 14),Z5533,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u14 Z1517 14),Z7196,(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R (R Z2608 u113 113) u122 122),Z3776⟩,⟨⟨Z864,(R (R Z5651 u32 32) u96 96),Z864,Z864⟩,⟨(R u4 Z1828 4),Z7388,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2805 u120 120),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1115,Z6748,Z1115,Z1115⟩,⟨Z2047,Z7639,Z2047,Z2047⟩,(R u123 Z3244 123)⟩,⟨⟨Z503,(R (R Z5351 u32 32) u96 96),Z503,Z503⟩,⟨Z1310,(R Z6916 u64 64),Z1310,Z1310⟩,⟨(R u14 Z2364 14),(R Z7836 u64 64),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3581⟩,⟨⟨(R u47 Z712 47),(R (R Z5590 u32 32) u96 96),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1568,Z7252,Z1568,Z1568⟩,Z2671,Z3828⟩,⟨⟨(R Z916 u66 66),(R (R Z5689 u112 112) u120 120),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u68 Z1864 68),Z7430,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2848 117),(R (R Z4908 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z5731,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1948,Z7462,Z1948,Z1948⟩,(R u57 Z2955 57)⟩,⟨⟨Z306,(R (R (R Z5209 u32 32) u91 91) u96 96),Z306,Z306⟩,⟨Z1151,Z6783,Z1151,Z1151⟩,⟨Z2189,(R Z7684 u64 64),Z2189,Z2189⟩,Z3359⟩,⟨⟨(R u68 Z577 68),(R (R Z5447 u91 91) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1419 u32 32),(R Z6981 u64 64),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u47 Z2415 47),Z3642⟩,⟨⟨Z742,(R (R Z5623 u32 32) u96 96),Z742,Z742⟩,⟨(R (R Z1706 u105 105) u113 113),Z7301,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2729 53),Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5025 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5818 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,Z7508,Z1971,Z1971⟩,(R u123 Z3085 123)⟩,⟨⟨(R u4 Z341 4),(R (R Z5245 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R Z6828 u64 64),Z1176,Z1176⟩,⟨(R Z2264 u42 42),Z7744,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3469⟩,⟨⟨Z640,(R (R Z5510 u32 32) u96 96),Z640,Z640⟩,⟨Z1487,Z7182,Z1487,Z1487⟩,Z2467,Z3732⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5639 u32 32) u96 96) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1796,(R Z7352 u64 64),Z1796,Z1796⟩,(R u53 Z2758 53),Z4120⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5053 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,Z5860,Z1090,Z1090⟩,⟨Z2022,(R Z7596 u64 64),Z2022,Z2022⟩,Z3183⟩,⟨⟨(R u68 Z379 68),(R (R Z5327 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1209,Z6874,Z1209,Z1209⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7790 u64 64),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3543⟩,⟨⟨(R u14 Z667 14),(R Z5552 u112 112),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1533,(R Z7201 u64 64),Z1533,Z1533⟩,Z2623,Z3786⟩,⟨⟨Z888,(R Z5656 u112 112),Z888,Z888⟩,⟨(R u4 Z1836 4),(R Z7397 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2809 53),(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5124 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,Z6753,Z1119,Z1119⟩,⟨Z2056,(R Z7651 u64 64),Z2056,Z2056⟩,Z3291⟩,⟨⟨Z517,Z5395,Z517,Z517⟩,⟨(R u74 Z1328 74),Z6923,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2382,(R Z7845 u64 64),Z2382,Z2382⟩,Z3586⟩,⟨⟨Z716,(R (R (R Z5594 u32 32) u96 96) u120 120),Z716,Z716⟩,⟨Z1572,Z7263,Z1572,Z1572⟩,Z2677,Z3835⟩,⟨⟨Z938,Z5695,Z938,Z938⟩,⟨(R u117 Z1900 117),Z7435,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2880 u64 64),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4988 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z5736 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z7470,Z1954,Z1954⟩,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z322,(R Z5221 u91 91),Z322,Z322⟩,⟨Z1158,Z6791,Z1158,Z1158⟩,⟨(R u47 Z2196 47),(R Z7696 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3382⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R Z5456 u91 91),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R (R Z1443 u91 91) u96 96),Z7005,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u47 Z2419 47),Z3651⟩,⟨⟨Z752,(R (R Z5627 u32 32) u96 96),Z752,Z752⟩,⟨Z1735,(R Z7306 u64 64),Z1735,Z1735⟩,(R u117 Z2737 117),Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5030,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5834 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,Z7535,Z1975,Z1975⟩,Z3095⟩,⟨⟨(R u4 Z351 4),Z5259,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R Z6838 u64 64),Z1180,Z1180⟩,⟨(R u106 Z2271 106),Z7754,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3489⟩,⟨⟨(R Z646 u78 78),(R (R Z5516 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7188,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u57 (R u53 Z2518 53) 57),Z3739⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5643 u32 32) u96 96) u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1813,Z7358,Z1813,Z1813⟩,(R u53 Z2762 53),(R Z4333 u91 91)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5089 u32 32) u91 91) u96 96),Z175,Z175⟩,⟨Z1103,Z6449,Z1103,Z1103⟩,⟨(R Z2027 u111 111),Z7608,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3204⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5341 u32 32) u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1231 u120 120),(R Z6883 u64 64),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2350,(R Z7811 u64 64),Z2350,Z2350⟩,Z3550⟩,⟨⟨(R u14 Z676 14),(R Z5566 u112 112),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R Z1549 u78 78) u96 96),Z7234,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2646,Z3799⟩,⟨⟨Z899,Z5662,Z899,Z899⟩,⟨(R u68 Z1851 68),Z7414,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2819 53),(R Z4528 u112 112)⟩⟩,⟨⟨⟨Z251,(R Z5134 u120 120),Z251,Z251⟩,⟨Z1123,(R Z6763 u64 64),Z1123,Z1123⟩,⟨(R Z2078 u112 112),(R Z7659 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z541,(R (R Z5424 u91 91) u112 112),Z541,Z541⟩,⟨Z1346,Z6934,Z1346,Z1346⟩,(R u47 Z2403 47),Z3594⟩,⟨⟨(R u47 Z720 47),(R (R Z5600 u32 32) u96 96),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1595,(R Z7277 u64 64),Z1595,Z1595⟩,Z2695,Z3854⟩,⟨⟨Z956,Z5705,Z956,Z956⟩,⟨(R u117 Z1909 117),Z7442,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2916 57),Z4944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4995 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z5789 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1962,Z7477,Z1962,Z1962⟩,Z3052⟩,⟨⟨Z329,(R (R Z5236 u32 32) u96 96),Z329,Z329⟩,⟨Z1163,Z6809,Z1163,Z1163⟩,⟨(R u123 Z2223 123),Z7721,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3390⟩,⟨⟨(R u68 Z592 68),(R (R Z5484 u91 91) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R Z7033 u64 64),Z1447,Z1447⟩,(R u47 Z2425 47),Z3690⟩,⟨⟨(R Z756 u111 111),(R (R Z5631 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u106 Z1755 106),Z7328,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2745 117),(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5037 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R (R Z5839 u112 112) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,(R Z7563 u64 64),Z1984,Z1984⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z365 68),(R Z5278 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1185,Z6846,Z1185,Z1185⟩,⟨(R Z2293 u112 112),Z7764,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3498⟩,⟨⟨(R Z650 u78 78),(R (R Z5520 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1507,Z7192,Z1507,Z1507⟩,Z2582,Z3756⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z7373,Z1818,Z1818⟩,(R u117 Z2786 117),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5115 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,Z6716,Z1108,Z1108⟩,⟨Z2032,(R Z7626 u64 64),Z2032,Z2032⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z5347 u32 32) u96 96),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u57 Z1239 57),Z6906,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u14 Z2357 14),(R Z7826 u64 64),(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3568⟩,⟨⟨Z708,(R Z5582 u120 120),Z708,Z708⟩,⟨Z1564,Z7244,Z1564,Z1564⟩,(R u123 Z2659 123),Z3809⟩,⟨⟨(R Z911 u66 66),Z5682,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1859 68),Z7424,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2844 117),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z5165 u112 112),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1127,Z6769,Z1127,Z1127⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7666 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3337⟩,⟨⟨Z546,(R (R (R Z5435 u32 32) u91 91) u96 96),Z546,Z546⟩,⟨(R Z1363 u59 59),Z6940,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u47 Z2407 47),Z3613⟩,⟨⟨(R u47 Z724 47),(R (R Z5605 u32 32) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7286 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R Z2714 u120 120),Z3861⟩,⟨⟨(R Z968 u91 91),(R Z5721 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1917 117),Z7449,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2927 57),(R (R Z4959 u91 91) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25772 ok25772)
