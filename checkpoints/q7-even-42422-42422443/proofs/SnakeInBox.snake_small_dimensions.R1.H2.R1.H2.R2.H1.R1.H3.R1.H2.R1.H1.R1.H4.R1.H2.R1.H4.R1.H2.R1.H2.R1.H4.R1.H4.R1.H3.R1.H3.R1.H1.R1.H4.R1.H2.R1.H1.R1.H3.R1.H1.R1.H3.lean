import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s27707 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 86870478929950) (lf 990883187821690906) (lf 155653)) (node (lf 2617548835) (lf 126450682937372) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 963882478899740748) (lf 6107537483) (lf 6107537483)) (node (lf 2007267) (lf 7969714092754625363980) (lf 2007267) (lf 2007267))) (node (node (lf 2885787659) (lf 95666438012974) (lf 7969930276531855818784) (lf 2885787659)) (node (lf 1417261) (lf 837756397344473118) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 125352782102624) (lf 14698602707) (lf 14698602707)) (node (lf 3277077) (lf 693632411698937870) (lf 3277077) (lf 3277077))) (node (node (lf 1543675923) (lf 8926265422) (lf 114361826410552) (lf 1543675923)) (node (lf 1466419) (lf 94565516869676) (lf 1466419) (lf 1466419)) (node (lf 14832845004) (lf 1022407285701640218) (lf 14832845004) (lf 14832845004)) (node (lf 3375437) (lf 846761402273316884) (lf 3375437) (lf 3375437))) (node (node (lf 85232590831888008332066826) (lf 783713199668314140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432179320012783646) (lf 98964502855732) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 893027) (lf 127558584074344) (lf 893027) (lf 893027)) (node (lf 3441021) (lf 846761402407534614) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1335435) (lf 86869874556933) (lf 936833390257618970) (lf 1335435)) (node (lf 125906229502117) (lf 119853210615836) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124497688531337228) (lf 117656200593486) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7852433461) (lf 122055186382860) (lf 7852433461) (lf 7852433461))) (node (node (lf 42334217805837) (lf 98962489376773) (lf 120957285367844) (lf 42334217805837)) (node (lf 103915728511117) (lf 86868935426078) (lf 103915728511117) (lf 103915728511117)) (node (lf 12618104419557713690646) (lf 124807187365900) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3359007) (lf 999887087736193038) (lf 3359007) (lf 3359007))) (node (node (lf 83417800140907063963435012) (lf 8456404997) (lf 108864268189758) (lf 83417800140907063963435012)) (node (lf 31339638579237) (lf 6862999539014284247086) (lf 31339638579237) (lf 31339638579237)) (node (lf 843875) (lf 124807187529760) (lf 843875) (lf 843875)) (node (lf 3178841) (lf 999887088138846228) (lf 3178841) (lf 3178841))) (node (node (lf 15944730714125) (lf 94564442800156) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021443) (lf 1026919679543509044) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859787) (lf 124809335406672) (lf 1859787) (lf 1859787)) (node (lf 94566925828124) (lf 990882088041611286) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 188423) (lf 963864887183458348) (lf 747685502832132128) (lf 188423)) (node (lf 1384489) (lf 6641602572536254922782) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 119854284357716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3113068) (lf 999907978323214348) (lf 3113068) (lf 3113068))) (node (node (lf 81605370723237347941498886) (lf 102260219002885) (lf 1044957170347343908) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 981871587702292510) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332287348821) (lf 1022431474152505358) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457327) (lf 120955808972814) (lf 3457327) (lf 3457327))) (node (node (lf 10671546515) (lf 119855693824090) (lf 120959567183934) (lf 10671546515)) (node (lf 1458326) (lf 963865983540953134) (lf 1458326) (lf 1458326)) (node (lf 9003074085041039229092) (lf 1022435873675477028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391845) (lf 990888684977258516) (lf 3391845) (lf 3391845))) (node (node (lf 34636696870927) (lf 837768490630152220) (lf 34636696870927) (lf 34636696870927)) (node (lf 98531217821732469624815622) (lf 963872580610719802) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315497005) (lf 5903624713299868942348) (lf 7315497005) (lf 7315497005)) (node (lf 9060335644) (lf 1044938477710147606) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 1384583) (lf 810743599364210734) (lf 120958896832544) (lf 1384583)) (node (lf 15637815465) (lf 8043564129339985739806) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 117656200675414) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 990873291411587086) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 112159246368844) (lf 1044931877552980016) (lf 3288473613)) (node (lf 1071952929991475342) (lf 810742497369554988) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 190221619118106) (lf 124809334915092) (lf 190221619118106) (lf 190221619118106)) (node (lf 3359035) (lf 990910674807488526) (lf 3359035) (lf 3359035))) (node (node (lf 10268893333) (lf 125352782102533) (lf 122060556238916) (lf 10268893333)) (node (lf 103916399648923) (lf 1026916380069101614) (lf 103916399648923) (lf 103916399648923)) (node (lf 1071983720075411622) (lf 1044959919931719728) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3285391) (lf 120956211675156) (lf 3285391) (lf 3285391))) (node (node (lf 999887088878010510) (lf 102261024309276) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 7047028805) (lf 102262098362426) (lf 7047028805) (lf 7047028805)) (node (lf 16040902830) (lf 6125012663782550487052) (lf 16040902830) (lf 16040902830)) (node (lf 8455946245) (lf 1044956069896192022) (lf 8455946245) (lf 8455946245))))) (node (node (node (node (lf 548871) (lf 86867861291015) (lf 990888685379911706) (lf 548871)) (node (lf 11476983971) (lf 119852807913500) (lf 11476983971) (lf 11476983971)) (node (lf 14698520779) (lf 1035940071998275660) (lf 14698520779) (lf 14698520779)) (node (lf 2056403) (lf 6493992581253686394892) (lf 2056403) (lf 2056403))) (node (node (lf 10403029131) (lf 837768490630152197) (lf 990910676015448096) (lf 10403029131)) (node (lf 26941055082509) (lf 837756398552432670) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1035953267077333092) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 990876589946519566) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 126450682937351) (lf 114354578505784) (lf 10403094675)) (node (lf 3959840803) (lf 8486466138791496826924) (lf 3959840803) (lf 3959840803)) (node (lf 1810636) (lf 138001327013914) (lf 1810636) (lf 1810636)) (node (lf 3408207) (lf 990876590349172756) (lf 3408207) (lf 3408207))) (node (node (lf 120407194820747) (lf 86867055984668) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548449) (lf 1026919677798547508) (lf 1548449) (lf 1548449)) (node (lf 909355) (lf 16846143550) (lf 909355) (lf 909355)) (node (lf 3359103) (lf 990876590483390486) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597603) (lf 783720902088310828) (lf 1044919782925123610) (lf 1597603)) (node (lf 8412526040113556504708) (lf 119855223881756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793849485) (lf 8456503374) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 120958896668684) (lf 8523800679) (lf 8523800679))) (node (node (lf 112709673787531) (lf 1035926877187244037) (lf 936852087592583204) (lf 112709673787531)) (node (lf 130304812884109) (lf 86867861733406) (lf 130304812884109) (lf 130304812884109)) (node (lf 122610110881991) (lf 1022431474018287628) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277089) (lf 7674593210272011567118) (lf 3277089) (lf 3277089))) (node (node (lf 810731505810817156) (lf 117656804655190) (lf 127555966140478) (lf 810731505810817156)) (node (lf 11363716796102272647188) (lf 810743598894448686) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1859747) (lf 124809335013408) (lf 1859747) (lf 1859747)) (node (lf 3293529) (lf 846766899831537684) (lf 3293529) (lf 3293529))) (node (node (lf 1279039888305635340) (lf 94566456066076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926681079912863791333380) (lf 918836583800078394) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1663147) (lf 124809335472216) (lf 1663147) (lf 1663147)) (node (lf 95660598853639) (lf 846773497035620374) (lf 95660598853639) (lf 95660598853639)))) (node (node (node (lf 1237127) (lf 1026915281966759980) (lf 7674638256163890004000) (lf 1237127)) (node (lf 7046766631) (lf 8043555122140730982430) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 7516979284) (lf 44535523106831) (lf 44535523106831)) (node (lf 210015244697710) (lf 999917873928011788) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 96217938911371) (lf 981886982274367546) (lf 8560081975002093977638) (lf 96217938911371)) (node (lf 91277957880799342247591950) (lf 86868935573534) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53332287332425) (lf 1022401787740766228) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260721) (lf 120958896685070) (lf 3260721) (lf 3260721))) (node (node (lf 7895918115861830975622) (lf 126450683084805) (lf 1044949469739221054) (lf 7895918115861830975622)) (node (lf 1405154423310975000) (lf 95665968021550) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892455) (lf 1022424878693253158) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 120956211626004) (lf 3539301) (lf 3539301))) (node (node (lf 88521357615247) (lf 963869282075574300) (lf 88521357615247) (lf 88521357615247)) (node (lf 963880284776317062) (lf 102262098264122) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307430383788) (lf 666609714423037964) (lf 130307430383788) (lf 130307430383788)) (node (lf 117653515763717) (lf 122055857520662) (lf 117653515763717) (lf 117653515763717)))) (node (node (node (lf 1384581) (lf 95662746484743) (lf 972865486348337184) (lf 1384581)) (node (lf 3959791659) (lf 783713204097630238) (lf 3959791659) (lf 3959791659)) (node (lf 101553310987325458780586000) (lf 1035945569556414550) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 6493929531958414721038) (lf 3326217) (lf 3326217))) (node (node (lf 5436219409) (lf 981896877879017548) (lf 1044938479454978096) (lf 5436219409)) (node (lf 62125695672361) (lf 8412553061706957799468) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610379350219) (lf 1022405086409916438) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522875) (lf 5903633724897170210836) (lf 3522875) (lf 3522875))) (node (node (lf 14563877013) (lf 126451354222597) (lf 8560226107782356140102) (lf 14563877013)) (node (lf 1126003273486385306) (lf 8043618184630142189620) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 62129454227529) (lf 124808529051704) (lf 62129454227529) (lf 62129454227529)) (node (lf 3482023) (lf 990899680093700116) (lf 3482023) (lf 3482023))) (node (node (lf 53328528793629) (lf 102263037575196) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490512069) (lf 1035930177333149754) (lf 13490512069) (lf 13490512069)) (node (lf 13577312605488510992464) (lf 693631312589963276) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 774706006252159006) (lf 720660606532976666) (lf 774706006252159006) (lf 774706006252159006))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026907585519583262) (lf 122056125906970) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 7516880924) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 6443139150) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 846773496364531724) (lf 1728691) (lf 1728691))) (node (node (lf 11476787339) (lf 98964972617780) (lf 1044957170078908448) (lf 11476787339)) (node (lf 11068532859376786292748) (lf 918821191039942686) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544182333624451366932) (lf 666609717308719116) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162395) (lf 6125039686479826386958) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 8926511182) (lf 122059078811704) (lf 12013723795)) (node (lf 12148170915) (lf 1035922479141093420) (lf 12148170915) (lf 12148170915)) (node (lf 14967062686) (lf 124809334964250) (lf 14967062686) (lf 14967062686)) (node (lf 3244369) (lf 6125039689778361270292) (lf 3244369) (lf 3244369))) (node (node (lf 837756402512576650) (lf 1035914782559158300) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 963869282746941492) (lf 5033730115) (lf 5033730115)) (node (lf 1941731) (lf 124809335308356) (lf 1941731) (lf 1941731)) (node (lf 3473791) (lf 720658407509721110) (lf 3473791) (lf 3473791)))) (node (node (node (lf 172037) (lf 837764097616855084) (lf 999913476820959258) (lf 172037)) (node (lf 88859811084653856798556166) (lf 8456503324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 126452293746766) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007257) (lf 120955674804236) (lf 2007257) (lf 2007257))) (node (node (lf 918813498284261508) (lf 98964972896308) (lf 122056797044772) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 8043744273325080887326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118211661586583) (lf 124809469067276) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326245) (lf 792711603501269006) (lf 3326245) (lf 3326245))) (node (node (lf 10256524826167014998022) (lf 117656670568534) (lf 122059750867024) (lf 10256524826167014998022)) (node (lf 846776247694688404) (lf 837765194645454894) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 107598678076773038304280612) (lf 138003608764448) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490139) (lf 990882087907393556) (lf 3490139) (lf 3490139))) (node (node (lf 18144022454295) (lf 95663149137948) (lf 18144022454295) (lf 18144022454295)) (node (lf 918844288368394372) (lf 918836585008037946) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 925805) (lf 16846143708) (lf 925805) (lf 925805)) (node (lf 98959536390151) (lf 103364159799318) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 204807) (lf 1035922481221517356) (lf 103364830887968) (lf 204807)) (node (lf 3825606697) (lf 774706004842872862) (lf 3825606697) (lf 3825606697)) (node (lf 12322920480632667160590) (lf 126452293746772) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 3162371) (lf 5534689832924518449166) (lf 3162371) (lf 3162371))) (node (node (lf 783713206245908614) (lf 1026922978548154426) (lf 999906880556400678) (lf 783713206245908614)) (node (lf 131403519221903) (lf 1026907584915603486) (lf 131403519221903) (lf 131403519221903)) (node (lf 12691792317210438467608) (lf 1022413882368851988) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3506485) (lf 120955809021966) (lf 3506485) (lf 3506485))) (node (node (lf 3825410071) (lf 8456503301) (lf 127558247841854) (lf 3825410071)) (node (lf 1405154423310975000) (lf 963865985285799982) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 108203214782563297027211302) (lf 124806381371440) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457383) (lf 882808890990297108) (lf 3457383) (lf 3457383))) (node (node (lf 122606352326799) (lf 1035926877187244060) (lf 122606352326799) (lf 122606352326799)) (node (lf 1035945575395639430) (lf 963872582355566650) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 7674512144379207122956) (lf 7584210991) (lf 7584210991)) (node (lf 6442680327) (lf 7674737329858134196246) (lf 6442680327) (lf 6442680327)))) (node (node (node (lf 1646737) (lf 963865983540641799) (lf 7674728328156437577760) (lf 1646737)) (node (lf 11611234467) (lf 810734799580200990) (lf 11611234467) (lf 11611234467)) (node (lf 114912656949392) (lf 119855223930970) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162383) (lf 7674521152677973508110) (lf 3162383) (lf 3162383))) (node (node (lf 14026940559) (lf 1035940071326973957) (lf 999907980739133488) (lf 14026940559)) (node (lf 11216124826914795094032) (lf 918828889500385324) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610245066907) (lf 1022425977131155478) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7674521155976508391444) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 126452293746693) (lf 122060556255302) (lf 32437673631771)) (node (lf 12685107373) (lf 837768495193604148) (lf 12685107373) (lf 12685107373)) (node (lf 13282160193960214593576) (lf 127558583386168) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3506547) (lf 990906277163565076) (lf 3506547) (lf 3506547))) (node (node (lf 10625473221738958618640) (lf 112156629106716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564270277) (lf 112158642389068) (lf 14564270277) (lf 14564270277)) (node (lf 958563) (lf 999883789067042828) (lf 958563) (lf 958563)) (node (lf 783713199668314119) (lf 7969714100451206758426) (lf 783713199668314119) (lf 783713199668314119))))) (node (node (node (node (lf 1138823) (lf 1035914784774340638) (lf 972880883940524058) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 1026938369496236060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12248998395249496195084) (lf 117654187327566) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958549) (lf 990888684440387596) (lf 958549) (lf 958549))) (node (node (lf 7453250302387237781643) (lf 963869285229969460) (lf 990888686051000356) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 963857187447881758) (lf 103915460059301) (lf 103915460059301)) (node (lf 1761367) (lf 1022407284762116108) (lf 1761367) (lf 1761367)) (node (lf 3440925) (lf 720654009865863182) (lf 3440925) (lf 3440925))) (node (node (lf 7748434236364146507923) (lf 125353251864660) (lf 122060286918712) (lf 7748434236364146507923)) (node (lf 1466515) (lf 1026915280557473836) (lf 1466515) (lf 1466515)) (node (lf 1585320401054597152) (lf 1022407286104293408) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490133) (lf 720657308400746516) (lf 3490133) (lf 3490133))) (node (node (lf 981886983751221386) (lf 810742494416699420) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624729795) (lf 981883682330198068) (lf 13624729795) (lf 13624729795)) (node (lf 1958115) (lf 124809469542470) (lf 1958115) (lf 1958115)) (node (lf 8926396423) (lf 7674566193072293806102) (lf 8926396423) (lf 8926396423)))) (node (node (node (lf 1220741) (lf 918828887084204039) (lf 1044956070164627482) (lf 1220741)) (node (lf 127005338427555) (lf 126451354222620) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886822541) (lf 117655261069396) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056379) (lf 990899679556829196) (lf 2056379) (lf 2056379))) (node (node (lf 1171471) (lf 918836583665713157) (lf 999913477492047908) (lf 1171471)) (node (lf 34637904994347) (lf 963857190132301854) (lf 34637904994347) (lf 34637904994347)) (node (lf 972895731106496662) (lf 1022401787338113038) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3309863) (lf 990888684574605326) (lf 3309863) (lf 3309863))) (node (node (lf 118207768879251) (lf 119853210615815) (lf 127558114312296) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 7896125293534955274286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 128108474179749) (lf 124807187562532) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408225) (lf 792714902036152340) (lf 3408225) (lf 3408225))) (node (node (lf 34636831121431) (lf 1026916379263352860) (lf 34636831121431) (lf 34636831121431)) (node (lf 1630279) (lf 963872580610670650) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 6493893502061884063756) (lf 7315693645) (lf 7315693645)) (node (lf 112155286536199) (lf 103364159848470) (lf 112155286536199) (lf 112155286536199)))) (node (node (node (lf 335889) (lf 94565516541959) (lf 120957016932384) (lf 335889)) (node (lf 11879653543) (lf 7527055295275178770462) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434569) (lf 981902374967394390) (lf 62127843434569) (lf 62127843434569)) (node (lf 3482023) (lf 6493920524759159963662) (lf 3482023) (lf 3482023))) (node (node (lf 2214731791) (lf 102263037575173) (lf 1044957170481561638) (lf 2214731791)) (node (lf 1071953480082866342) (lf 8412499018511429255212) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311374549144) (lf 124804502372372) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227961) (lf 990900779202691086) (lf 3227961) (lf 3227961))) (node (node (lf 5972893717) (lf 1035953265466703877) (lf 7969930296323065118788) (lf 5972893717)) (node (lf 1414164371814629402) (lf 1026916379263762478) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143297191) (lf 1022431476434206768) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309929) (lf 122058408362004) (lf 3309929) (lf 3309929))) (node (node (lf 122606218043535) (lf 102259816349724) (lf 122606218043535) (lf 122606218043535)) (node (lf 5973286983) (lf 981886980865081402) (lf 5973286983) (lf 5973286983)) (node (lf 8523735119) (lf 8559955859918876213260) (lf 8523735119) (lf 8523735119)) (node (lf 126450682527751) (lf 999913476552523798) (lf 126450682527751) (lf 126450682527751)))) (node (node (node (lf 7379454317793767374980) (lf 95666572099630) (lf 7674737335355692335136) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 8486313008707584557086) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 1035947769519194202) (lf 1728595) (lf 1728595)) (node (lf 3293455) (lf 8559964868217642598414) (lf 3293455) (lf 3293455))) (node (node (lf 14027071633) (lf 112159112544332) (lf 990910677089189936) (lf 14027071633)) (node (lf 11879702673) (lf 963864884029325356) (lf 11879702673) (lf 11879702673)) (node (lf 9224371956933029609626) (lf 124809469149206) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3342661) (lf 6051225691885624573972) (lf 3342661) (lf 3342661))) (node (node (lf 50031738724379) (lf 8926511216) (lf 1044956073788506192) (lf 50031738724379)) (node (lf 34638576082975) (lf 918833287546896436) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638241481) (lf 124808529936464) (lf 15638241481) (lf 15638241481)) (node (lf 3219847) (lf 122060555845652) (lf 3219847) (lf 3219847))) (node (node (lf 10625756950164750401552) (lf 5637783580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638143177) (lf 112158642438220) (lf 15638143177) (lf 15638143177)) (node (lf 974899) (lf 720652909951582220) (lf 974899) (lf 974899)) (node (lf 837756396002066437) (lf 846766900234190874) (lf 837756396002066437) (lf 837756396002066437)))))) (node (node (node (node (node (lf 90119) (lf 86870344761374) (lf 999890387076431898) (lf 90119)) (node (lf 11208532131) (lf 7516831772) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 112157703012428) (lf 6107553867) (lf 6107553867)) (node (lf 2007251) (lf 990879888347234316) (lf 2007251) (lf 2007251))) (node (node (lf 5033271307) (lf 95665028186119) (lf 990906277968871456) (lf 5033271307)) (node (lf 26941055131685) (lf 837756397747126302) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 126451354222688) (lf 14430134467) (lf 14430134467)) (node (lf 3293461) (lf 693632412101591054) (lf 3293461) (lf 3293461))) (node (node (lf 1812111379) (lf 9060483150) (lf 14765490232) (lf 1812111379)) (node (lf 3959857203) (lf 94566456393772) (lf 3959857203) (lf 3959857203)) (node (lf 1810650) (lf 1022413882771505178) (lf 1810650) (lf 1810650)) (node (lf 3457357) (lf 693635710636474388) (lf 3457357) (lf 3457357))) (node (node (lf 102815008776339) (lf 810734797835190300) (lf 102815008776339) (lf 102815008776339)) (node (lf 1432213954964701214) (lf 963869282075836468) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 893003) (lf 124807723647038) (lf 893003) (lf 893003)) (node (lf 3473789) (lf 693636810148102166) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597579) (lf 86870345105438) (lf 972862187813453850) (lf 1597579)) (node (lf 6641602578041397330052) (lf 1026940568519524380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301387) (lf 119854284357710) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007269) (lf 103363488759820) (lf 2007269) (lf 2007269))) (node (node (lf 80999653353768227677749252) (lf 98964972765236) (lf 122056796995620) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 86869874950174) (lf 130304812916909) (lf 130304812916909)) (node (lf 122610110882003) (lf 124803965501452) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178785) (lf 8560009904213916385294) (lf 3178785) (lf 3178785))) (node (node (lf 83418980732527781374738436) (lf 8926511188) (lf 114361826410558) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 7896017207143898185774) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876195) (lf 1022424878290599968) (lf 1876195) (lf 1876195)) (node (lf 3211609) (lf 8560009907512451268628) (lf 3211609) (lf 3211609))) (node (node (lf 18143888187405) (lf 1026915279751708700) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1035926877858742324) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859755) (lf 138003474939984) (lf 1859755) (lf 1859755)) (node (lf 94560953008135) (lf 999889287296352278) (lf 94560953008135) (lf 94560953008135)))) (node (node (node (lf 319495) (lf 981879285692973100) (lf 999890387479085088) (lf 319495)) (node (lf 2751782949) (lf 6862963501421172195358) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 119855223881812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 25502318700) (lf 990906276626694156) (lf 25502318700) (lf 25502318700))) (node (node (lf 81605370723245044590043142) (lf 102263507550266) (lf 792724797640802342) (lf 81605370723245044590043142)) (node (lf 34637770711055) (lf 981871588641816606) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106603545) (lf 1022435872199081998) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178801) (lf 122055320600590) (lf 3178801) (lf 3178801))) (node (node (lf 118208171532435) (lf 119855223881733) (lf 122059078811710) (lf 118208171532435)) (node (lf 11946737814) (lf 981880382318870574) (lf 11946737814) (lf 11946737814)) (node (lf 8707908163813707907236) (lf 124809335046180) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424613) (lf 103364025581588) (lf 3424613) (lf 3424613))) (node (node (lf 34636696838159) (lf 918833285130780700) (lf 34636696838159) (lf 34636696838159)) (node (lf 118210990497987) (lf 981886979388637242) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676941) (lf 6051198665889813790732) (lf 15906676941) (lf 15906676941)) (node (lf 5637373957) (lf 936831191234363414) (lf 5637373957) (lf 5637373957)))) (node (node (node (lf 1646727) (lf 837765197128482862) (lf 122058408460320) (lf 1646727)) (node (lf 1044931881915957412) (lf 783713203023888414) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62127843418129) (lf 8486529212276024311894) (lf 62127843418129) (lf 62127843418129)) (node (lf 3227913) (lf 999880490666328078) (lf 3227913) (lf 3227913))) (node (node (lf 5435957261) (lf 112159112200268) (lf 103365904678960) (lf 5435957261)) (node (lf 1450033) (lf 8412526040109193527340) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 124809469132820) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391803) (lf 999917874062229518) (lf 3391803) (lf 3391803))) (node (node (lf 10805780631) (lf 125353252077668) (lf 7969930297422576746566) (lf 10805780631)) (node (lf 103916399583387) (lf 1035923579323858990) (lf 103916399583387) (lf 103916399583387)) (node (lf 1908841) (lf 15235252280) (lf 1908841) (lf 1908841)) (node (lf 3375473) (lf 122055723302932) (lf 3375473) (lf 3375473))) (node (node (lf 999886538786652302) (lf 1026922976333217820) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5973352521) (lf 102263037886522) (lf 5973352521) (lf 5973352521)) (node (lf 62129722695729) (lf 6493947545257412608012) (lf 62129722695729) (lf 62129722695729)) (node (lf 8926511132) (lf 1044957169407819798) (lf 8926511132) (lf 8926511132))))) (node (node (node (node (lf 155659) (lf 86870479077406) (lf 103364428234778) (lf 155659)) (node (lf 12013854883) (lf 6443139100) (lf 12013854883) (lf 12013854883)) (node (lf 13758980235) (lf 112158642667596) (lf 13758980235) (lf 13758980235)) (node (lf 2056371) (lf 846766899294666764) (lf 2056371) (lf 2056371))) (node (node (lf 11476770955) (lf 837768495663366196) (lf 999917875270189088) (lf 11476770955)) (node (lf 59926672416781) (lf 8486340030305348829214) (lf 59926672416781) (lf 59926672416781)) (node (lf 981902380672499858) (lf 125352782200932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3277079) (lf 999883789201260558) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 126452897726542) (lf 118753161887800) (lf 12013707411)) (node (lf 3959840787) (lf 963864885774172204) (lf 3959840787) (lf 3959840787)) (node (lf 122610245099679) (lf 1022424877887946778) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440975) (lf 999883789603913748) (lf 3440975) (lf 3440975))) (node (node (lf 120409073901723) (lf 981871586225405980) (lf 120409073901723) (lf 120409073901723)) (node (lf 1450145) (lf 98963563380788) (lf 1450145) (lf 1450145)) (node (lf 614443) (lf 1022425980218163268) (lf 614443) (lf 614443)) (node (lf 3383707) (lf 999883789738131478) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 783720896249823239) (lf 999906879751094298) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 125351037239324) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121510062301381) (lf 125351842578510) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800663) (lf 122058408296460) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552835723) (lf 1035926879268028468) (lf 120958896865316) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 1035914782559600670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610110881943) (lf 1022435872064864268) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195173) (lf 7969741115451901263886) (lf 3195173) (lf 3195173))) (node (node (lf 98966046916740) (lf 1026938371710943318) (lf 936856487249707076) (lf 98966046916740)) (node (lf 11363716797751741415444) (lf 837765193437495342) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1876069) (lf 138003474546720) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 738671706910261268) (lf 3342681) (lf 3342681))) (node (node (lf 1279038238836817932) (lf 810743593928343580) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 918836584202731578) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023323630321834) (lf 124809469689944) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 95666571690012) (lf 792716001950433302) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1368199) (lf 1026915279751708679) (lf 990888685782564896) (lf 1368199)) (node (lf 3288670245) (lf 774706003769131038) (lf 3288670245) (lf 3288670245)) (node (lf 12322920481182758551622) (lf 8456503380) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1720444884563640382) (lf 122060555780108) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6420178585566483398790) (lf 102261024309253) (lf 1044926379994841126) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 86869875097630) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332287332377) (lf 1022405086275698708) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309873) (lf 122058408312846) (lf 3309873) (lf 3309873))) (node (node (lf 1253401) (lf 126450683084807) (lf 120960775290942) (lf 1253401)) (node (lf 171527639564312) (lf 963865984212058158) (lf 171527639564312) (lf 171527639564312)) (node (lf 57731273252903) (lf 124809335062566) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359079) (lf 122055723253780) (lf 3359079) (lf 3359079))) (node (node (lf 122606352326811) (lf 981883680853491740) (lf 122606352326811) (lf 122606352326811)) (node (lf 1035937878814244998) (lf 102263037788218) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584211047) (lf 846758103201513484) (lf 7584211047) (lf 7584211047)) (node (lf 117656670355484) (lf 1044917583901868054) (lf 117656670355484) (lf 117656670355484)))) (node (node (node (lf 1646725) (lf 95666571952174) (lf 120957016981536) (lf 1646725)) (node (lf 3959808043) (lf 783713205037154334) (lf 3959808043) (lf 3959808043)) (node (lf 101553901283135817486237712) (lf 1035945570495938646) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195149) (lf 846759202847375374) (lf 3195149) (lf 3195149))) (node (node (lf 9731956877) (lf 112159112298572) (lf 120958090723376) (lf 9731956877)) (node (lf 62125695672337) (lf 837764096207568940) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610379350171) (lf 1022407285433204758) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162431) (lf 675621311724306452) (lf 3162431) (lf 3162431))) (node (node (lf 14563942553) (lf 126452763590758) (lf 990910678565584966) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 837768493180338228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129454227497) (lf 124809065988152) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506545) (lf 999906879348441108) (lf 3506545) (lf 3506545))) (node (node (lf 53328528793617) (lf 112155421147164) (lf 53328528793617) (lf 53328528793617)) (node (lf 14027399367) (lf 102263038017594) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510992432) (lf 7674539165976971395084) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 774706000279355399) (lf 846764701210902554) (lf 774706000279355399) (lf 774706000279355399))))) (node (node (node (node (lf 1138821) (lf 1035914782559158277) (lf 103364428283930) (lf 1138821)) (node (lf 55528894275619) (lf 8456405020) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 7516880974) (lf 44535388921869) (lf 44535388921869)) (node (lf 1126034062429536434) (lf 792710504392294412) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 13624270987) (lf 98961684070405) (lf 792723698129174564) (lf 13624270987)) (node (lf 11068532857727317475340) (lf 7896125284738862252062) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308436063486623764) (lf 1022398488668962828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244315) (lf 6493974567954688507918) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 8456355847) (lf 120960238354488) (lf 14161207443)) (node (lf 12148170899) (lf 94565516967980) (lf 12148170899) (lf 12148170899)) (node (lf 14967029918) (lf 138003474497562) (lf 14967029918) (lf 14967029918)) (node (lf 3342673) (lf 6493974571253223391252) (lf 3342673) (lf 3342673))) (node (node (lf 981871590588432522) (lf 86868935032860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 8486466143189543338036) (lf 5033746499) (lf 5033746499)) (node (lf 2056429) (lf 124809469526084) (lf 2056429) (lf 2056429)) (node (lf 3506559) (lf 846764700942467094) (lf 3506559) (lf 3506559)))) (node (node (node (lf 303109) (lf 837764092583575559) (lf 990910675612794906) (lf 303109)) (node (lf 11745435815) (lf 1035953265466703900) (lf 11745435815) (lf 11745435815)) (node (lf 130306155323533) (lf 8456634446) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908953) (lf 122055186432012) (lf 1908953) (lf 1908953))) (node (node (lf 7527046280383705464964) (lf 98965107114036) (lf 1044925280483262500) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 963857188119035934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976533143) (lf 1044959917515800588) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162407) (lf 846773496498749454) (lf 3162407) (lf 3162407))) (node (node (lf 84023517438318590189256710) (lf 117656200593413) (lf 1044949475376562256) (lf 84023517438318590189256710)) (node (lf 1098981675319574692) (lf 837765195719196718) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 107598678076771388835266596) (lf 1044959918857977888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539291) (lf 999889287162134548) (lf 3539291) (lf 3539291))) (node (node (lf 18144022454287) (lf 963865983540641820) (lf 18144022454287) (lf 18144022454287)) (node (lf 8412634141899923931268) (lf 918836586081779770) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584194637) (lf 127558584336488) (lf 7584194637) (lf 7584194637)) (node (lf 98965106622492) (lf 936831191234314262) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 335879) (lf 1035922479140667399) (lf 87965091430432) (lf 335879)) (node (lf 7046832169) (lf 774706005782396958) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 8456634452) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 5903624714399380570126) (lf 3195139) (lf 3195139))) (node (node (lf 783713206178758790) (lf 102262098051077) (lf 999907980068044838) (lf 783713206178758790)) (node (lf 96218744414351) (lf 1035914783230836766) (lf 96218744414351) (lf 96218744414351)) (node (lf 12691792317210304249880) (lf 124804502323220) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3522869) (lf 122055320649742) (lf 3522869) (lf 3522869))) (node (node (lf 5972893719) (lf 8926511200) (lf 7674737355146901635140) (lf 5972893719)) (node (lf 1531963) (lf 963865986225324078) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 124807187660848) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178857) (lf 936852086518841364) (lf 3178857) (lf 3178857))) (node (node (lf 87421577519247) (lf 98963563118620) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 963872583295090746) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 7969660049559096819724) (lf 8523735143) (lf 8523735143)) (node (lf 125353251864604) (lf 990900779739562006) (lf 125353251864604) (lf 125353251864604)))) (node (node (node (lf 1384601) (lf 981880385204600878) (lf 7969876233336327274528) (lf 1384601)) (node (lf 12550774955) (lf 7896017198347805163550) (lf 12550774955) (lf 12550774955)) (node (lf 14027423888) (lf 8486529214475047567450) (lf 14027423888) (lf 14027423888)) (node (lf 3211535) (lf 7969669057857863204878) (lf 3211535) (lf 3211535))) (node (node (lf 10805715085) (lf 112159112429644) (lf 990906279042613296) (lf 10805715085)) (node (lf 11216124826914660876304) (lf 963864884029276204) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610245001371) (lf 1022431474689376278) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 990874391325884436) (lf 3195205) (lf 3195205))) (node (node (lf 50029859676187) (lf 126452763705446) (lf 999917878491414608) (lf 50029859676187)) (node (lf 103916399665325) (lf 918833285667848244) (lf 103916399665325) (lf 103916399665325)) (node (lf 15638257893) (lf 15235252286) (lf 15638257893) (lf 15638257893)) (node (lf 3252619) (lf 999913476418306068) (lf 3252619) (lf 3252619))) (node (node (lf 87046200935750735069642768) (lf 1035940071326973980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638012101) (lf 1026932871938080844) (lf 15638012101) (lf 15638012101)) (node (lf 958547) (lf 8559982881516640485388) (lf 958547) (lf 958547)) (node (lf 810734797835190277) (lf 990879889286758426) (lf 810734797835190277) (lf 810734797835190277))))) (node (node (node (node (lf 1204359) (lf 86868935032837) (lf 120958896783386) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1035945568885194780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827885064449117683724) (lf 1026938369496236110) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958517) (lf 999895883695128588) (lf 958517) (lf 958517))) (node (node (lf 1155085) (lf 963869282075574279) (lf 8560081973902582349860) (lf 1155085)) (node (lf 103915460059277) (lf 86867861684254) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 1022408384273760268) (lf 48934106488855) (lf 48934106488855)) (node (lf 3473693) (lf 7674566188674247294990) (lf 3473693) (lf 3473693))) (node (node (lf 1220629) (lf 126450682986501) (lf 14899970104) (lf 1220629)) (node (lf 12550824099) (lf 1026915281496997932) (lf 12550824099) (lf 12550824099)) (node (lf 193520556769312) (lf 1022408385615937568) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408215) (lf 7674566191972782178324) (lf 3408215) (lf 3408215))) (node (node (lf 8043618172539877081226) (lf 94563637493788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 1026919677798645812) (lf 14161600707) (lf 14161600707)) (node (lf 2056431) (lf 138003609075782) (lf 2056431) (lf 2056431)) (node (lf 86870344319004) (lf 990879889018322966) (lf 86870344319004) (lf 86870344319004)))) (node (node (node (lf 1351813) (lf 94566926106668) (lf 6493992592248802672672) (lf 1351813)) (node (lf 15503515811) (lf 126452293746716) (lf 15503515811) (lf 15503515811)) (node (lf 130306960629901) (lf 117656200593492) (lf 130306960629901) (lf 130306960629901)) (node (lf 25502318700) (lf 999906878811570188) (lf 25502318700) (lf 25502318700))) (node (node (lf 43433863667727) (lf 918836587491065914) (lf 990910676283883556) (lf 43433863667727)) (node (lf 26941189349391) (lf 981871586628550686) (lf 26941189349391) (lf 26941189349391)) (node (lf 999917878962077846) (lf 1022405085873045518) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3457325) (lf 999895883829346318) (lf 3457325) (lf 3457325))) (node (node (lf 10671562903) (lf 1026940570734198874) (lf 127558248530024) (lf 10671562903)) (node (lf 1098981675319459988) (lf 963865983540903982) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 130307497435301) (lf 124805576114212) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490145) (lf 846773496901402644) (lf 3490145) (lf 3490145))) (node (node (lf 34636831121423) (lf 1035923578652311580) (lf 34636831121423) (lf 34636831121423)) (node (lf 47834058006599) (lf 102261024473146) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693613) (lf 7674485122781442850828) (lf 7315693613) (lf 7315693613)) (node (lf 112159246352412) (lf 936852086653059094) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 79791760605869320014184452) (lf 94566456066053) (lf 122056528560160) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 783713201815928862) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192783) (lf 1026938369496318038) (lf 62128917192783) (lf 62128917192783)) (node (lf 3514795) (lf 846758103335731214) (lf 3514795) (lf 3514795))) (node (node (lf 3288473615) (lf 102263507894330) (lf 103365904629808) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 783720900679024684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1794139) (lf 1022424877485293588) (lf 1794139) (lf 1794139)) (node (lf 3277113) (lf 999907978457432078) (lf 3277113) (lf 3277113))) (node (node (lf 3825475609) (lf 1035953267547095140) (lf 990906280384790596) (lf 3825475609)) (node (lf 1414164371814563866) (lf 1035923578652721198) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1071984270166999238) (lf 1022435874480783408) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3342697) (lf 1044938477575929876) (lf 3342697) (lf 3342697))) (node (node (lf 720663361889681550) (lf 102260219002908) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7047028807) (lf 981886981804605498) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 846759202713157644) (lf 8523735087) (lf 8523735087)) (node (lf 8926396444) (lf 8560226081394077073430) (lf 8926396444) (lf 8926396444)))) (node (node (node (lf 1138699) (lf 1026916381478387758) (lf 990900780410650656) (lf 1138699)) (node (lf 11745452171) (lf 810734801861902366) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 119855224062042) (lf 5839167571) (lf 5839167571)) (node (lf 3326223) (lf 5903651735997144842254) (lf 3326223) (lf 3326223))) (node (node (lf 14027202705) (lf 9060384846) (lf 999917876343930928) (lf 14027202705)) (node (lf 11879686313) (lf 981879282807242796) (lf 11879686313) (lf 11879686313)) (node (lf 9224362949183415074970) (lf 138003608682518) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162439) (lf 6125012668180596998164) (lf 3162439) (lf 3162439))) (node (node (lf 50031738740763) (lf 8456634375) (lf 122060556402776) (lf 50031738740763)) (node (lf 69823216705583) (lf 963869282075787316) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241449) (lf 124809066807384) (lf 15638241449) (lf 15638241449)) (node (lf 3375485) (lf 1044956069761974292) (lf 3375485) (lf 3375485))) (node (node (lf 10805829785) (lf 117653516173340) (lf 10805829785) (lf 10805829785)) (node (lf 8560262142083443769540) (lf 8043744298613848326220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811091) (lf 846764700271378444) (lf 811091) (lf 811091)) (node (lf 837756396002066439) (lf 990882088310046746) (lf 837756396002066439) (lf 837756396002066439)))))) (node (node (node (node (node (lf 155655) (lf 86870478979102) (lf 846773497304055834) (lf 155655)) (node (lf 11476967587) (lf 8456355868) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 112158642536524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 999887087601975308) (lf 2007219) (lf 2007219))) (node (node (lf 1812062219) (lf 95666438127662) (lf 999913477223612448) (lf 1812062219)) (node (lf 26941055131661) (lf 7896044219945569435678) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 126452293746784) (lf 14430134419) (lf 14430134419)) (node (lf 3162391) (lf 7674539167076483022862) (lf 3162391) (lf 3162391))) (node (node (lf 1812127763) (lf 125353386082382) (lf 14899707960) (lf 1812127763)) (node (lf 3557187619) (lf 963864884700430380) (lf 3557187619) (lf 3557187619)) (node (lf 14832845004) (lf 124804904976410) (lf 14832845004) (lf 14832845004)) (node (lf 3490125) (lf 7674539170375017906196) (lf 3490125) (lf 3490125))) (node (node (lf 120407194820755) (lf 837756396002066460) (lf 120407194820755) (lf 120407194820755)) (node (lf 1432213954964602910) (lf 981883680853753908) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 892971) (lf 124809065988158) (lf 892971) (lf 892971)) (node (lf 3506557) (lf 7674539171474529533974) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335443) (lf 86869874556935) (lf 120956614328346) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1035947767908483100) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724082829) (lf 119855223881806) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007221) (lf 936852085981970444) (lf 2007221) (lf 2007221))) (node (node (lf 81000833945388945089052676) (lf 98962489376775) (lf 1044925280483213348) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 963857187447930910) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311441748167) (lf 1022424876948422668) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211553) (lf 6493992582353198022670) (lf 3211553) (lf 3211553))) (node (node (lf 810731505810817156) (lf 8456404999) (lf 14765490238) (lf 810731505810817156)) (node (lf 11363716797751741530148) (lf 810743596881182766) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1892579) (lf 1022431475360464928) (lf 1892579) (lf 1892579)) (node (lf 3227993) (lf 6493992585651732906004) (lf 3227993) (lf 3227993))) (node (node (lf 10477894764999764770828) (lf 1035922479140667420) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55531042086981) (lf 1035926878798266420) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056395) (lf 124809469624400) (lf 2056395) (lf 2056395)) (node (lf 95660598853637) (lf 7305658333195195957270) (lf 95660598853637) (lf 95660598853637)))) (node (node (node (lf 581639) (lf 94564442800133) (lf 792721499105919008) (lf 581639)) (node (lf 3288670247) (lf 774706002561171486) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 125351037239380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 25502318700) (lf 999913475881435148) (lf 25502318700) (lf 25502318700))) (node (node (lf 96216999387275) (lf 963872580610506757) (lf 990888686185218086) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 1026907583170740254) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53332287348809) (lf 138003474399246) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211569) (lf 103363622977550) (lf 3211569) (lf 3211569))) (node (node (lf 14429642899) (lf 119855693938778) (lf 120960238354494) (lf 14429642899)) (node (lf 1360022) (lf 95663954755630) (lf 1360022) (lf 1360022)) (node (lf 9003056068993060733092) (lf 1044959919126413348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457381) (lf 936830091722686484) (lf 3457381) (lf 3457381))) (node (node (lf 10551681742394114621454) (lf 98961281417244) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 127008023060679) (lf 102261024522298) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909)) (node (lf 8926167068) (lf 972859988790198294) (lf 8926167068) (lf 8926167068)))) (node (node (node (lf 1187973) (lf 918829990421299246) (lf 1044938478381236256) (lf 1187973)) (node (lf 1400875) (lf 8412499010814847860766) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 1026938370301657174) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260681) (lf 5682272792713718054926) (lf 3260681) (lf 3260681))) (node (node (lf 3288604689) (lf 963882479369502796) (lf 120958896963632) (lf 3288604689)) (node (lf 62125695688749) (lf 810742499382820908) (lf 62125695688749) (lf 62125695688749)) (node (lf 1558295504352788506) (lf 1044959918052671508) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473723) (lf 122060555796494) (lf 3473723) (lf 3473723))) (node (node (lf 14563877015) (lf 125352782102535) (lf 990906280519008326) (lf 14563877015)) (node (lf 1126003273486450858) (lf 95665968250926) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 62129454243941) (lf 15234220088) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408241) (lf 1044916484390240276) (lf 3408241) (lf 3408241))) (node (node (lf 1318945) (lf 1035930175722176540) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 1026922977138868282) (lf 7047094345) (lf 7047094345)) (node (lf 62129722499121) (lf 693631312187310092) (lf 62129722499121) (lf 62129722499121)) (node (lf 8455946247) (lf 6125039693076896153626) (lf 8455946247) (lf 8455946247))))) (node (node (node (node (lf 286731) (lf 1026907583170199557) (lf 84666556547098) (lf 286731)) (node (lf 8338730055520019054755) (lf 125351037141020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 117653516222542) (lf 14698504387) (lf 14698504387)) (node (lf 1859795) (lf 990882087370522636) (lf 1859795) (lf 1859795))) (node (node (lf 13624254603) (lf 918833285130780677) (lf 122060555943968) (lf 13624254603)) (node (lf 11068262641749675245580) (lf 837756399626174494) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933972254741) (lf 126452293828710) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 8559982882616152113166) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 8926396494) (lf 14898675768) (lf 14161191059)) (node (lf 1482931) (lf 963864886713696300) (lf 1482931) (lf 1482931)) (node (lf 14967062742) (lf 1022431474957811738) (lf 14967062742) (lf 14967062742)) (node (lf 3457359) (lf 8559982885914686996500) (lf 3457359) (lf 3457359))) (node (node (lf 120409073868947) (lf 86867861291036) (lf 120409073868947) (lf 120409073868947)) (node (lf 12617908384) (lf 98964502904884) (lf 12617908384) (lf 12617908384)) (node (lf 13355938164704931299370) (lf 1022431477776384068) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3408255) (lf 8559982887014198624278) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1089541) (lf 810742499852582956) (lf 999907979262738458) (lf 1089541)) (node (lf 1368103) (lf 126450683084828) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 125352782102606) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798679) (lf 1044938477039058956) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552868493) (lf 1035926877187244039) (lf 122058408493092) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 86868935475230) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311441649815) (lf 124809334849548) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227941) (lf 990883187016384526) (lf 3227941) (lf 3227941))) (node (node (lf 98966248267908) (lf 1035945570965700694) (lf 122059079778374) (lf 98966248267908)) (node (lf 103915996995749) (lf 837765193840148526) (lf 103915996995749) (lf 103915996995749)) (node (lf 57731139018789) (lf 122056528912416) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 7231862348601457147924) (lf 3359067) (lf 3359067))) (node (node (lf 1279039888305586188) (lf 837765192095219740) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311491) (lf 7896125300132025040954) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941613) (lf 138003609223256) (lf 1941613) (lf 1941613)) (node (lf 98959536390149) (lf 990888685111476246) (lf 98959536390149) (lf 98959536390149)))) (node (node (node (lf 1630343) (lf 1026915282100977708) (lf 999895885037305888) (lf 1630343)) (node (lf 3825541157) (lf 8412490003615593103390) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551566) (lf 125352782102612) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 210015244697662) (lf 1044956069225103372) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 711647915559436422) (lf 102263507648570) (lf 120957419634726) (lf 711647915559436422)) (node (lf 97318524510351) (lf 8486529181489698734110) (lf 97318524510351) (lf 97318524510351)) (node (lf 103971162662587912732344344) (lf 1022407285298987028) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3424565) (lf 936826793187852302) (lf 3424565) (lf 3424565))) (node (node (lf 1677910037) (lf 7516979207) (lf 122060286918718) (lf 1677910037)) (node (lf 1405154423310975000) (lf 8412679163596036030510) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 108203214782563847118798886) (lf 138003608813606) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 1044916484390191124) (lf 3408231) (lf 3408231))) (node (node (lf 88521357582479) (lf 98962489376796) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486466154191170060422) (lf 963872581281824826) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523751535) (lf 666609714825691148) (lf 8523751535) (lf 8523751535)) (node (lf 117653515763719) (lf 990899680227917846) (lf 117653515763719) (lf 117653515763719)))) (node (node (node (lf 1253521) (lf 95666437783598) (lf 122056528609312) (lf 1253521)) (node (lf 3959775243) (lf 6862999530218191224862) (lf 3959775243) (lf 3959775243)) (node (lf 14027423944) (lf 117656200806486) (lf 14027423944) (lf 14027423944)) (node (lf 3244301) (lf 675618013592076302) (lf 3244301) (lf 3244301))) (node (node (lf 10805715087) (lf 112156629106695) (lf 122057602351152) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 918828887621337132) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733439131) (lf 1022408384944848918) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277119) (lf 846759203250028564) (lf 3277119) (lf 3277119))) (node (node (lf 972865490711134356) (lf 126451354222599) (lf 999917877820325958) (lf 972865490711134356)) (node (lf 1126002723126591642) (lf 8486340042399976734772) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13282128667113555558440) (lf 15235514424) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359091) (lf 990900779605344276) (lf 3359091) (lf 3359091))) (node (node (lf 53328528777241) (lf 112155823800348) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564270279) (lf 112155823816780) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510795824) (lf 7969687071156861091852) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 783713199668314117) (lf 720660606935629850) (lf 783713199668314117) (lf 783713199668314117))))) (node (node (node (node (lf 1204357) (lf 1035914784640122910) (lf 882808891392950298) (lf 1204357)) (node (lf 55528894308389) (lf 981902372551442460) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 8456405070) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 7231916387398939181068) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 98964972666932) (lf 846773497975144484) (lf 11476885643)) (node (lf 11068532859376786243596) (lf 918821191845249054) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308434414017740820) (lf 1022401787203895308) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277083) (lf 720654009463209998) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 9060728910) (lf 122059749982264) (lf 12013756563)) (node (lf 1532083) (lf 94566456492076) (lf 1532083) (lf 1532083)) (node (lf 53332287299617) (lf 138003608715290) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375445) (lf 720657307998093332) (lf 3375445) (lf 3375445))) (node (node (lf 981886983952621714) (lf 86869874556956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13356277955) (lf 963869283820683316) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 1044959921273897028) (lf 1941707) (lf 1941707)) (node (lf 3539327) (lf 720658407912374294) (lf 3539327) (lf 3539327)))) (node (node (node (lf 565253) (lf 918828887084204037) (lf 999917874867535898) (lf 565253)) (node (lf 15503532199) (lf 125351842578460) (lf 15503532199) (lf 15503532199)) (node (lf 130306960629957) (lf 981902372551442516) (lf 130306960629957) (lf 130306960629957)) (node (lf 16376463576) (lf 1044912086343729164) (lf 16376463576) (lf 16376463576))) (node (node (lf 918828891447050372) (lf 98964973010996) (lf 990899681167441956) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 8486466131094915432478) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999917878962176198) (lf 1022398488803180558) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211559) (lf 792711603903922190) (lf 3211559) (lf 3211559))) (node (node (lf 10256777027746147745798) (lf 117656200593415) (lf 120960776110168) (lf 10256777027746147745798)) (node (lf 1098981675319574676) (lf 837765196658720814) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 130307766132933) (lf 1022413883442593828) (lf 130307766132933) (lf 130307766132933)) (node (lf 3318163) (lf 747678905762365460) (lf 3318163) (lf 3318163))) (node (node (lf 34636831121435) (lf 981880382318559260) (lf 34636831121435) (lf 34636831121435)) (node (lf 1026930679425286276) (lf 918836587021303866) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194605) (lf 138004280344680) (lf 7584194605) (lf 7584194605)) (node (lf 102263507337244) (lf 120956345843734) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 598023) (lf 94565516541957) (lf 936836688792453152) (lf 598023)) (node (lf 7046897705) (lf 6641611579735509680158) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412365) (lf 8486484176279750525014) (lf 53331750412365) (lf 53331750412365)) (node (lf 3227907) (lf 6051198666989325418510) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 102263507779642) (lf 999913477626265638) (lf 1187857)) (node (lf 131403384938639) (lf 1035914784170360862) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384969) (lf 103364025933844) (lf 14564384969) (lf 14564384969)) (node (lf 3178809) (lf 1044913185855356942) (lf 3178809) (lf 3178809))) (node (node (lf 2214797333) (lf 8456503303) (lf 999907982081310788) (lf 2214797333)) (node (lf 34638576115739) (lf 981880383795314734) (lf 34638576115739) (lf 34638576115739)) (node (lf 131407277777063) (lf 882802290632196144) (lf 131407277777063) (lf 131407277777063)) (node (lf 3228009) (lf 972880883537870868) (lf 3228009) (lf 3228009))) (node (node (lf 122606218076311) (lf 98964502642716) (lf 122606218076311) (lf 122606218076311)) (node (lf 4899528773) (lf 981886979791339578) (lf 4899528773) (lf 4899528773)) (node (lf 7449927759) (lf 990873291277369356) (lf 7449927759) (lf 7449927759)) (node (lf 126450682527749) (lf 999907978994302998) (lf 126450682527749) (lf 126450682527749)))) (node (node (node (lf 1646745) (lf 95666437881902) (lf 990899680899006496) (lf 1646745)) (node (lf 11611234443) (lf 810734800788160542) (lf 11611234443) (lf 11611234443)) (node (lf 14027391120) (lf 1026940570264436826) (lf 14027391120) (lf 14027391120)) (node (lf 3244303) (lf 990874390923231246) (lf 3244303) (lf 3244303))) (node (node (lf 11879456909) (lf 112157702848519) (lf 999913478297354288) (lf 11879456909)) (node (lf 11879702701) (lf 1026915279751987244) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029675210) (lf 1022435872735952918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260741) (lf 999881590580625428) (lf 3260741) (lf 3260741))) (node (node (lf 32437539397651) (lf 126452293746695) (lf 8560262142076933308496) (lf 32437539397651)) (node (lf 12685058221) (lf 7896125296833490157620) (lf 12685058221) (lf 12685058221)) (node (lf 15638257865) (lf 16845865022) (lf 15638257865) (lf 15638257865)) (node (lf 3449251) (lf 990910675210141716) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884652056) (lf 112157702848540) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14564335817) (lf 1035940071327039564) (lf 14564335817) (lf 14564335817)) (node (lf 958515) (lf 6125039685380314759180) (lf 958515) (lf 958515)) (node (lf 810734803271188510) (lf 999887088541499418) (lf 810734803271188510) (lf 810734803271188510))))) (node (node (node (node (lf 1597575) (lf 86868935032839) (lf 122058408411162) (lf 1597575)) (node (lf 125905692565667) (lf 117655261069340) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688531386380) (lf 1035945568885194830) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7852564565) (lf 103363488710668) (lf 7852564565) (lf 7852564565))) (node (node (lf 24740957921293) (lf 981883680853491717) (lf 103365099323428) (lf 24740957921293)) (node (lf 103915728511141) (lf 1026907583170592798) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104419557713788998) (lf 1022413881831981068) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3490077) (lf 7969714093854136991758) (lf 3490077) (lf 3490077))) (node (node (lf 46732801155093) (lf 126452763508820) (lf 127558113624120) (lf 46732801155093)) (node (lf 12550824083) (lf 1035922479812231212) (lf 12550824083) (lf 12550824083)) (node (lf 193520556703776) (lf 1022413883174158368) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424599) (lf 7969714097152671875092) (lf 3424599) (lf 3424599))) (node (node (lf 18143888236565) (lf 963864884028997660) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 98963563479092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958091) (lf 1022435876628267088) (lf 1958091) (lf 1958091)) (node (lf 86870478536732) (lf 999887088273063958) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1613957) (lf 94566926155820) (lf 990882088712699936) (lf 1613957)) (node (lf 15503581351) (lf 8456634396) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132676) (lf 1026940568519524436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 25502318700) (lf 8560172032700990390284) (lf 25502318700) (lf 25502318700))) (node (node (lf 81604190059559036492267526) (lf 102263507501114) (lf 999917875538624548) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 8412697169198452523038) (lf 34637904994343) (lf 34637904994343)) (node (lf 999917328870719638) (lf 1022413881966198798) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3522861) (lf 103363622928398) (lf 3522861) (lf 3522861))) (node (node (lf 118208171548823) (lf 1035947767908483077) (lf 120959432949822) (lf 118208171548823)) (node (lf 12013854871) (lf 95663954706478) (lf 12013854871) (lf 12013854871)) (node (lf 134705543946405) (lf 1022424878559035428) (lf 134705543946405) (lf 134705543946405)) (node (lf 3514795) (lf 792714902438805524) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 95665028186140) (lf 17044242358287) (lf 17044242358287)) (node (lf 56630687948871) (lf 1035930175722340410) (lf 56630687948871) (lf 56630687948871)) (node (lf 893005) (lf 990869992742436876) (lf 893005) (lf 893005)) (node (lf 5234720773) (lf 120958896750614) (lf 5234720773) (lf 5234720773)))) (node (node (node (lf 1187975) (lf 94566926499884) (lf 1044923081459957792) (lf 1187975)) (node (lf 11879653541) (lf 783713202218582046) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434513) (lf 1035945568885276758) (lf 62127843434513) (lf 62127843434513)) (node (lf 3383707) (lf 666610814337318926) (lf 3383707) (lf 3383707))) (node (node (lf 5435957263) (lf 102263037575175) (lf 96761184452656) (lf 5435957263)) (node (lf 1071953480082866318) (lf 810742496564248620) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 190221619183690) (lf 1022431474555158548) (lf 190221619183690) (lf 190221619183690)) (node (lf 3309881) (lf 990906276760911886) (lf 3309881) (lf 3309881))) (node (node (lf 5972959257) (lf 125353251962980) (lf 8560226106682844512324) (lf 5972959257)) (node (lf 1414162721943142426) (lf 95665028595758) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1071984270166999206) (lf 124809335144496) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359083) (lf 882786895388983316) (lf 3359083) (lf 3359083))) (node (node (lf 999887088878043286) (lf 963872580610506780) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 5436416069) (lf 1026922976333529146) (lf 5436416069) (lf 5436416069)) (node (lf 7449731119) (lf 990874390789013516) (lf 7449731119) (lf 7449731119)) (node (lf 7516422151) (lf 990910675344359446) (lf 7516422151) (lf 7516422151)))) (node (node (node (lf 1006739467) (lf 1035923578652311557) (lf 999907979665391648) (lf 1006739467)) (node (lf 12550758563) (lf 810734802801426462) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 1035953265466703968) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 6125012664882062114830) (lf 3178773) (lf 3178773))) (node (node (lf 7674638256168252850316) (lf 117656804573262) (lf 122060556075056) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 94564443127852) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956382669815962) (lf 1044959918186889238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3342663) (lf 6493947549655459119124) (lf 3342663) (lf 3342663))) (node (node (lf 50031738707979) (lf 9060728944) (lf 1044956074325377112) (lf 50031738707979)) (node (lf 69823216705567) (lf 98962489589812) (lf 69823216705567) (lf 69823216705567)) (node (lf 1049465172316979368) (lf 15235514556) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391869) (lf 5903651740395191353366) (lf 3391869) (lf 3391869))) (node (node (lf 10805829777) (lf 119852807864348) (lf 10805829777) (lf 10805829777)) (node (lf 1663051) (lf 8486466156383682871372) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 720652910354235404) (lf 679987) (lf 679987)) (node (lf 918821194328277022) (lf 747682204297248794) (lf 918821194328277022) (lf 918821194328277022)))))) (node (node (node (node (node (lf 286727) (lf 86867861291013) (lf 792718200973688858) (lf 286727)) (node (lf 12013838499) (lf 117653516222492) (lf 12013838499) (lf 12013838499)) (node (lf 13758980291) (lf 1026932873683042380) (lf 13758980291) (lf 13758980291)) (node (lf 2056419) (lf 8560009903114404757516) (lf 2056419) (lf 2056419))) (node (node (lf 9597722763) (lf 95665967710215) (lf 8560226086891635212320) (lf 9597722763)) (node (lf 24741897609229) (lf 8043618172535514284062) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 8456634464) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 7969687072256372719630) (lf 3211543) (lf 3211543))) (node (node (lf 10134659219) (lf 126450682937349) (lf 127555966140472) (lf 10134659219)) (node (lf 3557187603) (lf 8412679162496524402732) (lf 3557187603) (lf 3557187603)) (node (lf 14832845004) (lf 124807187480602) (lf 14832845004) (lf 14832845004)) (node (lf 3359055) (lf 7969687075554907602964) (lf 3359055) (lf 3359055))) (node (node (lf 102815008776331) (lf 86866653331484) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548465) (lf 98962489638964) (lf 1548465) (lf 1548465)) (node (lf 909387) (lf 16846127166) (lf 909387) (lf 909387)) (node (lf 3539325) (lf 7969687076654419230742) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597587) (lf 86870479323166) (lf 122056125956122) (lf 1597587)) (node (lf 8412526037914533249156) (lf 119854284357660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713566560397) (lf 7516979278) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443547829) (lf 972880883000999948) (lf 16443547829) (lf 16443547829))) (node (node (lf 81000834017446539126980612) (lf 1026919680013271092) (lf 103365099372580) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 981871586225848350) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311441748119) (lf 1022425976460066828) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244321) (lf 7305658328797149446158) (lf 3244321) (lf 3244321))) (node (node (lf 83572884127876) (lf 9060728916) (lf 14899707966) (lf 83572884127876)) (node (lf 11363716797751741530132) (lf 810743597954924590) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1859779) (lf 1022435873407041568) (lf 1859779) (lf 1859779)) (node (lf 3277145) (lf 738671706507608084) (lf 3277145) (lf 3277145))) (node (node (lf 1279039888305635348) (lf 94565516541980) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926090784102505085681668) (lf 98964503134260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056363) (lf 1044959922079203408) (lf 2056363) (lf 2056363)) (node (lf 95666437472284) (lf 999890386807996438) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1171591) (lf 94566926254124) (lf 792721499508572192) (lf 1171591)) (node (lf 3825541159) (lf 774706002963824670) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898083468) (lf 126450683084884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826975227967) (lf 990910674673270796) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 96217938927759) (lf 963872580610506759) (lf 999895885439959078) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 1035914782559698974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287348761) (lf 124809469083662) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244337) (lf 936852086116188174) (lf 3244337) (lf 3244337))) (node (node (lf 14429708439) (lf 119855223881735) (lf 122059749982270) (lf 14429708439)) (node (lf 11946737814) (lf 95665028497454) (lf 11946737814) (lf 11946737814)) (node (lf 9003074083391570215076) (lf 1022413883576811558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506533) (lf 972858889278521364) (lf 3506533) (lf 3506533))) (node (node (lf 88521357615255) (lf 98961684070428) (lf 88521357615255) (lf 88521357615255)) (node (lf 127008023044291) (lf 1035930175722389562) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 6493920523659648335884) (lf 15906480301) (lf 15906480301)) (node (lf 5637373959) (lf 120956345892886) (lf 5637373959) (lf 5637373959)))) (node (node (node (lf 1253509) (lf 95666437734446) (lf 936836688792502304) (lf 1253509)) (node (lf 3154485291) (lf 8486285987109820284958) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192721) (lf 1026938371241181270) (lf 62128917192721) (lf 62128917192721)) (node (lf 3293449) (lf 5903633721598635327502) (lf 3293449) (lf 3293449))) (node (node (lf 5436088337) (lf 963882479503720524) (lf 122058408591408) (lf 5436088337)) (node (lf 62125695688721) (lf 837764095133827116) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610379350227) (lf 1022401787874983958) (lf 122610379350227) (lf 122610379350227)) (node (lf 3506491) (lf 1044956069359321102) (lf 3506491) (lf 3506491))) (node (node (lf 10805780629) (lf 125353386295396) (lf 999913479773749318) (lf 10805780629)) (node (lf 1126003273486450842) (lf 7896044232040197341236) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 57731273498697) (lf 124807723647032) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457393) (lf 7674728321559367811092) (lf 3457393) (lf 3457393))) (node (node (lf 18144022470673) (lf 102262098051100) (lf 18144022470673) (lf 18144022470673)) (node (lf 7047159881) (lf 1035930176393625658) (lf 7047159881) (lf 7047159881)) (node (lf 62129454063665) (lf 846761401736445964) (lf 62129454063665) (lf 62129454063665)) (node (lf 774706000279355397) (lf 6493974574551758274586) (lf 774706000279355397) (lf 774706000279355397))))) (node (node (node (node (lf 286739) (lf 1026907585385365534) (lf 120956614279194) (lf 286739)) (node (lf 1351717) (lf 126450682986524) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 119852807913550) (lf 14698504331) (lf 14698504331)) (node (lf 1859763) (lf 999890386136907788) (lf 1859763) (lf 1859763))) (node (node (lf 10403045515) (lf 918833288956182580) (lf 1044956070567280672) (lf 10403045515)) (node (lf 11068532859376786292772) (lf 837756400565698590) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308436063486623812) (lf 1022395190134030348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326231) (lf 6051252710184853962766) (lf 3326231) (lf 3326231))) (node (node (lf 10403111059) (lf 7516831751) (lf 122058944577592) (lf 10403111059)) (node (lf 12550840499) (lf 981879285223211052) (lf 12550840499) (lf 12550840499)) (node (lf 122610177982622) (lf 1022435873004388378) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490127) (lf 6051252713483388846100) (lf 3490127) (lf 3490127))) (node (node (lf 120409073868939) (lf 1026907583170199580) (lf 120409073868939) (lf 120409073868939)) (node (lf 4765294659) (lf 8043744285419708792884) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 1022435875822960708) (lf 1958125) (lf 1958125)) (node (lf 3441023) (lf 6493974572352735019030) (lf 3441023) (lf 3441023)))) (node (node (node (lf 106501) (lf 837764092583575557) (lf 990906277566218266) (lf 106501)) (node (lf 10846892702916925472774) (lf 7516979228) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306960662733) (lf 126451354222670) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007273) (lf 936825693676224524) (lf 2007273) (lf 2007273))) (node (node (lf 774698310208405636) (lf 98963563118597) (lf 1044938478649671716) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 86869874999326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609976631447) (lf 138003474382860) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260709) (lf 999890386271125518) (lf 3260709) (lf 3260709))) (node (node (lf 1237015) (lf 1035945568885194759) (lf 120960239239248) (lf 1237015)) (node (lf 103915996881045) (lf 7896044228741662457902) (lf 103915996881045) (lf 103915996881045)) (node (lf 107598678076773038304280644) (lf 124809469231136) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391835) (lf 7969732111551181389844) (lf 3391835) (lf 3391835))) (node (node (lf 1302559) (lf 95662746484764) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 8043699252721969889338) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584194661) (lf 15235530972) (lf 7584194661) (lf 7584194661)) (node (lf 98964972404764) (lf 999895884366217238) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 139271) (lf 1035922479140667397) (lf 8560081971703559094304) (lf 139271)) (node (lf 7046766629) (lf 8486276979910565527582) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758518798) (lf 126451354222676) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 210015244632126) (lf 1044957168736731148) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 783705509597364358) (lf 102261024309255) (lf 122056931262502) (lf 783705509597364358)) (node (lf 97318524477583) (lf 1026907583976079390) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691760790363645214744) (lf 792714904921833492) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3473717) (lf 972855590743687182) (lf 3473717) (lf 3473717))) (node (node (lf 2214797335) (lf 9060614240) (lf 14899970110) (lf 2214797335)) (node (lf 171527639466008) (lf 8486466139891008454702) (lf 171527639466008) (lf 171527639466008)) (node (lf 108202919607636519910162470) (lf 1044959919260631078) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3424615) (lf 103364025630740) (lf 3424615) (lf 3424615))) (node (node (lf 122606352326807) (lf 1026919677798285340) (lf 122606352326807) (lf 122606352326807)) (node (lf 1035945575462789254) (lf 8486466146488078221370) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584211023) (lf 7231790286609372577804) (lf 7584211023) (lf 7584211023)) (node (lf 8926265372) (lf 999906879482658838) (lf 8926265372) (lf 8926265372)))) (node (node (node (lf 1384593) (lf 963865986695086126) (lf 1044923081460006944) (lf 1384593)) (node (lf 11745468587) (lf 7527082316872943042590) (lf 11745468587) (lf 11745468587)) (node (lf 114912656949392) (lf 119854284406874) (lf 114912656949392) (lf 114912656949392)) (node (lf 3326221) (lf 7305586271203111387150) (lf 3326221) (lf 3326221))) (node (node (lf 11879456911) (lf 112159246516300) (lf 7674737344151785357360) (lf 11879456911)) (node (lf 91882494582086001678942224) (lf 7896125292435443646508) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733373595) (lf 1022424877619511318) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 675621312126959636) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 126452897808486) (lf 8560262136579375169606) (lf 1269787)) (node (lf 12685107381) (lf 837768494254080052) (lf 12685107381) (lf 12685107381)) (node (lf 13282160193960348811304) (lf 16846127160) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424627) (lf 999907978860085268) (lf 3424627) (lf 3424627))) (node (node (lf 53328528777233) (lf 963882476215304220) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638012103) (lf 112156629123148) (lf 15638012103) (lf 15638012103)) (node (lf 974965) (lf 990876589812301836) (lf 974965) (lf 974965)) (node (lf 783713205506916382) (lf 7674566195271317061658) (lf 783713205506916382) (lf 783713205506916382))))) (node (node (node (node (lf 1335429) (lf 1035914782559158279) (lf 936852086921494554) (lf 1335429)) (node (lf 55528894341157) (lf 117654187327516) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386436) (lf 981902372551442510) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958565) (lf 7674638245168773726220) (lf 958565) (lf 958565))) (node (node (lf 13624369291) (lf 963869282075574277) (lf 792723698531827748) (lf 13624369291)) (node (lf 97318390292621) (lf 86867056377886) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486509076) (lf 1022405085738827788) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3375389) (lf 846764700405596174) (lf 3375389) (lf 3375389))) (node (node (lf 14161240211) (lf 117656670355540) (lf 120960775290936) (lf 14161240211)) (node (lf 1466531) (lf 8486529189186280128556) (lf 1466531) (lf 1466531)) (node (lf 193520556769360) (lf 1044959918455324698) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424597) (lf 846764700808249364) (lf 3424597) (lf 3424597))) (node (node (lf 981886983952621706) (lf 783720896249823260) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161584323) (lf 963869284760207412) (lf 14161584323) (lf 14161584323)) (node (lf 1941675) (lf 124809335324742) (lf 1941675) (lf 1941675)) (node (lf 95666437472263) (lf 7305631311597431685142) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 1155205) (lf 918828890909671468) (lf 122060555894810) (lf 1155205)) (node (lf 11745419427) (lf 125352782102556) (lf 11745419427) (lf 11745419427)) (node (lf 121509793800333) (lf 117654187327572) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056411) (lf 7674728317161321299980) (lf 2056411) (lf 2056411))) (node (node (lf 918828891648401540) (lf 98964502642695) (lf 999907979933827108) (lf 918828891648401540)) (node (lf 1433647) (lf 963857189192777758) (lf 1433647) (lf 1433647)) (node (lf 999917878962176150) (lf 1022399588314824718) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3260711) (lf 7674638246268285353998) (lf 3260711) (lf 3260711))) (node (node (lf 10256777031044749778950) (lf 119855693693018) (lf 14899970236) (lf 10256777031044749778950)) (node (lf 1098977826827436180) (lf 918829987132964910) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 130307766132901) (lf 124805576065060) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375457) (lf 747678906165018644) (lf 3375457) (lf 3375457))) (node (node (lf 18144022421519) (lf 95663954444316) (lf 18144022421519) (lf 18144022421519)) (node (lf 1026932878649892996) (lf 102260219166778) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893029) (lf 5903597691702104670220) (lf 893029) (lf 893029)) (node (lf 112159112134684) (lf 122055857471510) (lf 112159112134684) (lf 112159112134684)))) (node (node (node (lf 204817) (lf 94566926385196) (lf 972865486348288032) (lf 204817)) (node (lf 11342766245) (lf 6862972508620426952734) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434573) (lf 981902374027870294) (lf 62127843434573) (lf 62127843434573)) (node (lf 3416479) (lf 6124985643284297842702) (lf 3416479) (lf 3416479))) (node (node (lf 1140973581) (lf 102262098051079) (lf 999917875672842278) (lf 1140973581)) (node (lf 792729753094504590) (lf 86869875228702) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564384921) (lf 124807187431444) (lf 14564384921) (lf 14564384921)) (node (lf 3211577) (lf 7305793436785970806798) (lf 3211577) (lf 3211577))) (node (node (lf 3825410069) (lf 9060728928) (lf 8560181070686570725444) (lf 3825410069)) (node (lf 1414164371814629418) (lf 981880384734838830) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 128108608413863) (lf 1022424879364341808) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260777) (lf 120958896734228) (lf 3260777) (lf 3260777))) (node (node (lf 122606218076303) (lf 918836583665713180) (lf 122606218076303) (lf 122606218076303)) (node (lf 5436416071) (lf 8486484160886587736122) (lf 5436416071) (lf 5436416071)) (node (lf 7449927727) (lf 999880490532110348) (lf 7449927727) (lf 7449927727)) (node (lf 126452763508764) (lf 990906277297782806) (lf 126452763508764) (lf 126452763508764)))) (node (node (node (lf 1646761) (lf 95663954444295) (lf 999906880153747488) (lf 1646761)) (node (lf 11745452195) (lf 8412526032412612132894) (lf 11745452195) (lf 11745452195)) (node (lf 114912656949392) (lf 1035947768579670106) (lf 114912656949392) (lf 114912656949392)) (node (lf 3260687) (lf 999881590177972238) (lf 3260687) (lf 3260687))) (node (node (lf 14026940557) (lf 112159246647372) (lf 8560226095687728234544) (lf 14026940557)) (node (lf 11879702697) (lf 94565516820524) (lf 11879702697) (lf 11879702697)) (node (lf 9224371956933029675162) (lf 138003474464790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293509) (lf 5903651739295679725588) (lf 3293509) (lf 3293509))) (node (node (lf 32437539397643) (lf 8456634373) (lf 122060556337232) (lf 32437539397643)) (node (lf 103916332548268) (lf 918833286473154612) (lf 103916332548268) (lf 103916332548268)) (node (lf 15638257833) (lf 124807724630084) (lf 15638257833) (lf 15638257833)) (node (lf 3187075) (lf 999917874464882708) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884619280) (lf 112158642372636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15638077641) (lf 112157702914124) (lf 15638077641) (lf 15638077641)) (node (lf 974931) (lf 6493974566855176880140) (lf 974931) (lf 974931)) (node (lf 810734803405406238) (lf 8560009910810986151962) (lf 810734803405406238) (lf 810734803405406238))))) (node (node (node (node (lf 1204363) (lf 86870479208478) (lf 1044938477978583066) (lf 1204363)) (node (lf 125905692598437) (lf 117656200593436) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124496039062568972) (lf 117655261069390) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852564533) (lf 120955674755084) (lf 7852564533) (lf 7852564533))) (node (node (lf 42333143965709) (lf 981883683739484212) (lf 90164114685988) (lf 42333143965709)) (node (lf 97318390243469) (lf 1035914782559551518) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419557713788950) (lf 124803965452300) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3522845) (lf 990879888481452046) (lf 3522845) (lf 3522845))) (node (node (lf 46732801187861) (lf 8926396500) (lf 107764756545598) (lf 46732801187861)) (node (lf 1482805) (lf 94566456623148) (lf 1482805) (lf 1482805)) (node (lf 827491) (lf 124805307629600) (lf 827491) (lf 827491)) (node (lf 3473751) (lf 990879888884105236) (lf 3473751) (lf 3473751))) (node (node (lf 18143888236557) (lf 981879282806915100) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 98964503003188) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 120960238510160) (lf 1958059) (lf 1958059)) (node (lf 94560953008133) (lf 8560009908611962896406) (lf 94560953008133) (lf 94560953008133)))) (node (node (node (lf 122887) (lf 963864884028997637) (lf 999889287967440928) (lf 122887)) (node (lf 8486285992611741450374) (lf 6420241643651337650206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8117504253868195217548) (lf 1035947767908483156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3113076) (lf 990900779068473356) (lf 3113076) (lf 3113076))) (node (node (lf 81605370651179753903570950) (lf 102263641718842) (lf 1044956070835716132) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 8486484145493424947230) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777753) (lf 1022424877082640398) (lf 1777753) (lf 1777753)) (node (lf 3359023) (lf 78069486780430) (lf 3359023) (lf 3359023))) (node (node (lf 14429659287) (lf 1035947769988956250) (lf 122058944577598) (lf 14429659287)) (node (lf 1458342) (lf 95665028448302) (lf 1458342) (lf 1458342)) (node (lf 9003074085041039229124) (lf 1022431475628900388) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375461) (lf 7231916391796985692180) (lf 3375461) (lf 3375461))) (node (node (lf 34636696870935) (lf 95665967710236) (lf 34636696870935) (lf 34636696870935)) (node (lf 98531217785703672605851654) (lf 102262098214970) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892973) (lf 999877191997177868) (lf 892973) (lf 892973)) (node (lf 5234720775) (lf 122058408378390) (lf 5234720775) (lf 5234720775)))) (node (node (node (lf 1253511) (lf 94566456066055) (lf 103364830937120) (lf 1253511)) (node (lf 15637749925) (lf 7895990176750040891422) (lf 15637749925) (lf 15637749925)) (node (lf 62127843418185) (lf 117655261151318) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 7231790287708884205582) (lf 3178761) (lf 3178761))) (node (node (lf 2214731789) (lf 112159112151116) (lf 120958090674224) (lf 2214731789)) (node (lf 1071953480082833550) (lf 7896017206044386557996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 190221619183642) (lf 1022435872601735188) (lf 190221619183642) (lf 190221619183642)) (node (lf 3326265) (lf 999913476015652878) (lf 3326265) (lf 3326265))) (node (node (lf 5973155865) (lf 125351842578439) (lf 8560262135479863541828) (lf 5973155865)) (node (lf 11584834533905444192282) (lf 95665968119854) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1044962122311188646) (lf 138003474677808) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3457387) (lf 936830091722735636) (lf 3457387) (lf 3457387))) (node (node (lf 999887088878043278) (lf 981886979388424220) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5973286981) (lf 1035930175722487866) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 999881590043754508) (lf 16040911023) (lf 16040911023)) (node (lf 9060614172) (lf 122060555862038) (lf 9060614172) (lf 9060614172)))) (node (node (node (lf 1812045835) (lf 95665028186117) (lf 8560181050895361425440) (lf 1812045835)) (node (lf 12550758539) (lf 7527109338470707314718) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 125351842578528) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 6493947546356924235790) (lf 3195157) (lf 3195157))) (node (node (lf 1204243) (lf 119855693643854) (lf 12616974392) (lf 1204243)) (node (lf 797232803100295312) (lf 1026915279752036396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832845004) (lf 1022405086678351898) (lf 14832845004) (lf 14832845004)) (node (lf 3244363) (lf 693635710233821204) (lf 3244363) (lf 3244363))) (node (node (lf 85231410240267290920763402) (lf 774706000279355420) (lf 127558248792168) (lf 85231410240267290920763402)) (node (lf 69823216607263) (lf 98963563331636) (lf 69823216607263) (lf 69823216607263)) (node (lf 909421) (lf 16846127292) (lf 909421) (lf 909421)) (node (lf 3416479) (lf 6493947550754970746902) (lf 3416479) (lf 3416479))) (node (node (lf 88521290481808) (lf 6443089948) (lf 88521290481808) (lf 88521290481808)) (node (lf 5302231115) (lf 963882477960216652) (lf 5302231115) (lf 5302231115)) (node (lf 13651122103079349665842) (lf 7674566187574735667212) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 918821194462494750) (lf 747682204699901978) (lf 918821194462494750) (lf 918821194462494750)))))))
set_option maxRecDepth 524288 in
private def p27707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e4308831b063a497c27e529387c6484a948c48700554a3e31c84f70c220db232bc6570ef94a3622b85eca5170c548ea521f8b061902396c63904f20da232ec72f24aa1cb4324865d0bde487a944c78b0e59495627084df0b0e4952617c07100ea07fa39dc5d90c9d1cbe3c4878d0cba195c3bd872f185d196e32d873aa34718e48d1521180b648441a85287821e064a942c27f030e4942941c7890cba1dec92052818b7e190491e877b0bee197439684dea4ff130424f51938c72464a91ec5bf247949f631c836ca4f7051c0ee52798c72062c9275277828e0d1a93ac63b247218a42e9864a8aa314842a852738b7a191630c8644a4e3096c12b8540a4df1494294823e8ebb19743ae858c8c87190c2c6877b0f161d72398c65b0e6149b62de926ba4ce18ec934c77b0cba1cb43c491c8a4cf100c2ec85ef0be619248e284dca4cb1dfc3975263881e497a930c097031a497e206802aa4bb09cc8d2525b8816101c01551c5a38a1cba92cc0270325495e1b891a4a46b48d43c752558bee1922929c5270a5200aa928c639062a0db2918d2310f11493e240850b09f949363158648a4971e0c381c7690e0549262da845707fe028420e52478c2e18f2922c5eb24871df43bf8764a13f0954127909e8d7f46343b142c78b6a0b1c2f586bf0f161d8a920c5b10c8148fe2e685b1247b19043bd865d0f12192291dc63f247348643c45237a446192a91ac7750e9d0b1e13382e5058d48ce1de8550a46319743bd86408e3f1d443b4871ea45f195c3be8640a45b167c2cd8364857716142c585ed0576113224ec47b093948ae2d8863aa453161431e52278902142c0a384bca44b1924911c7892443197490fc77b0c75487620184dc89cb100c272521b8e5a48663c5877a8d831da4360521781a6034400f806d029148560838128a4270d3c02d92118db619963b08664a41f0c643098113068148361ca83ca867700ec12b8203044d0cc61988605067502be01b82a1015d07d60aa8103024207d4905c67f24131de43525207890213da902c0df03e1480e086810b0c2505fe001800502fd48061878364a3ff0c341a0412580720c3418c8124a3fb00e4312812ca3f7128c30951f9a3f2411412a904ea3f30944129905ca3ef14942ac85aaa3eb080c11282230c4e0cd28f9c203044947c62918527076547be12c8257055947b631c82730b5547ae0848124a3d340fc275903ca3cf09441a451e58c6e46f405891df84de171c20485aaa3bb0fac23a51d3809a0fbc03c51c7854a46f601b80ae8d571de435546fb8eee1bea63bc6e10dce197432d877b0e6230be26f84e10be630262c1864297470fdc03c4b638316478258ec107025528e603684d892df06140c4802a8e0f1e2c3704473947231dc5d18ad308e6323232cc1fb02760782239c70708e618dc61785d90cb230244b78453163a13d42408c4f18d218ac260919c963b13b48de877b0efa197432b87890e72192428b862b097e474c634496f8e0e302461785d908e6062c5f3816f0c6e25bc4b591c709da46f48ec877b16c6197437087890c9217e4315835d18d209941348147163a0d1425b83410b8e0bd411984d509ae183c2d5807905aa02b40fe80fca38f30bc239818b17ce06240c2863712de25ac27a86110902121c01583d122e2453c8bb837b08922d8c772823703a60d1a604d1c723be1e2232ccc2f0bb23024236845507fe47740ea84eb238e142c7eb87890f2231a432e86590e6e1c3428b849b0895477660484550a1245da8cec649233a145a8e2c6570f1911ce20484ef09e63024617845522ee11b6236807108e51c1e31b91dd0cba1c1c3c491c7238a13f41fe8409181230bc2ec84550c92113431580b918d2051c0f151c5890247128f1c45507fe10728c2d18509f9478631c827306e20da28d4c5c1235147661bd85db04d6193c8d6835a947332345d18ad3147247648efc65d23bb1dec8de51a18a3e187c2dd91a0a3b7047c24951d98f121cb4627847d09ba137c2c381790c922f9c31591d7862a31a48eac1470681474e0a384b6a3a30c3c19c51cf8982145a29fc5230a7d473634487730ce9472e31b840909f547262ec84030c9217dc26e51c78a1647166348c2f238718ac8e0c5d90c9146fe1be817104d20d6a8dac217023e3ca21afc17b06bd46ce18a8612a33b463439b4ba3991a2e8c8ce8be706fa46ca8ced19d236946f631f8619189d46ee30d91b78b7e18f28dad1a504f209cc5b18b1d0bb6193c3c4865d0ef6462a8d2c639062a0d928cec63923492e8e64691b506fe0df45b18be7062a09e41b7863906da28e45d1816f03d246dc3c2865b0d3a46728dcc17b235546d664691b317ce46d432e877b236f18fc320861b0b7e2e8c1b98b1ca36b1e24646864f0bb230ba8d9d1af147146c6326864f0bde15fc31e51af82e246ae8d5865d0ef618fc2f785f50c9a0d648d6c78d0dc71dfc37151ab8dc21e241ac85f90c9946a60508292a34f0c0c1ab51a586fe2d8c8d1c31504f20d928d0c2170a65467e22a8516a33b069c08f8c4ea3371cb4397865d0cae1dec3c691998c7615fc324519782f609ac26f85fd06bd46560f4851aa3270c541b351918b7a18f28c7c47d09b946363c58788a31716fc320518989f618441b5518789f6461624384890055460e29285df047a15828c0c39907a1) (q (ReplayFast.packedGroup 6 0x11548f2d1e50f090d6631e92af06b1031613d80c505b94c7e37583a88e37195c38d43af8b860ebc29f531d811e032a98dc6cb0cc14c6613c8364a62f023c06953158b1e14fa989c22106654c460f59212a57b499432b92bca603189419a52f9811e4a8a97ac08f01994bb6087819085f30be417b8078a59b486c31d5217a55e0d6a8fac0f101a1479632d85168c8709ac321519784a2484a8c2c2610af91e2e17e82fb00f11dfe33086cb05e51de624084f48eef03bc06847758802463a15dc5dd05751dce1bc91968ee3148c97c476d86324bb2163c2e5058d07d60ce81f48ed318dc8c24767807647d23b0c03723c91d6e29093008eb304e497a436d8c720db23abc04125991d5618a833e8e97012490b454f8a42153a297c51f0a5d04860188120843700cc10d4219806608621d4c03507510e9e01a83a6875700d41d540a7805e029a051c02f0145029601780a4826b010409a4133808204ca09bc041026d04c60208130817b00fc05e40c1807e030205fc03f017d030e01f80c28463010c118422f808608ba091c03102450efe02283be878301141e0454d8a4215323a0c77f0e81199e3c586668e7b1e2c3a546a18f161a8237ac7610de91ade3b086b68d5f1d8435747358ec21d5a364c7610d9119de3b0867680231dcc00846f18ee61d52344c7730d111b4e37886d28d7b1bc435e469f8de21a7a38cc73d0e311c1639e87048d3b1cf434e458d8ed2163238bc7690ecd1b363ba86cc8df31dd438b46ef8dde1be2395c6ef0eb51c4e377872a8dff1bbc38946fd8dde1bf2379c7350eb11b2e39a86ca8d731cd435c46538ef2194a375c7790de519463bb86508d671ddc37546698eee1aca2ffc7710bfd199e3b685fe880b1bfc202405b8cd2016a330c66700b5197e330805a8cab197c02d40118caa0042329c653002114c628f85308a67147c29952ff809a4bfa97ec04725f94bce29392f2a547011c95140af81ea02ba938c52324e1485601c9214a41b0134906524f8c6e493a903c637240d480631c9200a3e7095c8f951eb807247aa11fc04b047d0f3602683cc87a301341e843cb809a0f2a1e4c04d07910f3e02683cea30301348c042258076089227cc63709f113de31b84f689fb18dc27e44f58c6e13d227dc63709f502d601b80b4816300dc058420d8a5208321cec527073904ae01c812a824f00e409340cf808e033a069c04701a515862928560963b00e458e414980920522068c04701a1032e02380ca819b011c06640b3806e02ca05bc037016d04a601c8128825b00e409645418a4615022a2c5230a89157e292855e8abb14942ae455b8a4a156a111c03b044508ae01d822a844f00ec1134229807608a21d9c03d07650ec601e83b0876b00f41da43b7807a0eda1b2c63906c90d9e31c836686d318e41b445438a46150a2a3c5230a8d498e31b9262a4df012c93751f1807a47c2328c65100214c3e0749212a61b024c2d5530b879a149c1cd8612a613184c08c9302a60f168c13f827d0c264c16241848500554c0e2d193028cff056401a867ea607168404c9252a603174c2a652ff87320f2a97ec09301994bee2dd8217051d4be629485a3044e0aba97bc3ff08aa1132718ce311ec2068c83552f5890a4bba979c3ed07e20e72978c19d034637ba977c4d709714bb69608025021e08fc1a352eb9ef2068c72552e9a07e3c84191905aa5cf3b4c8a3844922854b967f98f9b037a3a7a971c13b06814b8613592a786f64b823bed2a70ef94b862ed911ea443055c90952198c2e16dc31e51a79bce3c0235dc7690d754106201918e9ffb068467f4fe59fce3c4c0d08df69e2309ac8d34df59fca37d40d08f109e6b3ff479a819d2081447e31e8789a4321e2271ace3522511c363b4870c9c6b14b488f4dfb9eca38d40d1906e9bcf1d146fd81a11fd51d160ce81a31bcd1b8691086e08cff123433f44a5894a184a367c7450ed21b3a96fc625007200ec186833686db0b341b6474f823a484a385c74f0eea1c2a96ed26b10754b6e3b487448cc71dcc331805a8e231c4402d52d9849a484a96bc33b06854b5630b85b70a3e0cdc10785310c7a1d0e3a187750f014b4e25484ad03c11c960fb872509a11c8e39086858eee1a1233fd2d302461c8c3bc867ea5a70f7c26952d18d4e07e2967c15b242519e636587350cf14b360808132a5970bc41a792098db21b1a335d2090cd54b261ea92128edf1dd43b785fea58f1a8c338c7770ce14b160f987258e4a1dcc35352c38ef219aa960c04900960d0a95fc66b0ef21a1a388c6630ee61c42356c7730d59259e4b1896700f1065e0788078832b065c00f8194a57b463c30c8c08a57707a428e46e98dd21bc4399471d8eea1c72387c73d0e1d4ae607d8078a56f1bc437447518ed21d423c4c7890dc24ad632592b38bf20d5a958c1bb22894abe383877aa55b17ac17182d8a55711fc26f52a982f61382953c77f0e7148ce2909232a54b18a42e98648a54703bc06652638b42183427d525584f24942397c72f24a948b62e080a123c5462618a922c86d718e48c3836b23120c6c18e9262a5431a8c348c7770d214a7e35486658cca016a8c3c6390b5209f413f9186a53b1a9c36cc7730db14a6e91c864ea53318ac91e47298e521b7639a86dca52f04ec03c52958b9a19723afc5cd0c9116363af858ca4bf) (ReplayFast.packedGroup 6 0x9f41b24ff98a8e097c29f4e0b9ff2382c0d08f28a84b170c1d68546a847171c159542182d247aa9c1d3830c254d3e07c934ea83f012402381e2a83b062c91f941b8316506493e523f8c2248faa0cc5a904fa09fc3b44705874a1c12a0bc40909e91e963d289bca7ff16fc91249b1a70226c2983c163029113c630884e709e2461c93e52d18c76486c90e47a58f4a26fa92fc7830e2e17a291fc4fd081e497a911c481096926e6a08877a86d713c41b549ab8cc64b424cbd279031616a493e47a98b62488a3d2c9b727fe1ea43d2923f0bee17e4314862b137626cc29283150b6249043c187810ef61e1496d86cd2512196c9a38997260e188c31289b9135626c410b85310a660ca419285690ad60474246921308ce145a983c3150f4e1eac31c91b3260e120493e89b502de137aa0ac18b06cd504e11d802aa8234634952540f8812493a92bc27324ad08863138221281b0dd4199540b847e0cfaa04c18b2325501e07082ed01461d1e96186c48917045c24547058a5e105c38287468457097c11554058ae618d2a01d21b09bd50061348356a7ff18644d853fd8ac60b8c2f553fb8442171415647418e821d922bdc5c3087a111429f80f70af615e403c46bf8d7e19229fcc30d23a94d9e31c9366a7ef11cc6414139804a007c09c93288dfb0c8c10c411182260444309467b8dfa19ea9fac5df05b14fce0b284ad02914fc62c7859d0881111e2238595087d10a621d84290b554fbe090834927db1b7434153eb82ce049a9f4c2d526e508c62a582308aa7154c1e553e782060674091468f8dfa1a3a377c04500823f52177c6610d960bba337c6ef0cdd4f962188476a7c703dc23a53738b8e4dca9f0c07700de11d29efd3b7024e4f763129202a76b16c49da53db87b6198a9ecc30d067d10ce2ef823d0ab9109621284330b554f5e08a808906c206629eac1150c254f4e1868612a7a3081c11353cf8212049a9e6c33d0c254f2e29c83b4a79302240584673a58619ca9e3c39507614f1618c802a818301f406053c3820a060409986890d254f0604380eb01994ad68c6870725694efe3078342a77b192c8d6d1ad06ad4eee12e8226a76b491431d53a9810e46f29d1cf3b1e520a246e553a181b60364824539b81ce03747495361806200d40198f2ca6bb0f7c1f383e322b915c633086f30ae14d0682590f90a2a43ca994d305096d4b6630d9328a477184425b5215853e089243fc50309d621fc9da836f06e248546438c4918be2c4c30c862b0b7e4d841bf93a8a42b485496c81e924aa48ea96cd215143a269c315939b2479485651e81e918a64d04636487f8a0613ac43f8c8723260dbc1b892d890ff140c27384eb276a0e241b7887f06e20e1c1b78a3d18a62e9c9d18b1f27424d740f4811f0f021a740d686cd242a09e493e8301063a0ca409593b985123c4a90ac37106de30cc4be89790c7206bc5b280bb062a494413f930701a648528d9c63923654ede0b4812c860b05ac26c807103fd0846182821106514ea692a8b5ca4774ea49ae923b270d4ea65a3933716a14b665ce8b1323761dec8c6925104f24e1c5ae487fa6ba18fc3bd918d24a209e49db93a9270e2d1c441887f167e176496c53a996fe4ea459353b794064ea44de53b58a0613ac8c953b38982047c9d8c47b0925485618a8b1f174e25e43aa8623068247cc645813f242a085c72a53af81da03429d6c08903254eae2ed864aa75317641bf864e9d3306f474c43278d9a0c9a9d3c11f064d1c6e38d927ea74b093c33253a18f0a18e418a92510b464e8430953a398a64e7c58f53a18c2a18fa9cfc619236d4e76260851aa7370c542ed89bd273309e493e5397823e12529c9c66527254e562ed8b5ca7271c9c2674347847a0d1a9c8c10f02911db63b6823f0042064a3c9c7930f0a46c29c7cbbf08aa2eca9c6c11f03554e2e08f8a3ca713085c30f8530a70f0dfc2ed864ea70b0c3498053838c5e156a9a3c371268d4e0630c863ea6ff0c5c11f537d8b0a0d729bdc5850c810d7e1bc826b0e664adc1af5379861a0cca9bbc26f05b94dd63138612a6e709bc2d5537182f60d729b7c45308814db610b832495e316f45784b198b6e16fc58c536b82e64da623e84dea6cf0c3c9839200a6cb0d8430953638c364642989c62726254d8631d92390c994d7e313853e980716f4601535d8c3618645c5535b8c3618f29acc5bf051d2bc62df8af0a6af09fc1b4535584f2466a9a9c61b0c7d199e333877aa53f4a7c0f8527f88f649fa9a8c5a905614d3e0798440a68b01bc03981fea413158c2a042f3a4120bca153c2a70b554bde2ec873b08aa4d1497b534d84424d2e2e28546a693170c1da47758c32464490d8774a35f0df48d7534784e60d929a2c1bb0a394d0e1878612a5b307a430c811f0c7e1e043bd87850d9a463434e865b0c9206b428d92bb0bf2038c26484cb064e4b6419453418c32130431f87118efa146a235c71108d54cfe04880d2a67b09cc8cd533b811646f2999c47d26654ce63c2869d03514cde30c862b09824cd428d519b86de48022c3c397076113768cd84dd0b06161c91253338c324af48cd84dd0f1a4cca99ac7390e6e195c8c69198a667161c32453318ac60ee42ad532f8e62137a996c5df0ab54cae1038222a653047c24a93278c7a4c9638c8784a6470e541e45321a322))) (q (q (ReplayFast.packedGroup 6 0x33d2a69c0ef29a508c612482308dfb093437e553d87de55daa64c25f2ae552e6205953ca90f1644a6453a1833e52e22a9c3ef0aa5030606b80c0a42b097490a539b81ba4e8258cc0e927352bc62d88af08eb716c458c47578c521d6a361c14d0ead0bc606d82f1290e1b0a4d6c7a5135953a604394e8ab0b059c9e7543387d250caa4dc0eb29354d361f894768c4f189c9a6520d87d248328f9c03b23e555861899560ab07068c7a15581a56e1e1c31f46e98dd20d72abfc5b1189108861868220aafb09741115531876254c41da557b87c603a432a557981ee02da9afc22326be0892986c6230a81482e07780cf24164c32337c66f0751504e0259412aaef155c1e5557581e2075c97a55738a72089aab8d1f32856189c1d7556f80120e9aab6c0f52a8155ae077931caad303dc21893c8aacf06cca6753cb844a00a49e555658b1e167c1564ba38d921aa2130c0f1019d025e1308ba2812b025c04a85aaaac703ec13082feaac30c44015555f8ed2063401544cd899a0e9a9a1c6392685105e1ff8416aabb490c2f6540d861a503216fc3eb07950b5e16f859f05ad556e29085cb0eb955662b98432aaaf09bc17a943b05611e563ca864eaaab188c31a55538c364892aa8c4f909f61204289554f861e0dbc980553baa7610f2aa6c48909e9552e9a48442887f10fc22185c3286555263c192db0a65551e07692f4821b059c09393cf021a13eaaa2c6050681550e0799541811246f2a0dc61109e2506aa9fc5b126b554f60558275013145ce7719173089245b2a9dc5c7237a111aa9cc4fb039613d23bcc50b0ef154de332872709a154d61a69533aa0604c2a78c0e729e14f5608b93d4814b01f406b80a4aa63170c2a0552f840208baa96c03507ba1992a95c01b002a05a41fa8078a90b5214052552987da01e205fc085017d549e0e781feaa4b13ac28054a981ee52a2a91c0f1019954863188110aa3f0c8c1a842b58646536a155c2ab0b2e0ad2a8ec31f069150c618c8612899b50c4266551b87d60f22a8cc4eb0a050fce1f983b4aa2f0fbc1e6551581da0332a1bc223286e089aa89c3ef0791544607980b0aa1f03cc8de5375861a4dd2a86c3f109b1542e07184150149542603f80a4aa0f054412a950582620d3ca81c6dd0d1954060888148a53b07c494e834ea9ff0fb41e454fd810e03ac05854fb821253529edc04527b553e6009801900f147f68fe8126a9ef480c09354ef83aa53baa7ac12923fb47f490154f387ee11daa78c045006a0f544d553e782aa4f9a045c08b011a16aaa77c4ab29d553b61fa8165095613629e5c3f3279550ae12b942a817f112405f54bf806252faa75c165272153a607591bca9cf00dc0798078a9cb0fd423b42cd859a0b442d554e3893604ca14ac10306460482146c28d0b0a0a52a70c3ef0aae4bfaa6fc0432421537636e8348822712bc0898148a9b709341a454d9879e0f4403894d78046033aa6ac169024d28e60388a38a85b0394a16520b81220b34067412383e6482c091532387d24c8a5d1c0fb1745534e167823f0042033aa68c03507be1992a67c08501791d163a28dcaa99b168c2918529299202c403780f5044e0ab2a2bc08f24a5343ea2b8a2a9a1b343c28a8d0ca993168ca6454ada95a358aa65c0d91981532615993bb0561531e2f38d24a98b05340808130a94b52946ca83dd1b4d530e0078218a98305740aa8cdea97f19943408122819703ac04380caa907520c0f854bd9a0e067c6504d698a2a35a2a5dc01f024d52e606f94b780fe028a9ddc5230a524eea679c13319e552c6a588334a96b183c19f54b38c1e52c61a094af82c2041c09354ad99ae0c8c69c54ab9af214546bd54a9886202c2a53c035006634f2a52c3e507c23632a51ccd7033a341a654c0df01ce32a2a50c031006a336aa4fcca10346335aa4ec01900ba02c2a4dc087019d0bbe2f382ee9a8f351c6b082451a9d351e12982491a8d51ce1f694729b5734bc6d285151b55526666f851519b9525e691819d1a155256692819d1a19524e0ce867f820619faa48cda10bce357267ac14f02aa33d458e8cdea91f071c1a0548d82ce04b2a45c69d0dcd5226084812aa90f19c405e54858cd607caa41c6a30d0a04c2a40cd051a020c8c664547f829e04ca3bfc0e50efd51f6022804119e136a66948da10a2a36a2a28c60f28a151ee291852904be089aa3ccd23091a349aa3bc5230a4e0ed2a3ac6f30cc151ce292852709520f32177c2bf05dd1ece96180a28f5f1ebc3d980788f571e9c3d58078a8e3058c1a0546f8c1e4b02a23c039288d51b63078340a8d7351467283231ae151a61198262a8cf148c29289910aca263aa32c5230a4a274c4e88565139d518ea2689c6a8c3148c292806300c215f2a2fccad03463382a2ed4450c69516e12d93bea8b334dc2968d66a8af28b42b28a2ea7cb03dc9f2542d8cc650b2a2ac15d26374c6c176545386760b62a28c1450685513e0c4818524a5513668f8d190646332aa25cd991b56126c67c544984b208faa23c1090112494aa22c5230a4a01d4039857ca887100c270544187ee50fe07d84748e530d3c39484cea87b198436e91e6a877163c2cb82dca8730ceca1594378b8a14faa1ac36f232550ce1ca83b4a8631bd4393542f8962184aa16c6a703ed50ae1018222a8530c541a054278636) (ReplayFast.packedGroup 6 0x16c43af878d0cae5aa28e4c45b0b62145c3be863a97af158c9c44b6d977a5a9c5f496af0f021dec37c9289231a19248e485f70bde2f5c0a3963723fe279425f8b6d23b62f1ab57cbc72d5b19142d88be6ad5748e493956a98c8a2f1ab53cbe90bb22ef2b52c021004a0662b51c07d01795a86150956cad3f184c9ea84ed03315a7614e942a8e33059c8f546d18e321b42b32d1bb042e59943c0521d88fe4872b4dc5632d335654b4bc7432431510e0bc9442a3730df48dc4b7d8c1e2df2b03c3e12c0d57662e195d88273017c09c53fb86ea4fea2a8c6290aa1563e18b958ea71316ec9c454df8066537a3b0c2f50ec15a562dc9694a5d74bac84645818b024d6ab4ac3a52d215a4e3c187032d23115420b568f8e2e5a362e7845b0bd15a2e2e585e8ad1309ac1ab44398b6610e2b43c39507655a1622d85ecad0711842d985ecad0317342f447478e8e0bb28efc6370a4a177c8ef567f974607c2b3ec203299157e62de95f8acf71674222567981ca4a7a3b0c26f0559022e0458760acef116c28b56758bbe1572b39c5cd0bb22a82b38c5a705b959be2e1925b00560eb421e55c384ce0b94ae1566d8a1213d21acc17106b159ae0bc8abaacd348e490c56678dc20d5ab32c6cd06491586ad98560acc701b417f5661823e3de2b2fc5cd0bb2309a193c3270f014fee17a93faa6630ffc2f4933108954ff691c91c2a40f120427e965f240d09de13b93fcacbf1024284475d84d61d729fdc26f27f54a36a44812b063a0d9a926c26907fe4a3238cc7190925471695591c5249959762e6924c868747cc1a1551181125442b2dc30306511b3e10b93890d9e0ca2b2cc2891e75522ea4581aaa77b0dec2ed826b2779595e24091b2acab02540c8565383664a7ab28c303173d593e13d82e08ebb17741ff875cabef100cafb44058b3e0ac2008c0110809593611b833eac9718449e2840d09f959263c086f90925591e11089a0ac8b171cb21c2f5055d5646ac6959109e915462e98550a54f52247ab526584d216fc9534c09a4ca195c60495aaac83468ca13823e8ecf495c18a836f23fe0cfca578766a42f485c31f543d84a250f2b1fc3030cce4d6aad6c26f05ea56b2b1ec5af0b19534e12c94d2aae70de4ab9563b84b20bfab1cc75b0c752df6300852323e60cca5bbcb7d16ed58de24081470a1612dab1ac11f14614f1618b93c496fb2e7422b8b7cab3327c41d28a2a865b0cb43094339807600e419c416182c25662b19d0471f5606dc75a563183164e62b17c18b24a958b63c6864aac574864515562983c2077404780ceab035604788562780fa035c0535625831e06349295623a59a4102b10c3630b552f7690c8bdcac3f0254ae8561d80ba00aa930d5a5046e4982b0dc203055d58662048442ac2f18fc369c6d30f0d58562d08612ac270f9ca9b561196ae08f463c55c98c3211ecae4560f8ac65822b06c17b02e228a2106c5e722a108160108317041a08dc102859d2b49582ea5791fea7fb08e49fe56098c4a18d2b03c52d07513fe63118ff8ac0b180c31a56038342380ab00c18b24a157fe3028634abfb158cafdc5c3261957e61ff858cabef17742c655f58ac610caaf9c5a9055d1ade11786b70d1557c603b823eabdf05bc92a55ed840608faaf5c30f06e64c4aaf4c5c50a8507ce96381f2a90b01fc06f819f2909579e2e1853eabcb00c401a8494abc7170c2a155c98a425722901d2030255578622b8416a6f318949bc55df891a422294bc1df03ba031c94b55dd845a15322ffc7190bfd1d9e3b38330abb7120430955d980520eb47fc55cf8b9e573a3a2c19f0e89575e0448198880305e420055d58d3e069aae9c4151ee157469ea8198ab9f115c2f447418e8217a2ae6c19d201d572e0bc8ac2ab9318b43b743b187e20ec221fc44707d210faae3c03b006e0aaaae2c023004e0642ae1c0a10b820a42ae0cf571c52068c830528d8b821632272c47d09c910e62e7928c884f109c21c85aa880311f420055bfa01e41640cf8e1e8803100427155bd811602c2abdc6712af556ee07a80b6a4b317442f546ff80464962234c05b0dfe11a2adcc5410a8a0fa41ca85c3076156de8258f41033a4022adac72b0ad956ce02683c7005556c607b9540ab5f05940a455ad847a4fd2ad5c47d09c556a6024804703c14a3e94785a909f14e2e9c58ba6ab4f18441b084faa52318e493e861327aa063c94855a585b24a8c17055a380460332938d271047d50660398127066d48fea0c923f24f93fe62a38ff904454c5698a855aab430c5492a818f090e0cfc11b802aab3f022405a559d847a0cfa9fec5df05b24ff42ae559b8ac617aa900c279240156660838148ab2f083caca420d84ee08dc10655958b6e185c298559389ee13e42449591881e00aaac7c23b04195636243840d09e9562e13392faa55b177c219823d0ac64ab2a89d1832a2610caac4d1bb24724e1aac3c26705ca46ec97d95778d7a1e1aab9d35b255e3c42a00c30328011ca60af87288af7188c2bd44cd87be1332091c155024554d60a89534a70714949c153ef82ae4fba985c04d2615536e0a794daa86349bca1854cd8b22533209cc06702710dae273836a8ee316443b842c78ba20b1a0fac03103e91d9e12b8766aae300ecab8429582ae0a5205fc0dd017d4dd62919374a9c7054ca714cf582ba)) (q (ReplayFast.packedGroup 6 0x149c5d2c60107e618d24b0c3750449085625f94570c1e180410a896129664b524b2c5cb0b9e30c24b0c215097e515c06285b10b42183c29185910a4a14a43008c89146e172c31a8c810c821e0c3c287170d3a17a422984610a2a301c220809b035a046c980833706ea5bd210ac523042a28dc25f9457018a183ca2485231742186c2928c890b9625944b085b1189a047c31e8ce519b6334c3c1947b07be057c38b8ccd049a17a464084672425085625f9457018a180430b94910c6a2e9410a95950e8648aa5d2c4bf28ae180431a946d163a3584a228617018a16c43078525173e2e945c685cb0c8a13043c18b9725b61c5c8ea852f0bd207fc246851519950856a368b1d097e183c2918525042a085ca56838707120cfca26825b24de33d42be82b707ee531c1918d6926cd531e6698cd1069e0394b6754918c1e148ca2cc33b067d515e30085630c69512658e8340a61f0c0c19252c999a212346ab4d6384b649ba6b0c5230a4a3466038806f0af9323629285272dc12df630b93b492ef183c167833e853b148c294829d04ba089238fc5990b4651b40e682dc8baf52446d945679a66531c68e42f7842e2c7a062cb7d018a175c17b8523191625dc4bd8525191a358c6908d531b0209540ad80e50ace484a17bc71f018a148c645860f0a52180417b82f5044a2c7c19997228e3f149430785290e37512419f46c1a4de0cfa2ebc5a3018a46945f58b7d0c1e5c8419f838d04b60bd493740c58a4a148c0628b7d12ee25ec2cc85a30c1e0d0419f825b0c660e1c2be926f190e0f4c1fb82dd1b56076456b84a11a4e347468f8d2502be153e128930e894307a451e40c5870603142918c8b0a4a32343078341025e13546438c6d18a64864316871a8707180431a42c5821e515a062c97d12f2149464685990c1e14a429384bf058a52d4116926f068204bc0b2807905f203140158145186631b43169233077a1c7c25042c982e228f2162c24116fa148c645897712f61494646860f067e08b4119825704b22d942eb8c870b6e185c90c878325b61b043a8854f0ace0b24162947728b10b262918c8b1a3214b4a3b8d22858b056c909834f03d6036407286d5058a0b24359826b0705153e6b88d331ac214bc2a7815b01ca4b225bec38916f95c9607682dcae43158c2918c8b0a522c7cb7a85bb26f22e9c30f94ad0606046c3674b7d8a46322c307838b06820cfcb908b1f23e62df4b91cd39042e2e9ab90c5a30a46164429482ad23de089cb8fd4af270942ae19190aaac6b0fd423a538ba716314a8dad1b510b94d9eb1a8c4a8673189419c9366ae3b12e41dc9234832f0fd40cb571b8b6249aa91ad2a5246a1542b8cc6650d1604dab1ad635173d08ee014823b079559862819660a36b019c0328039007601ac3f188b512ce46d449157178b8a15cc9864327864e18f2b8ad3c50c255c4e8bb8ee5089245c2a0bc481282d5c46031805f09b15a3e2db92a50aca5a3c3c8570f836e41ec2249082ab2756344b79592ae1b4d4cb85c6d306515b0e18796c2ae13012402684bcae0f05849c24997862a265ab82c3a525b15c0e1c382ae9c730e9471c5701862e184aa94c04d2a5157de2ec923ca597094496545fb862a5672165c5fb2bed0b16165858905895bfe134837b2dfb176c325537da6fa4d6ab7dc61125c55bde3c6865726a55b267a7905f0346388ab33c1b31da5522ea45835cac7b0c0c30d96668dcb1b943c196f72dbd48ce3169232ac2b18dcb0a84fca35b147cb1e46e18dc20d722c1c26b2d91108607b94f2883310842c18418811718dc045511fa5b64e22325d11f0c9617d48d6464b8c9617bc88f56f98b7e09a4373878502f218f42fa835ca48f16e492356f78bea18f2b7ac25f044909f618d827d24f95bce18a862506de0cca919c5d524655bc63149224addf10341ce56ed8c564892b75c621023e0ca2b74c0890055576e31b95daadcf0b6417c813f06891c2e2a8870b08a150660ee808f03c11a3e12b9418877f0efc3478130adcb07a49ce537184960bb436386ad0cc6001c10c52a9a552162c0bd93712dc717f426f56e187de0f2ab6fc17106b95b762db9622adb716dcb4b852eaa8f0724aa34ee3a1164ebc77156d98316472ab6bc29301c20a3ab6ac24d2b295376a6e851d01ca037c14854dd81d2038c148468da9ba1a32b69c40912de493ab68c5d90bb62caab67c6db0d920bb2b66c1790e5d5b2e2db8644a76313049d845198882114c28c56c986f20d6a71cc0a11c714ace327864d0b124acab62c47b2d895b1e3c893869c6b38d485356c58982123a357c6af0db55b0e1b79414ad8359a432456bf8c0a4752925c5af074a492c93956bd8c564ccab5dc37b0c9d5ae62e6864ead6f1df49ce56b588b619143be91cea497492caf0568b8aca5a2a914c6e30cae48a41ad4773a5121c1c3b956b38b621912b58c40909f95abe2208508ad5b1dec9c056a98c0a56723c4c5db04d60dec3c49380ad4f1e049c05475808a010c2a84be7806200d424b47118e224e025efc78d0cae4e025e3c9b927012ef62d88b6d8c761dec8c6875e951751d42b749e5978e2f7c4f296ad0f0a196c28e8bdf17ce116c5de49e597be2db44f28a8aa5db023c97651db87da0f324f2c1e913c92fa60478190979f0e247f9419b821e023c0cd4b6d97d22db45e7862b17ce) (ReplayFast.packedGroup 6 0x13ac685810d29aa4fac691819f194a10c407b94f30c6904366c9897309d6342c057801f295232940cf9478815f25cc6c9800b19b614942938d8d015e348c0b3810d09d6342c93780f303fe549c0d781d10a1633bc1e88cbf020a362c05f86750d12538c6c793eb276e35dc00f930386ea46f2937c10d1ffb16842c896ae821b002c66d80af1a4625cc2d0810c815f36446c9897309d6342c6bb8ffd033e32946c6800b19b602bc6c783e3070608646abc15d021204146ab84d10e4651fa6abc5250a4e126424d95171b1502be0058cdb28e618cca5794d5276e3654a528d6719de51f400f832f04aa056c08480af294e50b46ab4ffd9b1a039c0058cdb0a2a07b46c794730c6652bc9db8d95294a359ca3e831f065e0954a5392109b070b041784d4988621422084c00b19b606c40db8d0b021232fa083c10724a534f6a5d91bc92ef076425c49738a06364238fc01f27d50bbe03993ce8213011c08442db82ce00e402481072606073407681fe843352bc677400b9b260b6c0058219292e54646c8421985de183c10c8683a68a0d2419f42199b061c7c652821905de355c6b381570c1e06bc19f834123ce1a0c0e686d51a1632fc33880db0582533a38fc2db00160bbc0d08d0b0346348ca5a86838c1e0d24a479344869316642d1926f2e4a183ca38871e85df0b6c00582ef194a068c9dd42ef87160b6c0059449292d0b6e6b3811b04a209346ab83351a79002e005946c8433359c2918529063e0c8c69e8d77054a08a2005cd6702ae1a0c36d800b2a3e34f2007c5290a4e00dcb74400b869236349b3803112e6359c0ab800f197e00fc32f92c30d061a04024811b0b32168c29185290a4e00ec19a8d5704320c7c09080ff0016040c0158d0b0112329405182812dea47cc6ca8d4905b6179c15f89bc8433046c19a8d57007e359c0ab80310a4614a419d947b045235246ca828105dd003e1a48d8d26ce1a0c34089730092359c0ab80310a4614a44bb8d57001e34f401d82c51a16040c090831f067651ec1148d771a92365414082a51ffa329496194c6801f1a0c34089771aae0d246c6936712e601246b3815700620c8c14a81211a16001400782c50cbe00dc3558ca5051208624bbcd6702360cd469e82951a16074c4bb956aa7770e2c691468386924eec34152c984b20b3c937468380620d246c689731ace055c33280431a9200146b385230d060cec69e83230f6125ce1e983e307ae25cc6c74683863e4fba1a4d4571a16040c6b38349063e52ac9f74349a8ae342c0818d6702ae4b2409086830dba52ac1a454c780fe038405152c9a8ae342c6b394ab02ae046c01885230a4a14a429383231a7a35dc19a822728f608a41528d5700ee36541408ca501c252dc964866ca8af515ca3ccd23071235daa2bd47901b2515aa55c5230a4a090412a8d9507ee15f2a3ccd6702ae51e46b386a7295634f4a96831f298d54b66b3811b066a355c12881570062148c29285290a4e51ec1138d9500ee4b269ed92c8a98f359c08d94ab1a7a0cd46ab82510d4e1b640ab8348a9571a9c36c82b582ae0ad2a48c5230a525bd41ba947aa8f307c46c181bb28af364caba8cbea8935a846bb53bb9b1a4d9e07480dd01c6355c65f8ca51b0a35da964c3cb1b1546560e9931c9ffb010c124865e92e725cc6c543358c1e180414e83352775361604380ae9ac70394b3f82ec99d316642d182dd1ac532f606c80e5197932de67481b1036632da674cce9037a32ea084c0390a52149c0478109005535a62d885b719153596b0695cb13290c9e0ce83269ab733b467e854b19e134ee2db86172a92486269ac5250a4e0f2a655cca5195612346494d33a8f2332a68dc183030e494a682d2c91ab50bde64582f7174d327e64f8cc98346067c6644d01994235dc20a8d7899eb14a429380652c39337e15f8d1a99b3339c65c81b719fd334e12d823e999b340468182891929327e7fe8cca991309341288d34986334ec6b2832319b130b6307860129660cd2603d1f3067d25ce2928527095a0f323b2d4ab1a411c7e38f81fe8a5f4e2458a421586464fba062c21512e651b460380c50c6652bc6b585630c1e180496a8cdf28f62e7c1918d40818b25cc31980c5180e25cca368d61288a158ca3782150b6214946b58c3103fe349c0ad852f14761f943f089950b9607ac3b285e90bd611948cb47658eca195cb658a128a5f07fc69386170b6214940f4921915aa1e0c2e592db0e2e4ed42978251185930c630785230a4a06bc19f81411b0a096c937857d056e01ac1fb838524a63674376807b0192119c33b80bd198530b629281ff1a4e07b40f481ef069e209456a86db0b9654b42f44c0792e63584a228215018a16c42918a37190219043c18751185a2b440ff81e90c66349a4b9d4b30c1e0d040628c07186208542d8852312e6320432087830f0a1d4432d8c2d232a2b42616c5250a46322430791d5067e319c1169233185925ce0628c07186251bc10a85250aca15a42b5897112ea32144b992190f0a196c8ca8ad50282494c28d81ed03de484c669819d034634140448c9e9863148c2928a3b0aca28da603c6010c1e148c6038a3728da52bc96a89d528b251aa603d46f0c1e301c6998341186252bc6724c318a52149c0ce81a31a2e32cc044810f006e00aa603c3891b01085610a84bf0a46)))) (q (q (q (ReplayFast.packedGroup 6 0x16a42ce82e08167010c01f86ef1f4e39dc11d80b30a76377c35b83e90b8647cc1e48fa31fc611c47d7828910b2212c151852d1fb210b47e7447181de58ea1f4c03f1cee1bbc1f48fd901e211c21f4c3e91fc60a8c38543e987d21adc29d8ddf016608ec01f8e7700863e9c12d85350a6e3f3c7d1841510720a247d780ef05fd1c2e35b853b1bbe216447a80a10fb90fa635b853b1bbe010c7d386ef23e60f247d18fe30546257c47a852d07d25a1c7e746b78a76377c11d80431f4e1bbc2e385c507923f8c35b83eb07d23f6415188f48d6f08ec2e285c7007e39dc37796871f9e1adc37780431f4e08ec2e283c91fc6171c29d8ddf05461ad620a88f48a7702cc01f949b1ced0f2612d83ef0aae15f2059c03f1cee02cc6ef80eb079102ce05982811f7e00fc73b80431f4e0b3c7d7823b00120014028805500a60a247d1942b23e60c7c197852b0a763edc77a8fcf23ce4fbc36b80a1263d0f260598281007e4ea473b40b39f7e08ec01f8e770d6a377c075808705520f2405946b5807e39dc0218fa7059e3ebc15b8003009e014c17686c52586029c37783e9082200fc73b86b50d6f3f64078846e8d6b0fa42088415278e3f3a1f4c3eb07d23f6420a8fce8793010c7d3823d047601142e3885f246a214a1e2cba303ed08ee01f8e7700863e9c3778cfb19f20f14038823b05a60b5435b85aa84771ad47e4803f1cee0f140788fd900de01c40218fa70dde33ec11d823f0aae47dc7f1809307320a8c44180d3079225ec1bd928b11ad1ad601f8e77078a03bc7d78fc901e23f640758ddf00de010c7d386ef19f2167c2d48209047e155c7f182a3110625ec1bd91ff11ae47b442c942b05123e8a1e2c03f1cee010c7d386ef19f60f1435a42a38546179c7d746b5819e008c0108091012647dcaf883ca878b00fc73b80431f4e1bbc67d8cf905a60b3c16a8faf0b5653847f186b50dde0e641fe890f0d6e0f14a8991808e0b060c18e9398878b00fc0218045078a25b44bd85d50e151adea70843325fd1ad637785e723ba3f6233ec67d019e156420580910b550a8e0218fa7007e39dc67c8cfb0dde16e40218fa7007e39dc167825901de0a8c17f447187d611c2151c2a31f7d19f607883eb29ae0f2a2dcc2cf29a61564905454b857e0bb21b6c1b1029e520a16dc9d905b627744f4862313b6278c9fe96ca85b7278430a82db2392279a16dc2db13ca27a431189db13c64a9491c96ca85b712fc4f486150c46276c4f196dd2d96277c3bd918d2c6e26149c396a913590a761918f5a846316e4382417d8a125ac4281412182ce07fa083c16b05b5015ea3680df00ae327465486931966036464792c919360164653854b0242011c16281068243002c29185250076256c2968c98820f037c02b8c95193a328414e805701be327406c8c8f2592326c64c800b19521a4c659852d00b2329c2a585230a4a328c0da8acd03b232c202bcc9d01ce015c5d28d851af1015e02b8c9d0d260e0a02bd46d01b2015ca768cc680af015cab495751b5d015e0238037010e494c64e92c90d2614a42919215009e035430786b72546033c15b836d00ae01640a080ff00161684306852519ce33ac6768cf11ab652a4100838f0462279427d817d0d690166292852705bd015e64e808701aa033c15b86b7008e00dc92980ff25921a4c2948523242a015c02c8cfd1a9e345c6a2810719ca067463981210cfa19a4a974c738a52148c90a946a82fb002c01a85230a4a0804296865302fa31ca349c3f70d251ade64e8087008e00dc92985290a46485407f94a9193a4b2402b805901aa350c6a58d11040206c406782b70d6e04c264ec0e501ce32f464e8d59010e52a46ae4d6787b619926abc65f258634d60cf95089a470674685c103297d33be29185250af9336e5038a0f077a27e265fcd11033a3382083c049020d2e8e5d182ec993b039406f8c9c994b056c6b541f3836607ccab34ba581ce532a4b9c4bf0c691a56197947a85e301f417846938a4614948c2449588f61252005c00b0a46149c9a68ba48ce7073ca3643fb871235f210ccda508923662086c6172db5003e024810f001d04260b581fe817f03cc0ff40af8ce6028a005cd930016336c292852712e6136c0578d9109d6342c0848d2302ce086408681af03a2073c1e88cbf19de362c042810503021a4c34a86890cee538c05f8d8f1b1a0b6e1fa84d8821b08640058cdb0212348c0b38d9312e636442758d0b015e07fc617816101f203b469a810c8433002c66d81091a46059c6c989731b2213ac68580af0a1607fc61780f301f203b469a82db021b363465f8d8b19de11240de89868213002c66d8219021a363c0ae8d9312e636442758d0b015e136c0848d5707f634d46c5849b142e4f0c28a807b00fe3634a548ca49aaf136c24c8d772786021465f43fb821a0fec1fb838287f70f4c0868d8f1b2625cc6c884eb1a1614942938d8d0a2a355c1e883fa821b364c4b98d9109d6342c057800b19b605a4a578cef029e04240868cbf1aee359c26c4d7789b6126428593c3278201fc6524d678016336ca578cef02124edc18f94d501fe0fe46ca8d6704aa54d2086c00b19b63644a6a80ff295e33bc6c994731b1605a44b984eb1a1602bc26d808503024f0c34a84990cee136405f83f51b1902be6c880af12e6364c0058cdb0c02) (ReplayFast.packedGroup 6 0x3430c8065007200f403580a109fe086c23780a71ee2456c246932111e5086e050800d123a23fc3ba88de814f0054006891d0c32115447496dd10b1028600a800d123a186420888590b6e2504b11890c802b00340328037007a01ac23a801500ca01ac23a800d123a5acc3c2865b0b6200f427f80a1128a11848ad848d0a2d0286006891d0c3223a4b1188de802b140c223400da5be028448e8619002a48ac204877b231a1e0c38b80150b621adc2e6800d123a00dc01e92a5014e10cc95685630b2e4dbc2f440a78fae047c45540a1923a186435b801524561dec8c685b10b9a00dc01d850925be0284140826f05460dc4b2185952b5a24b4952864f0ef227941be88148143247428486190d6e005491587830e2e16c42e6800d007600f404087d30c4615142b185e908c2228c08f87ce81031edc08f888e802b003448e92df12c5004e1d28742801b1e6c00683530026005496f80130f360ea41438283042e1adc00685cd0b7e09a4325837d01020a041a9803906ee1fd42858f5881030034009879b123a1adc040939f07521dec143918d0506085c96f895a81030d4c00ad2df05020ddc0508859042e22c2009c91d006e00ec040826f05460dd4b2185ad0b8e004c00a89310e8a1f6c47988b108f65c1200ac03b006e09bcb2185ad123a1864496922a802700ec01b826f2c86171c2ca84812cda00ec0068353006e09bcb2185c70b2a0054009850b0a120644aa84081801a0d4c48e86190d6e00e442b85b124561dec8c6870725be24b4959837706fa3d6428587e8801b1bdc04088570dee02040328037007a01ac14388370812003423a8440801b1bdc3cd8081050e20dc0068039007a086c2968f69085e211c0538f668437247430c86b70dee48ac3c18717010216c4b408847014f116c41d4081806e00ec13782a306e2590c2e38287117500363a285b10d6e1e6c31b891d0c320adc01c8037007a48ac3c1877b0e2e00346498dd50a12102404080a71bb25a0431784530a8e4fc49b98848814f00dc01c874500ca01ac2f384751ba102063a285b10d6e173401c8037007600f46e385eb05ea158c42486230a8900368c685cd0d5a17ac2f683e5049e038c00680a70cda1bc4952856c801b093c00680810106086caad95b50d611ab612580e105da1b1c36286ad2586086c00680a68e8b24ac311895c8def1e6c37b8745042e0a1c42c40a1807200dc6e580a10fb521664ae88f30f5f188c2a3474591624d5446a46f785021e6c14383a90506085c37b92df123a186491587850cb61e0437c828700ce0194034806b06ee223c3d788a308124ec444c92790fea4aec22d88908def1e6c14383a90506085c0338065007201a4035896b0f5e222c4518f170e8a07a40c587f4875300e401b8389071659646e5428780ca01ac208850908ee2512141c79b0d6e17342df891d0c3200e401b802d007a0a0c9158f511b963c5c66a878305120a1c06f87510e2e21642c683e1049e0e447a183a902b61bda141c79b007200dc1c389e305060a1c6e349e38d6e247430c922b0f061c5c35d879b070e278c2e685bf007200dc01e858d1746373c6e082911b920e44125815b069e1b5c37583a92c0e0f74b404ba38d6e247430c922b0f061c5c3a883870b7e00e4016803d05123cfc79c8f1310b20e44126815b01be0f84b0386f78dee1bac379865f28ea15b24f1c039006e32441448cce93bf1c1c8c6837d25651f2e7908f730a2a3dda3cdc91d00ce00e401d806b13be278c3cd850b09b23cbc3e584c10f9d1e6e4ef806700ca00e401d8ba31df21e6c0ff8f0f036a3caa5d1c9e3007200ec2758f3093bf00e401d8f3113be3be427589e3807200ec79949df807200ec01b8dc3033e3ca41c48f0e92db051c1a2496b807200ec1984547807600f42e1854692c722c408f87da90b317342f5470b807600f43854743a3761d0c8d04745807200dc42c8de71e2e00e401b8744925b1adc3c1877b0e2e4634952892d12c61734b2e884104de4ab24b1d5ad10ad24b635b892d2cba25aa4adc8b12cba226248ed2df0d6e22544ad883d23761e0c3bd92db231a4a9448e955908662f5c48c495ba5be225430d86b704de247c2e685b10c7a48943c186290e2e4ab448e492b807600f44ae85470b8a215a453c26f2c8920b6945892a8fa7019c0328037007a01a403587d3105a229c71c87ae8fa700e401d803d0fa60e9485a8f69042e047c3d047d3807200dc42487d30142047c6ea4945807200dc01e8dd52ba63da2491c2172d3123d62ec922491073c7470081a11fe1216601c8037234d214e0de8f9c90973fb474c8f94907318642d89622904716c4b5a47e39e3e580c7f947dda0ea577c78f46b78d6e1f8a385c62326951ade96f88b51246047c01b803b0d6e2174137964312a625e40328039007a01ac2e285c712c623e423b8461074a3d9a35bc28112464b7c45a93810f0a1a7408f806700ca00e401d89530e161adc41181ff03d206b478b8f0f070e4ee2385c95312f2019401c803700d623e423b84610142374235bd2df002e00f403486b7236a1bbe2e18ff88d6f248c96f93810ef64a241bb962f128a4104488453b85020dda29bcdcb1e2e067c780453582b63d1a238c5630a8a2462216c5b70b7e2122057c07d01ae02bcb5143e98c4a0c34aed42a385ea571a11dc04b008e)) (q (ReplayFast.packedGroup 6 0x1242033c6e7256e1cc43c3921f09c5019606e8449018500f630c92cd2b55003696f800c8077163c2cf82b2806f099415740138d761e0c320400d8102004c006806700ca01a4035888512f224442e8861b0b62254c23a845b006e23e41ff91910f061c5c2f682e5050e217446d870b04d646b44b34037802616c400688850ba200dc01d803d24561e0c38b85ed05c60b9442e85c7060d0a8e172958a850f004c006888505c60b9442e803700760a1a14ec5b12ae509ce0dd81c31f1d086e191903a8143158caf44081802622d202dc1a3033a378a01cc61f26d900b614e9106802f3cf470981a3208d005618193bc802700340328017007a01a402d85cd0b62004c10d827301020bfc050886d1052005443091bb0f061e0496d87170d9a00b4377887a805b00343cb8039005a00ec10b93890ad215ac15182eb06423ca41958389259e3c3a190c00d023e1e9a151c039006e00b401d85ed1c123c9484980e30e9d0286139801504e6004c10d805b0b9a0a8c17293b50ac60c84ac383250752104c050893b101e5af44164413807600f4af143a98026016c10d87a9270d0c96151805b0642561c2d885cd05ca004c10d827324561e0c38b85ed08a61ea401b803d081211042cb85c32c024e1c407432180b616c42e682a305ca004c10d827324561e0c38b85ed08a61ea401b803d0642227c20484410b2e4e1cb0087f48643225402d801304361ea413996bd11324a2c9c387f48547016c009821b0f52016c009827301020a8cb2e88408547004c139808125164e1c3f442738026086c02d85b104e60a8c19092e110610c86151801300b616c414188c306421024464821111790c8602d80130436173491587830e2e0c842d882a3064a0a0c46888c30b8e00340328037007600f422084530bd217b42b1856505c6279415785250b4e167c3da855d0ab6047c33e83a9058248dc2fb85f925b214b4b8643a9807200ec01e8e550a5a397a192c2a325be222c3c4889486431ebc00942a384e6003441482a30e1621ea151c00d05464b7c43042a3802609cc00688290b8e016c2d885cd006e00ec01e953f0f061c5c15196810bd6114c1718307abe61102151c00d10c6016ca9f877b0e0e0c0c00982731052171c01b803b05460d5c132970328450a8e006805b10c654fc3bd87070f021be43c18717002609cc41485c710da086c2d885cd006e00f41be87ef05460b8c2f68453088e1104204850285470c0c2e3800d00ce019401b803b00d201ac15782650f560d7408f817902de5c34439852d281e125443742738026086c02d85b10b9a0034016828104e61e5c436886304d24e7c3c1878125b61aec38b86cd25be218418182a305d20bac183887b042e4e242b483250e9e0ca2183c013002e00f437742a3801a00ec01e85eb25f6158caf1887a84e7004c10d805b0b62173401d803d24ca0b9496f888b0c7a561c3c188d10e2e170cacd85428437185430c86170a8e2462050c8952b0e2462040c037007609cc1b894228027016c183801301420dfc10d8619001a019401c803b00d20ea415187fd111e495c945883705fe239404082e5237618ac23d8ccf1e4a1e043b783211e710ea600a83068547016c1838013043649cc3c187170d7616c42e6800d00ca00f403482a324ae0bfc3d0826705ca17b41488413082a35542c642a380b60c1c009821b24e61e0c35d95c3060e0a8c92b8846843700ec47196f324ae225441e87c5237655dcae140a180b6086c050878d2d71028637186570141086e96f821b0f1a195c93993631129086eb5c805a80270c1c00a800d10da2194183886124ae086c414801310f50c1e151800d10ea016c2d88283119a0a8e02d85b10b9a003418382a30752219414188ba8753016c2e6830705460ea4032806b08ee0034033806908de4b7c430850908e21eaa237d2df00b6173418382a307520194035847708de222c28487b508e3047c4a2446f80b610b62d882828753016c2d8800d10da230c141c37b05050c1e2d8803b007a1e443c687170cae5acc47184612322491c2f4861508e10a8e02d800d2cba0a8c432886d10de49cc3c187850e1a196c183928b0fdd0c1e00692f710cd0a8e02d965d0b621734151891711ca49cc23087830e2e17b492b82e510810a8e9c3928b25be200c3fe9257043614243e9428786e20aaa02dc05b123d0a0e13596fc84231864b1140a1a5be0034432888f014e46ec45d9257106d016e050877b0e0e1e0436687830d764b6c00688810bb61e6430c802d002e01a496f88b1014e235492b88570b7e099c141851f042e4e248d092fb0b1a0a4cb6b825307460e840418755047e15242b787530e56016c08e832904220c1c3284283a5be22c442c80a10ef61c1c0068881014e235492b88570026257410dc00d002e00ec01e80690eaa08fc31185730a89029e1bd8f10814300344408619014e028442b40a7801a220401d926523762354b7988b08143495c3c488d4802b00e401d862506de4742006d2df001a247435b80150142029c9998842814f028400a86b70c52029c42840a1814200dc01d88a6814f029c35b95592b5a10b496e40a78d6e18a4006893f2b5a210a00ac015001a16fc053893723761dec944891d2082005448040a7801a1adc44f926b112102860508015123a1dd447540a1801a24dc00ac015123a) (ReplayFast.packedGroup 6 0x22ba380c6c50c42215a369c02f0062522a20fc377083e1e7c417885b235e1f9c9fc8855107e16262d892312cb9107e20f858904d22364314923c883f16fc01780330e0110663698375106a00bc01980350b7a19043c187030d76107c2c58293108a106442a4835805e00cc41a88b915e209a4380c84f0c811b4e01980310e021b4c2de86410f061e0438186cd0832234c45787d58c361f52369c8a11196186c9b186d30fa91c0644687011171215e23d85fe883300bc01a841890a302240c8475d806600c43ae484faaee0a4a20dc02f006a0ffc2d984570835204e11687548fab00cc018965a8a6716dcb4b85328833118420c45f18be2213c2df87d5005e00cc428863d0f061aec149826710fa09a44f287850d3a00c4af781aa8ebb1be436695e50bfa0ca22f8d25713ca17c40198035006234ec4ac93fb11521c0630d83032e1917c6483802f006600d443e881311e216f44a48d3b23c6256438087030f0646442f8861b0eba22a4af589e4902725c44b485b10b8e204c483887d0bba00d4005926b0bc224f431b840916c616ac4f2826506f6192a409c96910fa204c4b893870f1a195c42b4533806600d430b853290af48ac428c619123521260df81510f5e1e6ea8191e6832f0b043cd400d801a065a162c00d0589211e0068d1a90870034a944841801a5c5241ec00d247d20ee0069592906f0034b734831801a5b4a2b0c00d0ac120b6006966e90530034a0e4827801a4f1240ac00d12dd20460069590901f0034b254805801a56ca401c00d2b41200600692968fff003494847fd801a504a3fbc00d2ac11fd6006955e8fdf0034a0d4097801a025a3f4c00d289d13c600684f08af700342bd436b801a0daa3efc00d26511f6e006930485f3003417c4771801a1dc23ebc00d26111e2e006878a8fa700348c347cf801a496a3e2c00d24a51da600687688f8300348e9402b801a00aa03cc00d00f11eee31c863703291ede94d922a8f6b00341fa92b88f5f054409847538c4a1d4a2dcd2c90b71152e06d854a86db04141b64339861e0ce23d5c61b2cc91a3e312868e88df115c23747a987ee33ba3d3c1632a4d1e8629497008e8b18843a2479d8c323022121c2432a5d1e6e06c95668f33035cb5147978c4a4d0a3b5c62528190cce3128332816701040594753861a52c23a7c24b29bd1d2631292d48e8b0c0c9d3473f8c424e9a395c61b2b011c3e2d995e08e170cbcb4e46e784a250b21f9c39707e51b3e32b86e306064d6c2c283568d8b18849d946bd801a063c2ce92608d6f0034b1292628d6305c42c1449b8f524a921d9c7a92cb900760d98e748033006448a88270d7a00644ab891508b625f200cc6b10936007403186b70032204438587ff0766115440283a522b5006635886c50d9e102400c46cf8d9e126c35b805f00ba011c0ff87bb03d21b9c74f470b8d8a1024358801980ba006400e8063076a54ea367c49b0d6e115435ec0470e1d1ade3588801120a59a435b46b18d62200435b878d0cae4e0447d46b7809a4e1c952890b230621aa358c6cf0d7a126c35b86c5008e1ac4289870b0e1f1b9c76e470b88b622cc22d88f70902170cb0c91cb013605bc38581e926724d4a385c45b0fbd1b3e24d86b700be006c09488050d9e116c40f46f7adee4a92367c7f71ee2047c3ce46bd89361adc362804708aa1ac476e85130dce1fdc30d9321097e1b3a35bc6bd0d6e200445f91af0f811ade36286b70a460fa2373c04d008e012437b84490dce3f4a37bc04d008e01247eb86e7838613fa35ec49b00be017402680470dce1af447087ff03fe1eec0f4870b20f6112474f46bd8a461b1402380490dee20041f485130d791c2e02f805d008e01247eb8edd036e07fc84146f7893611541b7912e8dcf1b1402e80190b865864af591bc8d9f0134024848109711ade28986b089371b14481849b0a26120424d880b0c6e013400e804900c612e435b86cf23961b9ca3b83b50c4647ec00d8019062a0642373c40900ba0064a9d46cf808e0124477894f08ae3b740db8fd68d6f202c02f805d009a011c02481ff1d3e5c3c7cd449b9016126c36786b689371b9c02380491cee013476d805f00c61bbc49484d9093645ca377c04d0092120425e46c58a221b12373c04d009206dc7ea84491fb11b3e405804d0096011c1c592e705ae0dfc43c46c58d62011c02488010d7b3b947ef81c3229d1ade0268047210a3a84224907c8d63013402397128d5b5acc33ed2392cb90cde31283368cdb4b1426846518c4a2c7230fc70f0ed517ae0178d5683e703640f943ab871e0f541d545bb805e038c330456f805e035c32a4547896a12e40a385108a870d149bf834089ff450476884492289138e06f8d34892f0f741f29156892b00c40178dc0892305a49ef4477801a5894aed44718b9e1c5c3868457266111be1ff85cf0895104e1a79503026d0ea616082bf21990cae75c8ead057a3b42192c5b504ce0b94147428d813a0bac1464321989a085c30f85bb060609a419093890d9e1cfc3a487070d7a0d7414981a114250c8662685bb124a4d6c183c2690606085c30f85bb0f061e043bd92db0d761b3438391a1051e5b5c149930f06520d741f082510342055c68542b38046009c0cc42758b8e09d405582ae850f00cc9d2408182a604ca035c46108ae2eea034c4970be6))) (q (q (ReplayFast.packedGroup 6 0x184a498cf130bce3c8a496cf390bce3d322b7d0450bce4172060c56f0ce20302495c04500863e9248fd0a1049e4472460c0411181247648e900703863dfa48ec1c1037a3eaa48dc51521f51aae35584b8918300fc7334535915214d2445cf5f03723bc209bcecd026e39c20a6c15702aa05347c84467808e222a231c8bf118206ec0dc8e6488bb119c231845d17dd243648680df01ce385a486cdf701c6412206bc90d1d26035c6fb49199232246c07180dd1b6d246e6ff80d71d35246606f80e701b236ea48bd0f711d643ba48ac15b029e3baa488c04701d601e2479d39b16323ada471c8f311c63942486c0df01b236e2485c8050739110e2c985a50885241e06d8e9a920b0f5c8b7490381fa01e2480c15503e123fe8bc851522f923ee144822a91f300fc7374873851221ca47bc0db01c236da09ac101026923ce0db81bb1ddd23c60db81bb1f9523be29485910c1e4d7c19b48eb808a359a36bc03506a21b5c36d86eb2ade1992474d37510c92396a90814891c706e472e48e1857a0b0472b4849820a212237ac5c50d03188c29f43a782aa4f9c691868100121bd41d348df8c160d0246dc6370a0636c246ac16b2a19234e2c885a108812346021803f1d21092612490df04964282124c24d04a24262123c2470492094c12290ca8493091c861824921c1091e123825504a24322466c1f1258e02f2465c1651085232642183f926591aae0ea84b482630934a6d86d50dae1a1435594c302611a360a6868d2989230e9ab802a8a6f379c29b48c19f063fb40db8e82917f22fc0e081b5037e399a45fc84b036606c4736485382da214c0d88e7682db3fd44298ea0827b04f40b648bd83325bbc01548bb8c424e5a45cc6250a4a4f4a45ac26f0a4617142d548b3a6d2486c9cf48b184d2192a196c625065922be2df96fe915b011c00648ab84aa00c40ab93da915305640ae815f1e29229e21b93c891470fdc23a48a182224c1a44fc16b09b1214e0d98852913b01ccb3146d18606047c36896ea91333c0c7f681a31bd1225608f82171e61224e8358f61033a4092448c12f25ca06c40db8e88911f3594547488d8342067c78c416d83f605b2445c0ef00f12226442898d2cd62a22442c88513c205cc5ea488582e205ec5104881991a12e2024c04900960d1243ec04b04b601e2399c1e926d605ccaea87328dcf056c373487b8c3a18845d0487988c211545014875945e27c422b89fe90e714b4115486f88b62712035c06b271e2f82035c06b1762116c5d4486da1520a247124321971a2c0c1908bca90cf05e48e24861915a51d445b485b9f1606dc745484d80ee01cc26c45718a5a0f842b8475b96420dfc536457786f22ca2115cb1b10b62ba41158867149908ae42d822b06ee47fc2bad4af10c908ae4308ae30c362c6c1158b170ba618a43ad92248457216c5748b1b109a08ac1bd8ad9047a10cc9ec83450aea15dc1bb813b05f201e40fe838c8457216c5748b1b04562b643c48afe8457216c11e843327b20d141158ae306ee2c74435d0a721fe0c8c7a74867a35e268a277c4ef0325216e433877b231a216a433c75523e65bcc9a98ae290b7216c58d4865a7b247cc42c486386fa46aa430d3d923e64de242ec37b0e551df628e877d0c81216e42d8a4d25162c1c8e18af490b706bc9c392a515b20b8458b4859861a0cda42bc56527110d9e18e818306cd21567ac832321590b862ef8279047a4954ad2808f05c1206612f83368f27083c19b472385124e82374c39707691af606f819f06d9085608182148c8f00bc07086648103054c26887230101139613c925504761af219cc5230c46184a01cc62b0c52215c3148647251626443148647251618ac18a8819007217e42f785f709ca2afc23b862506722152272c16f0bee1392323c0390c5618a42fb8ab50c8e05bc0c584e518a9191e315862910ad1396997879286730c7c311862f09ca2aaca4485b725b2047cb86852d1ec900e631586290bf217bc42b833900721ba219cc16f24ae191c315862903164a2c62a9281161100e642b816f062a4b0455a803910aa0a361b7833880732ad440b9257149e17c48dd87830f021dec96d86bb0d9a4a244c8885909ca085c8d0938900720a3419483e10ad6488242cc5230c462aacb2b9369157d215e92b8755062a495413e927d286a08fc2cb88552856096c98684e50dd2215c9458a4f2b0e299a42bcb4f2b0e2c2242aca7925162e4a427c2552da921162e2930c907f05a4a864137837204da41ac56316de2bac9c48be48dd3475c56944e598c64a2c566403d880600f427285850dd120be12b95ec8fcf051c8c1823d0bbe0d1c1e388270192593a009c5bd002646a23d6c1fd03f601e23aec2e524b11b4e07d9441075e11d22ffc4070739107e0178033006a00c47988dc3086e3cb220cc41906e20dbc01a802f006600c418a875528560d0458e8f311b863cb421b8508883317c420f83750832222430d85ff26b61e043ae88c08bff16c446944198be2107c1ba84190f5a186cb0b87d4883317c420c841f06ea00cc01886d302de05e40b887e70bfe1fce30d970c8bff148401888a1113a1fcc204924f112e224c316861908f617fc9d847e7805e00d4018830106aa0d0458e8f611b9a10dc7ae46d3805e00c40d586990d3e1b343c387d526f61b4c2fa863d0b62) (ReplayFast.packedGroup 6 0xd862518ca901860d849eb808923f6066407f8d0a86c3102c22195d0818718e49b240a58d461a9c33880c31d82398477388ab1db1000624c963500ba18c46c994ed095201f423684112c6a03541fa93e3035e000464a80a480fb18e41b0884723f500062088677029a18cc03e8e31193a2bfc5d28b4f04a60b04345828105da1b1c34493db000251fa345d1ff06ed1a1e99684192e3101f66c6807c8cef3c7c7018e9f0cee3e6a052ce191f5a3ae47a080a5257e1b0a33bc6c30d0e1a2c96186772c4e0b943cc4d93828e07826c8cd8d2239363e0728d8c9b17412c86f8e191b16037c4d1407d9f6a3b0403e8e1e9b1b09444d14d8b848e50ac49d4d859cb23ac41918ea49af33d04a628fac9aef342c9ea4741962a0b945af45318e8214c2527d1771c9610548b0492d925a293a5a7cb4f1ed935c615291c700de0892106d147041a43b269acd35205d359e72185e71c99356e2c7859705b125a684889692099356678494b71ba915be2b7905499f316c467c4d579e82179c7bd4d559eae41840ce901a9a9f439c89d85e72261352e81b8f79033a42326a2c0d71dca43f4725911b211a3f7c0ad807c9a77478499d927c9a6b40242f390388f1701243c54d23aada570268bcd1721050056315801492a723e43d991f91262240c01891f911f21ecc4a9856f0202348c2f3907f07ae4882691d507209d346e64a8c9d0bce24ac68bcf710346390a685ccf71b6a541c6b74915922a3132481d07920aa24c484383db108b00c4910421f908a087c152890299fb03e4a7246bf8d7e17b267dc5af0b6a08aa67cca31136e0a0c4f04125824a0d025adcd5f1aba1242588cb5b05ca2c42678d1e126760da2677c0f1263933b604481952a9a0642675d0ab0d19327664e908e81af23dc06b4c97947258d25ebcbd7033e06746e44b0996123c1464b8fee96132c2464b819f1ba12c265848f1a962308ac2b28b1091c7238c7184b5b96b615945ac40e381c603a406e8db899cf061c18d802a996702241b08190931732cc83348399316262441c89868f8b02ac3e28cd98b8e0a6c2d5405b80b63f92223d1cb088e586424383f1269132de65b8cd899bf337c65d48f781ca23da672c5c7056109c62e38271055d22fe2c7967a8f6722fc3d94cdd86461a321d4c3a91f0a3a140e19020875333741d48e7099bb07040de8fc299ab3acc80281bd1f51333e7dd8ec7037a405a651cca320c1324614c932a97df0a84add47e397de1f8a626d02f1ee206748414891a92a337200ecc4d1122007497243a9837e3b32195c3a9065632448754cc9859e0d1265ecf9b03863a7a5d0cba1205206c47e5496792ce419c7cc81bf1fdd259e4a98cbd0bce259c0df8ff6997b411c0df8fe6996738bc0d18f5e8dff563437f4ca9a69a10f2205c4470046102caa5409988160262653c2c12291328e714819f2035327e2f38bba993b3dec0d18e4c992b32548254c9bab4e0dda5eacbd520c92f960208fd297772eec64d8f0c80b72f9402d819f1b8d326e0d18df29933407c7ad81a11c59325e0ce81a31bd52bfe57f8e60992b38640d18f40887b16442d0843c992716442d08444922b56dc2f389149187509c1b388c290df21bc4e64c9185864312647d42b26560cfa3e2c60f0c1a1f12646c255259d23e602088f898e701140208f9698c7091c4798662929300d40178948989b22447c4439787e20e5ca98494595b245e20dbc945036e424c12790e09863390c0578edc865b0cb44a0492b9256420a604c45908ca2a6a5f7d2f11e12067c6ea4be580b63bf25ebcde503463bfa5eace2d03463d6a5ddc19d033e37625d8cc9f192e3324649819d19292e966ee81a31de52e8e7cd906b037e3fca5d0c1b503723e321d4c3a90655238e47181bb15fd2e4e30d91c8969f068c71f4b29815602b4a9d4b2182b64842113c021044d2c6e9c293d125ad2c66a9d80b093d716549a844058b1e101248ad08f207206747bd414d922a053243ac87510f2116c4f54b179e46381c0d08ff6854f0fb41e7429985320a9a584c1a11bfd2c1e137933e95ff068c6de49658b9a259257ac04928d201e2578d09521b60c8c79d4ae9a15244cc296912a95c70f6c9104ad987c20f6c8a9492d82aa24b2533d481036a30c210acd4519ca345c10a8d70925b056c4964a4f82aa056c7a24a4d8f160e3210dcf13043641124f1c5b124be54fa4d1c15b253925f60228043007e3a9a4b7c031006a00bc6e74941a86e4f444a0490d921a25ba47cc04511f105360a68ee902a23c524bcc979036a06c47d54979a00e06e47bf4971808a01047e848f191e23b9a4a2c1b7128925264a48e14921b0394486496f921a03a40708dfe92d700c4019802f1b8525a62f3908492cf41bc2f3906692bb3a8c4ae8f9e92c73f6c0dc914892bb070c837449787ae125a4adc1b91f65247e48f824d04aa42fa425cfcd1fc214b47d0446388c6212a3e2c1190f8925660df8fea92a73e3c2f38f9e9257412c2f3908e91e7010449548bf81ca23ca425c84b117e39ec0e18f7c926324c478d47b38f6623ca4a7c1b10372409a48ac1551229241e73885e71cf11ece0748906836f094c1258251127a429203ec07d036e481446686a505ca1eca4a4ce3d0bce38da4a2c93d127525062948612927f0414a83493d848250e4123493b849a095484d49378f8a)) (q (ReplayFast.packedGroup 6 0x343078341000212ac10f409987ea168c23a809919e90f56230856e826b04d428443c1923a128a1d6c23506890cb62c985a508810cae1c783d507810036319800c862313f4207880e848f1bec1e0416d90a6216c0b6421fa40e140a10ed4e92a82078a09ad40f0a05030e1278255048e0cec849404b863e08a2006c3890002140c3188481001a012c06183e906ed012e0008503240e12ac8ff80010a060034318965706ed003600085030c6e1244284800d097e12641ba821d0622012c9e09317121a481c25584a9029a04d448687a106561254223404b800218c400685090a060dc410e85c70812120431b84d709aa012ca8c8ae32b8a1bbc220821f0769012e18880010c620034284850306ea087431b84910812120425f9207297212ac25484630f42254c195843719b20e742f0855f00962102195cb09193e016a188c0010c620034284850306e20dd410e85c7050218dc2488409056e477c20c831127824fa4220920d06564f545f4432b848e243425f8499240e12ac0a688f3065604d64b389791742179c09a432b921a1e84584805b18124c6a188c0010a1200341ba85c709aa135c16b804b043e0cec131c839015b02b457a421d8b8e102431b84d709aa503c28595a9244e4b4c131844128660eb4986821d102904dea0784090c6e04dc0e993e9068900361c4800c84170cac698400d8002082c28186370c621204061800d27aa0644aed830d00020084284842b0c620ddc13a93e1286d09c61578376801b0004281820b03121204a8c97090c6218dc9ea80c30a1210bc215853f2bb613549f293e1001a0cb496988bd062209c41bb420b89aa000428186370c621424217842b0a7e576c240840927ca481c9f084ab09520cb41ce88cd23fe082a466c4d508ea017424086370ab6167c04c884084170d1418a820b047e20e41bb48ab81e6042239cc10f2759157624091ca813300349f1809908d9102e413834084e740c40da9146800309cc31985d704e600041c486310c6613542ae86370902124439c840b1255157600082730ab91ede2e687b68307060c673453582aa14d2429c16f10a51d762da875c911716c4b46454b848a152a0cdc1d3033521be1f28ad8858b094449d40bf82ce02fa023c04705890c9e30d8326907309bcb2147ed80664dc22f5c0df0bd5102eaed84810c6e1fb443a91cb15c6102a3f6c4bf228a0c343d081b922ee12ac7eb456f9852115c602413592e2258c4458253026a256c88444478ade24c48fc8c7324423024481440b8c6e111c20589108e73346c57189148abb18cc288855c84e71354139846d27c62332343cf330512375a33bd0c10512393a251ceb51cd206fc73f432b9b1206d468a427388a61354236800d27c619e419584a3095212ac31b84812396124400084bf0c6618c48fd93d5018609ca2c1d09f049642ca139c14d0902472c24c819100f609cc718858311c632f22c1cc9d192a094c71888f901ae104433b8ba515fe2d3c16080bd07b619d434387ed0cc509ce24091cb032201ec0b7840901ae47fc64d82810f4223c41398839056e33e428b87390e6e1b8c8c68583270e27a2139c2732c6520e6129940705da387c6ea8e3f11561b1a3d0c987131a2e4c4c1432b88da19e49f084d508ea4f8c0068001065614446d8432b800218c4319805d0922257425384ad2a4246cc9e6861327b21e842af82d70f9e1784648896b05ae091c28880d7032a0cac3f189ad107226fc1be886e92bb000428892eb1a8909ce1398eb891e323c44ae4ae38c264f5465941358062484c1a786d50d0a04d47ed83db1fa124469ea80c3032121be4be91431ec644345719150908f0784ad4810f0055128ea0b846c8267011401f8ed8800304cc0008389108e4edc1ba84a2908f21bc31988470ab921be09983f527c5211e0998389000206bc25584d509ae18cc9f1836112220904a4d82b701d6021c48a814d29d2471c4958d3505020dd44238d631aae21bc86f832321311e6e07280e721e5128ea74836084c7021c0758911293653a48e393e904c504ce3cd84a30c66175c0d78499026525260228be48f3711b425181af09322334099c169295e4edc093831f01fe2d6c2488cf71ade05443cd8132927b190430c964891d7164c2d28444919b4d3464948479fae45e449f911289470e24251467987ea159e07c847489470004251927a8abb45dc87e85e722fd128e25180010fc606bc24c84a9095600340a6890d0c6634d449581f10d461a9434292c30aba35e40f886a905d2359c6c8802f0bce23ac8b2455d9ab24e843618ddc894700041b0c1db0956077a0dbc67905d900360789634800318c400081d303ae011c26a8633001a18dc0c284810ef256343f488110c2612f41e5859d04161572006c1d3039253ec04781af001a175c49581b703320dc41b794e91a3624346c58d910bce363c88941b781fe35da006c4d7008e4f840064001871253ec0008137a5a6489a03ec93d036d0006b5f81470c66135496980010f6606bc0a681e111f2128c1b0813700fa030c025949d23e252942b394a128be351c94f4137835e000426a863303c20d8426b92d309320acc1d8813708874f5c8ea413791f205343d980fd1a36252443a892b03e21a8c34281371b46110c0cc80ff19e64f52221c1f10d5201eca7c88cd04824a7c48b8ad9194d) (ReplayFast.packedGroup 6 0xdec0f941858a26076c06cc0d903ae144a06cc03b01b2075428940d98a2647fc0d7850d030a44d48308fbd1d92057406c81f70d461a14a62812b1ead23ce17a838c917f186431593fe90c727844c68863145d22f667c8a2e90c718641be87b68f43186c18186e08da703dc369957888eb11d477046d3a67610922e2cff5037e3e7201dd1370076143223acedd0a2a3a7a01dc03b11c10fde91c96b2807700ec0c884fb0c0618d41fb943f07190fce03a806d08e90d0e14f838c85fb21d43d0403b91c200ec1c680fb05fa0d0c0c488bd2b1a20ec413964c86870e3423683430c461b4a1a1c38d007605bc1a194891a460d0c17e91a305c6114c1f985c511e60c822e2c5cd008d0fce431899285fb03ecab182ff2bfe096419f4191881211b201dc8e1071a0bf431185c505ea0bec31b9257044211b431a93d5012e15cc2a1813b2caa21440c888bf00760084a6442fd871a0bf492b846d0812171c1f988bd09ea5814b7d8096917b075445188bc87e710242898ced09ea11141f99604928b18bc30944a98a7e12a249dc3db22c524c631293d291ff23fc847491d85ca2d2248ac6190c2e186c5c448f391e6287a488d14b228a14548354903a99a0224a4348f3898244d2478cd1929e50d0eb83830d06864de2471c5b72449238689a90610a2a44ba466c8cd211915c60ea91fe849f093c2b848cda2ee14548bd48bdabfe0d02455c6172449218e51e886313cd0cb619693f12c3d21e668988659a56067c657485b974a3e6a429caff1d3d1e8643c89f48adf1e847908e0503423fd229fc56f06fa14fa418c831057a0b0473e48319d060afc7ff481f91c23cdc15f8e5c8f431e84785819f1bad1e860d1819d1be11e5607884748e2316fc3884771821a3202388c2690dc11ade5d186b7037206c481246b79f1206d47e3455f8abe412c0708e028abf039406f8e18892f125c4a2409986f21caa02ec14704660d1201bc5a10fd2493a00cc099006e168429485270f2a157c38886b700ba58d400c47118f2a026401b85a30c1e180493e847709d61bba2afc50b0abe046628586ef1061026601b87950b42183404c871109e902663ca84d5006e51dc2cc85a10c1a183c30380010a121e841ba93b70ee212ac28584eb0232026446987c511564f0465b881e8ee31e841ba8037070e1e5430792070ee2003c1a047718b46183c2c88771055e1fce12b833e8f430ddc3d084ab23fd1e861bb80370f2a183c291920729f6301c19b4795806e140c6d78711895651b237dd2b70f2900de1c380368adf2a341bd8a688abf1204b36446b987e0b845a14455a35e2822200c61b170d0bde93392690c7d0bc62e996f084c70b041784137a3ca4e02056c52d2dd500de31880372852129c8d94037806e000425f80ad06ea04dc5088853179104de9c0877b25121c1c09b826317c21e84589426384c646bcb66871084c71bec0f493f9151904de9c0877b13ce277c9fc8992815b0e243198631000212fc1bb93b7015a142422a861927021e0437c86cd17ce04dc1318be1129a2e74181811f0e8a5bac0348f411e3e3dec12680e502b615c2131c61927021e0437c8be70f0a196c366826305ee2de48cf8b7e85ef0c0c08f87452dd601a47a08f1f1ef6083c126839f01ca07b4296934b12be15c2131d3810f0a196c0358516826f4e043c2865b145e27d48cf8a02815b0ddc01b8389000202b45088b8b17924d4c8d7877b155a4a2438396cd014e310409b8b46815b0ddc2e380370c66135c26a800127021e0436682f704c62f845ce878906062d74b75826f041e02b4157426385ee00049c0877b251210441bb8037071218cc31884bf08025b348d7878904c62e6453d8137164d098e01b8001270212fc318863308220bdc2008789235e1e0436686f90f061d4430c83770b8e135c26a8303023e5bac0348493041e0e7c23c827508d6098c534446b8092051c8ea8827068a101c1ce822d07720f1c2a893f6880318649c087810df22f9c3c2865b0ef6463446b86fb0a2e2dbc0f681ef023e01a4249839f07ba17dc03e91c108d50bde00093810ef61c1c8c6928906ee00dc1c4863313ce274c51789df014e264c50189bd026e157a01bc6330c62000425f8c53080218649c087810ef61e1437c86cd0e0e1a7401b836f06e24e2c5d3806909260e7c2fe95e705ee1fca01bcc530c3228f45f5856f006e0dd458f85bf04d21b842fe8493091e046c1cf95e710c900de5f58a3d18a60ddc9c58ba70b8e06ac18196eb01360d74107803688ab2fdc5c58c4926c61e1432d919f182510062848001097e314c6058a3d0c3216f431e87830f021dec38186f92512115463d840108fa2fac249836f2715115651e8c0b18a6321c31b849108da30cc91696912d2a115458f839f19163dc4313938a90a746bc9fc8aac8f434fe48df8ac88e234fe41f48ac08df72f243888be08adf05e42b78c7a8d830c0c0d386970d3e1c1c3c3937c8b4b16149ad456f82de05c4a078ad68abf41049528b55086611ca29fc37f16650c1e3c18307223d12a65f58ad706f22d92166d2fd05990b46168877687ab0f542b7845b17e1128e2d892452481111e2d89294808f16c4aae924080030e1c000400d8b9a172c56a4001801a183c0008047088e0d049a6800f1ff9011e006844728da16642d1860f008e0b749f086c0888f))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac41f8169276e049c220862706ea00941898333242a0e32055c0c100d6029431880ab06ea4e12055c08b0156477c941807f254a18ac62e40ab992e00b41368387015614da136c1f30116325c01684bf0156016c58483550bca0dec5e28bcd16d611ec08f893c815700b4a4d81db0156102431b884d14725c440b288cb09b20fc459484e70bfe0504413893680d728e4052802d00d64784a1a8509016e4edc3f1406b814a00b40d78c970c6e28e4284808b24c612443f18d55189a01ac3198bef016e117449595b705020a94496891f078901ae4498c4d06f601aa0fbc5cd272907ce1fc8b5c814b029451780a5142e0304a778a312cba16c43c6865726b647fc4e640a58182143406094ef03ae00b40d784eb0316062427994fb147212fc64b80a518c2321c625847b03e60e7c62585b10c324c9c24741f3963254ec1ea8d16814b53ec51c80a52a821a2cae040a5acbe325ca7d8a3902de09b4a9d83f12646136447c814b0c66022c0528bc5179a18642d896ec814b171cb0c828123b20fe48ef82f5071a471c3d9892b083207dc12486a70d520294331845903e50fe61fc8b4a84db05bc9e495c11c62214c42d89191a2e0dd45bb806b0d7a0c0c1bd935b0ef61c1c1ae826d017a19d433886890d46531478f814f03ed0fe65af8b3d27fa49021f6d2b70f0e49021e9cd2f19c6068c65843b190aa44121aac899111a37f40ce8dcc820f183408342c39e2a37e40d08fe883c339147b981a3210906b61528858818318cc16180c107ea50fa060c0c1058600b40ef80ef070e18c40d68503226d030616180c1011e0ec2060c2c3070e0d5401695a903c219640878a390182468c92b963b0ea903061c382b3033253fc044895307da0adc17c83d320c644c47659105227644b4715815b04aa112406043ed870e4f3c28195c111790d56161818906aa0ec607781d31992033a1aac63105860e1c01695a90fd2062441486370cb2124451c884d09b2210c1e983552792142456c891920c2440c89c813319190b0e3198a3905850da60b284d8858758d401681af0586140c1b494fb223645dc8bf90fd1ef242341f285e7006225343734369909a00b4ad481dd02ca52bc465807907e2446c8bb90fd22e245846a5908d02b60944a7842c3805a56a431881ad0fd20624a7d8829109a0b0cb14816500f20d5428493c925d622f21aac3f10c6e1024a9d969f09da4bcc41342c3805a56a431881ad0fd2062441486370586078416b833d046e5a7c41d42c3805a56a4414808b071a18c40d687e929f618dc0e982c3081247fc1a293e906ed0b0e01685092b1a53fc1d88497029a06bc28494fd107625244b7890d125607dc3538c630cc6080c48f41ad805a56a442681dd03be0594465814100f20fc40d682c2869317e41aa8303246e2e7a161c0cf29360084049883b09fa142430893f1067e156c11f41ad8192203cb0a833f090e256a083c60f0fd25852016c1070059040e16082c3218d00b601683f9113d00b61c5802d0712353c04540d981b230da045cc8718be309c624808597be470a016c107005901f647d90e280ef404c7a781a11c4500b601686330712072c0e781af0a0624fa016c1fd0712072c016941506d233c430885970b522354a9c402d8c6205ac319838b03fa0e240e581d1039e07940d7889f00ee0fb41f8802d0c6e2e4c49f84e70a1247fc4bc81250a86579c4a088bd00fa52e42ad93f101360212016c3f107da01dc31b863102d618cc1c581e528760b5c46486810692124458d833100fa2e4c49f84e911aa026c0459565005a343c042c0850d3e1e1c4c3402d805a407a042d36111f206b40d48103005a21bc042950724423eec06e8e6a810b3af486d91010bce0212016d10721d23f04857802d10912e4e871912922463b1489085e70892309a49fd1392036440c49f8fbc971338747a181a12015030e16280c3214a092c87048d591aa5aba5bccc7102f22f8a5b7d27d06ed171631b85950b3a1024ade41f58b8a07d4836440b8092102a5b2d24127022ab24b8c9711e31030e12980c296b7002c1cf88d2969f13c427d4affa0b23c7c191903c95c7405c89181bf1f752b66018802f1b95261e48a963892f301241a0840b0c2217fa4b8ce5303823bda4b1c96312e23f140de8ece92e306fc0e08e72916b22d4137945292cf0944a0348fb9c6a429c47d8e2283f307e474a4181800600140c04185830a41a40c28ff103823a724b1ce872046070c7c3495fa11606d48a64085810a07046c1495d837607047f9495b846e00aa4a9c045007e3b6a2e2c1f50b89253e18b834090fb0d141a0887d2bfd245e011951a91e7236c214486390c606d4b334863a04e06ec74541f583ea253c7c546bd8b62300a0fccfe90382414a0fac1b503623f220f9c6c905da245a0c2c185204606cc7674185836a06ec743403b9afa00ec89b41599462285c51096bd1415036608f8b9080ff597c324403b807603640c29193203644d4830815d02b253a46518e2901be01fc0fc86a30d22143480d84db03e606bc0ec8181020a3ef20f9ca3110c6282a0acd06120363b240d9851303b6056418f81f5028204ec0938f56830b03648f081850a26076406c91e1030a406c8308fbd0d7a38a4479949a830b00ec06c81852e3e056658e8d551eae406c89a90611d92449451889e102b2) (q (ReplayFast.packedGroup 6 0x1c0c9168c010e2e1aec6368b0d0c3647244458449097e158c5a995ff2c610ef626783bd002913a660a85030982047c7bc93b722f50ef69a987830f021d4437c86c5182a314440992328117314462983bd0baa48cc2d8845b045a13a4023844f05c6022a267c01509ee30842a48c6d26a61dec94487810d9a1e0c38b86bb0c3624cc49a85cf0b62116c4f191c90bda1df41f3825303de07b433286610e4e1bcc267856d2082492c62c8c0116c62c34224821716a65bac180963089ef00549a987830f021dec38187170df24a2436284f3243a310c00a818b16c6031431c892716061fbc2df922d17f25b642048c5309d2116c13c87050bbe1df42d58429025607942178b0889d32d242ee8c5309d25a12279c01526a61e0437c86c5182913a6629891d160513865a880a717a11126ac383250eba112463343af8c4615e41d743f18c4615e437a83f10c69130e2d78530892f142489b448f98ee1cc41ae87850b490e6e1cd83d08917412c804819f1c3111fe82c95cd1e9111c67a490590346387a234ce1d2b06414222ed4892b810f3601483cc88b355646334449841e57f2200d60b10b10fe6992936287ab463c61d43498bbe0b72187c2b309150b0e35d95c2852316d41728267052108ee11693d883ef11e427e415998aa0bdc60e40d998ae0bdc60f40a18b9e16c422b924b0e1e49242f48c67073e0284586409f8b620ffc22b84392492107404f931a80ff47fc0d68574807b18f43bd928902f2138426f858b0bfa1b82016c1790079005600a815900fe5b0c016407f802a01fc4d08a31145e16fc50b862b16da1864505407f802a056400a89e1005a28c450b862b06ea08ec4db807f0f224b6c0fb80d8847700545178a31142e18ac1bd93ab0f1a195c00a96b3141507de2e3826f27f60bd48ef82ad1456343cacb40d9945e28c4b2e878d0cae27c49398a0a805b005451785b1002a28c450b89cd0c3618ac5b68a2e802b005406c9435002a00b463081f701b1084e3c291b683ef05bc0fb8c7108fe321ca01924083ef03144ab86390fde24c206cc02d03ee2c542df8c61002a2e7c06c8c7126b61dec944921d185103665cf8c4b273e1e0c35d818b12ae1fbc6438639062a49545af833905463202055c40f081a08ec015402d802a00b4055821312520b0c28180d885870054b6180aa842702ac00a858918925af4b618c6e81b30c3c1b7930106ce4fac01d40ab805a0b0c62f8b9101b2173410985b106922c149128c5f2a7e1e0436685f901560ca4060821718b50d2616180d9002a2d8c28191e106e24a9a161c62b03ee162458982130b7e597c91242318316507c41441f7a4ae00520bbc61d046102b62d98470814b08f49ec408b81720b5a00ac02d002a31845f1808b190a18b40528b9f190e172c0fb874d0cae4e0462540a5990a0b0c643408b802a00b404580c11902582418691ff0ac652bc3a4408b802a31840168c87014a030404540a58b9e30a2045cc8717c62e7ca9f87830e2e4b6c2d88c81011617dc0528433255a158c137852e814b32045f18b9f2a7e1e0436686f906062d7cac38b151896029405688ba8117320428f8b9f06060d246254015811600540bb41f78c4a18d49ec85632bb905de05585cd0c921e3432b87910ea200b4a9f9381170e1734b0493d90ac608b42a68c46802b00b400a8be1179a59743c686572a7e2dacb04857317b90056016817718be18ac00a960927b215cc11e8c7f03ee5b0200ac62b173a005430d955918fe597c471417782ee4f6411e85b105060fe20bbc5cd0b620a0c1ea84332ab2158c0bb922b244a1e0c31592db1722316cad6938916090f565928b4b0743186cb7643498c3211ec333938085870c0ca9f87812b92312a109c619080105de30d8617173505d60be84f6814b0b0c2e880a502ee05d41a4895112aa32046258771173e16c448a969908f64ed41d083a3023e092c10982e70ca624f4261865e8693174431593bd0bea16c41a443698c5622aa00acc8717c22d7400a8b9c85872d145ac8b2516be186423d85b10a3e18acb1f41ad86ea1d4a052c26b0b620a0c64086172d320294107876a8183188ca0240a58b620a0cb2886e0811b2f5c161406b81ba11a2016c02d141618645188a17076628ba016c06b18c20294060802d097e28e4625861908f60f540d68b15273e1e0c3c086bb0df2124c08d811f0fc635545cf809b237a02341b78b150b7e2f8c1b4826909f60a4c3088792835b12fc1ea8c4b08f6186464396b30f021be4249811b023e1f8c6aa81ad173d0f56643850309ce18dc625847b0c320314b5987810df2124c08f8931173d0da6638847f18e22f8c5bc8313a65e5be2136ccbf1a5107cea518d20815718ac3148c5c80d701ac28680c080d701ac05284bf23c250d4b2f80ab18be312445f8b1281574a0c03f85f70c5630dc06c85b1127901ae055806b192e18dc51c80a5005a022c13681f3107e05a40938d3d11a64f720f9c02d0182029403580ab011609b464b884d147218cc0f9831323961f8c6aa861129d20e1c19b82d703b655c41b443138c6e139c1898b5b12610c4e21b88ef126107ce0f982ff062656dc62685e505ca0a0c57343138c6e139c474426d947212fc9db83771aaa14dc21d91bd086e4a0c010807f1ff217dc3158cfb186e036449e40ab80d6171c2048c97005a) (ReplayFast.packedGroup 6 0x243423884f704a2011c1f18087119a14540eb81d5092a230490940879a2e011c1f184f70fc624340d781b70e4a1c8429d8f1f0d0a074c361885a806300b4281803108863554040c12b02164752018c02d0032110c281802d093206bc0188b1d03b6526ca7482b704de0a04152812b025a009c07f807502961d6412483cb0a9203049fa83b5079213a4040934111fe021c0f782ed0d8e1a24378947f109615b2043d0592a0e3e6a040c0810f361c941e290f8810342240408f9a806306bc62695b709ee11fc0748251006253a4075808705020a9424781d9019e13cc2a082b70a2a0f12018c8932b6e11fc1288c4d01d213dc24c81af03be076c259813307ae150c23a82c10062019628a8f75033a40ca018d07b1e3e422403280312af5150e27b853b0dce1c940188f748887110c1c645419eea445c85d8cdd1fb90f5e1f183d722d514ee27b87b320b23c7c841904b21123a7c128803107c614ea221c443005913ce7cd8aff20b21a3478f44e989e613a48ba83e122b114ee01f95368a6b14d46e9819f1e0d14d60d1819d1bd914be2978dc5033e3bea297c1a3033a3782122c2451e6914b6296908107be41c2296c3e307ba41ca279c3e309e513de29a88a909ed0f561ea8f9289ef13dc82b44fb9d26179c75144f782ae056c78e44f387ba0f948af44e987be0f9c8ae44e184a6584a268c4d709aa01e2267c041007e39aa262d05f202606747a7448f828e48ec8ea4459a032389c0d08f5488933bb47c081a11bb50fe6a5e8d2087ab3bb40d18dda877b0fcc0964365a9d20bd4a4d432d828e076a193d0171ea606847124321825a4edca2e920280b30acc1e583eb241a0cb402c8b5a860f440c8558f5685d7416c0d18e20833302241b2819885d32c749db84b6827304b409593b7027106de1f184d082b3509cb524137a03a3d640d08e2a817b06847ab40a19e7638440d09004813f059ca7a408b836e02f2023cf752112068c723402d802a00b40458b7b008e2e545b38b97112e16c492082830f061dec3c28b230e2e463432d888b2bea0c1a023c02d01162e541a9802d01162dec5cb85d9002a225c44d81af0b62116c9358b8f16c62b7c5c180470efa186409b84c905d20b9417581ed0f6e19943768380811700b4045809f23861e3432b858927022e2a04fc02d011600545d388231719022e5c0858916fd01a61bd86fb2d1100b600a802d26a61e04366815900d2027c3ea877b0e0e029c8c6808b0f0a196c3c1871701420c1e95285d918d224bc2d8845b111659dc3be804707ce07940f781ed05c6094c1c6853b2635028600a802d26a61e04366815900d2027c3ea877b0e0e029c04580a126a61dec8c685d90c9217e43c086cd060e30e4ad695592dd62c2c10b8c64860f4d4c3c187172bea222a050d3530ef646342ec86490bf21e1432d87070f061c5c27088710b62116c44596770efa011c25f83e703de07b412980c1259e4c6c3d58b4c813f00540458bd1118a231c9a9877b231a176432485f90f0a196c3c086cd0f061c5c2d8845b111659dc3be804707ce07bc12992cf0e7e2f02045d3530ef61c1c3c192db1772029c59d808b26a61deca088c1c811756b4219955915e6158c9c48c1a80d300b40ac80150c360ecc9a987810df21b14315877b231a19242ed92a523862edc4878473167e56b4aac8af7060e30aa016c159005a2f4c610830300d231640bc848f288501a600a802d184205645e9806918d631b42ea830308b6278c2b1856518ce188c61d953f0f021b343c187170e065bac10785410142170c600406998da3084a9f87810d9a1be43c187170d761c0c2e7845b13c6011c1818c3b023e1d14b75820f014230040348b0d0892085c22c8b5280d3083c1298933126a477cb8b8b5318ce0b9c2b4852d2426132c034402d802a022c0ac850d0a0613a41ea913706060ddc140832118f600b4629408b89e600540ac809f07aa0c0c193953f10460c843c182810e1a1d4438b808a864f4fdc62985210c5a1c02190c61b0b9e16c422d88232392011c3be89e31242249419384c5098e094c0f783bc813f13cc00a8159013e0c8430d88230d8a2c7c37c8781236d0c861ea83212ab20c9a04fc01509e6056430d83d5013e477c19384c1104611ec36286d10df2083c3c097172432322a193c3030c36314c49089251692173c2d8845b239209ac023877d098a131c3d082e7064d027e236809f10461b141fc8c0a813f142430d8c53124224945fc93530b9e16c422d91c907fe1e0c02389e31b3e131426386430e061c5c129809e87ab2fac4118bca877b0adc98d4327a32e0c9a0acc3bd07aa13dc286815905ee50a458e9661186905669a9877b231a4a940ac852525121e0c35d8c170e5e05bc8f08af3183e18e426786032406598460644f7a6a61dec8c681af09ee1764324803909ee2d8c00a93530ef646342ec86490bf217dc952818b0f021b3437c87830e2e4b6c30d852f023e124c45d96eb0e7e12fc26484cb049a03041a786db0e6a13ec4458b0b27123192297cc3915f2495422d8b410a3f0b9402344fb8a5a15b227bd35303162d8c3c186bb11fa2bcc3f78c1f099f18e418a925506722cec1518c1a87ab005430d83b326a61e043bd86f9231a1b148e18c12877b00541de8c21099e316420193530ef64a241ea44cf96c62c3430d91b70f06))) (q (q (ReplayFast.packedGroup 6 0xf5e6a085151a7d0f560058523194234e44398d80865b003c196800a87a7002c291959914150f2665d8cc10a2a330a1d6c0571a4a03a468e43ab80160e7c6908d0119425214683432d9a4e332c33f8cfe85f7002c6908d7b19ae524c68342ef87aa32241258d3684e3519c4c941f387ae329469340e380160f741ef8d9c80bf002c1cf8d32801f017c616800f0716183c016868280bf0e24007c05f03e609c40718271001e35246be42ed80321362175c65f0dd60eaa0f9c00f04e20cb40f995691af909c602f800f07ea0064136c60f09b205941a040e3a9f60fe2007d4b304da003c005839f0b42164430080e305f61104282946f020d09b613680e3801e00b430785230a52038c04493011ae20cda071c00f005a183c29181f3066e0a94603400f84e20f4c071800f28d9038e071827180be002c1cf860f04da144c00c81f32602546421e8903075909b6005839f0b42164417d8bb108825492112c2a52de908663068880836f0bbc3d441358036511a02fd4b300bd037658e946c80c310c4210405f8c1e037402f8383291e04d202fc1b700c20374005839f0b42183430785910c0258541c18135005a20643d484410a02017a030c0dd00c254641fd4061836e0184284805e80c303740db800b073e1684306860f0c0e1644300934f16b61e9c03087a9070506de06e860f0a4614a41c18135005a206419b8225260104d62918525185e4d142be40dd81ba36bc0db832d0c02037409a82190a0618d4115c5a30c1e164434987a928c2206412f83c904e108660db820980160e7c7fe41b7826a037430685250a4e35240078dab096e00541e8860d001e12dc6d5944b2782086460c413581ba038e306860f0c02585410440dd8706037417d826d001e038ca2d87a881c7037417d826d00160e7c04485a1163218046b0863481bb03746a4951917610376a8c800b176222440f983dd082604d49e0844301ba0e1c27b8383088600fc0f9800b006a168c307822b19d2038c33086cb29220cdc5b7828105da0bac0db4443997232ec0ce8cb4882707cc5d8860f0a4614a41c18513005a206419b8225854a08921ebc15f02ba347a1eacc891aa10f262d085290a4e063c3fa42198432331a175c00b006a5304175931a80bf344465681a119c1006e00d805f024d0f1614487ec80c301849a281cb03a21f5a162d09f0b060b1487043bd808600fc4688ea90a2a3aaa1dacf5f20ce067481043ad80160e7cacf95b108790d96288855d0a250cb6a4f8d2085f7517c6944017802e179c6fd42e9885e108c01b41b183620ba44ac8f9285d720c40ce881e85d306e40da8f808363417c7dc81b120250aa619380a10bce326214dc3230fd90a5e7628fb9037a404a132c3e507c62412131c25104964272124c53310190916036812c8257007c095422b99a234740ce8d028413140c13641d7916a50aa0c3c8c3030e00aa0e4cf63034641b203dc147251658dcb52807a838f14d444141b799be34720cccbbb162d062e30186090c1a480a0c1c1a31c91059e79e90dd0646425a0a6c2092c35050e2ab8cd282530bac7a540f582be055c7aa40eb81b603a476340e384a2091203ec0351ea101360268395102900de31c9620806338ec0d18f6a805b00c401680370ef2103c2d0850b2b1a120431b86ef2c6e18c44204037806200b401b850b240d00de075838b01d60e240fe81c703921c64018818901ea00b428584810c6e12640d786ef096e12f401b85090c6218cc2688241068a095c42082ab284a25ac1ca867900fa04a40a180e310da2ba411540e3899e038c1f285e7029a3af41318e1c829b484c91081511dd9050e7d48af11e761a3486d41299f82441c07bc151082503ae07b803101ea00b42858481093206bc17480eb0c662f542348255028e11a40a6841307a903de018802d003258da07ac031005a03d407980f7249e042e2d085c481ef03d4018802d0a1603cc0f2809b090218dc0b7818b2a22071caa188a708760e2437784b7097a00dc318863309a20ee425286f5068a0c0411691ef075a09940d4869b0d2e1a7c3a887070f0e0d744f28551179621ec31f40f5805a00c428584810dde03d4a7e94e9281e074c25b84d509ae006452640f5805a00c42858d9281d700c4b1b802c817b14bc6fa408185360aa42d54031810200c40b38129021647540164081805a051c2818031035e07ec0fe838923aa0d1402486050c2202f4268824104ae020205ec63510fa022e1f784b881033d5c8818ceb1f7901ee25d804d0fbd018e71480bd203500c601883bd00c6140c0168d55003200c42818063005a01ec3f180f723ba02044519604810325dc25a407b80c60cb40164063a91201ec0188503005a5704ad880f723ba4f8cb1a86ab00c6120c24295d703064d1a03dd489005a00640188081070e140c24c81af192a11c427b82510abe104c42d81d503a64a2cb5282b306ee0a0471881af108e214c03d82c101150206ad880f706e2575c0a184850032477425c40318a0600c404080eb1946355458e836503b503ae04080310a0600b407594211a46135c26a878a81d70204281845d0062020401680f52ada0a5c17d948901d61aac09e87c12bfe4752075c611090a0662040c38700630e340408030810f391c0cf9088810302040164031805a00640188503005a126464a8d170fc6) (ReplayFast.packedGroup 6 0x111618182692dbd110e60089ef235e110a1b5c9ef15260dac1b7844517590dae1b58bad13de11168d78c0086d7239c1a8836b092d110e92b8bac887b0df44ef86cf0ef61e348d8418982364e120bad2a527ed045608a89b5137e0bdc4d74115937a10f439e918d137e26b4b2e89df1366260424092270a16051c1dc894f02ea47544b68115031208b44028551137510f63bd89b088630544a99834a84074f6410184008853186ca9f83032e15109e0bc901a837335944f481b917b510962c383388843453489f848d1ec5104e57791bb16e90fee2e8851e85e70944179834e85d303c497a4031806241da005c00b05d100de00580368103002c040409f8016027a1fcc00b11e50fd6005894487d3002c36943d7801624c21eac00b2ca90f4e00595008533002c14c43c98016587a1d6c00b11c90eae00588a0874f002c21343a580160fa21cbc00b0921025600580948707002c3ff435180161e5a19ac00b27a90cce00594f6865b002c8fe4321801650ba088c00b02210bee00593cc85df002c9b942cd801610a2138c00b084909b6005920e849f002c2d542478016184a120c5b12d0108ee17087a48457068c6df42298f061d44b07823b0ead08962e684a284331d9c0164215a7f200b2104c173088d07ce32492a50c56286a014c023005210343b441c9821e488c0a44187a84e061a0dcc173111d06de3bb800b01de0b320b5c2532635056e29b8b0903320e1c0ad4017ad92262c1c3801682d30f1c3fe415b8bce016a09ad2432b9d04c609888631fea0704750413190c641b2083c00b2cad03e600591b281c7072471940dd8c32271a062c5cd0bb2280a034c5db00d101ce5a7928e80af053c02b40618c060e5a02fc15d0cd9015e0dc81308097122440140358b7e22c200dd60b2919003e1238654801751bc00580351af9002e00d805f02d6002c07c83f500f200d42d1860f0a4614a41c58cfd27ca3394007825704520184980400f806a002c00d805f07ea4f941c585a319fa339431983d51aa5002e00d838b00e6002c3198056801700d4039800b0ea64eda005c03500e618cc007801b02d616442d0800b073e4d3c0ff860f0c02140c08387a70681003e3079301001e148c0259459295901ce02f8383003616843068d61288a07fc6d7953900e5017e1c1805f0a0501ce0e782190a19017e6b0801b288a07fc3008673020d015e005839f087a015a01ac389003751bc02f860f006a0374199801b00e605a412e87b50a4614a490a80c50c66003c9e7800b073e52942d08591088a34a46d98d6d1b4232b4688815b04aa10543dc85ea81bb037403940c5803601cc02f803502d2183c2918529276e0ccc90a825d0f6a0822039c05f066a00d4a56860f066e0b8c00780c50a4614944e789d128ca274c2e98b7c80c30fd40b484d928a2535202fc0350719015e00780608097270c4e989cd28ca11846d34035870e006c00c803507ea09b201ac05700160e7ca5283ad00be1494293801b0032476c01a85230a5234a46cb8d5d0bae36cc02282531ada056c332824f0efe1b6c6a1828100960d42030c5d70016148c5088a35074a27d202fc01b0032017c00d93b702d2049c00f8a39109a54ac284930316b5017e1c3805f00ae183c3f9800b073e183430385230a5218044b0894080bf017c00d80190a065c443f494eb28d9017e30780570b460cdc5b7801b0032003c2d18591055e183c19b8523018616642d0860d0c0e5c44284817d0f8a017c0ec821528ca5134533827080bf21342cc860f0a4a14a49bb940a80af18cc00dc05701c60e0c007800b073e16842c8805f279e006c03994470f5211041e9405f80ae0e0c07181b700ae038c005839f0b42164409a96ae80af0e0c02b81f300be0e0c307930128f652b42b1800f0b46164411284530d260184156800b073e148c29289cf13a2271c4e989990c3a34146558cfb0b960a24298422581c6015ca8c8daa80bf015c071838300be07ce1208da880bf546428485031b5610c411540578706003c3078057260251eca5689cc80af0e0c2b1800f070e07cc00580350a460cb451587d11416083c02f83a305de015c4d540e387060904071800f00160e7c1fc40e3844a038c17d860f07061ea412f833304b62c749df42fb81c61d9417d80e3044a07cc1908d211a0e0eac0da8d72865b5a6451543218c02183c30385230a524854199832085f70e34071c38301c609069f087a881c70e1c005839f0b421644b57860f0b46089417d8b6f063e0e0c34a82ef075a038c0f9800f001600d4a748241079200fc33286db065a038c0058035007e594c68642418c1e168c11282fb16de0c7c1c1869505de0eb407181f3001e002c01a87d10cca1b6c19687d101c60902196c34d1a3d0bee1ba80dd044909060058035135508960f98383001e002c1cf85a30c1e148c2c88525044a4c04a3d94ad05f61ea43498061048223c4156841107ae26644e789c70f6233341d185eb19550bee3b282fa844b0e0c2d18591044a1ea4349806104be0abc1c1860f1032168c3078b6e844b002c1cf85a10b225abc1c185230a5214242088387044a003c1eb805701c60bbc1d3832c87af183c19b805f28c50e9e17780e3001e002ca4c8d0d07ae0e9c2468d6b052b0a549f682b4865b07cc007800b006a0cb43e889aa87f310f41e9cda907a5)) (q (ReplayFast.packedGroup 6 0xdcc5a192572b122bea1b9cc43141211ac553802d24020dcc57d928b0af24a6461a446b84f206bc1708c3f0c52174c92b8afb0b7e466caa98b8488ab0dbc146938502c250a21d0c3a1168611ac14143a188aa11ac1d085710c5230fa235c5bf0b6e2bec2358c3c8ae311542bd861b0ae22e122bdc57924490e862bc823d0ac24f6461a83a1170915e62ec8c0e8ae34fe461a8589188111ae2b8877b231a11ac110802d141111ae5538455270e2f0c952846a8ae34904620445588aa2a9a23bc1d3021e0c5407c84770096052403691948aaf0fd41f7862f0aae12c4985456d87c60f9c8b445458966144a030c583132a15c408a857912fe22bc4c28639072e0184aa7898280c315b44ca89930ae204542bc897f115e261418a86390af6158c2c187830d76561c192898f041e188c19c80610a8915c62bd85630ae115ee2bd8991132615e44bf856d0f061c5c3ae8115086618cc2c1c57b1322264c2bc897f0ada1e0c38b92db0b06158c2b9875d131e04549c480a51305160e4c9857912fe15c408a96091306561caaa898e8ae315ec2b8457d80320eb60b283ac8af726544dc856c8af315b43bd918d132a4a944c89257130a15d4ad681148aeb176cb5d4571886626422b6d38113110bbe29282ee858705749c9404980920b0a13bc04904ed158602487e6851b0124146431180920c42014c0490051061e024818689a30124268455f80921eb2039c04900e500ee024803a88ef012423b455d809220f22a8c0491075153602488368a87012441645418092209a29dc049102914d60248810809701240254533809220021c1c049070514c602494e6812f012404b44f1809213c2297c0490af514a602487da85f3012417c452780921f4a292c0490f9d00ae024802a80f3012403c4523923643d223fc47f222914868a68515228d109e0bc84268a3f0e5c9804183a116060c7bb4501802a0032279c5cd0d7d05d6b2e8174897716bcb4544b786fa1cea252c5bf05060452223c5bd2d2619121fec88b0c3e11ba1f6c5cf2d090f56240863706710d5e2e18680858718943fb824682ef15940bb428f84d20fb41ab41f78b9e0ffc22b844c8177176405d8446817f3f2c0de8ed4813b411c75a81b3200d00de01b83d4801b2b2c04e8a891592003456380bf25490036564809d15120034559965d017f1e3432b953f0ece29d2006c09d151217ec5318ac9062a003431b83a5090229d419c8ac52b0e495c525409d959216c440584132d661e0c3bd8717231a2b2c2e682832cba4a945318ab304ee2b1a006c511013a2a2456485b1001a298c1418aca801b02745448ac90b62202c0068a4b04d22b2c2e680bf14ea0c0c30d91bb0f421e0c3c0877b02de222438b828f158e1484314955b0ede0ff40fb428f805209dca8940bf817e029456340bf95922b2c2e6800d1496263404e8a890c4a47fc05f8ab310ce2aec31b826d082656bc114939e817f462c11480190ea50036006837505ea0e349c280bf024203b4aab400d94ea186c56485b12b5a2b2c563800d2de1027692b8acb131a292c564809d14c61d9c53a953f051e1e0c1618a94863752bca14428f95920b94133861b2a7e561c1478783158a083c38b86230b8648243ae409d959226345258639101609e49aa8a752a7e1e0c3bd878525b6463434e84a515360bdc8e18abb1566102441e818f090204e4209816f023e069c0d5809d096e177c5638857158a188caec833906361fd225bca75131a047c5258ac91012201c12795a50b8650ac5628217271215ac7938569259d12964c68ac926aa29d4a9f87830e06292c54a92491535044608884a72b5d0d1e2b1897284ef4ab411e91830bbe09dc13d83c70ac2209c0a28346894700544c6449787c6057c3304491805a04521e6c3ef0286155c1e6448f805a28f2202c1050f5d0aae155840513d622d219ac3352bad121638f951488ff145488c4469874a00b222ec17925551116a5787e28887177c906428f8b7e46dcabb828e8827312c1b6c44315520db42098bc488870db45e28c49088a2d141bf84430f1a195ca9f8767170d111e226870d2d8d11162228a0b005a312c5c3836d178a3124a9f877b231a0b84623862923823042222c36d26aa2f121b6c44506da2e1c18691d500291116624836d170e2aa4625837d2d721e34371845d0ac6111c57e8221188a15946238433088a2d12223caa918960df462496b90f1a1b8c223445d9552312c1be836d170e3124b5c879125b6173422e803515f91176110876b2b2e3112223d1bf141511163588a0a86db0c7c222836d15511116abf935b0ef64634625837d08871cec6084413a51600521b6c02d14150dae2d995ce86270db493f41cb93de0dac01681cb035a2bba0e5c36b039627bc01696c3175a462c3bd918d180222bc9528b39014a2ff20e5c9ef06d600b45fd85050626104c5d6842715de0dd40e59136884f31dc13496f906ba1cc4b7144138a0a27bc1b5802d286a0dbc2b89136862727bc1b5802d02de05e4a1a8bac839727bc1b5802d0a0a239c1898bad0c7250d41b7954f03960e5c01d431393de0dac016857113de2fec0bc850506d600b42138d1306ea0f5c577847906250dae549836b17f627bc0b98c01088e2ffa1b5ca9313de0dac5ba844315de104c3bd918d0e0e11145d68c01270e4a9459c82e117f9) (ReplayFast.packedGroup 6 0xafc7694245890e0e7208ec621023905de0bb801484870f642b6422f83a64bb2100c61106210796a1583f10675054e1fb96b8829f04ac53e857716e104ae06f875b06f6295206fc37d06fe1242043cfbf203a06fc89340578036344c6bf8cc500ae34ac0d986370b4e166c31c83871b0e0b746af82c114ae05e45304057871235fa00dc01b2782006ca74805700c70dd40164057803653a403181e52782015c01640638036018c7f993c103a240da031c01b29d2018c9e0802d063e4de414f838d03a2446c8a790fd10923f7a031c01b278253a401681cd00af0d0c9bc401b8036015c016903703b247fa02bc063090a006c03194af1f1237bc7f98ca3010e0c7c1978ffb201e037c082805709150416167877680af0a2402b902481bf006c0318ca3010e403c1978ffb063e344ca5780df072e40ca06fcf89200209346f78ff301be053c0208105205e47d415b82430cd21b541a64105840209341f1822f0e9e0adc3bb9008810f018c0958063048a033200dc063295e006c20d806307121adc1dc8105088e021c0a983bb2a0a56fa1ddc3bb2b7d111e00d838900c621941cb43bb849a09441dd870b0915006e031801b1945106e9ec8063163a0d121ddd03d033e38321dccddd033e3e6a031c06307121f8a1b6c11f08250bae0da8060850b5474a15425f84be14e49e5424183f206d40dd8e8082ef085405dc0bb145e28c42e685b1050a197451040bb850a05dc05d888504822222142ca2f146205dc1d28a172cba1e3432b962b146228bc2e680bb13c205dc1d284a3006a591a120d3f9094505de05d89e1145e16c40bb8115050628c20bbc241134227345178a312a7e1decad6918d02ed090605d89e104d2273430d8a2f0b6258f48db877b231a28c41be84a5001a128c2b08176817702ec0d79257134228bc120811505ca28c41bf875528521154a1594af139a21ac1c381668483495c4d08a2f0b6209e451885cd26aa27348dd87830ef61c5c8c692ad02ef4a945164135812613f205dc00d2516128a056c5990b4205dc05684110a0e02ec2cc83ff0b9e16842d9926d249604d493985630f061c0c38b8417083a17b41cf85a3050a57e42368d9e815b090405d80ad0b3216842d9927323861e0c1fe850b07fe1c0c20e809b082e0e7c208846d0a12293a120d6ab017702b42cc85a1082249b450480bb0482281c175836c84831f1c3e183ba8177470c503850b028e14244a78550815b16641ff85a100c209041dc80ad0f861f1c05d811507764a9425b8a0f05c2276a1ddc499231a161c1b640ad815a16641dc83bb0c32492c24d8a3287771044284846d077201842cc83ff0b9e16842d9852b24e604d46cf87830ef61e142b187030e1a1c5c2c6918d0cb6105c20e85ed050a4bdc1cf85a4815b0ee403085990b420ffc05d81150bbe02b43c19272877316642d08177942605dc51d83b9249628da1dcca130c4615cc518844707760e7c1dc931482ef284c30c85a10b320ffc0bb8a370c4628c409a8347264109062cc82411426287c4118a30848301842cc83ff0b4202ec08a82412cba162c50b42418b320ffc2e785a10f221e3438687170cae112c12092730772158c9968cda87770ffc2e785b3089648bc38442eb8b6618ac27991c30f221c5c120825307fe173c386844d01b6112c1dd80450e06106c3c68657233a491c38784c705d504d62d9813524e5169651586f51341168e51186f5133d166620885090b32104423685a122ed16662d185a50b3228122d2c7bf0f7a27ec28589ff140a01842c3918d2d724a949c3837d1402045417089d88b4727f43ba89f88b3319f42cc45a1882221d22ccd27313f11646502882314250ff61fe8a1e8987122401543fd943a07cc50b418786ce061a0f9c1f30f1a195c2d8859083e75ae40f9811506f6277492b899d05ca17343af85ef0eaa1d9c4e4942b276a561c2b18a1907f657ec43a41f38b9a07cc3af8433230608f42f789fb0ac615cc1dc93d90b62116c93583fd1432272450a81cb0986477c10b899c806b0df401a45918c8a281a2c5c0610b9a1f243e68587231a07ccb5c938706fa045417089dc8b0f11842d985cd0e6e1d8c3bd85170a3a17b42f4927307ce057407282532725047608e84cb0925160e08f8732865316bc31e87810d9a1e0c35d8303042e09a449187ab2dae0ca42b4856b108908be11786b90b75078e0f181dd01da033a2bdca5d05c22aaa2bcc1e90ef91246248857b165e4fe42bc4491892215e22bdcb350b122cca2bccb2d166616c45988a570c8a1e1432d8b2b08b64aec08a4571ada2193a290d6b72d6511fe290906c80bf145402f446b84ae0d12216c47f20b50b1e5fc842d17ea18a4235861b0c2e2dcc1638bf288d72ef45fb42c7858e2cdc5fb85cd26aa4fec5d58aed006a0df4548858927f2072a216c41317ee10b42b1857317e648643c1871711162fb2216c46b058f2fdc16385630b6210b45b9861b05062eac2b88bf30c460ecc0e580f92852129c31a457197ee16c42168b7305062eacac38570885b2fdc2d8876705062eaa163c2c70af22eaa1d0c5cd0b62192a163c76707422fdc163842d17550b1e5fb925715da204c16343a186fe0e822bcc42d17ed0e861d08a908ae3495c576446b88662cda1d0c02d13d90dce621837307422f0a1b9ca090ece310c0168aa7170a)))) (q (q (q (ReplayFast.packedGroup 6 0x4abc8d841d184d60dec2ed92b4807b00f403041cb84ca0bf41219174813b02740e881cb1fcd079ea19807100de1ba49c1823e839702740e881c11d25070e3118272837f284c51e85b10c8a18943c18717140a02ec30c81a59116158c14f863481cf02ec1ba8625063e1f943f093850ed60c3410781a52d3248642b185690ad61e14b04865b097e147c281851b0a2e35bc0738b20834b18dc12383972d3658120a8cbb3058e2ed40a886ad039505465d48619176a48ac3bd9289208205445d78a7f074a00b44eb41518b9e16c491587830ef61c5c8c6938723864a9424881cb04ee279205fc0bf06ea2c3c2df815127f2316400a86410f061d4438b93d918f608b40d28c79246630920d2c5bf0a92584417283ed1849054605f836f17b628a41ba8b0f04d216fc56186e50d7606541c491ff061a52bc19b820f0526026c28187e2817f1d9c05f8bdb26f2083c1868151161e09a48c587830d764d64171838d02060d020a8d3f9002a31649c2811b061a4c4c63a861724321e0437c93b106e502fe5ed938502364de410780bf061a0c7c4a18947158628a40b88195202a402ca578f8102a206fc587931318ea48643c1877b0f0a4b6c383869d2b2a213c1a586b107c21b6c5ab921105ea079c8028647034906fe0b88d09063e16fc13486e50d765b5c9ac825124220f7c28f9018817f28a42818c7b073e0c341b987670c325acc3c086f918e25b1462c91d5158606540dc81e9179e406a00ec01b003a1f8a013c027003e0514205406b807e01aa00ed4af0039022e1d483c10bce022c05f8e8d037e241a05fc1c303823e32045c3c10752179c05f808a863b0c7420940498c6e130c024431da29644f42468f6080e7149c13e807324fa1034207831d00550cc62c48a1085fb0f941f3893a840b094c54540ab828a120427e8205015504d63a580d3090204d2165c4ab0759092e128824b21450b0e181878f0f1a1dbc32b8580857b06d49ce42bb92ba224a02bc7bb00ad0ae691587830e2e1c342d8845b25a20aec16542ada14e438c1448e2284eb40d47bb81a11c9109ce0609270849b11942b485e8805f00cc01782930f3d02be12680af08e909367018e470a2a30c2120c27d058649f211cc17b0ee61dec91585f30bea0d7c26f421dacea4cb411c880483fb012c27284f483f716c431d87850cb61e0c38b845b07da5a348e4851d04a60f9c263967881b7410406d41f9805614a448540678c7e19042f985f50b0a019c1ae41e38b6e28d20d9c1f9048240340d98ebe83a306ec0da8e7e839f43b40cecebb037641320cbc3eb079d061e1c39062824b129c1eb411984e642148a39031023244c4030819f295e39147ec93c11dbe0e1c87a9115032e4734202411984e642148188f73033a018207bc5232099025604a84ef049d022e81490210bce401a02ec187011618c40fe84d10206017407b8389071607ec0928257129e046413a85c72aca1d8415685a706660cc4016804d0792078a08cc05d03fa040c10e808b0c62135431980f7071207ec0e781192a62140c475833306620c1c18841cf83fa022c268810300ba03dc1c480270906101c9f584bd27c20cc421f802d009a140a0c3c1fd01161344081805d01ee0e2492e8187132e087424184070a0612f49f0843e824b040c1a2405d8a16140c0e8838902060e2c0fd81fd011613449fc8125042a11ac02e8311022a073c435408b8206551408181fb03fa18d48ea887d0c22022a07bc2150932040c1c581af009a141407b41cf95e20ae41608e5a81ef11b40e78fd721e603dc88941cf85fa02ea081d4af057a07341c582d7039e09340818115005a0e249c242bd8712073c15e823307610ede2cd9670815702ac27e42bd839e0af411a83b18abe1d4c1888b1d03ca0ec215ec82f26f20c4458e83b0849b093401683892e3d09361c4824d0ea60c4458e82bd10d60cec12b83f10abd0af61888b1d285621aa126c1cd039e0e2c16b824d022909ce13990848207040c75782bd1d750b0e13f802a81b716c420185cf1116116c1f6921d089a112c28b851d04a6036c1ed82c286d318a426e4357875a08a21a6c04b01f10d0e3c0878f23310cbe38a86f9231a1e048cc42bf81b6094415f4311805a00d217cc31f086103de12880f685bb0c5cb2642bf85824c6a158c425076d0aae13782b10b260aaa15cd0ab2205096600682150a01013617c81150c6e12041eb8035028e0d144a792270a164754100853b078e08fc12c81392c6e00644178af110d60ae40a183190a6a1424026835702de08c415f89e91ad21e8215fc50b04620b7401680350c360c444f382bf13b10c46016803527021dec38380a7022a0be6b1b805d09ae006426a855f05f20e3216ec02d017600d430d82dd140e18fc3c296370cb6284425f967713f10b7601680350c360ecc50840e181c20b043a39626847747fc016421384d205ec63b92a906ba1cc42fa821281bb31dc3bd9289255100d601a89cb138a2754b8d89d2806b274c05689c3081216c44e289d5017600d406e89cf2d1e27444e3864510461dec4e4918d24f25ae4030837f047503764e388231392188c0834035938a274c05689c3138227542d885d90506045406e89d123be266401a80610ac255644e48369139d03764ea85b10bb218a406e9224857f58dc05d829f897e4722126d0cf21da) (ReplayFast.packedGroup 6 0x4f040314081809e014402a82890535018e0c1954704e9010e312803b00be02cc022833d00c6010c3a5823d07360a9c6d683d680c718946cd916d04da0494ad74043895a36b4190403b8076031c02f82cf056e02cc0e6804f00a2011409d8147046608f4021907d209a416c3e0819712d24b2a021c0b300be00ec11e8147018e032416a82d30086018c9919181032e2c641fc80b080c7010c059805f007608dc0a0813b018e032416a82d303a601146cd902d29fa0b3417782710a860a648f98d3d0529010e059805f00760b3c15b81d3035e013c0288053008a010c8168e41222243c40cf81f11ac61a9c14082890db20a1485b4043835e02cc0e9803b018e017c09d8233059e018c11e8147056e1f040cb839b010240440218e20810306bc02780530102010c68a83d7005a268a040c04f00a239147278e1b0bce4b2a021c003009e01440218045033e481435186a50d221acc9618181070a138c05192350b8249ac4844063809e014c040403b80c6526c05981d3035e017c0288045028e00eca6c882f29a640b472090b721e2067c902866b0e4500ee05980632936074c0d7804f00a600ec040d0271c6644340cf89a2807702cc0a380632936074c022803b205a39040cf817e807702cc0a3805f00c6073499183cd007603c403880b3028e04ec26c80b3035e013c0299609005a52bc4d18122807702cc0a381cd00be00ec1e682350276018c06788cb00f24a141f58175085a03dc0d79609005a363a01dc147046a073407788cb070e00ec46d85b905fe171c2844063816607340c380b3039a413402f804520fa41b4a4d8e051a5a013c028805500a6051c1c6905b2646536403190770ab2020409a849110e221a4443882b238618ac2ec828b0f224894926861b0c321b5a09ad04d026a217c172897a826b41341bd883305ca235a040c0b3039a074c02f92510b520a8a02fc0b30102017c0e693ae8123074c98b405f8086410c040949b1c1e011486980b301224c5c8fa874b267e400c09a90d5093212b40cf90d70a2a017c928893902f6233a048c0430102526c70780b3009e01440d781d32006067c0f886a52586051c048405f809e015402f409180860204a4d8e0f008a434c001932321a2542c86a891704c102069ec8043012202cc04090cf039a410c0e99003005a05fe11c817e812302cc0a38081808a010c86993c11c1e0204a8a80230122024c1c58d5b218e0b649fa84430aa60b7c868844121b243542f386b4810302040219043219e4f04707822f2006067c17540818086410c86793c11c1e011486980b306a609e404082d9088643440db9003021e0ba49f990d527e2435c28a8242836f067c0bf408186a6010c8678d4d036e4be4168859520061cb4040817e85e71fc41bd8824810335340cf80811c1d048e002804f20b63d2c2169119221e12340914295a05a44447b78295216d0b8e0218045104a48d440b42c38ade0312106c04f00a243b48868e332162083414482f2825702cc25884ad02ea236c216832107ae194409587cb25d20c8c28a90bc857b010c02289e5246a2372151c63901660dbc1b8808128562c74702903f0ade0a243d14081810253a20bfc04f00a206d40bf92a103e10a660cf94e91c8105e60e98178845f08bc059412b825622da147c94b05e22552146c04f00a20154702904d25d20f1481f4243882a23b211cc353018908a62b08b3e840308041a0406386e2018c0624223860a088c06281032851088e1828103047507ee535858914bd07de38b827683c7115c1ff87830ef61c0c3868717231a105c20e81f708de10e439d92a505821e6433d832a82732a840fd81e3152e2a8c1d98a990ece29c4111851102725984030422383c61d9c5389257148a07ec54b8aa115460ecc54c96b30f061aec0838223153e0b8452d82a30c462a72111c1e324ae29143b38a71062a07ec54b8aa115460ecc54c96b30f064b6c42b83d5153907ee30c8a9683c72a5c5408aa3154259ccb5985b10f061dec38b918d254a59742ba8a9f153209dc52d41bf874a0a340df8a8d15822ab499992bd0c521e345698575014a29a20dfc5b1074a01fc3a98019248203041148abf24d62a7a0bcc08f250d019e0bc96cd2436019a062c0c507f905d64aa887706f6233a097c02101260a6411140e7825e039c51e412f818a0ff4030827306fa06b48dc812f04d20e941d08a26825f0e944cf40e7818a0ff413993f9074a01845148239042604544d493fb01ce28da062c02f147a164405d402f8c5600bc139812f06020c3401a93bd022a56b4062861b0c5605d4b7682c30b6211ec508412f8c5600bc13981bf06fa0dec1a08061022a04bc08182f5071a03141ba8649017600d43c7878d0c361c7432b922b24fe28420dfc273048600d4017862b0c9a1e3432b822103c60cc431d402f85fa09cc1718269017616fc8db87830f021dec3c286bb0e3a1c1c32d802f066628f40fd94dd051e0af43d081bf00690af605d82bd14250a3e1398269051e0d6c2fc8a13062614820fdc333147a1f9405d81fb14090cce8db877b231a16fc31588f52cba280a198c6170c32283217ec6190662284a171c9a713521ab44cd42db8c320cbc249429f93be5ab20f1c5b103c509ce05d89db05b6279c2d896b30f061e1438b865b13b20996b3b83472d19090e367878d2566)) (q (ReplayFast.packedGroup 6 0x4cdc31582db065e4cd41a181552d8a473c38e83dd093a127c1c78101010a4e043bd918d254a0efa021c05f00aa009c9c0877b231a010c0268b9500ba5b0c5e881d116a20294952847280bb010c02680d900a901360138215004e4fe401a4043863e01740218027005a0132021c027063e010a02ec027063e00b450e805527021dec8c6802700ba074403182f7254a2d542b093f680c7308c01380550c3211f41b4822927ed0176013928b17b20bdc5df4055804e123cb53805d18da01541ba805f0c321be40c493b080bb4fe40134055804e01549fc8c6c80ab2c7c013805517d65b0ca1a8c7b02de22ca02ac05f09822c7c2df861904d246dc3c187810ef61e1435d86f92512196c9d896c502360e7c51e845d18f64f6442c91f3041e46a41498c0b0136068c20485c30a31009e02a802700ba0b2402e802700be128402e8a3d00e6046c031805d004e015402f8619270a0dd458f91b704261e1463d865b074a5b94636407380c60174013805f0c321ccc0d38c7b0d321be49d883a518d9018e02e802700aa017c5d38a3d271607a40b886c080bb015414f8027a7022b5c02a877b0e0e01743158629156e4fdc0df8a7b014e29a48c18433047a177c16e802707de201413d854c80bb1dec8c68ad72ce6192202ac055151a2b5c40d881d00be495c22a8a5114f616fc8dd87830f021dec3c292db0d761be48c6865b254a4fdc1708a690bb6099c32494dd0bee1d5408e942b00ba2b3c3a183a32712081497d405580e6495c22a8063174e2c7c8dd87810ef61e1437c92890d3a2e9c02f8a3d271607a49b586c5034e31ec636816f00a9018e02f808f00c60dfc22a925705c22b6c5938755285250ac58e805d16c2045410b811f112a21fc7994063a7021dec8c69387254a1cec03193f680e7017c5f580730a7e020457595ad011f2f1c239408197d6186414091b70f061dec96d918d254a4fdcaac80a5106a10ca039cbeb0c3201cc57591b70ef6463439d8bbe80e72fac30c80730c8a49d43bd93f7231a56b42b840738afe2f7c327405580aa481a031c2e1167d017e05d82590176018c0b8805f0c3201cc5ae826b06f2485a039c0bb02e256b46438c8306fa18a42e992292c59018e02f925717c1017e05d8619162616fc9cf877b0e0e017c5ae8063190e46fc5f08c87035e0b841788c8280c702ec58985bf001a14042348c6f0422309a02fc05f02ee003202fcb13273e1dec8c69387190d01763118573261a56e42c7855a80ab21fc039405380a6140c02694090189014e02980c5284e01543b3803524ba55f4183405586ce4a340939201267a2272029c0bb00aa017c09e805d04ba014a02fc055035e0e2ca57805f00da4fe40c592ef23ba238202fd4af065a049c0968cf71ade03fc17c405d80aa0e2c09e8053270a238409e80fb012e01e4aff81e524ed0156026838b09ae13543c5805304ba119c1b08159279e4e14abe4053a6f200d4096830680a3043c08b88df068a5514a18404f87ce484a022d43301824832021c02d143900ee30d82b880430174062401f871244dc10f850302fa180c30483ab040100260d793c1043e07d40b0856e800b124452182e50951000e059805f007604140018091275e4cfc19e927d001200141c640099b12082c17987fa800b017c059803b00060cf499f809124fa1d2c0228005001212c40ba91428013017c059803b0006034c01080d100de08fc8fa93af0122046419e933f24fa1d2c02184bf020a4f0445c84b502861564097812b0419001602f80b30076000c069802101a201bc11f91f5275e024408c833d267e49f43a58043097e011428a847f20fa12c42ac812b117204ba001c043097e017c01d8105278202cc15b82d305aa08f411b8003027e009c00280cd2a2a14a401580f1096a0e64004801f0c7203e41a8824f23d618540eb85ad051a0a3c21684bf01ee14543e58e45010242e200fc22f0013000c02184bf0166017c11b80050a5212d4013802b072a00ec06680f12a2a1264027823d2782002402892550156046400f82e3057a0df40bd8946803f34546f8902b1fea0bec20a8515099a19442468f0a800b017c0598003004e1264027823d067a010c01d805500a6011405c8023011e090405582e3057a0df44898975128e100c2ea817b08a24044384879d0e51000e02f823d046602cc15b803b020a4f04002800300a601140b080630046007c04783d1260e15bc8788f6f1c8244444b393ef052a0a0418f8c8e80c702cc01d816127820334a8a806d27224954161404f80be08f401d80452286013c1e783d100e2568a027c05f047a01148a1920d1b1202cc19e82d5007604149e0849909620f5c190804f0046024ca9e82df03ae0832027d13f00764f047198043097e02cc00480512a2a548c8a3847f082a13343288420808700ec02f80b300860cf40318b1d009e12b4153959d0e95013e01d80b3008a366c7b791110146013c08882468147011401d93c11c8206840d1902d2a8e41f2027c04500764f0472080b302ca017c00480050006013c02a805327de0c8c85b825728560cec45682810a5614f48b380a322aa105433740638166010c58e805f0166446401d93c11c92041487d8043000a000c027805301723ddc03193ef064642f4a158281280e028c15b92c301224ebc77186a5206a257c48040638076) (ReplayFast.packedGroup 6 0x2da430d8bdb0c7e1dec3c2918d0d3a4e1c95281a7035212444f2811b013656b42888377026d008600680050026003c8d781e90022009c2d8877d08b63092009c00d001e004c30d8005004205c41818711087a2c5401c837916be56b464280a30c7a1e043c286cd0d3a009c01d85c70826047cb7581ab041e026c41c403b980a028c31e87830e2e1c0c614836b0e1e158c2b2839f0dea320201cc17106b2161490b40218c3600145f180270b622ef4a9f85cd0f6e18a4315878301be27940fb8bcc802700145b591af173d0046007800d000a0044104802680230034007800502e6009c00880dd248100465f18b710b062f2a007c027017609cc01a8303001a001430d843d0b6254fc14e87830f021dec38b86cd0e0e1f543f28a0508b6222c1f68253142647243be84c9099607ac98d8711036a5002006c02d06220314139800f0a1602ec0138011001a0452008c30300d2281401d8a28801b003401680c5028e003c1bb8027068203142b08147000202b401083870a160a04302860b0c220c5c18c85470022004c03880c707960acc0ed40138b1e03142b082b7028e000401091dd00260b544b64013818a02ec28581af03b60cd402c9525015d004613782d905de08b44fb971d13e5003e01680c5001a00840a381dd2832006403d400d805a014c0168021071900160028aaf000a003c22a8a8f009a2b441108a530b7e186401e800d000a003c0268ad10442294c2df86450f021be43c186bb0ef6186422a8a8f04d200e456a8821104a136c1d28ab92b925b149d8830b0612046c42c802700c2083c411955b00260a4c1c8808300210136002803915aa003c01385652d32083c2004039800a003c22a8a8f00722b442db8617009a00f601e80be809b001401c8ad10c2e16dc00780a514d600341d28ab9155e19143c187810d761be49d8811b270a21641ba820f009a294a01cc005001e0294535830d0c4a00341108a530b7e00e45618637074a091c55c8aaf16ca11e42608783127a1aec08d8859041e013619280268073003c22a80050442294c0478a8e801f009c0028aaf00722b540268139093229f430d8821104a00342d8953f08b6173c3c1870d0e2e222c1f6856304a610cc53582e505ce294c92b8a8f0e560b048e4844f089a13242658393001d0136013800d000a29f430d922b0f021be455c804d00c100e60028a7d0c36009c91587830e2e2abc0068027000a04e422d84bb00722b42026c6c5155d00e631196b30f061c5c30c81a50271001601380670d5a5acc02680390c6e00141d2878903f6029455a835723fd019e01c8005074a009c2c48aa4809b00e4002804d15060e9454286ad004d013622a80048073001422a803901262a1a01cc027000a01842c48067037e2ac2002c0910c3600e40498097000a2a1c31f885d0f06298496d95ad086629242b193890ae62af2002c00d012200e404b80a7004e16c430d863f0f0a196c3bd918d0f061c5c09c873b2cee222c1f688f5097e158c31a86230866001442e8a3f0fe2013453240a78122186c006863f0f0a196c3c086cd0f061c5c04b8281014e21743ea80270b62162405580b10272477cb3b888b08b60fb403087f107ce14740f7815d02d502c62e685b10f061c5c09c81e304ee2962055d5ad14bd029e048861b0c7e00e40538151004e16f42c481e31501029e01c87f90ff6024430d800d0c7e1e1432d877b231a1e0436687830e2e025c8ef84910bb604e432485f9004e16c4b3b888b08b60fb403083e70a3a094c17392cf0e7e2a0a051c5b1004d025e04b86f70121025e01c8091001a279418180690be2205c30d863f0f061e1438b865b012e009c2d881392cee222c22d83ed07ce147412980e528a9025e048803913ca003404b95f70271025e30d85bf0c7e1e1432d87830e2e205c013804d02722b34311826481270bdc09c4039a4ae02449a987830e2e024c01382790c3616c42e68bbd255a00e2049c091001a018401381390c362ef42fc87b70b624d4c3bd918d254a1e1432d87810d9a1e0c38b96771116116c1f684bf07ce158c28e82530c6a07bc0f686230492024c1fd8a470fd6484c39f409386a615ec1c087f12dd60a1c3764091801a02440498a770b6e48643c1877b0e2e463401385cd2cba29cc13b92a514f1024e00680270b62188c32087830f0a1c5c32d82650271024652a80270b620a0c536809314ee0244537846107f6495c52040938b620a0c53692190f061c5c92b8a4105ca0fb4538409194aa009c2d8828314da170c92b8755148250ac172930d0ac60892047c42700c10216ac2838c81033b74958908280e70ad435786fc80c7059c10d81bb1b09010e12a804280bf08c40fe405d881a091202ac00312a501362f7832880870f9c39440378f7600da017c1690291009e017802718a500be017802705ee304a017c02f008601541d28027155a2e2c02e802718a62f2492b8b010b7e186c0268aac80bb009c1d28b8b087a314a02ac027042a2842021c02706e500be01383730086009c556802f1716186c629843d1792495c58085bf009b56241788b4705c2313a017c02718722ab422a80271792314c8d7802e8087009c02196c31792009c61c804d035a2c02026c5bf004e314c3158283168e48f405285d3189d010e0168a11004f009c0d7805f0c320154021847b0982))) (q (q (ReplayFast.packedGroup 6 0xb848d1805f08320c5428480270c72012c19c935500261e1434e87830e2e49540c7818d0eaa08dc01583f5070e495ca1580c3069a1854a148b1d071200642d884e5000200c41ca842b086e072c4868055007b25a49678128806300141ce803100ea0f0c9c8403192ca0e1c27b816f079e126409f8af5007a114c6a485e9070e06740068129030600c4343848d008500f606a819d01fa13a404d81ab035207a40dd80211d860a3ca1e403b838e5464023403990c2484201ad355006700b4000402980024f04a918d1a804b0fd40ad400f8c22122424384ed04810006013800f004a0314000836f286a014c0429384804b00049fc800f800211540074001800e495c0008115006a54fc3bd918d0052001c05d965d270e00940f94029800204542e880352a7e1e0c38b86bb1352561c172875d064a28dc2b1820f2bf602ecb4189f68003001c00080bb13521f943f08279006a54fc3c2865b0ef64a243c187170e1a4b6c30d8a051116036c2b18a291426208c50f91c9097e57fc93e83d5031e063451b821d10ae28ea000c007006a173413c953f0ef646343c187170c3616c431c8315234649549568389070e05bc1a0875501762c74a15965d03e6000494584f7000a489495285f90be226943ec8a0f1166289424083d507ea030c51982170f56093498891e8804b4a2c00240238012031442892ea803f0654004400f81ce001a004c01f00120014281908d206e06d48a74009801e1574004400f801e007c27e8481000a52bc2ae803901890026007801f000a05b427e848109f20024062400f803e003c011855d000d008e0118025081e00a40244023a95e10242ae8007074a0524062930700da042c28487e2804307a41b64019a9d618c40834013922a48aa008c37506e2001a007c1f503ba0012006c00d037608ac731400d870e073c24a8e051d423c84094803f02ae094415f80e10822117c23681e0800f001c0b78010800f003400280230032008400c8023001a001c58e80052782118a003c00d0a220064006800703223524aa84007804600340028033003218dc9e0800f0026118c2be8007057611d2003c03306ee00641508023001a18dc9e087b3000a003c00981e9013a06cc12884630afa0a041528509086e25c42968845007e001c0398e8e8033008c007800d000a011429b87e30082006402b803b007a0e1c3d98b0900b6009c2be815b038e13dc04685030c5e09442738247069e004c19e86dd03d20ef424a849680af0064011800d02620012022cb1d0083008c00680050032118a01ec023003200340028463001e008c3f1850929da003c01181c700660e1c02d87e30032035c1bb82810b8e52e4211842b12de140c273803d09660e740a2808d09ee00ac128814d069e02f44be86db24261b24a6883d90a963b5a01ec00f00461f8c0068033007610ac28184e706ee0064a5c803d0066003c30280230fc6003401d850309ce0e1c02d8453000a0fd401381990bc615e4009403d87a6091c036854123ba17fa01dc00f001a00ea00cc00f001a006401dc6370a06015a00cc023001e003400280190ade2c740fa40198066003c00d850906ee171c2818409004e00ec22084e7070e008c0068b070a260abc00c804509722c740ad83f5040e532201dc5c7001a47d43ca952327c220e41d782268067008c007800d000a06c458e8537098a00cc0f48012806700147f581c127823a5a011c02307124074007800d000a449c04381c1163a3b2c9e08136804700346178023071200ec2b380328077003400286371a1235d406f81b88067003400783890046009c01d838b0066027c01e4033801a0e240118027007630bc9a2838b000a03cc9e085310f4e052c2678cd5199e018414b896301d60f8c128814f01be153c42280330852236201ec005064e11640508ad9171201dc1f1815f029e037c2a7888701322372011c389001a30bc2b3800d001e009c01d838b000a008c076848503fe1e9c0a58ae32782116456c83e3089201045c4854f0141008e006800f004e00ec1c5800505ae50ec01e81ff02421e9c0a584cf19aa333c045896301d60f8c02c80230ec259f40308251232e211403e40619f62402c0de8ebc80471e9c0ff838b185e02dca87933b00460d24288851307960d9427392ee80b30f8c15b82ab15b22e24a158251092e0164705403d801a0e2c16b83b7001e009c01d82b700da035407982ab285600f4317809f064e11640508ad91712382c1f1826301ea0134267849700b34c6c36e82b52745013608982fa807b003c006800501162c74154403b871600141118109095603b4319808a807304c400293c100121f8a010d3c102610046008800f0026003400281e9004200ec01e838b0072439c0269104807313ac01391030072439201ed06309d6418201dc389001e0034002801303d200440108387007600f482d804d8072009a01ec00f001a001400981e900220e1c01d84eb004e00e482c403b8712412c275904c8043003c009800d000a07a401d838700420e247f34021801e00340028021002500e612881e9007100860f48389004e3fa42d8924104a2008201dc00f0026003400281e91fd60e2c802800503d2402c1288027007316c492080218efa1dec3c280e908ca1a8434e81a7108a010401f81c48023003c009800d000a07a400881950042) (ReplayFast.packedGroup 5 0x1d02006c3630712495c0018639006e172400695b1074e10ec488831c801b000401380030c7238c400e80168017495c0d784550eaa50ac0138315000618e498c9427234a462413f8b1d10d6002c1c59543055a2b740a98ae4800718e4001803124ae0c540069427232646948c4827f001e50a43aa800b821e002c00c813f0a5200bc9c1400f84320002006c00f02de00a4002800106de495c0018027001a026c2d886410f061e1435d869d035206ac0f4802115c20a44592400da4ae0dbc3aa942b0c7200a4a14857d295e003c087836300020e1c18a8031000600341fa862f04b6155c009803325d6009400e84ed0aaa1db2019c4f1095e143a012c90d12d613dc002819d03c204a40c1805504964a4a009d42908ee05e2006d25706de1d54a158029285252bc0078027000a00041c380310006004c68d9519262e0e1c0ce81e10bce19dc0064013870e495c1b78755285618e418a8029285215f4b0283390186009c0008003295e25ac0078363006233bc06b80130b1e167401292eb0a0600cc01ad1f70bc100ce1f981c8804b52bc27b80012a3200ec2a28471193a04cc02740138c720ce467d94af021e000400e92eb192a32742a2801327062c4200ec509085e0252009c001000a07a4229877c801f00a40028001070e0dbc18a92570062000c31c827d24a200242cb859f28521d5401394af0596070c019801d00b6140c00783f5004a004c0cc84530a8a1e149c1865b25762c42019c029000a0004001925104fe09f41b78031001218e4a1494af059613dc2cb87550386495ca1580270b3e0e1c18a809b019602d41f48d3b0f6602740d98185083e01b40f38251069e013436f862f00261c4c9ae8785232e1a7401f803303d206d4269938d114900ce27d8e9a806300c4081823b000100c61c491a504fe46248c98315284e000c31c9345285201440b19391067e14a4b208805270500a61b7803280331c6c1c6400ba72222741c64003800649548d18001006a002c9aa942907122c7439c850325d5002e01a85108007468c01a82e124aa0c5492b93550c72012c0c7818d070e009ca148755069a0ce400c838907ea2c7411b942b0c2a00ac00195190052144c4b28499096601741cf84192a32004c3c2865b0f061c5c27b85b10002001400584532b6217a42f692bb11ee00ec14784e08017004c3bd918d0f061d4427b80c30f66072c00580810bce018c01c90de8017043447f8c81254a31f2001c0270c7200d4025831506724d548d1838904f250a458e925500320fd41c392570eaa50ac06184e500020b8402f8509083200c4a7482d5049e002c21a84e9121a000c01e4031806a)) (q (ReplayFast.packedGroup 4 0x52bc51c82b1189a01943ee800a802f14242224013805a142400982030aa1004e0168509002636c41eb401383be0854187400f805a003c282801b033647fa007c30d0682080c0ec85090aa10036003802d00060012005c41308c20b1a001c1af000618e492b831508aa002c8c99251001200042cf838728521d54013857d071252bc019942b001a0d5427b83f50a124f041f48437083e02740d983b509d2153c2f3803f1da90036000831b1125002ea14810f035e000c0058389000252bc0098193001e005c3aa810f0c7215f4a5780030712004c0c984e5069a18bc311800d05aa0e1c92b845528560b140138cfb046e00ac30a82e109ee5504ad8959f00da0354208939109320064a8c84b31222072c76884ff228a106403540198dfe11fc21b841909d20064a9b9213221500664a5927512a9003e18a800b021e06bc00183890c7252bc00981930afa0d8c92b84550eaa50ac007958f00325504acf806d08124e4408383d50c5e1784006401980020e2400180179c6213ac07140138002063c04485031c61003e31c94af000215f41b183870712009c3aa810f062a495c001802b03261034243838307ea0ce430a800d0b1e003c71880170a1210ac01a839c801f043c0158193081a5504ad8959f00de01b411f939103f210dc48890eb0f6e) (ReplayFast.packedGroup 3 0x400687530012002c2888009001600140018007074a144a004c00b000a000c0038389003e0e9400487bb061a18941a083d704da52bc27680228017003c0058215005a236c1eb830d06820504971833f0c4a00a41c48011080201fc3478203075e170c29282ed0c6a070c12f85330a5e13b4187400f842a00b418683890682075400780130c6e140c43c401387ae14342738444801f00b4186821506820504971833f00161434186863707ae01fc3478203090e0ebc01580a900f1002e0148215002a00b418683890022009c007823b0a12004c0ea80172af202dc038850d0c6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27707 : (runProg 6 (evenMask 217) (s27707,get4 s27707 0) p27707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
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
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h64 h78 h91 h95 h96 h103 h106 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s27707 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4080 u103 103),(R Z7328 u46 46),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4854 u78 78) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),(R Z5679 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2932 121),Z6788,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4238 u120 120),Z7474,(R u1 Z181 1)⟩,⟨Z1076,(R Z4968 u103 103),Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R (R Z5842 u112 112) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3417,(R Z6921 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4526 u103 103) u112 112),(R (R Z7691 u30 30) u92 92),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5153 u106 106) u120 120),Z1235,Z1235⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6238,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3671,(R Z7058 u30 30),Z3671,Z3671⟩⟩,⟨⟨Z621,(R Z4734 u78 78),Z621,Z621⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5372 u103 103) u127 127),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u53 Z2722 53),(R Z6562 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3876,(R Z7178 u30 30),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4117 u127 127),(R Z7364 u95 95),(R u65 Z29 65)⟩,⟨Z908,(R (R Z4876 u78 78) u112 112),Z908,Z908⟩,⟨(R Z1950 u46 46),(R (R Z5724 u103 103) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2956 57),(R (R Z6836 u47 47) u92 92),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z248,(R Z4285 u112 112),(R (R Z7518 u46 46) u92 92),Z248⟩,⟨Z1116,(R (R Z5008 u103 103) u120 120),Z1116,Z1116⟩,⟨(R Z2214 u47 47),(R Z5990 u30 30),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3460,(R Z6943 u47 47),Z3460,Z3460⟩⟩,⟨⟨Z461,(R (R Z4585 u106 106) u127 127),(R (R Z7734 u30 30) u95 95),Z461⟩,⟨Z1290,Z5194,Z1290,Z1290⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6310 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3725,(R Z7079 u47 47),Z3725,Z3725⟩⟩,⟨⟨Z657,(R (R Z4761 u78 78) u112 112),Z657,Z657⟩,⟨Z1720,(R Z5407 u127 127),Z1720,Z1720⟩,⟨(R u117 Z2747 117),(R Z6658 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨(R Z3978 u78 78),(R Z7211 u46 46),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4154,(R Z7412 u92 92),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,Z4905,Z970,Z970⟩,⟨Z1973,(R (R Z5764 u106 106) u120 120),Z1973,Z1973⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z6866 u47 47),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z304,(R Z4381 u106 106),(R Z7564 u47 47),Z304⟩,⟨Z1137,(R Z5032 u120 120),Z1137,Z1137⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨Z3540,(R (R Z6988 u46 46) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u91 Z531 91),(R Z4634 u120 120),(R (R Z7778 u46 46) u95 95),(R u91 Z531 91)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z5268 u106 106),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨Z2608,Z6382,Z2608,Z2608⟩,⟨Z3776,(R Z7114 u46 46),Z3776,Z3776⟩⟩,⟨⟨Z719,(R Z4785 u78 78),Z719,Z719⟩,⟨Z1789,(R Z5542 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2763 53),Z6733,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R (R Z4008 u78 78) u103 103),(R Z7255 u30 30),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4190,(R (R Z7449 u30 30) u46 46),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),Z4929,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,(R (R Z5801 u112 112) u127 127),Z2044,Z2044⟩,⟨Z3352,(R Z6897 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z346 4),(R Z4472 u103 103),(R Z7641 u92 92),(R u4 Z346 4)⟩,⟨(R Z1181 u95 95),(R Z5081 u112 112),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6154 u46 46),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3589,(R Z7027 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z574 68),(R Z4689 u127 127),(R (R Z7812 u46 46) u47 47),(R u68 Z574 68)⟩,⟨Z1479,(R Z5299 u120 120),Z1479,Z1479⟩,⟨(R Z2665 u123 123),Z6486,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3823,(R (R Z7141 u46 46) u95 95),Z3823,Z3823⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z4819 u78 78) u112 112),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u4 Z1834 4),(R (R Z5568 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z6766,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,⟨(R (R Z4045 u78 78) u127 127),(R Z7288 u46 46),(R (R Z4045 u78 78) u127 127),(R (R Z4045 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4095 u112 112),(R Z7339 u46 46),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R Z4860 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1905 117),(R Z5698 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2940 121),Z6794,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4257,(R Z7479 u46 46),(R u65 Z206 65)⟩,⟨Z1088,(R Z4972 u112 112),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z5856 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,(R Z6928 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),(R Z4535 u103 103),(R (R Z7699 u92 92) u95 95),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),Z5160,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z6256 u30 30),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3682,(R Z7064 u46 46),Z3682,Z3682⟩⟩,⟨⟨Z640,(R (R Z4741 u78 78) u106 106),Z640,Z640⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5376 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2729 53),(R (R Z6592 u47 47) u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3880,(R Z7184 u46 46),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4122,(R Z7368 u95 95),(R u65 Z33 65)⟩,⟨Z915,(R (R Z4882 u78 78) u127 127),Z915,Z915⟩,⟨Z1959,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1959,Z1959⟩,⟨(R u57 Z3010 57),(R (R Z6844 u30 30) u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z258,Z4293,(R Z7525 u30 30),Z258⟩,⟨Z1122,(R (R Z5014 u106 106) u112 112),Z1122,Z1122⟩,⟨Z2220,Z6006,Z2220,Z2220⟩,⟨Z3472,Z6965,Z3472,Z3472⟩⟩,⟨⟨(R Z490 u106 106),(R Z4596 u112 112),(R (R Z7739 u30 30) u95 95),(R Z490 u106 106)⟩,⟨(R Z1313 u30 30),(R Z5207 u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6334 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3730,(R Z7085 u30 30),Z3730,Z3730⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4767 u78 78) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1735,(R Z5521 u103 103),Z1735,Z1735⟩,⟨(R u117 Z2751 117),(R Z6674 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z3983 u78 78),(R Z7228 u30 30),(R Z3983 u78 78),(R Z3983 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4166,Z7428,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),Z4913,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1984,Z1984⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6875 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z321,Z4390,Z7576,Z321⟩,⟨Z1152,(R (R Z5038 u112 112) u120 120),Z1152,Z1152⟩,⟨Z2253,Z6106,Z2253,Z2253⟩,⟨Z3548,(R (R Z6997 u30 30) u46 46),Z3548,Z3548⟩⟩,⟨⟨Z541,(R Z4653 u112 112),(R Z7785 u95 95),Z541⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5276 u106 106) u127 127),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2613,Z6418,Z2613,Z2613⟩,⟨Z3783,(R (R Z7124 u46 46) u92 92),Z3783,Z3783⟩⟩,⟨⟨Z733,(R Z4790 u78 78),Z733,Z733⟩,⟨(R Z1813 u103 103),(R (R Z5547 u106 106) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6737 u92 92),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,⟨(R Z4013 u78 78),(R (R Z7262 u47 47) u95 95),(R Z4013 u78 78),(R Z4013 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4211 u103 103),(R Z7456 u95 95),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z4933 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2052,(R Z5807 u120 120),Z2052,Z2052⟩,⟨Z3359,Z6905,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z353 4),Z4482,(R Z7650 u30 30),(R u4 Z353 4)⟩,⟨Z1195,Z5109,Z1195,Z1195⟩,⟨Z2323,Z6174,Z2323,Z2323⟩,⟨Z3596,Z7038,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z587 68),(R Z4693 u120 120),Z7821,(R u68 Z587 68)⟩,⟨(R Z1497 u95 95),Z5332,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2678,(R Z6510 u92 92),Z2678,Z2678⟩,⟨Z3830,(R Z7148 u46 46),Z3830,Z3830⟩⟩,⟨⟨Z762,(R (R Z4825 u78 78) u127 127),Z762,Z762⟩,⟨(R u68 Z1848 68),(R Z5580 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2880 u64 64),(R Z6770 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z4050,(R Z7296 u92 92),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4100,(R (R Z7350 u47 47) u92 92),(R u1 Z18 1)⟩,⟨Z869,(R (R (R Z4864 u78 78) u106 106) u120 120),Z869,Z869⟩,⟨Z1924,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1924,Z1924⟩,⟨(R u121 Z2944 121),(R Z6819 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4270 u103 103),(R Z7486 u47 47),(R u65 Z213 65)⟩,⟨(R Z1100 u30 30),(R Z4992 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2158 u46 46),Z5957,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3441,Z6933,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4550 u103 103) u127 127),(R (R Z7715 u47 47) u92 92),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5173 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6278 u46 46),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3691,Z7069,Z3691,Z3691⟩⟩,⟨⟨(R Z646 u78 78),(R Z4746 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5383 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2738 117),(R Z6614 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3884,(R Z7191 u92 92),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4134,(R Z7385 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R (R Z4888 u78 78) u112 112) u127 127),Z940,Z940⟩,⟨Z1965,(R (R Z5746 u103 103) u127 127),Z1965,Z1965⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z6852 u46 46) u95 95),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4298 u120 120),(R (R Z7536 u47 47) u95 95),(R Z276 u78 78)⟩,⟨Z1126,Z5021,Z1126,Z1126⟩,⟨Z2230,(R Z6018 u47 47),Z2230,Z2230⟩,⟨Z3496,(R Z6971 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R Z514 u27 27),(R Z4606 u120 120),(R (R Z7756 u30 30) u47 47),(R Z514 u27 27)⟩,⟨(R Z1335 u92 92),(R Z5228 u112 112),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2582,(R Z6340 u47 47),Z2582,Z2582⟩,⟨Z3739,(R Z7091 u46 46),Z3739,Z3739⟩⟩,⟨⟨Z706,(R (R Z4774 u78 78) u106 106),Z706,Z706⟩,⟨(R Z1760 u106 106),(R Z5525 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6692 u46 46) u47 47),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨(R Z3987 u78 78),(R (R Z7238 u30 30) u92 92),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4170,(R (R Z7434 u30 30) u92 92),(R u4 Z145 4)⟩,⟨(R u4 Z987 4),(R Z4917 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2003 u47 47),(R (R Z5782 u106 106) u127 127),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨(R Z332 u103 103),Z4398,(R Z7609 u47 47),(R Z332 u103 103)⟩,⟨Z1165,(R Z5046 u127 127),Z1165,Z1165⟩,⟨(R Z2267 u60 60),Z6122,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3569,(R (R Z7005 u46 46) u95 95),Z3569,Z3569⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4669 u112 112) u127 127),(R (R Z7794 u47 47) u95 95),(R u4 Z554 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5281 u120 120),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2639,(R Z6450 u92 92),Z2639,Z2639⟩,⟨Z3789,(R Z7129 u30 30),Z3789,Z3789⟩⟩,⟨⟨Z740,(R Z4794 u78 78),Z740,Z740⟩,⟨(R Z1817 u103 103),(R Z5555 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2810 53),Z6742,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨(R (R Z4023 u78 78) u112 112),Z7272,(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4219,Z7462,(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R Z4941 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5822 u112 112) u127 127),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3382,Z6911,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z367 68),Z4493,(R Z7670 u47 47),(R u68 Z367 68)⟩,⟨(R Z1207 u32 32),(R Z5134 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2334,Z6206,Z2334,Z2334⟩,⟨Z3620,Z7047,Z3620,Z3620⟩⟩,⟨⟨Z602,(R Z4705 u127 127),(R (R Z7827 u46 46) u47 47),Z602⟩,⟨(R u96 Z1528 96),(R Z5339 u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2692 u60 60),(R Z6526 u92 92),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3840,(R Z7159 u46 46),Z3840,Z3840⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4842 u78 78) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1859 68),(R (R Z5662 u103 103) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2916 57),(R Z6776 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z4055,Z7302,Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R Z7357 u30 30),(R u65 Z24 65)⟩,⟨Z885,(R Z4870 u78 78),Z885,Z885⟩,⟨(R Z1946 u46 46),(R (R Z5718 u103 103) u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z6825 u46 46),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z225,Z4278,(R Z7508 u46 46),Z225⟩,⟨Z1107,(R Z5003 u103 103),Z1107,Z1107⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨Z3454,(R Z6937 u95 95),Z3454,Z3454⟩⟩,⟨⟨Z436,(R Z4566 u106 106),(R (R Z7724 u47 47) u92 92),Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5179 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6294,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3713,(R Z7073 u95 95),Z3713,Z3713⟩⟩,⟨⟨(R Z650 u78 78),(R Z4752 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1698 65),(R Z5393 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2742 117),(R Z6642 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨(R Z3959 u120 120),Z7196,(R Z3959 u120 120),(R Z3959 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4143,(R Z7393 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R (R Z4894 u78 78) u120 120),Z956,Z956⟩,⟨Z1969,(R (R Z5757 u106 106) u120 120),Z1969,Z1969⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6859 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z281,Z4373,(R Z7554 u47 47),Z281⟩,⟨Z1131,(R Z5028 u127 127),Z1131,Z1131⟩,⟨(R Z2239 u123 123),Z6038,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3505,(R Z6978 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z523,(R Z4623 u112 112),(R (R Z7764 u30 30) u46 46),Z523⟩,⟨Z1339,Z5249,Z1339,Z1339⟩,⟨Z2602,(R Z6362 u30 30),Z2602,Z2602⟩,⟨Z3759,(R Z7107 u92 92),Z3759,Z3759⟩⟩,⟨⟨Z711,(R Z4778 u78 78),Z711,Z711⟩,⟨Z1765,(R Z5533 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2759 53),Z6719,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z4003 u78 78),(R (R Z7248 u30 30) u95 95),(R Z4003 u78 78),(R Z4003 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4175 u120 120),(R (R Z7440 u46 46) u92 92),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),Z4925,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2036,(R Z5795 u127 127),Z2036,Z2036⟩,⟨Z3335,Z6889,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z339 4),(R Z4417 u127 127),(R Z7630 u47 47),(R u4 Z339 4)⟩,⟨(R Z1177 u95 95),Z5067,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6134 u95 95),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3583,(R Z7018 u46 46),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z561 4),Z4673,Z7803,(R u4 Z561 4)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5292 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2658,Z6470,Z2658,Z2658⟩,⟨Z3799,(R (R Z7134 u30 30) u47 47),Z3799,Z3799⟩⟩,⟨⟨Z749,(R (R Z4815 u78 78) u103 103),Z749,Z749⟩,⟨(R u4 Z1827 4),(R Z5562 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2820 53),Z6746,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z4031 u78 78),(R Z7280 u47 47),(R Z4031 u78 78),(R Z4031 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4228 u112 112),Z7468,(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),Z4947,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2083,(R Z5831 u127 127),Z2083,Z2083⟩,⟨Z3388,Z6915,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z378 68),(R Z4510 u127 127),(R Z7678 u46 46),(R u68 Z378 68)⟩,⟨(R u96 Z1216 96),(R Z5148 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2345,(R Z6222 u47 47),Z2345,Z2345⟩,⟨Z3641,Z7054,Z3641,Z3641⟩⟩,⟨⟨Z609,(R (R Z4718 u120 120) u127 127),(R Z7838 u46 46),Z609⟩,⟨Z1567,(R Z5359 u120 120),Z1567,Z1567⟩,⟨(R u124 Z2706 124),(R Z6546 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3868,(R (R Z7167 u46 46) u47 47),Z3868,Z3868⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4849 u78 78) u103 103) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1864 68),(R (R Z5671 u106 106) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2922 57),(R Z6782 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z4065,(R Z7310 u30 30),Z4065,Z4065⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4082 u106 106),(R Z7329 u47 47),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),(R (R Z5689 u112 112) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2933 121),(R Z6789 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4239 u120 120),(R Z7475 u46 46),(R u1 Z182 1)⟩,⟨Z1077,(R Z4969 u106 106),Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R (R Z5843 u112 112) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3418,(R Z6923 u95 95),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4528 u103 103) u112 112),(R (R (R Z7693 u30 30) u46 46) u92 92),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5156 u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z6246,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3675,(R Z7059 u95 95),Z3675,Z3675⟩⟩,⟨⟨Z637,(R Z4735 u78 78),Z637,Z637⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5373 u106 106),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u53 Z2724 53),(R Z6570 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3877,(R Z7179 u95 95),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4118 u127 127),(R Z7365 u95 95),(R u65 Z30 65)⟩,⟨Z911,(R Z4877 u78 78),Z911,Z911⟩,⟨Z1952,(R (R Z5728 u103 103) u120 120),Z1952,Z1952⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z6839 u30 30) u95 95),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z249,(R Z4286 u112 112),(R (R Z7519 u47 47) u92 92),Z249⟩,⟨Z1117,(R (R Z5011 u103 103) u127 127),Z1117,Z1117⟩,⟨Z2216,(R Z5994 u95 95),Z2216,Z2216⟩,⟨Z3469,Z6944,Z3469,Z3469⟩⟩,⟨⟨Z462,(R (R Z4586 u106 106) u127 127),(R (R Z7735 u30 30) u95 95),Z462⟩,⟨Z1302,Z5199,Z1302,Z1302⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6318,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3726,Z7080,Z3726,Z3726⟩⟩,⟨⟨Z663,(R Z4762 u78 78),Z663,Z663⟩,⟨Z1726,(R Z5408 u120 120),Z1726,Z1726⟩,⟨(R u117 Z2748 117),(R Z6660 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z3979 u78 78),(R Z7212 u47 47),(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4158,(R Z7420 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),Z4907,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1974,(R (R Z5767 u106 106) u127 127),Z1974,Z1974⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z6870 u46 46),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z306,(R Z4382 u106 106),(R Z7567 u92 92),Z306⟩,⟨Z1146,(R Z5035 u127 127),Z1146,Z1146⟩,⟨Z2246,Z6082,Z2246,Z2246⟩,⟨Z3545,(R (R Z6989 u47 47) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z532,(R Z4645 u127 127),(R (R Z7779 u47 47) u95 95),Z532⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z5269 u106 106),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2609,(R Z6386 u46 46),Z2609,Z2609⟩,⟨Z3778,(R (R Z7118 u30 30) u92 92),Z3778,Z3778⟩⟩,⟨⟨Z722,(R Z4787 u78 78),Z722,Z722⟩,⟨Z1793,(R Z5543 u106 106),Z1793,Z1793⟩,⟨(R u117 Z2785 117),Z6734,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R (R Z4009 u78 78) u106 106),(R Z7259 u95 95),(R (R Z4009 u78 78) u106 106),(R (R Z4009 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4198,(R (R Z7450 u30 30) u47 47),(R u68 Z163 68)⟩,⟨(R Z1018 u92 92),(R Z4930 u112 112),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2046,Z5802,Z2046,Z2046⟩,⟨Z3353,(R Z6898 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z347 4),(R Z4474 u106 106),(R (R Z7643 u30 30) u95 95),(R u4 Z347 4)⟩,⟨Z1182,Z5082,Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6158 u47 47),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3591,(R Z7028 u47 47),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z577 68),(R Z4690 u127 127),Z7818,(R u68 Z577 68)⟩,⟨Z1481,(R Z5303 u120 120),Z1481,Z1481⟩,⟨Z2666,(R (R Z6494 u30 30) u92 92),Z2666,Z2666⟩,⟨Z3826,(R (R Z7142 u47 47) u95 95),Z3826,Z3826⟩⟩,⟨⟨(R Z757 u95 95),(R Z4820 u78 78),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u4 Z1836 4),(R (R Z5571 u112 112) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2872,Z6767,Z2872,Z2872⟩,⟨(R (R Z4046 u78 78) u127 127),(R Z7290 u47 47),(R (R Z4046 u78 78) u127 127),(R (R Z4046 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4096 u112 112),(R (R Z7343 u30 30) u92 92),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1907 117),(R (R Z5704 u120 120) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2941 121),(R Z6796 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4258,(R Z7480 u47 47),(R u65 Z207 65)⟩,⟨Z1092,Z4974,Z1092,Z1092⟩,⟨(R Z2131 u106 106),(R (R Z5859 u120 120) u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3427,(R Z6929 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),(R Z4536 u103 103),(R (R Z7700 u92 92) u95 95),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R Z5161 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2440,Z6262,Z2440,Z2440⟩,⟨Z3683,(R Z7065 u47 47),Z3683,Z3683⟩⟩,⟨⟨Z641,(R Z4743 u78 78),Z641,Z641⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5378 u106 106) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2735 53),Z6602,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3881,(R Z7185 u47 47),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4123,(R Z7374 u47 47),(R u65 Z34 65)⟩,⟨Z916,(R (R Z4883 u78 78) u112 112),Z916,Z916⟩,⟨Z1961,(R (R Z5739 u103 103) u120 120),Z1961,Z1961⟩,⟨(R u57 Z3011 57),(R (R Z6845 u30 30) u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z264,Z4294,(R (R Z7527 u30 30) u46 46),Z264⟩,⟨Z1123,(R Z5016 u106 106),Z1123,Z1123⟩,⟨Z2222,Z6010,Z2222,Z2222⟩,⟨Z3489,Z6966,Z3489,Z3489⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4598,(R Z7742 u30 30),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1314 u30 30),(R Z5224 u103 103),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2560,(R Z6336 u46 46),Z2560,Z2560⟩,⟨Z3732,(R Z7086 u95 95),Z3732,Z3732⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4768 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1736,(R Z5522 u106 106),Z1736,Z1736⟩,⟨(R u117 Z2752 117),(R Z6678 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨(R Z3984 u78 78),(R Z7229 u95 95),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4167,(R Z7430 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R Z4914 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1998 u47 47),(R (R (R Z5773 u106 106) u112 112) u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6878 u46 46) u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z328,(R Z4393 u112 112),(R Z7586 u92 92),Z328⟩,⟨Z1154,(R (R Z5041 u112 112) u127 127),Z1154,Z1154⟩,⟨Z2255,Z6110,Z2255,Z2255⟩,⟨Z3550,(R (R Z6998 u30 30) u47 47),Z3550,Z3550⟩⟩,⟨⟨Z546,(R Z4655 u112 112),(R (R Z7787 u46 46) u95 95),Z546⟩,⟨(R (R (R Z1417 u27 27) u32 32) u60 60),(R Z5278 u112 112),(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R (R Z1417 u27 27) u32 32) u60 60)⟩,⟨Z2623,(R Z6434 u46 46),Z2623,Z2623⟩,⟨Z3784,(R (R Z7125 u47 47) u92 92),Z3784,Z3784⟩⟩,⟨⟨Z735,(R Z4791 u78 78),Z735,Z735⟩,⟨(R Z1814 u103 103),(R (R Z5550 u106 106) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2807 53),(R Z6738 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨(R Z4014 u78 78),(R Z7263 u95 95),(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4212 u103 103),(R (R Z7457 u46 46) u95 95),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R Z4936 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2053,(R Z5810 u127 127),Z2053,Z2053⟩,⟨Z3373,(R Z6907 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z361 68),(R Z4486 u112 112),(R (R Z7656 u46 46) u95 95),(R u68 Z361 68)⟩,⟨Z1198,(R Z5111 u120 120),Z1198,Z1198⟩,⟨Z2325,Z6178,Z2325,Z2325⟩,⟨Z3606,(R Z7042 u92 92),Z3606,Z3606⟩⟩,⟨⟨(R u68 Z590 68),(R Z4694 u120 120),(R Z7823 u46 46),(R u68 Z590 68)⟩,⟨Z1498,(R Z5333 u112 112),Z1498,Z1498⟩,⟨Z2679,(R Z6514 u92 92),Z2679,Z2679⟩,⟨Z3831,(R Z7149 u47 47),Z3831,Z3831⟩⟩,⟨⟨Z767,(R (R Z4838 u78 78) u103 103),Z767,Z767⟩,⟨(R u68 Z1851 68),(R (R Z5583 u120 120) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2881 u64 64),Z6773,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z4051,(R Z7297 u30 30),Z4051,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4101,(R (R Z7353 u30 30) u95 95),(R u65 Z20 65)⟩,⟨Z873,(R (R (R Z4867 u78 78) u106 106) u127 127),Z873,Z873⟩,⟨Z1928,(R (R (R Z5713 u103 103) u106 106) u120 120),Z1928,Z1928⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z6820 u95 95),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4273 u106 106),(R Z7501 u92 92),(R u65 Z214 65)⟩,⟨(R Z1101 u30 30),Z4993,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2159 u46 46),Z5958,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3445,Z6934,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4551 u103 103) u127 127),(R (R Z7719 u46 46) u92 92),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5174 u112 112) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6280 u46 46),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3696,Z7070,Z3696,Z3696⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4747 u78 78) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1672 1),Z5385,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2739 117),(R Z6618 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3885,(R Z7192 u30 30),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4135,(R Z7388 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z948 91),(R Z4889 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1966,(R (R (R Z5749 u103 103) u120 120) u127 127),Z1966,Z1966⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z6853 u47 47) u95 95),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z277,(R Z4300 u120 120),(R Z7537 u95 95),Z277⟩,⟨Z1127,(R Z5022 u112 112),Z1127,Z1127⟩,⟨Z2233,Z6022,Z2233,Z2233⟩,⟨Z3498,(R Z6972 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z515,(R Z4617 u127 127),(R Z7757 u30 30),Z515⟩,⟨(R Z1336 u92 92),(R Z5231 u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2585,Z6342,Z2585,Z2585⟩,⟨Z3741,(R Z7092 u47 47),Z3741,Z3741⟩⟩,⟨⟨Z707,(R Z4775 u78 78),Z707,Z707⟩,⟨Z1761,(R Z5528 u120 120),Z1761,Z1761⟩,⟨(R u53 Z2756 53),(R Z6694 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨(R Z3988 u78 78),(R Z7242 u92 92),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4171,(R (R Z7435 u92 92) u95 95),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),(R Z4920 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,(R (R (R Z5785 u106 106) u120 120) u127 127),Z2030,Z2030⟩,⟨Z3319,Z6886,Z3319,Z3319⟩⟩,⟨⟨(R Z333 u103 103),(R Z4405 u120 120),(R Z7615 u47 47),(R Z333 u103 103)⟩,⟨Z1167,(R Z5047 u120 120),Z1167,Z1167⟩,⟨(R Z2268 u60 60),(R Z6126 u92 92),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3570,(R (R Z7006 u47 47) u95 95),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4670 u112 112) u127 127),Z7797,(R u4 Z555 4)⟩,⟨Z1447,(R Z5284 u127 127),Z1447,Z1447⟩,⟨Z2645,(R Z6454 u30 30),Z2645,Z2645⟩,⟨Z3793,(R Z7131 u30 30),Z3793,Z3793⟩⟩,⟨⟨Z742,(R (R Z4795 u78 78) u120 120),Z742,Z742⟩,⟨Z1818,(R Z5558 u127 127),Z1818,Z1818⟩,⟨(R u53 Z2817 53),Z6743,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R Z4026 u78 78),(R Z7274 u46 46),(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4222,Z7463,(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),Z4943,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z5823,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3384,Z6912,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z371 68),(R Z4498 u120 120),(R Z7674 u46 46),(R u68 Z371 68)⟩,⟨(R Z1208 u32 32),(R Z5139 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2336,Z6210,Z2336,Z2336⟩,⟨Z3633,(R Z7049 u46 46),Z3633,Z3633⟩⟩,⟨⟨Z603,(R Z4706 u127 127),(R Z7834 u47 47),Z603⟩,⟨Z1531,(R Z5353 u106 106),Z1531,Z1531⟩,⟨(R u124 Z2694 124),(R (R Z6534 u30 30) u95 95),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3854,(R Z7160 u47 47),Z3854,Z3854⟩⟩,⟨⟨Z780,(R Z4844 u78 78),Z780,Z780⟩,⟨(R u68 Z1860 68),(R Z5666 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2917 57),Z6777,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z4057,(R Z7303 u46 46),Z4057,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4105 u120 120),(R (R Z7358 u30 30) u46 46),(R u65 Z25 65)⟩,⟨Z887,(R Z4871 u78 78),Z887,Z887⟩,⟨Z1947,(R Z5719 u103 103),Z1947,Z1947⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z6826 u47 47),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z228,Z4279,Z7510,Z228⟩,⟨Z1110,(R (R Z5005 u103 103) u112 112),Z1110,Z1110⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨Z3455,Z6940,Z3455,Z3455⟩⟩,⟨⟨Z440,(R Z4569 u106 106),(R (R (R Z7727 u46 46) u47 47) u92 92),Z440⟩,⟨(R u121 Z1279 121),(R Z5182 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6298,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3718,Z7076,Z3718,Z3718⟩⟩,⟨⟨Z651,(R (R Z4758 u78 78) u106 106),Z651,Z651⟩,⟨(R u65 Z1700 65),(R Z5397 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2743 117),(R Z6644 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨(R Z3974 u78 78),(R Z7198 u46 46),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4146 u103 103),Z7399,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z958 91),(R (R Z4897 u78 78) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1970,(R (R Z5760 u106 106) u127 127),Z1970,Z1970⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z6860 u47 47),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z301,Z4374,(R Z7557 u46 46),Z301⟩,⟨Z1132,(R Z5029 u112 112),Z1132,Z1132⟩,⟨(R Z2240 u123 123),Z6042,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3531,(R Z6979 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u91 Z525 91),Z4626,(R (R Z7766 u30 30) u47 47),(R u91 Z525 91)⟩,⟨(R Z1340 u92 92),(R Z5259 u103 103),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2605,(R Z6366 u95 95),Z2605,Z2605⟩,⟨Z3762,(R Z7108 u30 30),Z3762,Z3762⟩⟩,⟨⟨Z713,(R Z4779 u78 78),Z713,Z713⟩,⟨Z1770,(R (R Z5535 u103 103) u112 112),Z1770,Z1770⟩,⟨(R u53 Z2760 53),Z6725,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z4004 u78 78),(R Z7251 u30 30),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4185 u127 127),(R (R Z7441 u47 47) u92 92),(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R Z4926 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2038,(R Z5796 u112 112),Z2038,Z2038⟩,⟨Z3337,(R Z6891 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z340 4),(R Z4418 u127 127),(R (R Z7633 u30 30) u92 92),(R u4 Z340 4)⟩,⟨Z1178,(R Z5069 u120 120),Z1178,Z1178⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3585,(R Z7019 u47 47),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z563 4),Z4674,(R Z7804 u46 46),(R u4 Z563 4)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5293 u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2660 u123 123),Z6474,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3800,(R Z7135 u30 30),Z3800,Z3800⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4816 u78 78) u106 106),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u4 Z1828 4),(R Z5565 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2821 53),(R Z6754 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R (R Z4034 u78 78) u120 120),Z7281,(R (R Z4034 u78 78) u120 120),(R (R Z4034 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨Z175,Z4230,(R Z7470 u46 46),Z175⟩,⟨(R u117 Z1065 117),(R Z4948 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2086 57),(R (R Z5834 u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3390,Z6917,Z3390,Z3390⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4516 u103 103) u106 106),(R Z7679 u47 47),(R u68 Z379 68)⟩,⟨(R u96 Z1219 96),(R Z5149 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2346,(R Z6224 u47 47),Z2346,Z2346⟩,⟨Z3642,Z7055,Z3642,Z3642⟩⟩,⟨⟨Z615,(R (R Z4719 u120 120) u127 127),(R (R Z7843 u46 46) u47 47),Z615⟩,⟨Z1568,(R Z5364 u103 103),Z1568,Z1568⟩,⟨(R u124 Z2707 124),(R Z6550 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3873,(R Z7168 u46 46),Z3873,Z3873⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4850 u78 78) u103 103),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1865,Z5672,Z1865,Z1865⟩,⟨(R u57 Z2926 57),(R Z6783 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z4067,(R Z7316 u46 46),Z4067,Z4067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4084 u106 106),(R Z7333 u30 30),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R (R Z5692 u112 112) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2934 121),(R Z6790 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4250 u127 127),(R Z7476 u47 47),(R u1 Z186 1)⟩,⟨Z1079,Z4970,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R (R Z5846 u112 112) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3422,Z6926,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z398 1),(R Z4532 u103 103),(R (R (R Z7694 u30 30) u47 47) u92 92),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5158 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z6250 u92 92),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3677,Z7062,Z3677,Z3677⟩⟩,⟨⟨Z638,(R Z4737 u78 78),Z638,Z638⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5374 u106 106),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u53 Z2725 53),(R Z6582 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3878,Z7182,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4119 u127 127),(R (R Z7366 u46 46) u95 95),(R u65 Z31 65)⟩,⟨Z913,(R Z4878 u78 78),Z913,Z913⟩,⟨Z1954,(R (R Z5731 u103 103) u127 127),Z1954,Z1954⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6842 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z250,(R Z4287 u112 112),(R Z7520 u92 92),Z250⟩,⟨Z1119,(R Z5012 u106 106),Z1119,Z1119⟩,⟨Z2217,Z5998,Z2217,Z2217⟩,⟨Z3470,Z6947,Z3470,Z3470⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4587 u106 106) u127 127),(R (R (R Z7737 u30 30) u46 46) u95 95),(R Z487 u78 78)⟩,⟨(R Z1310 u30 30),(R Z5201 u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6326,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3727,Z7083,Z3727,Z3727⟩⟩,⟨⟨(R Z673 u30 30),(R Z4763 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1729,(R Z5411 u127 127),Z1729,Z1729⟩,⟨(R u117 Z2749 117),(R Z6662 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨(R Z3981 u78 78),Z7220,(R Z3981 u78 78),(R Z3981 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4161 u112 112),(R Z7423 u92 92),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R Z4910 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1975,(R (R Z5768 u106 106) u112 112),Z1975,Z1975⟩,⟨(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),(R Z6871 u47 47),(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z310,Z4385,(R Z7574 u46 46),Z310⟩,⟨Z1150,(R Z5036 u112 112),Z1150,Z1150⟩,⟨Z2247,(R Z6088 u46 46),Z2247,Z2247⟩,⟨Z3546,(R (R Z6992 u30 30) u95 95),Z3546,Z3546⟩⟩,⟨⟨(R u91 Z535 91),(R Z4646 u127 127),(R (R Z7783 u46 46) u95 95),(R u91 Z535 91)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R Z5270 u106 106) u112 112),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨Z2610,Z6394,Z2610,Z2610⟩,⟨Z3780,(R Z7122 u92 92),Z3780,Z3780⟩⟩,⟨⟨(R Z727 u47 47),(R (R Z4788 u78 78) u103 103),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨Z1799,(R (R Z5544 u106 106) u112 112),Z1799,Z1799⟩,⟨(R u117 Z2786 117),Z6735,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R (R Z4010 u78 78) u106 106),(R Z7260 u95 95),(R (R Z4010 u78 78) u106 106),(R (R Z4010 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4206,(R Z7451 u30 30),(R u68 Z164 68)⟩,⟨Z1023,Z4931,Z1023,Z1023⟩,⟨Z2047,(R Z5803 u120 120),Z2047,Z2047⟩,⟨Z3355,Z6901,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z351 4),Z4478,(R (R Z7648 u30 30) u46 46),(R u4 Z351 4)⟩,⟨Z1186,(R Z5087 u127 127),Z1186,Z1186⟩,⟨(R (R Z2321 u47 47) u61 61),Z6162,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3594,(R (R Z7031 u46 46) u47 47),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z581 68),(R Z4691 u127 127),(R Z7819 u46 46),(R u68 Z581 68)⟩,⟨(R Z1495 u95 95),(R (R Z5309 u120 120) u127 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2667,(R (R Z6498 u92 92) u95 95),Z2667,Z2667⟩,⟨Z3827,(R Z7143 u95 95),Z3827,Z3827⟩⟩,⟨⟨Z758,(R Z4821 u78 78),Z758,Z758⟩,⟨(R u4 Z1837 4),(R Z5573 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2875,(R Z6768 u92 92),Z2875,Z2875⟩,⟨(R (R Z4047 u78 78) u127 127),Z7294,(R (R Z4047 u78 78) u127 127),(R (R Z4047 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4097,(R (R Z7344 u92 92) u95 95),(R u1 Z13 1)⟩,⟨Z859,(R (R Z4862 u78 78) u106 106),Z859,Z859⟩,⟨(R u117 Z1914 117),(R (R Z5708 u103 103) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2942 121),(R Z6802 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4265,(R (R Z7483 u46 46) u47 47),(R u65 Z208 65)⟩,⟨(R Z1097 u30 30),(R Z4975 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2151,(R (R Z5865 u120 120) u127 127),Z2151,Z2151⟩,⟨Z3428,Z6930,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4538 u103 103) u120 120),(R (R (R Z7702 u47 47) u92 92) u95 95),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5164 u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6270,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3684,Z7066,Z3684,Z3684⟩⟩,⟨⟨Z644,(R (R Z4744 u78 78) u112 112),Z644,Z644⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R (R Z5381 u106 106) u127 127),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6606,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3882,Z7186,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z35,Z4126,(R Z7380 u47 47),Z35⟩,⟨Z917,(R (R Z4884 u78 78) u112 112),Z917,Z917⟩,⟨Z1962,(R (R Z5742 u103 103) u127 127),Z1962,Z1962⟩,⟨(R u57 Z3013 57),(R Z6846 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z270,Z4295,(R (R Z7528 u30 30) u47 47),Z270⟩,⟨Z1124,(R (R Z5017 u106 106) u120 120),Z1124,Z1124⟩,⟨Z2224,(R Z6014 u46 46),Z2224,Z2224⟩,⟨Z3491,(R Z6967 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4602,(R (R Z7751 u30 30) u47 47),(R (R Z492 u78 78) u106 106)⟩,⟨Z1319,(R Z5225 u106 106),Z1319,Z1319⟩,⟨Z2576,(R Z6337 u47 47),Z2576,Z2576⟩,⟨Z3733,Z7087,Z3733,Z3733⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4770 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1744,Z5523,Z1744,Z1744⟩,⟨Z2753,(R Z6680 u47 47),Z2753,Z2753⟩,⟨(R Z3985 u78 78),(R Z7234 u46 46),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4168,(R Z7431 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),Z4915,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2001 u47 47),(R (R Z5778 u106 106) u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6879 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4394 u112 112),(R (R Z7601 u46 46) u95 95),(R Z329 u103 103)⟩,⟨Z1158,Z5042,Z1158,Z1158⟩,⟨Z2264,Z6114,Z2264,Z2264⟩,⟨Z3566,(R Z7003 u95 95),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4659 u112 112) u120 120),(R (R Z7788 u47 47) u95 95),(R u4 Z548 4)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5279,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2635,(R Z6440 u47 47),Z2635,Z2635⟩,⟨Z3786,(R Z7126 u92 92),Z3786,Z3786⟩⟩,⟨⟨Z736,(R (R Z4792 u78 78) u112 112),Z736,Z736⟩,⟨Z1815,(R Z5552 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2808 53),(R Z6739 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨(R Z4015 u78 78),(R Z7268 u46 46),(R Z4015 u78 78),(R Z4015 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4214 u106 106),(R (R Z7458 u47 47) u95 95),(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),Z4938,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z5813 u120 120) u127 127),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3375,(R Z6908 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z365 68),(R Z4487 u112 112),(R (R Z7657 u47 47) u95 95),(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),(R Z5128 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2328,Z6182,Z2328,Z2328⟩,⟨Z3610,(R Z7043 u30 30),Z3610,Z3610⟩⟩,⟨⟨(R Z595 u92 92),(R Z4695 u120 120),(R Z7824 u47 47),(R Z595 u92 92)⟩,⟨(R Z1499 u95 95),Z5335,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2690 u60 60),(R (R Z6518 u46 46) u92 92),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3833,(R Z7154 u46 46),Z3833,Z3833⟩⟩,⟨⟨Z771,(R (R Z4839 u78 78) u106 106),Z771,Z771⟩,⟨(R u68 Z1853 68),(R (R Z5653 u103 103) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2883 u64 64),Z6774,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z4053,(R Z7298 u95 95),Z4053,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R Z7354 u30 30),(R u65 Z21 65)⟩,⟨Z879,(R Z4868 u78 78),Z879,Z879⟩,⟨Z1937,(R (R (R Z5716 u103 103) u106 106) u127 127),Z1937,Z1937⟩,⟨Z2946,Z6821,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z218 65),(R Z4274 u106 106),(R Z7502 u30 30),(R u65 Z218 65)⟩,⟨(R Z1102 u30 30),(R Z4995 u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2161 u46 46),Z5966,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3446,(R Z6935 u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4552 u103 103) u127 127),(R (R Z7720 u47 47) u92 92),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5177 u112 112) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2472,(R Z6284 u47 47),Z2472,Z2472⟩,⟨Z3707,(R Z7071 u92 92),Z3707,Z3707⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4750 u78 78) u127 127),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5386 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z6622,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3886,(R Z7193 u95 95),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4141,(R Z7389 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z952 91),(R (R Z4890 u78 78) u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1967,(R Z5753 u106 106),Z1967,Z1967⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R Z6854 u95 95),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4310 u127 127),(R Z7542 u46 46),(R Z279 u78 78)⟩,⟨Z1128,Z5024,Z1128,Z1128⟩,⟨(R Z2236 u123 123),Z6030,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3500,(R Z6973 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R Z517 u27 27),(R Z4619 u127 127),(R (R Z7759 u30 30) u46 46),(R Z517 u27 27)⟩,⟨(R Z1337 u92 92),(R Z5234 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2598,Z6354,Z2598,Z2598⟩,⟨Z3756,(R Z7096 u92 92),Z3756,Z3756⟩⟩,⟨⟨Z708,(R Z4776 u78 78),Z708,Z708⟩,⟨(R Z1762 u106 106),(R Z5531 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2757 53),(R Z6696 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨(R Z3994 u78 78),(R (R Z7244 u46 46) u92 92),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4173 u120 120),(R Z7438 u92 92),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),Z4921,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2032,Z5791,Z2032,Z2032⟩,⟨Z3321,Z6887,Z3321,Z3321⟩⟩,⟨⟨Z334,(R Z4406 u120 120),(R Z7620 u47 47),Z334⟩,⟨Z1174,(R Z5050 u127 127),Z1174,Z1174⟩,⟨(R u124 Z2276 124),(R Z6129 u30 30),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3581,(R Z7007 u95 95),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4671 u112 112) u127 127),(R Z7800 u47 47),(R u4 Z557 4)⟩,⟨Z1459,(R Z5288 u120 120),Z1459,Z1459⟩,⟨Z2646,Z6461,Z2646,Z2646⟩,⟨Z3795,(R Z7132 u30 30),Z3795,Z3795⟩⟩,⟨⟨Z744,(R (R Z4798 u78 78) u127 127),Z744,Z744⟩,⟨(R u4 Z1822 4),(R Z5559 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2818 53),(R Z6744 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z4029 u78 78),(R Z7275 u47 47),(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4226 u112 112),(R Z7464 u46 46),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R Z4945 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5827 u127 127),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3385,(R Z6913 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z372 68),(R Z4499 u120 120),(R Z7675 u47 47),(R u68 Z372 68)⟩,⟨(R u96 Z1210 96),(R Z5142 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2342,Z6214,Z2342,Z2342⟩,⟨Z3637,(R Z7050 u47 47),Z3637,Z3637⟩⟩,⟨⟨Z605,(R Z4707 u127 127),Z7835,Z605⟩,⟨(R u96 Z1537 96),Z5354,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u124 Z2700 124),(R (R Z6536 u30 30) u95 95),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3861,(R Z7163 u46 46),Z3861,Z3861⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4845 u78 78) u120 120),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u68 Z1862 68),(R Z5667 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2918 57),Z6780,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z4058,(R Z7304 u47 47),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4107 u120 120),(R (R Z7359 u30 30) u47 47),(R u65 Z27 65)⟩,⟨Z897,(R (R Z4872 u78 78) u120 120),Z897,Z897⟩,⟨(R Z1948 u46 46),(R Z5720 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2954 57),(R (R Z6829 u30 30) u92 92),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z242,Z4281,(R (R Z7512 u30 30) u92 92),Z242⟩,⟨Z1113,(R Z5006 u103 103),Z1113,Z1113⟩,⟨(R Z2210 u47 47),Z5982,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3456,Z6941,Z3456,Z3456⟩⟩,⟨⟨Z456,(R Z4570 u106 106),(R (R Z7728 u46 46) u92 92),Z456⟩,⟨(R u121 Z1280 121),(R Z5183 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6302,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3719,Z7077,Z3719,Z3719⟩⟩,⟨⟨Z653,(R Z4759 u78 78),Z653,Z653⟩,⟨Z1706,(R (R Z5399 u112 112) u120 120),Z1706,Z1706⟩,⟨(R u117 Z2744 117),Z6654,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨(R Z3976 u78 78),(R Z7199 u47 47),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4150 u106 106),(R Z7407 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z961 91),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1971,(R Z5762 u106 106),Z1971,Z1971⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z6861,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z302,(R Z4378 u103 103),(R Z7558 u47 47),Z302⟩,⟨Z1134,Z5030,Z1134,Z1134⟩,⟨(R Z2241 u123 123),Z6054,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3534,(R (R Z6982 u30 30) u92 92),Z3534,Z3534⟩⟩,⟨⟨Z526,Z4629,(R (R Z7772 u46 46) u95 95),Z526⟩,⟨(R u91 Z1381 91),(R (R Z5261 u103 103) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2606,Z6370,Z2606,Z2606⟩,⟨Z3763,(R Z7109 u95 95),Z3763,Z3763⟩⟩,⟨⟨Z716,(R (R Z4780 u78 78) u120 120),Z716,Z716⟩,⟨Z1782,(R Z5537 u103 103),Z1782,Z1782⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6727 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨(R (R Z4005 u78 78) u103 103),(R (R Z7253 u30 30) u46 46),(R (R Z4005 u78 78) u103 103),(R (R Z4005 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4186 u127 127),(R Z7442 u92 92),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R Z4927 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2040,(R Z5797 u112 112),Z2040,Z2040⟩,⟨Z3341,(R Z6892 u95 95),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z341 4),(R Z4419 u127 127),(R (R Z7634 u92 92) u95 95),(R u4 Z341 4)⟩,⟨(R Z1179 u95 95),(R Z5078 u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6146,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3586,(R Z7023 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z564 4),(R Z4678 u120 120),Z7806,(R u4 Z564 4)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5294 u112 112) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2661 u123 123),(R Z6478 u46 46),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3801,(R Z7137 u95 95),Z3801,Z3801⟩⟩,⟨⟨(R Z754 u95 95),(R Z4817 u78 78),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1831 4),(R Z5566 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2822 53),(R Z6760 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R (R Z4035 u78 78) u120 120),(R Z7283 u46 46),(R (R Z4035 u78 78) u120 120),(R (R Z4035 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4233,(R Z7471 u47 47),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R Z4951 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),(R Z5838 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,Z6919,Z3412,Z3412⟩⟩,⟨⟨Z384,(R Z4520 u103 103),(R (R Z7682 u46 46) u47 47),Z384⟩,⟨(R u96 Z1222 96),(R (R Z5150 u106 106) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2347,Z6226,Z2347,Z2347⟩,⟨Z3651,Z7056,Z3651,Z3651⟩⟩,⟨⟨Z619,(R (R Z4720 u120 120) u127 127),(R Z7844 u46 46),Z619⟩,⟨Z1569,(R (R Z5366 u103 103) u112 112),Z1569,Z1569⟩,⟨(R Z2715 u120 120),(R (R Z6554 u30 30) u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3874,Z7173,Z3874,Z3874⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4851 u78 78) u103 103),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1871,Z5675,Z1871,Z1871⟩,⟨(R u57 Z2928 57),(R Z6784 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z4074,(R Z7321 u92 92),Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4093 u112 112),(R Z7334 u95 95),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R (R Z4859 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1903 117),(R Z5697 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2939 121),Z6791,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4251 u127 127),Z7477,(R u65 Z202 65)⟩,⟨Z1082,Z4971,Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,Z6927,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z415 65),(R Z4533 u103 103),(R (R Z7695 u30 30) u92 92),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5159,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6254 u30 30),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3680,Z7063,Z3680,Z3680⟩⟩,⟨⟨Z639,(R (R Z4740 u78 78) u103 103),Z639,Z639⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5375 u106 106) u112 112),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2728 53),(R (R Z6588 u46 46) u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3879,Z7183,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4120 u127 127),(R (R Z7367 u47 47) u95 95),(R u65 Z32 65)⟩,⟨Z914,(R (R Z4879 u78 78) u120 120),Z914,Z914⟩,⟨Z1957,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2981 121),(R Z6843 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z251,Z4290,(R (R Z7522 u30 30) u95 95),Z251⟩,⟨Z1120,(R Z5013 u106 106),Z1120,Z1120⟩,⟨Z2219,Z6002,Z2219,Z2219⟩,⟨Z3471,Z6964,Z3471,Z3471⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4588 u106 106) u127 127),(R (R (R Z7738 u30 30) u47 47) u95 95),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1311 u30 30),(R Z5204 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6330,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3729,(R Z7084 u92 92),Z3729,Z3729⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4764 u78 78) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1734,(R (R Z5414 u120 120) u127 127),Z1734,Z1734⟩,⟨(R u117 Z2750 117),Z6666,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R Z3982 u78 78),(R Z7224 u47 47),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4162 u112 112),(R Z7425 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R Z4911 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1976,(R (R Z5769 u106 106) u112 112),Z1976,Z1976⟩,⟨Z3229,(R Z6874 u46 46),Z3229,Z3229⟩⟩,⟨⟨Z315,Z4387,(R Z7575 u47 47),Z315⟩,⟨Z1151,(R Z5037 u112 112),Z1151,Z1151⟩,⟨Z2249,(R Z6090 u47 47),Z2249,Z2249⟩,⟨Z3547,(R Z6995 u30 30),Z3547,Z3547⟩⟩,⟨⟨(R u91 Z538 91),(R Z4647 u127 127),(R (R Z7784 u47 47) u95 95),(R u91 Z538 91)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z5273 u106 106) u120 120),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z2611,Z6402,Z2611,Z2611⟩,⟨Z3782,(R Z7123 u92 92),Z3782,Z3782⟩⟩,⟨⟨Z732,(R (R Z4789 u78 78) u106 106),Z732,Z732⟩,⟨Z1805,(R Z5546 u106 106),Z1805,Z1805⟩,⟨(R u117 Z2789 117),Z6736,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R (R Z4011 u78 78) u106 106),(R (R Z7261 u46 46) u95 95),(R (R Z4011 u78 78) u106 106),(R (R Z4011 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4210 u103 103),(R Z7455 u95 95),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),Z4932,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2050,(R Z5806 u127 127),Z2050,Z2050⟩,⟨Z3357,Z6902,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z352 4),Z4480,(R (R Z7649 u30 30) u47 47),(R u4 Z352 4)⟩,⟨Z1192,(R Z5108 u112 112),Z1192,Z1192⟩,⟨Z2322,Z6170,Z2322,Z2322⟩,⟨Z3595,(R Z7032 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z583 68),(R Z4692 u127 127),(R Z7820 u47 47),(R u68 Z583 68)⟩,⟨(R Z1496 u95 95),Z5331,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2669,(R Z6502 u92 92),Z2669,Z2669⟩,⟨Z3829,Z7146,Z3829,Z3829⟩⟩,⟨⟨Z760,(R (R Z4822 u78 78) u120 120),Z760,Z760⟩,⟨(R u4 Z1838 4),(R Z5577 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2878,(R Z6769 u30 30),Z2878,Z2878⟩,⟨Z4049,Z7295,Z4049,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4098,(R (R Z7349 u46 46) u92 92),(R u1 Z15 1)⟩,⟨Z864,(R (R Z4863 u78 78) u106 106),Z864,Z864⟩,⟨(R u117 Z1917 117),(R (R Z5709 u103 103) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2943 121),(R Z6815 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4266,(R Z7484 u46 46),(R u65 Z212 65)⟩,⟨(R Z1098 u30 30),(R Z4978 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2157 u46 46),Z5954,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3430,Z6932,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4539 u103 103) u120 120),(R (R Z7709 u47 47) u92 92),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5171 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6274,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3686,Z7068,Z3686,Z3686⟩⟩,⟨⟨Z645,(R Z4745 u78 78),Z645,Z645⟩,⟨(R u1 Z1663 1),Z5382,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),Z6610,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3883,Z7190,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4133,(R Z7384 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u27 27),(R (R (R Z4885 u78 78) u112 112) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1964,(R (R Z5743 u103 103) u120 120),Z1964,Z1964⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6850 u95 95),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4297 u120 120),(R Z7529 u30 30),(R Z275 u78 78)⟩,⟨Z1125,(R (R Z5020 u106 106) u127 127),Z1125,Z1125⟩,⟨Z2228,(R Z6016 u46 46),Z2228,Z2228⟩,⟨Z3493,(R Z6968 u47 47),Z3493,Z3493⟩⟩,⟨⟨Z493,Z4603,(R (R Z7755 u30 30) u46 46),Z493⟩,⟨Z1331,Z5226,Z1331,Z1331⟩,⟨Z2581,(R Z6338 u47 47),Z2581,Z2581⟩,⟨Z3735,Z7090,Z3735,Z3735⟩⟩,⟨⟨Z705,(R (R Z4773 u78 78) u103 103),Z705,Z705⟩,⟨Z1750,Z5524,Z1750,Z1750⟩,⟨(R u53 Z2754 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨(R Z3986 u78 78),(R Z7235 u47 47),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4169,Z7432,(R u4 Z144 4)⟩,⟨(R u4 Z986 4),Z4916,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2002 u47 47),(R (R Z5779 u106 106) u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6881 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4395 u112 112),(R (R Z7602 u47 47) u95 95),(R Z330 u103 103)⟩,⟨Z1161,(R Z5043 u120 120),Z1161,Z1161⟩,⟨(R Z2266 u60 60),Z6121,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3568,(R Z7004 u95 95),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4660 u112 112) u120 120),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u4 Z551 4)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z5280,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2636,Z6442,Z2636,Z2636⟩,⟨Z3787,(R (R Z7128 u30 30) u95 95),Z3787,Z3787⟩⟩,⟨⟨Z738,(R Z4793 u78 78),Z738,Z738⟩,⟨(R Z1816 u103 103),Z5554,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2809 53),Z6740,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨(R (R Z4022 u78 78) u112 112),(R Z7269 u47 47),(R (R Z4022 u78 78) u112 112),(R (R Z4022 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4218,(R Z7459 u95 95),(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),Z4940,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5819 u112 112) u120 120),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3380,Z6910,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z366 68),(R Z4488 u112 112),Z7667,(R u68 Z366 68)⟩,⟨Z1205,Z5129,Z1205,Z1205⟩,⟨Z2330,Z6202,Z2330,Z2330⟩,⟨Z3613,(R Z7044 u95 95),Z3613,Z3613⟩⟩,⟨⟨Z599,(R Z4696 u120 120),Z7825,Z599⟩,⟨(R u96 Z1527 96),(R Z5336 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2691 u60 60),(R (R Z6520 u46 46) u92 92),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3837,(R Z7155 u47 47),Z3837,Z3837⟩⟩,⟨⟨Z773,(R Z4840 u78 78),Z773,Z773⟩,⟨(R u68 Z1854 68),(R (R Z5656 u103 103) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2914 57),(R Z6775 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z4054,Z7301,Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4103,(R Z7356 u30 30),(R u65 Z22 65)⟩,⟨Z882,(R (R Z4869 u78 78) u112 112),Z882,Z882⟩,⟨(R Z1945 u46 46),(R Z5717 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6823,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u65 Z219 65),Z4277,(R Z7503 u95 95),(R u65 Z219 65)⟩,⟨Z1105,(R (R Z5002 u103 103) u106 106),Z1105,Z1105⟩,⟨(R Z2162 u46 46),Z5970,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3451,(R Z6936 u30 30),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z431 65),(R Z4554 u106 106),(R (R Z7723 u46 46) u92 92),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5178,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6286,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3710,(R Z7072 u30 30),Z3710,Z3710⟩⟩,⟨⟨(R Z649 u78 78),(R Z4751 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5389 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2741 117),(R Z6638 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3907,Z7195,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4142,(R (R Z7392 u46 46) u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z954 91),(R (R Z4893 u78 78) u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1968,(R (R Z5754 u106 106) u112 112),Z1968,Z1968⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6857,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4311 u127 127),(R Z7549 u47 47),(R Z280 u78 78)⟩,⟨Z1129,(R Z5025 u120 120),Z1129,Z1129⟩,⟨(R Z2238 u123 123),Z6034,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨(R Z518 u27 27),(R Z4622 u112 112),(R (R (R Z7763 u30 30) u46 46) u47 47),(R Z518 u27 27)⟩,⟨(R Z1338 u92 92),(R Z5248 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2599,(R Z6358 u92 92),Z2599,Z2599⟩,⟨Z3758,(R Z7098 u95 95),Z3758,Z3758⟩⟩,⟨⟨Z710,(R (R Z4777 u78 78) u112 112),Z710,Z710⟩,⟨(R Z1764 u106 106),(R (R Z5532 u103 103) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6716,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨(R Z4002 u78 78),(R (R Z7245 u47 47) u92 92),(R Z4002 u78 78),(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4174 u120 120),(R Z7439 u92 92),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4923,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2033,(R Z5792 u120 120),Z2033,Z2033⟩,⟨Z3331,Z6888,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z335 4),(R Z4407 u120 120),(R Z7624 u47 47),(R u4 Z335 4)⟩,⟨(R Z1176 u95 95),(R (R Z5053 u120 120) u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u124 Z2278 124),(R Z6130 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3582,Z7009,Z3582,Z3582⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4672 u112 112) u127 127),Z7801,(R u4 Z560 4)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5291 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2649,Z6462,Z2649,Z2649⟩,⟨Z3797,(R (R Z7133 u30 30) u46 46),Z3797,Z3797⟩⟩,⟨⟨Z746,(R Z4814 u78 78),Z746,Z746⟩,⟨(R u4 Z1825 4),Z5561,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2819 53),(R Z6745 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4030 u78 78),(R Z7279 u46 46),(R Z4030 u78 78),(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4227 u112 112),(R Z7465 u47 47),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),Z4946,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5828 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3386,(R Z6914 u47 47),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z373 68),(R Z4500 u120 120),Z7676,(R u68 Z373 68)⟩,⟨(R u96 Z1213 96),(R (R Z5144 u103 103) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2344,(R Z6220 u46 46),Z2344,Z2344⟩,⟨Z3639,Z7053,Z3639,Z3639⟩⟩,⟨⟨Z607,(R (R Z4717 u120 120) u127 127),(R (R Z7837 u46 46) u47 47),Z607⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5356 u112 112),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u124 Z2701 124),(R Z6538 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3866,(R Z7164 u47 47),Z3866,Z3866⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4848 u78 78) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1863 68),(R (R Z5668 u106 106) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2921 57),Z6781,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z4060,Z7305,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4108 u120 120),(R Z7360 u30 30),(R u65 Z28 65)⟩,⟨Z903,(R (R Z4875 u78 78) u127 127),Z903,Z903⟩,⟨(R Z1949 u46 46),(R (R Z5721 u103 103) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2955 57),(R (R Z6835 u46 46) u92 92),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z243,Z4282,(R (R Z7513 u92 92) u95 95),Z243⟩,⟨Z1114,(R Z5007 u103 103),Z1114,Z1114⟩,⟨(R Z2212 u47 47),(R Z5986 u92 92),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3458,(R Z6942 u46 46),Z3458,Z3458⟩⟩,⟨⟨Z459,(R (R Z4574 u106 106) u120 120),(R (R Z7733 u30 30) u95 95),Z459⟩,⟨Z1288,(R (R Z5189 u120 120) u127 127),Z1288,Z1288⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6306 u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3721,(R Z7078 u46 46),Z3721,Z3721⟩⟩,⟨⟨Z654,(R Z4760 u78 78),Z654,Z654⟩,⟨Z1712,(R (R Z5402 u112 112) u127 127),Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R Z6657 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R Z3977 u78 78),Z7200,(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4153,(R Z7408 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z4904,Z966,Z966⟩,⟨Z1972,(R Z5763 u106 106),Z1972,Z1972⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z6865 u46 46),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z303,(R Z4380 u103 103),(R Z7562 u46 46),Z303⟩,⟨Z1135,Z5031,Z1135,Z1135⟩,⟨Z2242,Z6070,Z2242,Z2242⟩,⟨Z3536,(R (R Z6983 u92 92) u95 95),Z3536,Z3536⟩⟩,⟨⟨(R u91 Z529 91),Z4630,(R (R Z7773 u47 47) u95 95),(R u91 Z529 91)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R Z5264 u103 103) u120 120),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨Z2607,Z6378,Z2607,Z2607⟩,⟨Z3775,Z7110,Z3775,Z3775⟩⟩,⟨⟨Z717,(R (R Z4783 u78 78) u127 127),Z717,Z717⟩,⟨Z1788,(R (R Z5538 u103 103) u120 120),Z1788,Z1788⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6728 u47 47),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨(R (R Z4007 u78 78) u103 103),(R (R Z7254 u30 30) u47 47),(R (R Z4007 u78 78) u103 103),(R (R Z4007 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4187 u127 127),(R (R Z7444 u30 30) u95 95),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),Z4928,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2042,(R (R Z5798 u112 112) u120 120),Z2042,Z2042⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z345 4),(R Z4470 u103 103),(R (R Z7639 u46 46) u92 92),(R u4 Z345 4)⟩,⟨(R Z1180 u95 95),Z5079,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6150,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3587,(R Z7024 u47 47),Z3587,Z3587⟩⟩,⟨⟨(R u4 Z566 4),(R Z4679 u120 120),Z7810,(R u4 Z566 4)⟩,⟨(R Z1473 u61 61),(R (R Z5297 u112 112) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2663 u123 123),(R Z6480 u46 46),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3806,(R Z7139 u95 95),Z3806,Z3806⟩⟩,⟨⟨(R Z755 u95 95),(R Z4818 u78 78),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u4 Z1833 4),(R Z5567 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2845 117),(R Z6761 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R (R Z4036 u78 78) u120 120),(R (R Z7287 u46 46) u47 47),(R (R Z4036 u78 78) u120 120),(R (R Z4036 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4237 u120 120),Z7472,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z4967,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),(R (R Z5839 u112 112) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩,⟨⟨Z387,(R Z4522 u103 103),(R (R (R Z7688 u30 30) u92 92) u95 95),Z387⟩,⟨(R Z1231 u120 120),(R Z5151 u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6234,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3665,(R Z7057 u92 92),Z3665,Z3665⟩⟩,⟨⟨Z620,(R Z4733 u78 78),(R (R Z7849 u46 46) u47 47),Z620⟩,⟨Z1573,(R (R Z5369 u103 103) u120 120),Z1573,Z1573⟩,⟨(R u53 Z2721 53),(R (R Z6556 u30 30) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3875,Z7176,Z3875,Z3875⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z4852 u78 78) u103 103) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u53 Z1874 53),(R Z5676 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6787,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,⟨Z4076,(R Z7323 u95 95),Z4076,Z4076⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27707 ok27707)
