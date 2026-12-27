import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s36506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 7674566193072293806102) (lf 90117)) (node (lf 1318945) (lf 837768495663366196) (lf 1318945) (lf 1318945)) (node (lf 34638576082975) (lf 116559775957036) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 124807187578918) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646761) (lf 3522871) (lf 7969876230037792391194) (lf 1646761)) (node (lf 12416589993) (lf 14227767301) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 131953475846196) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 8117206980551277395980) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 3211625) (lf 8117360117232259432486) (lf 1204243)) (node (lf 131403519221903) (lf 94563100622876) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434513) (lf 1144046255204073548) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856689) (lf 127552744914956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161576596) (lf 229383) (lf 114361960628286) (lf 7969822190145161576596)) (node (lf 9002857885867424759972) (lf 94568603549726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577667287) (lf 1022401787338113038) (lf 16577667287) (lf 16577667287)) (node (lf 17114783959) (lf 8117243013746342936596) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1204359) (lf 3293463) (lf 891816090379272214) (lf 1204359)) (node (lf 8338730055520019054755) (lf 8926101558) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228325425) (lf 9371756733043346669614) (lf 4228325425) (lf 4228325425)) (node (lf 57731273252903) (lf 11812167728) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 91270202834976) (lf 7453250302387237781643)) (node (lf 11745452195) (lf 1080981567239487574) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 1135020364117164086) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 846761401736445964) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3391859) (lf 972880885416919088) (lf 46732801155093)) (node (lf 3288703017) (lf 1080962874132037660) (lf 3288703017) (lf 3288703017)) (node (lf 14295916739) (lf 139652204838996) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 5903651735997144842254) (lf 811091) (lf 811091))) (node (node (lf 51129505521691) (lf 10603446277) (lf 127556503011396) (lf 51129505521691)) (node (lf 3825655849) (lf 963857187447685150) (lf 3825655849) (lf 3825655849)) (node (lf 1549287205854838808) (lf 1022424877485293588) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1024123) (lf 7305631310497920057364) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3277089) (lf 120956346138646) (lf 1613957)) (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8486430111093989425198) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 1540219) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 96217938927759) (lf 3490127) (lf 104464342564896) (lf 96217938927759)) (node (lf 103915728511147) (lf 17046683653) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140365) (lf 1080966172667117626) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484269) (lf 7010501415318493364236) (lf 16980484269) (lf 16980484269))) (node (node (lf 47832447000599) (lf 3359103) (lf 127555160834096) (lf 47832447000599)) (node (lf 1080961228892078224) (lf 113254932774940) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974708232082422267924) (lf 131956697071716) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859795) (lf 6789149494732342476814) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121435) (lf 954857687928700972) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911276715) (lf 113260301500446) (lf 105015911276715) (lf 105015911276715)) (node (lf 1567303803253391388) (lf 1022407285701640218) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 1139548161054703836) (lf 96766955749396) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 598057) (lf 3506477) (lf 91269800181786) (lf 598057)) (node (lf 3288670247) (lf 125353251864652) (lf 3288670247) (lf 3288670247)) (node (lf 56630687899719) (lf 12080037940) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 1022435876628267088) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473613) (lf 3277145) (lf 8117315080136474017828) (lf 3288473613)) (node (lf 34637904994343) (lf 1135039055815114757) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 9372080998813587701818) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194287) (lf 972880883000999948) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797333) (lf 98965106622492) (lf 990900782289879110) (lf 2214797333)) (node (lf 11363716797751741530148) (lf 1035945568885194780) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9003002018649834406084) (lf 1022405085738827788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549845) (lf 104463134605326) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282391) (lf 95666571755566) (lf 105014166282391) (lf 105014166282391)) (node (lf 1135011022429913260) (lf 9298239963929923944478) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1777873) (lf 1022431475360464928) (lf 1777873) (lf 1777873)) (node (lf 3293443) (lf 8117540251321749930004) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3260687) (lf 90170020102166) (lf 548871)) (node (lf 2214830105) (lf 954862082686615559) (lf 2214830105) (lf 2214830105)) (node (lf 69823216672815) (lf 9298122878036193493036) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598382910851810972958756) (lf 1022431475763118118) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1812045835) (lf 3391803) (lf 108861986488346) (lf 1812045835)) (node (lf 3154485291) (lf 1026937269984591879) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 9298194940028278063156) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 7010429357724455305228) (lf 1941707) (lf 1941707))) (node (node (lf 3422773267) (lf 3391851) (lf 7231952430489609371686) (lf 3422773267)) (node (lf 7010555477762724118670) (lf 1144008871808172060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226405969936) (lf 125358150811726) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367919587504) (lf 7231790287708884205582) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 32437539397643) (lf 125353386082332) (lf 120959030493246) (lf 32437539397643)) (node (lf 9002857885867424645268) (lf 6862972508620426952734) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 1022418280012775438) (lf 14430134471) (lf 14430134471)) (node (lf 16577667257) (lf 846761402273316884) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1335443) (lf 3391773) (lf 7231979443291280621590) (lf 1335443)) (node (lf 55528894341157) (lf 442373) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441185969377509408) (lf 1144009971319881774) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 131407277777095) (lf 1044959920468590648) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 8117360113933724549152) (lf 81000833945388945089052676)) (node (lf 12550758539) (lf 15301640197) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 1035945568885194806) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 84671790792716) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840614172431630340) (lf 3539315) (lf 8117423173124600873008) (lf 83418980840614172431630340)) (node (lf 7583703057) (lf 5100716060) (lf 7583703057) (lf 7583703057)) (node (lf 963886882651390098) (lf 9372026969911710318676) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023669) (lf 7231817309306648477710) (lf 2023669) (lf 2023669))) (node (node (lf 18143888187405) (lf 1035914784640122910) (lf 8560280150977884684358) (lf 18143888187405)) (node (lf 12416622761) (lf 102265185058846) (lf 12416622761) (lf 12416622761)) (node (lf 1777879) (lf 15234924564) (lf 1777879) (lf 1777879)) (node (lf 2089211) (lf 87970862596116) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3227941) (lf 6493974574551758274586) (lf 581639)) (node (lf 56628003282983) (lf 1035930177802911802) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 117659421818926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282128667113555558440) (lf 1022435875420307518) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113811198828687) (lf 3260753) (lf 107762877497376) (lf 113811198828687)) (node (lf 130304007577765) (lf 1035953267547095140) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 9298086856935755857978) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 8117315066942334484492) (lf 8523751535) (lf 8523751535))) (node (node (lf 84023517438318590189256710) (lf 3473791) (lf 104465953177656) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 138546787221532) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 138553901154406) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 7010555459613533536270) (lf 2007157) (lf 2007157))) (node (node (lf 17044242358287) (lf 11543085063) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 117658348077086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1761487) (lf 124807187480602) (lf 1761487) (lf 1761487)) (node (lf 9335178535360133824700) (lf 936852086518841364) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1253511) (lf 3440943) (lf 96767358402586) (lf 1253511)) (node (lf 3825541157) (lf 139647037456460) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 12080218164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 16846028880) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436219409) (lf 3514795) (lf 96768029491236) (lf 5436219409)) (node (lf 91277957943850287122169894) (lf 1144052852877934716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 14227767372) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718383) (lf 7969849200743446724620) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 8926101532) (lf 990910677894529112) (lf 5972959257)) (node (lf 11363716797751741415444) (lf 15301640220) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002017000365523092) (lf 792710508485935116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 8117459183229922230286) (lf 16443416757) (lf 16443416757))) (node (node (lf 12819112095) (lf 954858787440328750) (lf 12819112095) (lf 12819112095)) (node (lf 4228341807) (lf 9297942734051098345516) (lf 4228341807) (lf 4228341807)) (node (lf 14832836769) (lf 15235022880) (lf 14832836769) (lf 14832836769)) (node (lf 3547567) (lf 5903651740395191353366) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3227925) (lf 846773497035620374) (lf 286739)) (node (lf 88521290481808) (lf 1026919680013271092) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866543) (lf 138550008840236) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644005) (lf 1022418282294476848) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403029131) (lf 3522875) (lf 118757591285786) (lf 10403029131)) (node (lf 3959808043) (lf 1144030862511161428) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 1144016568389681206) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 81373255860236) (lf 1958091) (lf 1958091))) (node (node (lf 14161191059) (lf 3375473) (lf 12617826342) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 98959670804508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 139651802185806) (lf 16174948553) (lf 16174948553)) (node (lf 1085497268139327664) (lf 5903633721598635327502) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 837756402512576650) (lf 131950321729564) (lf 8560181070686570725444) (lf 837756402512576650)) (node (lf 30239992635415) (lf 95668115193886) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430036119) (lf 15234875406) (lf 14430036119) (lf 14430036119)) (node (lf 15638143161) (lf 8117261028144852451348) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1089541) (lf 3522845) (lf 8117450180428713984022) (lf 1089541)) (node (lf 88255274414894044227608580) (lf 126452763508790) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 9297996778346138517550) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 124807724630084) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 79174300680324) (lf 3375437) (lf 855787294031331360) (lf 79174300680324)) (node (lf 26941055082509) (lf 15436128358) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 15435874358) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 846764700271378444) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 3219847) (lf 107763951239216) (lf 810731505810817156)) (node (lf 132503030849681) (lf 442396) (lf 132503030849681) (lf 132503030849681)) (node (lf 51132995624981) (lf 138552827412566) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007219) (lf 6789122473134578204686) (lf 2007219) (lf 2007219))) (node (node (lf 10477894764999764770828) (lf 810742499852582956) (lf 127557308317776) (lf 10477894764999764770828)) (node (lf 11585104751532957909034) (lf 927828389892030494) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564368585) (lf 1022408384944848918) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756268) (lf 90169885884436) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1630343) (lf 3227943) (lf 7231844337501482516506) (lf 1630343)) (node (lf 127005338443943) (lf 1135009369739460666) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111478853827) (lf 126455514972206) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638257893) (lf 1022425980218163268) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842271574581174406) (lf 3424597) (lf 8117540257918819696672) (lf 7600842271574581174406)) (node (lf 6936768500368374268044) (lf 1135032459349426276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 8855401027962940342330) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 7231916387398939181068) (lf 7449927759) (lf 7449927759))) (node (node (lf 963853893275631750) (lf 98964972404743) (lf 127555697705016) (lf 963853893275631750)) (node (lf 12148170915) (lf 1080977167783411740) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 139654889193596) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852564565) (lf 101164599672846) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551816850933027127318) (lf 1080958476085460997) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 103916399665325) (lf 126454441230366) (lf 103916399665325) (lf 103916399665325)) (node (lf 1695903) (lf 16845586458) (lf 1695903) (lf 1695903)) (node (lf 1720444884832141374) (lf 7674701299961603538964) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1253509) (lf 3424565) (lf 891816090647707674) (lf 1253509)) (node (lf 7046897705) (lf 13825515598) (lf 7046897705) (lf 7046897705)) (node (lf 127008023109831) (lf 116560312827956) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 15235514460) (lf 893003) (lf 893003))) (node (node (lf 14026940559) (lf 3457381) (lf 855787294299766820) (lf 14026940559)) (node (lf 97318524510375) (lf 86866519113756) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893197967) (lf 15301640268) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992464) (lf 107761535320076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393367) (lf 116557158711324) (lf 15570796648) (lf 12416393367)) (node (lf 103915996995733) (lf 17046683676) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 1022425976460066828) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 118756785979406) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014032031887) (lf 1026916381478387758) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 11543167020) (lf 4228309023) (lf 4228309023)) (node (lf 827491) (lf 124807187562532) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 7231817313704694988822) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 96767089967126) (lf 1204357)) (node (lf 11476967587) (lf 1135006071070359604) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044462) (lf 9298239971626505338924) (lf 139650796044462) (lf 139650796044462)) (node (lf 8707908163813707907236) (lf 1022438073504071728) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476787339) (lf 3440961) (lf 7010501426313609642016) (lf 11476787339)) (node (lf 11745468587) (lf 14362402902) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 126450682921014) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 8117243009348296425484) (lf 2056395) (lf 2056395))) (node (node (lf 12013756563) (lf 3482023) (lf 107763280150566) (lf 12013756563)) (node (lf 62125695688749) (lf 963869282075574300) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 125358553464916) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 7231799294908138962958) (lf 958515) (lf 958515))) (node (node (lf 102264984453258) (lf 783713205506916382) (lf 8117540277710028996676) (lf 102264984453258)) (node (lf 93696104730988573316399126) (lf 98966650126366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1022407285298987028) (lf 1777753) (lf 1777753)) (node (lf 1108019664322756792) (lf 6493974571253223391252) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 565253) (lf 3490079) (lf 114359276273686) (lf 565253)) (node (lf 125906229436579) (lf 139646903238710) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 1144009971320061998) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 124809335242844) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 43433863667727) (lf 3539277) (lf 12617777184) (lf 43433863667727)) (node (lf 11068532859376786292748) (lf 16107044871) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 1144039658134208566) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 7969714092754625363980) (lf 16980517101) (lf 16980517101))) (node (node (lf 954862087250813060) (lf 3441021) (lf 114361021104176) (lf 954862087250813060)) (node (lf 1080961229026328744) (lf 138546787041308) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48933972254741) (lf 9298194958719975735382) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 8117288046444081840142) (lf 2023603) (lf 2023603))) (node (node (lf 10478164982626875768844) (lf 94563100622853) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105016045559979) (lf 1080950779504328734) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718556749) (lf 1022435872735952918) (lf 68725718556749) (lf 68725718556749)) (node (lf 1711436585663037532) (lf 91269397528596) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 335877) (lf 3375405) (lf 87971265249306) (lf 335877)) (node (lf 1035923583082487942) (lf 1089612) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412670170696942895236) (lf 9371972905825460846638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 1022435875957178438) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731791) (lf 3473751) (lf 127554087092256) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 1135033558861054054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 138550948364346) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 7231952416195958210572) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 95666437472284) (lf 972885284268736580) (lf 1677910037)) (node (lf 837768498751226002) (lf 1080980466318344220) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134704738771093) (lf 1022395190134030348) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007269) (lf 972880883135217678) (lf 2007269) (lf 2007269))) (node (node (lf 88521357615247) (lf 1144008872278605868) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916332548268) (lf 8486529181489698734110) (lf 103916332548268) (lf 103916332548268)) (node (lf 139652339712158) (lf 1022418281220735008) (lf 139652339712158) (lf 139652339712158)) (node (lf 17114718399) (lf 107762072190996) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1384593) (lf 3359031) (lf 12617728026) (lf 1384593)) (node (lf 15637749927) (lf 1135020364721520718) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 8855401024664405458996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 5460875833932270125068) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3408231) (lf 8117423166527531106340) (lf 11879587985)) (node (lf 97318524477583) (lf 1035914782559158300) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 17046683724) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074449) (lf 114358605185036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877013) (lf 117653515763719) (lf 107764890763326) (lf 14563877013)) (node (lf 134702591025317) (lf 1144046255204073500) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 1044959917515800588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 5903633724897170210836) (lf 2089207) (lf 2089207))) (node (node (lf 10671546511) (lf 1135002772669693998) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 11543347244) (lf 8523341855) (lf 8523341855)) (node (lf 1859779) (lf 1022435873675477028) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 6789122477532624715798) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 7969714098252183502870) (lf 155653)) (node (lf 2214846493) (lf 98964972601396) (lf 2214846493) (lf 2214846493)) (node (lf 69823216705583) (lf 9371900847131911159852) (lf 69823216705583) (lf 69823216705583)) (node (lf 64328208785445) (lf 1130507971215212582) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7379454317793767374980) (lf 3277113) (lf 8117450182627737239578) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 14228168788) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 138550545711156) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 78074720927756) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 3260777) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 105015105904783) (lf 954857684640038940) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418185) (lf 1144052852273938508) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 5534689832924518449166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 1105948) (lf 8117540274411494113342) (lf 1269787)) (node (lf 9002857885867424759956) (lf 9297933719155262193694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384919) (lf 1022405085873045518) (lf 14564384919) (lf 14564384919)) (node (lf 16577781975) (lf 82473304375316) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204363) (lf 3326231) (lf 936852086653059094) (lf 1204363)) (node (lf 1351717) (lf 113258623778870) (lf 1351717) (lf 1351717)) (node (lf 4228325409) (lf 837765192095285294) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563847118798918) (lf 16845766704) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3195205) (lf 6789194540624220913696) (lf 1155085)) (node (lf 12550791339) (lf 1135024762768031830) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 14227767350) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 7010456379322219577356) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801187861) (lf 3424627) (lf 990895283926433840) (lf 46732801187861)) (node (lf 3288702993) (lf 1135006070465789980) (lf 3288702993) (lf 3288702993)) (node (lf 14295916691) (lf 8486529211176512684116) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 6493947546356924235790) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 10604290078) (lf 8560226107782356140102) (lf 15944730714125)) (node (lf 3825655833) (lf 10603642910) (lf 3825655833) (lf 3825655833)) (node (lf 1549287205720621080) (lf 1022431474555158548) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1040507) (lf 7674566191972782178324) (lf 1040507) (lf 1040507)))) (node (node (node (lf 122887) (lf 3326241) (lf 127553416003606) (lf 122887)) (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412128323) (lf 9371873826633658515502) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129454243881) (lf 2056380) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 113811198713999) (lf 3178833) (lf 7305793446681575456800) (lf 113811198713999)) (node (lf 103915460059277) (lf 17046741118) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 1135009369000869946) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399366828) (lf 90169349013516) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 30238650327059) (lf 3383707) (lf 855787295641944120) (lf 30238650327059)) (node (lf 1466419) (lf 116553870311452) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 138553766936676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 8117315068041846112270) (lf 1859763) (lf 1859763))) (node (node (lf 18144022421519) (lf 963864887183458348) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911276699) (lf 9298086841542593069086) (lf 105015911276699) (lf 105015911276699)) (node (lf 1567320846287667228) (lf 1022408385213284378) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1139548161054703804) (lf 101165002326036) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 79791760605869320014184452) (lf 3522861) (lf 846773497304055834) (lf 79791760605869320014184452)) (node (lf 3825541159) (lf 126452763508812) (lf 3825541159) (lf 3825541159)) (node (lf 47834057990211) (lf 1144013269854765108) (lf 47834057990211) (lf 47834057990211)) (node (lf 15638241449) (lf 1022438075651555408) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435957261) (lf 3342681) (lf 91270471270436) (lf 5435957261)) (node (lf 26941189316623) (lf 1135039056419192944) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 963883575726948428) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 990895281510514700) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410069) (lf 8925921308) (lf 13289095238) (lf 3825410069)) (node (lf 11363716797751741530132) (lf 1080981565829988380) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8117540287063797563540) (lf 1022407284762116108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549813) (lf 7969876223440722624526) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805829783) (lf 837765197128482862) (lf 10805829783) (lf 10805829783)) (node (lf 138551150149804) (lf 9372026940224896368670) (lf 138551150149804) (lf 138551150149804)) (node (lf 1777825) (lf 1022435873407041568) (lf 1777825) (lf 1777825)) (node (lf 3416479) (lf 118757188632596) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 7305658333195195957270) (lf 155659)) (node (lf 10625473221738958618640) (lf 963869285229969460) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216672799) (lf 125355869110316) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076771388835266596) (lf 1022435873809694758) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2885787659) (lf 3440955) (lf 8117504225823265783834) (lf 2885787659)) (node (lf 3020251171) (lf 1035944471454072916) (lf 3020251171) (lf 3020251171)) (node (lf 7047028805) (lf 9372080995515052818484) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 7305577262904345001996) (lf 1941675) (lf 1941675))) (node (node (lf 10134659219) (lf 3457387) (lf 8560118003799113007142) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 95661135872028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595529) (lf 126457662455886) (lf 132505178595529) (lf 132505178595529)) (node (lf 8892402629997261095088) (lf 8117234003248553295886) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404098780955983101962) (lf 126452763508764) (lf 127556100358206) (lf 10404098780955983101962)) (node (lf 34638441930791) (lf 783713201681711134) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134423) (lf 124807187382286) (lf 14430134423) (lf 14430134423)) (node (lf 16443580633) (lf 7010456383720266088468) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1597587) (lf 3440925) (lf 8117423158830949711894) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1089590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926021652528) (lf 7600896323561772761134) (lf 175926021652528) (lf 175926021652528)) (node (lf 131407277777063) (lf 15235219512) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 96767761055776) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 15301910628) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1135024762163740726) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 6051252709085342334988) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840616371656237060) (lf 3252619) (lf 104465416306736) (lf 83418980840616371656237060)) (node (lf 97318524526737) (lf 113254932594716) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 125358687682646) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 8117261024846317568014) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521685) (lf 1134993976442454046) (lf 120959567364166) (lf 51129505521685)) (node (lf 12416622745) (lf 8855274911780210950174) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 16845537300) (lf 14564384921) (lf 14564384921)) (node (lf 2056379) (lf 6789140490831622602772) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1171591) (lf 3260709) (lf 6789122479731647971354) (lf 1171591)) (node (lf 56628540203047) (lf 1035930177937129530) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 9298122879135705120814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960348811304) (lf 1044959920871243838) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 6420178585566483398790) (lf 3342673) (lf 8117459193125526880288) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 1035953267681312868) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 116560715481146) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211023) (lf 91268860657676) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546404981246148614) (lf 3506559) (lf 8117450199120411656248) (lf 84023517546404981246148614)) (node (lf 3959840803) (lf 139646433067036) (lf 3959840803) (lf 3959840803)) (node (lf 121510330785989) (lf 139653412798566) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566565) (lf 8117360104038119899150) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870935) (lf 1026915279751708677) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227824150619963546) (lf 8412679154799943008286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089175) (lf 1022421579353014298) (lf 2089175) (lf 2089175)) (node (lf 2089087) (lf 972880883537870868) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384583) (lf 3457327) (lf 8117396139432208695322) (lf 1384583)) (node (lf 7046766629) (lf 954876379626373198) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 1135006070465986612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 1022438076188426328) (lf 909421) (lf 909421))) (node (node (lf 9731956877) (lf 3375461) (lf 7231952429390097743908) (lf 9731956877)) (node (lf 91277957943850287122169870) (lf 810734797835190300) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1144030862041055308) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 8117423153333391573004) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 9060319260) (lf 14497054808) (lf 5973155865)) (node (lf 103916265447603) (lf 15435874332) (lf 103916265447603) (lf 103916265447603)) (node (lf 9003002018649834291348) (lf 1022418279878557708) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 108861181181966) (lf 2023543) (lf 2023543))) (node (node (lf 87421577519247) (lf 963865986695086126) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 9371729710346070769708) (lf 4228341791) (lf 4228341791)) (node (lf 14832771233) (lf 16845635616) (lf 14832771233) (lf 14832771233)) (node (lf 3383707) (lf 6493947550754970746902) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 7010555464011580047382) (lf 548883)) (node (lf 2617548835) (lf 1026919677798285319) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866527) (lf 139649520484396) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 124807187660848) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476770955) (lf 3350935) (lf 120956614574106) (lf 11476770955)) (node (lf 3959775267) (lf 1144030862645379156) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 113254932774966) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 5903633720499123699724) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 3408241) (lf 7231979452087373643814) (lf 10403111059)) (node (lf 8781505959233624260750) (lf 98961147199516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 8486529207877977800782) (lf 16174948497) (lf 16174948497)) (node (lf 974965) (lf 6493929531958414721038) (lf 974965) (lf 974965))) (node (node (lf 86871821664394) (lf 138547391594524) (lf 108864805060676) (lf 86871821664394)) (node (lf 34638307581975) (lf 9371729702649489375262) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 16845488142) (lf 16577650839) (lf 16577650839)) (node (lf 135256306680024) (lf 84672327663636) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 106501) (lf 3408159) (lf 8117459187627968741398) (lf 106501)) (node (lf 125905424130211) (lf 131950321729590) (lf 125905424130211) (lf 125905424130211)) (node (lf 4765294659) (lf 9371783754641110941742) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 124807858847814) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 94567463469188) (lf 3440973) (lf 882808891795603488) (lf 94567463469188)) (node (lf 59926403915789) (lf 15436144742) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 16107044918) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 7010483400919983849484) (lf 8389500973) (lf 8389500973))) (node (node (lf 954846693886673028) (lf 3375485) (lf 8117459201921619902512) (lf 954846693886673028)) (node (lf 132503030833321) (lf 125351036895260) (lf 132503030833321) (lf 132503030833321)) (node (lf 46734814781461) (lf 139652339056726) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 7010483402019495477262) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875818004) (lf 94561624227845) (lf 120960775323736) (lf 10478164982626875818004)) (node (lf 11585104751532957909018) (lf 954849988058906654) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777865) (lf 1022413882503069718) (lf 1777865) (lf 1777865)) (node (lf 1711436586065756252) (lf 6494001592850987663380) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 204807) (lf 3260711) (lf 7674566195271317061658) (lf 204807)) (node (lf 783718705347707014) (lf 1144016568860000314) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125908377182403) (lf 131953073193006) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608659625) (lf 15235317828) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7600842271574514024582) (lf 3473749) (lf 118757993938976) (lf 7600842271574514024582)) (node (lf 8707709976289488486564) (lf 1144039658604183652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 125356808634426) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927727) (lf 7674638245168773726220) (lf 7449927727) (lf 7449927727))) (node (node (lf 963857191877664902) (lf 86870344319004) (lf 891817192441036862) (lf 963857191877664902)) (node (lf 12148170899) (lf 1144027563506122780) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 9371981942711529554020) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564533) (lf 855787292823371790) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551816850933027127310) (lf 1080958477495304236) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139100906021045) (lf 131951999451166) (lf 139100906021045) (lf 139100906021045)) (node (lf 2089119) (lf 1022407286104293408) (lf 2089119) (lf 2089119)) (node (lf 1720444884832075838) (lf 8117423157731438084116) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1384581) (lf 3473717) (lf 936852086921494554) (lf 1384581)) (node (lf 11342766245) (lf 1026933973664432206) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 8412670159695316156468) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 16846127196) (lf 892971) (lf 892971))) (node (node (lf 10805715085) (lf 3506533) (lf 972880884611612708) (lf 10805715085)) (node (lf 105015240155307) (lf 927828389891653660) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040714439) (lf 15435874380) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992432) (lf 8117459182130410602508) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877015) (lf 116553869918215) (lf 7305793463174249873470) (lf 14563877015)) (node (lf 103916265447589) (lf 1144039658134208540) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 1022431474018287628) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 120955809267726) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579279) (lf 1035923580733145134) (lf 10671579279) (lf 10671579279)) (node (lf 8523341879) (lf 1144008871808253996) (lf 8523341879) (lf 8523341879)) (node (lf 843875) (lf 138001327095844) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 8117261029244364079126) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 8117396137233185439766) (lf 1335429)) (node (lf 12013838499) (lf 1144013270325116980) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044446) (lf 9372026947921477763116) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003056068993060733092) (lf 1044959919931719728) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624270987) (lf 3473729) (lf 90170691190816) (lf 13624270987)) (node (lf 11611234467) (lf 1026938371710943318) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 139646433067062) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 82472767504396) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 3506545) (lf 101166881374256) (lf 14161240211)) (node (lf 3288719401) (lf 12080021532) (lf 3288719401) (lf 3288719401)) (node (lf 5704933443) (lf 126458065109076) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 7305586271203111387150) (lf 974947) (lf 974947))) (node (node (lf 837756402512576650) (lf 810734803271188510) (lf 118760409858116) (lf 837756402512576650)) (node (lf 1515577) (lf 9297969747952281223198) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 1022408384810631188) (lf 48934106603545) (lf 48934106603545)) (node (lf 135255501242552) (lf 846764700808249364) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1155205) (lf 3178785) (lf 8117540252421261557782) (lf 1155205)) (node (lf 125905692598437) (lf 139647037456438) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 7822347324439237607470) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 127558584074344) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81604190059559036492267526) (lf 3359055) (lf 7305766425083811184672) (lf 81604190059559036492267526)) (node (lf 11068532857727317475340) (lf 16912449541) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132458688525) (lf 1144052852273938486) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177901) (lf 8117288045344570212364) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 3473789) (lf 118759067680816) (lf 1237015)) (node (lf 8855234388183685070992) (lf 139646432886812) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51132995510293) (lf 9371981935014948159574) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056419) (lf 87970459942926) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 94566926090284) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 1134993975838081054) (lf 105016045559963) (lf 105016045559963)) (node (lf 51132995575837) (lf 15234940950) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664527069) (lf 846773496901402644) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 204817) (lf 3391789) (lf 90170288537626) (lf 204817)) (node (lf 1035923583015338118) (lf 622599) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276495052932) (lf 9298239972726016966702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257833) (lf 1022438074980466758) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473615) (lf 3178841) (lf 6789149506826970382372) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 1135033558995271782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551622) (lf 139650460008506) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 101164465455116) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797335) (lf 95666571690012) (lf 990899682778251332) (lf 2214797335)) (node (lf 1482805) (lf 1135023662652096540) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1022398488668962828) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007253) (lf 990895281644732430) (lf 2007253) (lf 2007253))) (node (node (lf 105014166282395) (lf 1144008872412823596) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135011022429913260) (lf 9298185920734395400222) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810649) (lf 124807187529760) (lf 1810649) (lf 1810649)) (node (lf 1148555360443678910) (lf 8117459186528457113620) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1646737) (lf 3408183) (lf 7674701303260138422298) (lf 1646737)) (node (lf 11879653541) (lf 1135020364855738446) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 9298122882434240004148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 5903597691702104670220) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3424615) (lf 104464611000356) (lf 14027071633)) (node (lf 131403519221927) (lf 1080950779503951900) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1035953265466703948) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 8117540246923703418892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458905) (lf 117656804573212) (lf 8117459209618201296958) (lf 12416458905)) (node (lf 134702591025301) (lf 1144052852273938460) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 15234859020) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 6493929535256949604372) (lf 2023655) (lf 2023655))) (node (node (lf 12819095703) (lf 1144009971790233646) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148527) (lf 1135001672419475500) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 15235055652) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 846764700942467094) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3211535) (lf 8117288050842128351254) (lf 90119)) (node (lf 2214846489) (lf 927840488210939956) (lf 2214846489) (lf 2214846489)) (node (lf 69823216705567) (lf 117659287601196) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 1022424878693253158) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3309881) (lf 107762474844186) (lf 1138699)) (node (lf 15637881001) (lf 14228185172) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 139650057355316) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 6493920523659648335884) (lf 1941731) (lf 1941731))) (node (node (lf 1812111379) (lf 3309929) (lf 96768163708966) (lf 1812111379)) (node (lf 105015105872015) (lf 11543085084) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 116562057658446) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132506789224625) (lf 5682263785514463297550) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 32437673631771) (lf 125351036682245) (lf 118760007204926) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 9371720695450234617886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1022408384407977998) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798361) (lf 5903651739295679725588) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1335435) (lf 3162395) (lf 990895282181603350) (lf 1335435)) (node (lf 55528357437477) (lf 116557158711350) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228259873) (lf 927837185984872494) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563847118798886) (lf 124807187726392) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217805837) (lf 3227973) (lf 846773497706709024) (lf 42334217805837)) (node (lf 11745452171) (lf 1135024762902249558) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 1144030862041055286) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 7674539165976971395084) (lf 8389533805) (lf 8389533805))) (node (node (lf 83417800140907063963435012) (lf 3473779) (lf 12617908272) (lf 83417800140907063963435012)) (node (lf 7583703085) (lf 1144013269854748700) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 9371972926716181774420) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 846761401870663694) (lf 679987) (lf 679987))) (node (node (lf 51129237069845) (lf 10604306462) (lf 8117540278809540624454) (lf 51129237069845)) (node (lf 3825639465) (lf 1026907583170396190) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 1022435872601735188) (lf 14564384981) (lf 14564384981)) (node (lf 1007675) (lf 7969714097152671875092) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3178789) (lf 6051252716781923729434) (lf 188423)) (node (lf 8412526040113757855876) (lf 1026922976333217797) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 116559910174766) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 1022424880303865918) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96217938911371) (lf 3211601) (lf 7674728328156437577760) (lf 96217938911371)) (node (lf 103915728511141) (lf 17046683655) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458639373) (lf 1144016568389828666) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 6494001588452941152268) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 3408255) (lf 12617973816) (lf 47832447049751)) (node (lf 3691421747) (lf 622620) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 139653278580836) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 91268994875406) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121431) (lf 11543085061) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911211163) (lf 116558836432926) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353237) (lf 1022413882771505178) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054572732) (lf 855787293226024980) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1106053) (lf 3359023) (lf 7231916395095520575514) (lf 1106053)) (node (lf 7046766631) (lf 131950321729612) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 102266661453876) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145161) (lf 13959454800) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288604689) (lf 3342685) (lf 7010555471708161441828) (lf 3288604689)) (node (lf 34637904994319) (lf 1144046255673950320) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 13825065036) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 12617613324) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972893717) (lf 3624108039) (lf 972891881338503248) (lf 5972893717)) (node (lf 93091568007182266614972436) (lf 1135024762163740700) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002018649834406036) (lf 1022408384273760268) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 8117450176030667472910) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282383) (lf 95666437718062) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9372080983420424912926) (lf 1564735) (lf 1564735)) (node (lf 1712289) (lf 1022438072430329888) (lf 1712289) (lf 1712289)) (node (lf 3449251) (lf 120956211920916) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 3178773) (lf 8117315072439892623382) (lf 286731)) (node (lf 10805829785) (lf 12080021509) (lf 10805829785) (lf 10805829785)) (node (lf 69823216607263) (lf 126455380754476) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132933) (lf 15235072038) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812062219) (lf 3473723) (lf 114359544709146) (lf 1812062219)) (node (lf 3959791659) (lf 1080980467727859796) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 12482723894) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 7674512144379207122956) (lf 1958115) (lf 1958115))) (node (node (lf 10403094675) (lf 3506539) (lf 101166210285606) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 11677319196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948559) (lf 131955220676686) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919390896) (lf 81373390077966) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 102815008776339) (lf 126452897726492) (lf 7674737355146901635140) (lf 102815008776339)) (node (lf 34638441930775) (lf 7822203200455068467230) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 1022431474152505358) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443580601) (lf 7231817312605183361044) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597603) (lf 3473693) (lf 104463671476246) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1105974) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926021652512) (lf 102266258800686) (lf 175926021652512) (lf 175926021652512)) (node (lf 128108608413863) (lf 16845832248) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017453136398098436) (lf 3260743) (lf 8117396142730743578656) (lf 81000834017453136398098436)) (node (lf 26941055131661) (lf 15301927012) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996995) (lf 1144031961552699446) (lf 5167996995) (lf 5167996995)) (node (lf 7315693645) (lf 6125039685380314759180) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283283) (lf 3449251) (lf 7674728336952530599984) (lf 117110136283283)) (node (lf 132503030849709) (lf 116553870131228) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972369477) (lf 126458199326806) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007267) (lf 84671925010446) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 1144001175226662919) (lf 118761215164496) (lf 51129505521677)) (node (lf 101716906541208) (lf 9297996769550045495326) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368585) (lf 1022401787874983958) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 7010501419716539875348) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1237127) (lf 3309861) (lf 846764701210902554) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 1080966174076698682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 9371909855430677545006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960214593576) (lf 15235268670) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600770206283894702214) (lf 3375445) (lf 8117504229121800667168) (lf 7600770206283894702214)) (node (lf 103915460010125) (lf 1080989262411497477) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 8412670162993851039802) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 846773496364531724) (lf 7584210991) (lf 7584210991))) (node (node (lf 711652314142883974) (lf 3539327) (lf 107764488110136) (lf 711652314142883974)) (node (lf 3959840787) (lf 13825064988) (lf 3959840787) (lf 3959840787)) (node (lf 121510330785941) (lf 138554572243056) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 96766553096206) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870927) (lf 1026915281966759980) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224218816401005428890) (lf 9371909846634584522782) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1761439) (lf 1022438072027676698) (lf 1761439) (lf 1761439)) (node (lf 1720444884832141422) (lf 990895282047385620) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1646727) (lf 3375413) (lf 101165404979226) (lf 1646727)) (node (lf 3825606697) (lf 963883579015348302) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 1144013269854945332) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 15235481688) (lf 893027) (lf 893027))) (node (node (lf 10805715087) (lf 3391845) (lf 7305739405685070168100) (lf 10805715087)) (node (lf 91277957943850287122137102) (lf 86865042718748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448463) (lf 14362001484) (lf 14027448463) (lf 14027448463)) (node (lf 1974385) (lf 104463000387596) (lf 1974385) (lf 1974385))) (node (node (lf 10268893333) (lf 113258623778844) (lf 1044956072446328924) (lf 10268893333)) (node (lf 101716973740197) (lf 16107044892) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 124807187365900) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 114358739402766) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014032031895) (lf 963865986829303854) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341883) (lf 98967589650476) (lf 8523341883) (lf 8523341883)) (node (lf 14564335777) (lf 1022408385884373028) (lf 14564335777) (lf 14564335777)) (node (lf 3178761) (lf 846761402407534614) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 7231916392896497319958) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1035926879268028468) (lf 2885984291) (lf 2885984291)) (node (lf 140200551768223) (lf 9371972904725949218860) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041039229124) (lf 1022421580829409328) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624254603) (lf 3375425) (lf 127553684439066) (lf 13624254603)) (node (lf 3959775243) (lf 14362001413) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 116553870311478) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 6493929530858903093260) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 3441009) (lf 8117423167627042734118) (lf 12013723795)) (node (lf 1450033) (lf 927840484519739420) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 9371981930616901648462) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 958563) (lf 846759202847375374) (lf 958563) (lf 958563))) (node (node (lf 102265185853586) (lf 139646903238684) (lf 8560226106682844512324) (lf 102265185853586)) (node (lf 93696104730989123407855654) (lf 810734797969588254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1022401787740766228) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306679992) (lf 6051252713483388846100) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 172037) (lf 3440927) (lf 108861718052886) (lf 172037)) (node (lf 99517413499043) (lf 138547391594550) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 927837185985052718) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 124808529936464) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 94567664820356) (lf 3457357) (lf 936852087324147744) (lf 94567664820356)) (node (lf 11068262641749675245580) (lf 16107044869) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 113263322349706) (lf 16912449590) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315497005) (lf 7305631306099873546252) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 108863462883376) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 126450682740764) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133264076869) (lf 8486529212276024311894) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 7231844330904412749838) (lf 2023651) (lf 2023651))) (node (node (lf 10478164982626875817996) (lf 94566925910060) (lf 127557845188696) (lf 10478164982626875817996)) (node (lf 11585104751532957843482) (lf 10603823134) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777817) (lf 124807187447830) (lf 1777817) (lf 1777817)) (node (lf 1711436586065690716) (lf 6789149498030877360148) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 335879) (lf 3309863) (lf 7969714100451206758426) (lf 335879)) (node (lf 8486285992611741450374) (lf 116557158711372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954873085387358340) (lf 138550143057966) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175145191) (lf 16845930564) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187857) (lf 3490133) (lf 8560280130087163756576) (lf 1187857)) (node (lf 8707655931444491223180) (lf 1144039658738401380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 126456320278586) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 8117360102938608271372) (lf 8523735119) (lf 8523735119))) (node (node (lf 963857191810515078) (lf 86870478536732) (lf 1044939579771912254) (lf 963857191810515078)) (node (lf 12550824099) (lf 14227767324) (lf 12550824099) (lf 12550824099)) (node (lf 134704738771141) (lf 9372026978707803340900) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852433461) (lf 891816089842401294) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551816850933027094542) (lf 1135001673023848492) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139100906021037) (lf 138549069316126) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114521759) (lf 1022408385615937568) (lf 17114521759) (lf 17114521759)) (node (lf 14093884496544902529086) (lf 104463537258516) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646725) (lf 3506485) (lf 972880883940524058) (lf 1646725)) (node (lf 11879653543) (lf 1026933973798649934) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 9371900851529957670964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 15571116136) (lf 909411) (lf 909411))) (node (node (lf 11879456909) (lf 3539301) (lf 990895283121127460) (lf 11879456909)) (node (lf 97318524510351) (lf 954849988058529820) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893165199) (lf 16107044940) (lf 13893165199) (lf 13893165199)) (node (lf 111225344864161882050265136) (lf 108861046964236) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10805780629) (lf 116557292929052) (lf 7969876249829001691198) (lf 10805780629)) (node (lf 103916265447573) (lf 1135033558256893980) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 1022435872064864268) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798647) (lf 127552879132686) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 1080959577006932014) (lf 12819095707) (lf 12819095707)) (node (lf 4228243487) (lf 102266124582956) (lf 4228243487) (lf 4228243487)) (node (lf 1876195) (lf 1022421580024102948) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 84672461881366) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 101165136543766) (lf 1597573)) (node (lf 11476983971) (lf 1144013270459334708) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196232862) (lf 9372080991117006307372) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074083391570215076) (lf 11811971120) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476885643) (lf 3506497) (lf 6494001599448057430048) (lf 11476885643)) (node (lf 12550774955) (lf 1026938371845161046) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 13825065014) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 5903651734897633214476) (lf 1663147) (lf 1663147))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 891816092124102704) (lf 7748434236364146507923)) (node (lf 3288719377) (lf 1026919677798285340) (lf 3288719377) (lf 3288719377)) (node (lf 5704933395) (lf 131955623329876) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 8117243010447808053262) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 86870344515614) (lf 8560280149878373056580) (lf 18143888236565)) (node (lf 3825655861) (lf 9371756724247253647390) (lf 3825655861) (lf 3825655861)) (node (lf 12691760790363645214744) (lf 124807187431444) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 134155989614776) (lf 7010483405318030360596) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1220741) (lf 3211553) (lf 118757322850326) (lf 1220741)) (node (lf 125906229502117) (lf 102263507484730) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 113261375242286) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 1540195) (lf 1908841) (lf 1908841))) (node (node (lf 81605370651179753903570950) (lf 3440975) (lf 7674701306558673305632) (lf 81605370651179753903570950)) (node (lf 11068532859376786243596) (lf 16912523388) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132727140421) (lf 12482871354) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 87970325725196) (lf 16980484325) (lf 16980484325))) (node (node (lf 30238650343447) (lf 3506557) (lf 8560280138883256778800) (lf 30238650343447)) (node (lf 1080961229026328720) (lf 12482723868) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632900) (lf 9372081014206750490710) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056403) (lf 846766899428884494) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454295) (lf 927836086473162757) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399648923) (lf 1144001175227039774) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 16845553686) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 7010555462912068419604) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 335889) (lf 3440941) (lf 6789149501329412243482) (lf 335889)) (node (lf 1384489) (lf 1105996) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404100) (lf 9372026949020989390894) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16175145189) (lf 15235334214) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435957263) (lf 3211609) (lf 7010510435711887654948) (lf 5435957263)) (node (lf 1433647) (lf 1144040758115811430) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 9298194943326812946490) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114734831) (lf 855787292689154060) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410071) (lf 98964972404764) (lf 13154877508) (lf 3825410071)) (node (lf 29140480991253) (lf 1144030862041055260) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 1022399588180606988) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007221) (lf 12617629710) (lf 2007221) (lf 2007221))) (node (node (lf 10805829787) (lf 810743599364210734) (lf 10805829787) (lf 10805829787)) (node (lf 138551150198964) (lf 9371972897029367824414) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810641) (lf 1022421579755667488) (lf 1810641) (lf 1810641)) (node (lf 3162371) (lf 8117504222524730900500) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384601) (lf 3424567) (lf 8117423161029972967450) (lf 1384601)) (node (lf 12416524453) (lf 1144027564110495822) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 125356405981236) (lf 1646665) (lf 1646665)) (node (lf 1007659) (lf 846754804666581004) (lf 1007659) (lf 1007659))) (node (node (lf 14027202705) (lf 3457383) (lf 107763145932836) (lf 14027202705)) (node (lf 105015240155279) (lf 810742494416699420) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 1135032458745249868) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 118756651761676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563942553) (lf 229381) (lf 108864402407486) (lf 14563942553)) (node (lf 103915996881045) (lf 6420241643651337650206) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 16845471756) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 7231799298206673846292) (lf 2023639) (lf 2023639))) (node (node (lf 12819095695) (lf 1144009971924451374) (lf 12819095695) (lf 12819095695)) (node (lf 34638576148511) (lf 113261241024556) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 16845668388) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 7010483406417541988374) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 87970996813846) (lf 155655)) (node (lf 2214846481) (lf 954862085975212084) (lf 2214846481) (lf 2214846481)) (node (lf 34638307647519) (lf 8855401020266358947884) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076773038304280612) (lf 1022425978204897318) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3359035) (lf 8117459189826991996954) (lf 1006739467)) (node (lf 1400875) (lf 1026937272199315540) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 9371972909123995729972) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 846758103201513484) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 3359083) (lf 7010591501604692099110) (lf 1812127763)) (node (lf 131404458745999) (lf 1080958476085461020) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226540187664) (lf 117661569302606) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1085498367919587536) (lf 5903624714399380570126) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 32437539397651) (lf 125353251864604) (lf 8560280146579838173246) (lf 32437539397651)) (node (lf 9002857884217955877012) (lf 783713200205316126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1022413881966198798) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577798329) (lf 6493947549655459119124) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597579) (lf 3244315) (lf 12617695254) (lf 1597579)) (node (lf 55528894308389) (lf 117656670355510) (lf 55528894308389) (lf 55528894308389)) (node (lf 3825606689) (lf 11677384750) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563297027211302) (lf 1022421581366280248) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 7010555469509138186272) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 1144031962157006934) (lf 12550758563) (lf 12550758563)) (node (lf 8560262142083443769540) (lf 14362001462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194637) (lf 8117261023746805940236) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980732527781374738436) (lf 3506547) (lf 7231979457584931782704) (lf 83418980732527781374738436)) (node (lf 7583703081) (lf 102258474139676) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 9371981933915436531796) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 7010456380421731205134) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069837) (lf 1026907585385365534) (lf 118760544075846) (lf 51129237069837)) (node (lf 11511025036863824265240) (lf 1144001175226859550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384981) (lf 1022438071625023508) (lf 14564384981) (lf 14564384981)) (node (lf 2072827) (lf 8117288049742616723476) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3195173) (lf 6125039693076896153626) (lf 319495)) (node (lf 1368103) (lf 1026922978548154426) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 9371900848231422787630) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 1022431477373730878) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113811198697611) (lf 3244369) (lf 8117450185926272122912) (lf 113811198697611)) (node (lf 97318390243469) (lf 17046757502) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625468941) (lf 113262180548666) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211047) (lf 6789149493632830849036) (lf 7584211047) (lf 7584211047))) (node (node (lf 84022336846697872777953286) (lf 3441023) (lf 8117423177522647384120) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 125351037075484) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 131956831289446) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 846773496498749454) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121423) (lf 11543814188) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 9371900839435329765406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16913244372) (lf 1022418280818081818) (lf 16913244372) (lf 16913244372)) (node (lf 1139548160517701820) (lf 882808890990297108) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1187975) (lf 3408175) (lf 8117360110635189665818) (lf 1187975)) (node (lf 3288670245) (lf 138547391594572) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 9371783757939645825076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145129) (lf 15235416144) (lf 16175145129) (lf 16175145129))) (node (node (lf 5436088337) (lf 3318163) (lf 8117360116132747804708) (lf 5436088337)) (node (lf 34637770711055) (lf 1144052852743716988) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448519) (lf 963886874261880908) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 7305766414088694906892) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825475609) (lf 102263507337244) (lf 13960183888) (lf 3825475609)) (node (lf 11363716796102272647188) (lf 1144031961552699420) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9002984002601856041108) (lf 792710506875322380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547829) (lf 107761669537806) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805829775) (lf 927837189676056622) (lf 10805829775) (lf 10805829775)) (node (lf 4228341815) (lf 95669054717996) (lf 4228341815) (lf 4228341815)) (node (lf 14832836817) (lf 1044959918857977888) (lf 14832836817) (lf 14832836817)) (node (lf 3514795) (lf 127553281785876) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3195157) (lf 91269531746326) (lf 548875)) (node (lf 10805829777) (lf 12080685108) (lf 10805829777) (lf 10805829777)) (node (lf 105015911243935) (lf 131952938975276) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307766132901) (lf 16845684774) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9597722763) (lf 3506491) (lf 8117540254620284813338) (lf 9597722763)) (node (lf 3020251147) (lf 1135023663256404052) (lf 3020251147) (lf 3020251147)) (node (lf 7047094345) (lf 1135009369000722486) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 8117234002149041668108) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 3285391) (lf 855787294433984550) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 1080959575597105180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595473) (lf 138552290541646) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367650955440) (lf 5682272792713718054926) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 102815008776331) (lf 131948911755269) (lf 8117459212916736180292) (lf 102815008776331)) (node (lf 31339772698647) (lf 7895990176750040891422) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 1022438071222370318) (lf 16577650887) (lf 16577650887)) (node (lf 16443449529) (lf 7674539170375017906196) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 7969876227838769135638) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 125353251864630) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926021586976) (lf 8855274920576303972398) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407143297191) (lf 124807321976894) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774698310208405636) (lf 3342663) (lf 101165807632416) (lf 774698310208405636)) (node (lf 24741897609229) (lf 15435874309) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 15301640246) (lf 5167996939) (lf 5167996939)) (node (lf 7315693613) (lf 6493974566855176880140) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136316053) (lf 3187075) (lf 8117450194722365145136) (lf 117110136316053)) (node (lf 132503030849705) (lf 117653515976732) (lf 132503030849705) (lf 132503030849705)) (node (lf 51132995625029) (lf 131955757547606) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 6493974567954688507918) (lf 2007251) (lf 2007251))) (node (node (lf 51129237020685) (lf 783720902088310828) (lf 120960238452816) (lf 51129237020685)) (node (lf 1531963) (lf 9371783745845017919518) (lf 1531963) (lf 1531963)) (node (lf 1777877) (lf 1022405086409916438) (lf 1777877) (lf 1777877)) (node (lf 14020088513050675347548) (lf 8117306064141126238228) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1368199) (lf 3162407) (lf 7010483408616565243930) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1135009369605242938) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904068) (lf 125356003328046) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789404901) (lf 16845881406) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7600842263877932630150) (lf 3391829) (lf 114359947362336) (lf 7600842263877932630150)) (node (lf 130304812884109) (lf 1080989263820882020) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 117660227125306) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 7010555458514021908492) (lf 8523735143) (lf 8523735143))) (node (node (lf 7895918115861830975622) (lf 95666437472263) (lf 120958627840056) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 1035941170838618140) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 139654083887216) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 8117396132835138928654) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696838159) (lf 1035922481221517356) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227823600260169882) (lf 125354929586206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2089167) (lf 15234973722) (lf 2089167) (lf 2089167)) (node (lf 14093884496544902529086) (lf 12617678868) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187973) (lf 3391797) (lf 855787293628678170) (lf 1187973)) (node (lf 7046832169) (lf 13825064965) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 113261777895476) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007725) (lf 16846094424) (lf 1007725) (lf 1007725))) (node (node (lf 11879456911) (lf 3424613) (lf 101166076067876) (lf 11879456911)) (node (lf 91277957943849737030778894) (lf 837756396002066460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 1035945568885194828) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 8117450174931155845132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780631) (lf 113258757996572) (lf 14765490268) (lf 10805780631)) (node (lf 101716973740181) (lf 16912449564) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587207) (lf 1022421578413490188) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 8117540248023215046670) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671579287) (lf 11678031918) (lf 10671579287) (lf 10671579287)) (node (lf 4228309039) (lf 9371756731943835041836) (lf 4228309039) (lf 4228309039)) (node (lf 120960776274080) (lf 1022418281489170468) (lf 120960776274080) (lf 120960776274080)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 8117360108436166410262) (lf 1138821)) (node (lf 11208532131) (lf 1080962875541815348) (lf 11208532131) (lf 11208532131)) (node (lf 105015844126878) (lf 9298194935630231552044) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074085041039229092) (lf 1022431476434206768) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403045515) (lf 3408193) (lf 6125057710773940551712) (lf 10403045515)) (node (lf 90067113590792198824411146) (lf 14362386518) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270279) (lf 622646) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 846759202713157644) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 3457393) (lf 104464745218086) (lf 14161207443)) (node (lf 3288719405) (lf 954862082686615580) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 117661971955796) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 7010438366023221690382) (lf 958547) (lf 958547))) (node (node (lf 102265185853578) (lf 774706006252159006) (lf 114362363281476) (lf 102265185853578)) (node (lf 93696104730989123407855638) (lf 810734799445983262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1022405086275698708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135256306548920) (lf 6125039689778361270292) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 303109) (lf 3473695) (lf 8117504223624242528278) (lf 303109)) (node (lf 125905692565667) (lf 138547525812278) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 11677564974) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 124809066807384) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1171471) (lf 3490125) (lf 990895282852692000) (lf 1171471)) (node (lf 11068532859376786292772) (lf 16107217008) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 17046683702) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 7674566187574735667212) (lf 16175177957) (lf 16175177957))) (node (node (lf 954862087049461892) (lf 3416479) (lf 8117504237917893689392) (lf 954862087049461892)) (node (lf 797232803100295312) (lf 131948911968284) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 51133264076821) (lf 8855464093750886432854) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023635) (lf 7674566188674247294990) (lf 2023635) (lf 2023635))) (node (node (lf 10478164980977407000588) (lf 837764097616855084) (lf 127558113624156) (lf 10478164980977407000588)) (node (lf 105016045559987) (lf 1026907583170576414) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810525) (lf 1022431474689376278) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 8117315071340380995604) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 598023) (lf 3309867) (lf 8117288053041151606810) (lf 598023)) (node (lf 1035920284480454790) (lf 622597) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026930679425286276) (lf 139649654702126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 1022431477910601798) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140973581) (lf 3424599) (lf 120957017227296) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 1080990363332509798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 131953878499386) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 96766418878476) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 94566925828124) (lf 12752224318) (lf 1253401)) (node (lf 12550824083) (lf 1026937269984591900) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 9372081023002843512934) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072821) (lf 936852086116188174) (lf 2072821) (lf 2072821))) (node (node (lf 88521357615255) (lf 1144008871808172037) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 139648580960286) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114456223) (lf 1022413883174158368) (lf 17114456223) (lf 17114456223)) (node (lf 17114783935) (lf 8117450179329202356244) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1253521) (lf 3522869) (lf 990895282450038810) (lf 1253521)) (node (lf 12416524455) (lf 1080977169192976462) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 117659824472116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 16846225512) (lf 909387) (lf 909387))) (node (node (lf 14026940557) (lf 3359079) (lf 12617809956) (lf 14026940557)) (node (lf 105015240155303) (lf 10603446300) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040714383) (lf 16912449612) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510795824) (lf 8117504218126684389388) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393365) (lf 117653515763717) (lf 8117450202418946539582) (lf 12416393365)) (node (lf 101716973625493) (lf 1144040757645852700) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1022438071088152588) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986667575) (lf 5682272796012252938260) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014031999119) (lf 1135002772535476270) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 8855274919476792344620) (lf 8523341871) (lf 8523341871)) (node (lf 1892579) (lf 1022431475628900388) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 6493974572352735019030) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 855787293360242710) (lf 1138823)) (node (lf 12013854883) (lf 102263507337270) (lf 12013854883) (lf 12013854883)) (node (lf 139650795946142) (lf 98967723868206) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892455) (lf 15235153968) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3522881) (lf 6789149504627947126816) (lf 13624369291)) (node (lf 11611234443) (lf 1035945570965700694) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1026933971449659446) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 6493947545257412608012) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1220629) (lf 3359091) (lf 936852088397889584) (lf 1220629)) (node (lf 7583703087) (lf 1035926877187244060) (lf 7583703087) (lf 7583703087)) (node (lf 14430150867) (lf 138552693194836) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 82472901722126) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 837756401035460638) (lf 120959433146436) (lf 18143888236557)) (node (lf 31339772813353) (lf 837756396002263070) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 1022421578950361108) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056315) (lf 7231844334202947633172) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1351813) (lf 3244321) (lf 8560280124589605617686) (lf 1351813)) (node (lf 6641602578041397330052) (lf 954865384510095418) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161633475) (lf 8412643134799017001006) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 1859772) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 96216999387275) (lf 3457359) (lf 8117423164328507850784) (lf 96216999387275)) (node (lf 97318390292645) (lf 16912539772) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1026922976333365306) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 846766899294666764) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830836387863) (lf 3539325) (lf 120958090969136) (lf 47830836387863)) (node (lf 1080961229026295952) (lf 1144016568389681180) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762089264516544363790356) (lf 126459138850916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056371) (lf 90169483231246) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 927836090164428844) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399583387) (lf 7822347315643144585246) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 1022405086678351898) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104127525053) (lf 8117360107336654782484) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 598033) (lf 3457325) (lf 8117315074638915878938) (lf 598033)) (node (lf 2751782949) (lf 125351037075461) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 9372080992216517935150) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 16845946950) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2214731789) (lf 3227993) (lf 7674593222366639472676) (lf 2214731789)) (node (lf 26941189349391) (lf 1144040758250029158) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758518798) (lf 9372026955618059157562) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194319) (lf 891816089708183564) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893719) (lf 98959536390151) (lf 936857586761334854) (lf 5972893719)) (node (lf 31339638464533) (lf 14362001436) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1022401787203895308) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 8117423154432903200782) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357582479) (lf 95666437537838) (lf 88521357582479) (lf 88521357582479)) (node (lf 138551150198956) (lf 9371981904228622581790) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810593) (lf 1022425977802244128) (lf 1810593) (lf 1810593)) (node (lf 3195139) (lf 114359142055956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646745) (lf 3473719) (lf 104463939911706) (lf 1646745)) (node (lf 15637749925) (lf 963886877416013908) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 126455917625396) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 7674485122781442850828) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 3539303) (lf 120957285662756) (lf 7674638256168252850316)) (node (lf 131404458762415) (lf 94561624227868) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434569) (lf 1144039658134208588) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856721) (lf 120955675049996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14564139161) (lf 1089564) (lf 8117504245614475083838) (lf 14564139161)) (node (lf 6936804533563976614036) (lf 774706002426953758) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384967) (lf 1022399588314824718) (lf 14564384967) (lf 14564384967)) (node (lf 17114783975) (lf 7969669061156398088212) (lf 17114783975) (lf 17114783975))) (node (node (lf 7010483411371519295630) (lf 98964972421172) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705591) (lf 9298086849239174463532) (lf 69823216705591) (lf 69823216705591)) (node (lf 64328477483045) (lf 1022413883576811558) (lf 64328477483045) (lf 64328477483045)) (node (lf 3260685) (lf 7231844335302459260950) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p36506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7265fc7ab26324c5c423870512021e447378e69062a1954332839b1afa32fc67d5325a64a1fc2995c48d02d2168c994c509264f237c992c92b118d32fe0718033091a117422b852b086a397c0248cbf098239cc2ae8dab02ca33fe03187f3121e23842d14cbf8f521eac65f4cfb9afa39a43d487ab1caa12fc65fccfb197e33fc1f6931d256124067348041007639546be84bf14c1211e399868f0e561bb438487070f260a0407e84a102fe39dc99282ab05960b146be8dfd006609ac993864d120224c4423823106b60eb2993c4850916397c72a80510082020a992c7ab07bd4c8e34d868f2476020c990c04b06252126495884895ab2b4c56a8082a62f1cec34787ab0e56197498b87090c2e0b141ed531f81e2020a98ed1c108554c6e4a4930125d1065e0bf8082832b065c0118194a6330b2c1ef53178e761ccc3ae865d0f2a0dcc30b5315865a4c4e370830e8ad705740b585768ac7158c397856aa62310f421a8560a61f1acc3da52ab8f521ba4955530d8f521dfc37187daa5d71ddc975526f8f4e49ba96fd2df0fb54c2e49688d6a61323a4460530782fe0a0407e8082a60b2284448530390fe4c0648c88fca4eb1a0493a888ca4e71e941ff9272a5ff0c5c17552fd8f4a0d241fe83b0a5f711c431952f99282221c97bc7a30f9e1c7c1d852f5a3da24ca979c7a507ce49ca978c4651cb94a2635492889177250c45d52798be649e2977c76d0d9e1f32976c315085d4bae0a28398a5d3119431152e7814a111c26852e592862252971c317085d4b8624f8082904b24bc412525fa4be018a442c8e711091fae3f58858a5bf1ce41e352dd8d921f3296dc6e10e194b664858680a5af1b8418541d58406051405c81d4a5ab1e843b787d08fc71f8c49a52d389fa1bda968c74b259f1fac49987b0a59b0a8c34f52b9a572235a3e9c7a30fa54b2e36a87d2a3c71eac8f152c9926a24dc44b52c78ee21f42962c11302a94b0e3b08564a5831484291802e867b49a44324339867a01e419c52bf8d624ad295ec6d70f461dc420487cea5771b7c34f52b9925a251a95bc4b3096200ba95ac7a30f5e4ace94092b18f461db4957c6cf0f9d4ab62f986268f731ac43a687b8a55710443ed52a984f209cc30b52a78bee17ec12a49078fd6241c34052a58d0224cc4a1890690c322dc4748860a38f17d439891c7242609e430b52a38056064a950c09f087e046c017529f87aa1b04169529d864a1bca94dd27d128d4a662fc85fb005d4a5e3b787cca52b24ec45ac91911694a4e35484fd095602942675291926a24dc489528fa37e2442946c6c925171e8c3e75289864a1bda943c5f50ebe1af430b5285a1823f540d48eec81930324151840f061d4a0e2fa86bf24854a069348940a4ef1e8c1449276a4ff1894434927d925a23ea93dc28906320ba2484c9090d0149e62328626a4ef0fdc18b87d524ce0ba293ac919121549ce1a483b0a4e314642ba47cd8f461f32937c5c50ec21f02936c941128622c2935c291063e0ba2934c943126521ae48c886aa4cf21ac48c8948a4cb094c3738256a4c7013c12986e724254986031888324bf243c3f9462b886a11d217dc04f0c560bec12a4389807e09cc10b824286ff0dfc3988388a4bb013c13a82f704a502be01d82cb015d496e4079259926220f202ec111021e1d1a02cc05d00b202240535257869e0f1a92ac03d0eb61d7409c5253892a13a428a52518bca1c32927c03d02ee020a926c62d093248c2925c5f70c5e1a7a924c2170481491e3ae8382a48b09d413982d2a4871eac14e869ea483003c0008539089148fe00780010a76112284bc26104ce425a918c04f246148f617b8416a477013c13b8082a47304340985237882e1ba420d5235821a05dc098523380f601e4033923184ae00b423b522f8b1e16243a3522d82f60842915c0510932020a914d0d90dde433a913c2cb068148963d5841aa4470b3490b5221875a487e3ae8386a43b0dcc1d6521b821a0ddc098521981e6084290bc03b015d48564988846a423013c908521384e6013c10b8256a423095c00d8082a41f013c13a8258915724bc455520d911224dc419520b853a0b6416983cd0122482607a80b0a40f08a43f252058f4e1af43af87c2a4071e8c3b8840b0fa948062518082a3ff47e43db91fd926647ee3f58887123e0ec433d8726a3f319b43398727076247de491892d111547d60858136a3e71e8c20291e123e347643ea47e58b76111c3a880a50be2182c47787e523df217445991d30cfe13423f3c8b70d021f9c48651ed9286221a8f5c941128a1fac3f1893311121ecc38c91daa3a71ad48e951cf8be21d4c35791cea3d30e7421651e7869e0e1a8f2c5f50c29478e1e483cb0e621a2c3e451e18f4610140c291df851a0ed244fc94d085e1fa63f4889ea3bb12743c941d1828a07428edc7b50ce60ec28eac74f0d661ec28e6c7a323aa1fac49991cd11121f8c4a287d10fa61c4c33587b0a39b0ecc38c91cca3b325148ebc937111147563d1888712820ecc38f87d0a3a7029415d51d1868e0ec28e7c2290c1547361da86730f61472e401892f118547263d186d705121f3c3408945121324dc48451c786aa095a8e2c43509261d643ad8458a3870c5c36b83f708561f3c8e0c895237f250c4a051bd8fce252a8ddc43b08f546e603b807d0681) (ReplayFast.packedGroup 6 0x393a401c3350f560f7c72146999cd21cac3998dfd1bd6039c3cb8e6f091a05a428388c7118624ac49788df1006168c2d0852b0ada1a6423b802b086a395429c8dab02ee04ca34cc56d0f521a643478e5f009215c46de8171010603d40778d7d1b2613e404385d9037602f22d5c72b0e662b2c48086670d1e1fcc38689e11bfa195437684d51cd237ac07385ab0f2e39bc2468169241211e45368e5f01de0124041924f02e236ac6de8a511be548267348e6f091a135439e87330ada168446f892b118e14249048a6d0b2e03bc90ac1710105482623a862b004e395425f92091af916ae90a85ab010603bc2bf8a6ca42b135423c8a6d01de292a707c2f704a9380e60485a09bfb39dc4f687969be7040c2b885a10292355e46d8819925e2062528c7a903761762525c5b5010527b60bd8a4a93c31a3c34c804b00a213e44f0879113da29b45284921926e24843934a6d9cd2397c26c8d9294a31cf402680510e66165c5368e6f0ae2397a4f6c04d1b7927860268a2d1b7a27841c78e2c93c3013c70747f3908e117448086670c7a2b2c38289e10a261fcc4f687330e561e5c3a586ab0be21e7c39e924f0ace159422085b70f5f1814477892d12721eba3f9c7330e5627843cb87050caa199c2fe8e231cde27b4041924f02ae0eac0bd81711b5637ac6de803501ca01146ab8a5104ae0e240168dfd08b2099c72a84890a72018c3f9890f11c23372552c20b154a20726abc7a90f5610642128e4e93db39bc711873d0e661a6c347804d0096013c0288dbd1b26383c1868e5f0b2e0b8c2b889ec99c3337409388dd101f24c44074cdd8912168a55fccab0fdd2786382879113c203ec7168abf1c4527863c887050cce38b471189e1010605f455fc4271bd52786347804b0d36013c186804d1c5a388c6de8d931c1e0e3c17189e093f3040c0a4445d9202199c56587330d1e1cac22e870d13f21e5c55f8ca099931ea49124cbf82e605323fdd2590ff532862da8adb8a26020a4fcc9f90f521eac56d8ce107ce32ea51bc397128e21f6496887c93f3240422e86550cce2b2c51b8ca113f20eac1edc7ab07b6390a650c68f08ba144c3864a3792021a3c22e870d0caa199c565869b146e27e407b82d7243a0b524fcc7a90d361a3c041923b00962ba418689f8991f1d4c644c92d12461c9a437c93710dd28de34d87ab00d20eac51b8a5104ae085c1ee82d298f724ac46f4c318086023410580bb183b20ec60bc92f1005302646f8aa5925620fa528c7a90d361a3c3d5830d061607f420d4a378f521eac552445d92021954333863d108e2b2c3d487330f561cac382845d0f2e307451b8077075605c456d8a51065a2a9620c8e4e94a31eac56d85fd066e09145528a5095b70fb41f98c8e954b393c17e8aa494a31eac1ed8c1714a23222552c5f10f3e1cf439986990d1e1eac5ff8c09154a2b6a5ffc76d0d9e2ffc2cb4c098eda1b3c27c8bff88be1f5494d862295b71eac1ed8c7b14a23022552c76d0d9e1f544a48945123224dc47e888925d233245ff8ca114f70a349394a378cce1954399872b0f2e3074382863d0be21e7c39e86990d1e28dc1989323010648ac1f282fd009a2b6c2cb84f90d9e1db453d8aa4946f199c32a87330e561e5c60e87ab241e27e451b8cdd1862323c1fb8cbe946f1ea43d58419242927e63d487ab08322b6c4fc8a3707ee380a625d3011119307660e87a90f56338462f83e91aae2ba465f8cba983b1ea457487ab0bfa0cc41968083183a0eac1ed8245191629461148df288bb1ea46a889010e0a1954333863d108e17f42f88acb0dda16d42d485af189611743b7879f0d321a3c3d5804b00a2294456d83ed09f21b3c53dc7d5263629ea22ece770106035407a80ef0bb611747398e691bd635f46c98e550066130404381ad090e14240548d39918a32ae49887fa98972a9469c80830d9e1db419a83311812312c93b824b195548561f68e4e9cef05f4525c0f9010524064238acb0e761ccc347872b0e121c1c3ca8901050203f45258e77010648ec0288635242a2b6a525ca4b1cef00fc0208e771bfa180472a4a4b81fa1cac399879505020c54480808324761a3c39d87330c6a01443a586ab0e561e541cd87a90f3e1eac90a8a4b15be0fb421592c90f61485673b8e0f0c42397a701c24b1c052b2e399868f0e5619943838a9d89421e4a53ac0fb0105211e4238e4292031ccc395879302fe1e52423c72b0e66211c3ca86550cca199c3cb93170d1e4c6490a870d0b52240434c868f265a020c915804b15962a7472f84f908ca29d2996c0f50bb635f47348e73098233c290ac6650cce144c90a53198e561ccc42385b50f2d48565568aab010532fe12587a90f56106465f51eb80c608b4666d2150fdd32fe12c8e02908f211c32a8665262e1eac65f8ccd1c461c1448091eb07b60cb41628dfd04be483c70751eb87560dcc6fe825f1c1e48ec198920e999b09841338e0f1bfa0dcc1c44cbf908e1e4473786550cca4c5c6a1868f0f5632fc3868ccd1bd647ac67d85eb0e7a1cac2b28d18999b39bc66691eb8a561eac67d8dab0a723954691c04108b9333671180e51cde05a43d4879f0f564c642db8cfb265a33346928d23084a47ac958532d9b5600d439e872b0ace01047378457086a397c024848319fd4c6639e87ab0e5634642b28cfb86ea)) (q (ReplayFast.packedGroup 6 0x1cd43a08071003201947d692ab081e2b9c4c989ab029a1e8c1018daf17fe051455150458452487247dc22911f50e4601e803b1b3e35bc0d48ddc85e701044018ad110d238b437083910c4e1954038806f007e01cc03a83db208a426450c875d05e628d49089029149e0f9c1ef90f0a133275431e921d146941164348e2d13aa1b841c886270caa2b64020880315a201c4037803d007e01cc03a83db045228643ae8a3524220bcc8148a4f07ce397c44888a1129a41141c2873922e541164ea8a35149e397c4438943112a0f9c100803b073610a415883df1db940a6037803d007e0a8c1a78313070a0f3c0ec922c85e721a47168391007a00fc7d6904510d238b44ea875d146a0e447d68a4f1cbe222c4968923110e250c47583490f4a189c32a8ad90eea01044018ad10d5e1b8431e85f1007a0f6c3c8878720520bcc547870d0bd6158a7d6c07100de103c1084ec186b21d1a755c24b073a441a53cc94d2561242e9819150872301044018ad110d238b44ea86e10c4e18f401f83db072228d48ba921d1432242c53c8a4f07ce43ea53cc03d007600fc1a783850f0e264c9048fad213206a4760490b8082200c56886270c7a21a471689d5072228d490e8a1922ea01bc03980710caa01d490886af0dc217c401e803f07b63aac386890b149e397c443894311d6181c3a88a8f14f241161ef837e94f31e4453c4eab8082200c56886270c7a21a471689d5072228d490e8a1922ea1abc370865515b217c41ed91f713563aac1794f958ef2106a755c03d007600fc1a783870776264c1018eab1f2a068c822521d8d5e17c43a98345073a181c8f8c36111e323c448c8872a2eb1abc2f887490eba181c50c88f1068a0e7448c887306c1442e1f183c6872321a471689d50dc2189c32a8ad90082200c568807100de00f401f807300ea0f6c1148a190eba48441c8870d22160e1439c85e10f2d45ce3ed92b115cd442e4ea822914321d7451a87750c7a1e443c3920922160c2c3ed82a315ce293c3d186cf23e1442e3ba89d504522864357803d1216293c3d283491cbe221c4458943125a23ac491902914f22a3a814c5f10ea2181439385170a6614b43a3836b1f9529e601e803f0082159c3a283df070d242e037801700ca0a8c207830d0d3e139406643918c4e195456c804110062b444348e2d13aa08a450c875d146a1dd435786e10be200f401f83db07220e1439c834f2412293c3d28e5f112222844a682f30fb64abc57342f39c5a275451a8a4f1cbe223448c890b051a1e9437082f323ee1a7c20d84a90d021b44301c5cf14f10e46037807300e201d41148a190eba484451a86af15b218f42f8803d0032019400e804107361e443c3920907221d443018a8f0ace147c551847702a240a48fb89ab028a442c7ff5029a2ea45cc2b89028a4130f941f987db15cd0e4651a822914321abc2f8920921820c5451a80710032019417991f70d3e26ac0a684a90722293c14692fd120210a21c8c77500760d3c955874715ce145c3d186cf0852226c44c8919125a23f448589230c4a1a0439382af07223a4a904c7750d5e17c488589ab23ee1f6c57387a30d9e482452791f1a3e2397a904c34f05460f3c0f98312a3ef0bcc20784150d3e293c57384a90f4a0a3472f86cf24e9397e14692f29c5b00ec01f832d05320b5247dc7530be21abc18b82890c0e0adc444c8ef125a2172434c6270caa2b644fb86d30c7a01044018ad10be20f6c7168a350eea092c31288f911f623f449b892d12322224434887f22a228648fb8e5f13aa211e18b8846a3ef27dc037803b007e01cc18a833705d20a1c14882d907a2293a8a8c345073a0e528a6c6930e194466435888ca217080c4c95109a3ee1c9a877c6d30eea092c93f82ec9c5b0fdc716877915cd438e4a188649cbf00ec01f82d5050e0a7452792f31469189e313803f1bf6189c020880315a2394c3008e74957f2afc0314e4f85ea0bf41e74e2d87ca0fdc5738df38dba1f6a4f0c03b007e1c2434982d48c4f28d43138041100627845684ccd807e010486d910b0c024422565c6db0c6927863ae8a1900e200fc0208073073a0eb48a890ef0c024532313c62715ce1de436e87930bc21c1a480d1ed1129189e3138a7911af1b7c2868706918717c401f804121c618943009118908f0a24174479f8efa16a43c946278daa1e8c020880315a217c43cf86db0dc22b644fb876d07ee1f544a48947123224b447e88d70c4e1e4c2d4884713c1189e4808a350496189a3cfc6d50f461c1c27d8a670956230c26d88bd118224b447488d7129627843c9876b0f3e1f524f0c5990b5216bc5518a8f0ede49c2461c45f12021e4c31985a9118524063bd877d11872b64423c4651545200e2fa8802908723ec49688bc90071d6432e86148f3f0fcc51a43db908e0f6c4808a59157a00f4020863d0e7a1cac3cf87f315051ebe48c88f08f3f1d2c35585f10f3e111c2dc87ae8fe716bc2b347f18f521eac17e841c8e671b3c311469992561fc403145ab9196082c449884288bb141c992806287b716ac395873315962404333868f0fe61c34423845d13c237f432a863d0f3e1cfc3768deb0d321e44401808302f22944347870d07b60cb44614a6d80c633341154a518e961aac2f883850446181c3d888df91de24b449c48c39c5a1ea43d584190846) (q (ReplayFast.packedGroup 6 0x1e843a586ab0f6224d449b8897007600fc02090fb1dda21a42158ce10562230a4c5c03f069e1d7401e83850736462c020880307ca103c7d683bb1316269c7a0898693171e84355874b0f6221a449a8937112e10b4215831521e226a4101898a92830bcc4328c4b213a2b0c020880314221aac3a589410ef628548e889fe92830bcc1ed88651896427456182a30f4201044018a110e961aac3d8893312862504716909f221601c4039873113fe0eb41f987952562195450a509f87ca4ac450a85f7199942763bc92aaa0970fe44344fb390e6217e48c885e98972194038835b00e60eb471683e318953aae1f989b4999b1b8432a863505ee43c2625c03d007e2ffe87b8fcf06be45124cac5af0ac5230e32a89ce90cb010440183db1d562194461492390fa24e2461c7350bee230c6f98c4b17fe3932461d1790831219675587350bee0bcc0208803007a00ec1ed8923118621946f98413199a26544ee899923160eec4ac82031b2e3584763c1a31b7d26562fb88c310ca104c4ca4ccd80e201bc108499580ca01cc95385f700de3ecc4ca8e0d049628544d483d1066e273c4c583170406375a4cac5f71c02462c1258a1490cb2654100886492473aac2fb82f30082200c1ed909f0e6a1cb4038835b00e60eb43ca863d0f2e17dc02088030bc63b1c825872d0e6a01c41ad8073075a1e5c02088030bee33346f984130bc642741dd8065254e005c0378065019601c41ad8073075a248a84ec03d007e36746f8835f1c493aae179804110060f6c755909d23ee1f2c032801b00e62ffc12984191f6a445c86e86d70f423cc43b8824b0f9e2b244a086ab25a147de84e80411006019400d807304a63ed4461c8c307e60fdc4ef48c380ca01cc00d8253118643764f889f311fb1aac3a5886891871e8401e803f11862854518875d069e462c3b8838507a20e6c8e189ce91871b5c01e803f0eda4ac44a089491286246444a88fd11861d741a7838507364374100842c918728444ff824b1185462e01e803f22271d748f350dda562252448c88fd0eda1b5c01e803b1e62092c7dc8ecb118642840d489869e6328bc3a58f30a13b427403280730036094c7da80411006462c625c06500e6006c129803f008228e44fd8ad315ba106452983ef0be21b4c3ba824b22264374148860125e6312c312509d80ca01cc00d82531f6a01bc00b801d213a080443286dd24a2173c19b84b52485219601e803f147227ec50d8add07de1d741a786d304960e1c1c283d107362764144831705d210a49728864a13b0194039801b04a63ed44ca87791be600f401f8413213a27744cc875d069e0e1c1dd8f4112b1427603284130dba01cc00d82531f6a0104401806f007a00fc7d9909d0eba0d3c1c383d1066e1c2431e9209049647dc4c389a704064282904c9a9139e262c18b8203215547de3a586ab0be21e8436987750496189496788f6a13b285412590a10826266c101895c9f6701bc01e803b007e01cc4ff899d0eba0d3c1c383d107760cdc4da8963062e080c762d0491f32068c757499580ca01cc00d825300de00f401d803f147227ec50d8add0eba0d3c125838707a20cdc4ec8995062e3b147d981a921393aae17980411006019400d807304a63ed4755909fa13e08043a791f70e9e1e841fb86d71e621dc41ce87cf23834704216509f80e20d6c03983ad00ca01cc00d82530e9e427c8fbc9f113be27cc35591d187e621a284fc74f007a00ec1fb8f31073a42bc7e18edb221a06a484f4f31945e28c435588689d570194039801b04a63ed4020880300de005c00e83db1d5633343bc86dd1be607a492885cf066e12d49218416999b01c41ad8073075a019400d8253147227ec56988ff95ba0fbc1a2839d0be21b4c3ba824b199a0e5431e88810c4a228447f4eab80ca01cc00d82531f6a01c41ad83ad07b63cc48c58a39083227ec56e83ef1d55462e3bc8df322f3174c20b509f8496262a84cc29125e51ece3d087b2a0bb0a448e84f3180ca01cc00d82531f6a01c41ad83ad0082200c0378019002e0f6c76383371e621de436e8df30e12104c31e80cb0326248c825c9f113be41144d74f31a1322b4a763c06500e6006c129807100de00ec00c8017007e0a7416c8ec70ef237cc20983bb029a032c49189df12b226641ce8f30924700640388065029a41741ce8923131626a4798c2031ff23cc40e4904aa0bb258c4ce8f41840600f401d9172924700f41ce824b213e45e482e89231e813b1e03280730036094c51c89fb132a2b741ce824b1d8d3ed632a877b15953b1e01e803b1f6a427c0d48ec6a2f341747da819d213d0b06160869ea2eb43c4123831505d145ce7d48ebd03464162883c6df0a1a1c32878c6550db61c2284cc06f00e60cdc01f89fb13b20c5c11490e8a0531ec493492f899c3462c3009178917f246445f4bff87ee0fb44f14aa395463ac40d1904c954706740d48ea0951f4b3c44349ab927e1fa42154923837e254a434c7a125661ec2313c53919c10e46123830a85e70bcc39a868d0e821d0c39686270caa2b6431e804110062b442f8807100de00f401f807300ea0f6c4348e2d13aa28d490887752412411450c83850f22159c547852d149e26ac4c99029072114b63a886af0be21e9472f8349110e222c4a1892d11d6248c30287270a6614b46d249ab946a) (ReplayFast.packedGroup 6 0x49601a81248c4717cc311422d806e08b2117c037045d08ae01b822a889700e4225444980721122226c039089902ae01980aa814f00cc05340a9806602a2056c0330159052e022814a829301140a44147808a051a094c035025102ee02180ba817b010c05e424f808e093a126c047049904ae01a812a889f00e42274231806e08c2093c035024d11a6024846888d7012423544678092119a3e8c7a30fa118962f9862490b724dc42d4829926e20a2467c937119d23b649b88ec8feb250c3fa48e9928623da43cc94310f1229e48788a690a7243c429484b921e212a3ffc90f0ffd232648789029013243c40448ad921e2322452c90f1159228649588a490a324ac428481d92562072408c92b10212206450888090ef228443b48639142218a418c8a11061235647488d4916f23a445b483991d220e2417c8e9105d23be48c92d891cf246448b4871925a21c2468c92d11a1239649688ee9127224c47248a9912622a2471c89311c5232e44988ca915f224c457429791ce0a5a482c8e7120921564738854909b239c42647df92621f7a451c93111451f7649787dc909f24bc427472792521c9a42bc9270e4d1fde49287268feb247c3934681921a1a0214bc857052d018e3fb80628fdf1fd403147ed8fde018a3f0c7ed00c500563f080148fbf1f7c00a52cb8f464b2a1d8c7a507610ece3d283b28f6f1e843db47b58f421ed2303c5f10c0d18262f886088c1717c430552078d6a481a97cc05125f1138e02884e2a5a3012c9684a798d7629e265fc04d197d1f3e3d487ce9be71ea46f94acb8bee2b2a1edc7a707b54c5614c931485f709d417d526384e6498a932c04f24c902be07a80aea55317d4954462b80a218aa94fc29d253d032637580c8a58b013496252978daa4a5a92bc7ab24ad49261399248a46b00f491a524d84f2493291cc03d2471094e027825284ab013c12a4257809e095a12dc04f04b511de028847688f7014423d447580a211d2239c05108e511e60288478a37701448dd47db8f521f6a12cc04f04b1090601f8240879f1eac1e747c58f4e1f12059c03b016502c601d80b0844317ec1104137807a04da099c03d026504c601e8130819f012c06740d38096034a31dc5f70c7547d601e91f4829f01340a74151809a05420aac04d02a9054e026815281a3012c06840cb8096032a066c04b019902d601d80b4826b00f409a414d809a0532992c03d0271185e2fa86168c3717d430d46398bee18e231bc5f70c6d18d62fb86348c6717dc319423f807e08fa122c03f0489090e01f824288af010422b44558082115222dc04108b511660208458878f1eac1e343c98f560f221e5c7ab07950f363d583cca3ab1e848ea46198bea186230ec5f50c391f263d387c88f8f1e9c3e347c38f4e1f0a3e0c7a70f814c5e0259316a5671e8495952698f4249a2401c6b7100538b635d8e2ca54f013c95351c5808247123eec7dd00294c8e065809918b7026c34f4c19871e40625f4cc19063e0c945f44c1998b60c5c60c531b88ee17e421e87468a4f3a4c7bc81a31fd114962928527005d4c6634b93188c4f059401c8626a6331a540509298a37b42e48a28427224943b60158023096910fe21f84b5004614a286dc39d208a08a4876862121b5230636786248fab1e8c36a84dd0faa46f4460531781e2139496852fb853203c407b830d24260b52271c4e325f310ec23a52e58e5a1cd43c952d181360332967c04b009e0c32959c7a519b14abe2fa86170f2a09f4885527f8eb219743c952778d5e08a415b52698f46354292cc77d0dbe17dc32a92faa49717ec34b824305a929e619a8a78a44b3d8417191168c2b1d648ee8614a43b41a40cf8ed6a4231df43ad85a70f2d482628f85668fe7171c3cec75b0fe51e6e3cd87290f3947de52585eea3a33bac7e981a9217d292e2d98a4a9e633cc467b4ea7833a06a4753517982e605c43cb510b8f261e540bf83aca1bb1d6c2a58746a13f3acc7ce81af217d40a60ee85ee9f6b3c8473d81a31e0d3cd679a8fff039241427d6d057200a072479c4f41803e00840c94f3196de16ec68f4ce19fae420c0d18eee999b1d6c2d8879294f31b7c287870c8a171b7c332850b0e0d22461ff92731122228453c4c4ba37e23aa4d3c5f30da61dd44d34a8f92c616f451249a98522262e201898a934f092c312498b8dae25063d09028926b28f42dc8a3e910f00f402089948fd71fac44348c38e961aac3d8c7a10f6121962fb8fb48f9f1de46f942f390ca38b437082f30f42010440183db118624d44a08a47139a0a341f68a2f0ee249cc44888a1129a4ac43e78ac90daa17dc32a877b0c6a43c453987070c660bc4271924a92830bcc49a88651c5a230c02088030d561d2c4c5894107e60fb450f49418f421aac3a587b11266250c443803f008221a487d89410caa33824c5ce2d0f421ec44998943110e010440183e510d225042fb877b1999250679889cf1cbe292249ac2f310ca38b446183db126a1de46f98415134601c4037803d0076006400b819b07be08444bf8aa304063e6a49ac7a10082200c5298ad313b228e4355874b151e397a461c8651c5a0bcc0208803007a00fc84e8ac312821d741a783850736262c46187a1007a00ec01f8a2f139a261c1f990fb1faa3bb415881af08564b2498748c39c5a230c1f98a2a9187)))) (q (q (ReplayFast.packedGroup 6 0x54a55cc0ed01a120ce09287bb901e206a28dc0910325022e99f8b6d1066353c2ef808b1a5e1dbc1fc85c51a3a32cc0a2851b07a632043aa839d068a048c1b183970a3b21e4436451b9a5e06ec65981450b8a347428c876f04061e8c9028d410f76480c36787571a8e1dec7fd917902a5022e5b688330bbe4cfc2e4808a852f025c0c9421581d602d2045ccf51a1a12ac6a786d50406171468e87a319661dc49e98947129a21c43f48f3305ba022c1e994391901022e4a488b50f5e33d42e28d1d156a2ae41d785b7240a35042f887510d5a111c3dd88ef09a2182c28d851d042a022c052829700293cce0dd8cb31a1a353c1fc8c53083e02e48ed94351e664cf41e547bb99ea171468e84470d5a1d442f885b71292251c3d788d11912182c2a18343068a088c08f8c810f760e1a99fcb6d1066080ca1e8933237e4cfaa1ecd4d0b6e4f0c49285df1902303c1e890b8a8771b5c94554359a1a06ec15482a301a6314c2069434a833072479950bb90e20d8a44ec76307a60d3c3e1868b079920ce41981bb16da080c2ed85df0b96173c6978d0d19660fc40a2889d261a3ff46a3815308ca01fc23c90ba913b34bc0dd8cb30eee05141f882030822314c0ea8835107221f444e91db28320eec9628ffaa8731d541ce8345286f048c1b1483396da06ec2ef85cb0b9e3434697820310664c346a3846519660fc40a290bb1ffa11ec0158154a86b02e479948338b96173c6868d4d1a5e16dc2088cb318a6075441987e3282233d2a0dc3f1283550ce1a293caa86309ac92f533fa806353a8edc3d307aa3204607839d267d1eee67a8ab70e621d8c3dd91db1902481c607542f88220a8c9558739079d50b63a69338a7d31ab49f4542b8ffe204aa14c3470765509e03b833ea84b0a8c1e7443d887a14a2a11c1230a85167e92f859ea8431d1ca0fc11b283b14a40138192a83705143bb940c928710444a1459f91c2167aa0cc7790eae1e5c3e1839b0d160e5c1a183cca82f1d5c3c954158d820f543e154138eae1f0aa08c6b10f69503e089814ea81b0e741a28396a7830fd414493c0a817088c1b454098d821f0aa03c7690e8d501603b8132a8074ffc65944718dca1e0c2388632a80308a43a98606a7ff102c48753fd8e9a1eca9fdc7630f854fe63ab8796a7ef19cc3db53f585320b5a9f9c299061d4fc614c869ea7df08a41b053ed8ef24fae2d78792a7d3111c30553e7877a1d1a9f2d0c1077641629f1d2b70d3d22064408726a7c31edc94087d0919f233c4a253df81721382954c75925514f763a79338a7b7023c01753d98d9e4f2c4a39202a7af1d3c3db53d5868a1d3c9e553d38daa480a9e8c16d02994f3e11e8616a79b1dd412589a726074c0c1ca53cb8be61dd464453c9869e0f229e3c3fd19bd4d4e03a9352a3ff1b648ff53c58c7a18d29e1c74f0f654bf614692fca78302e436c82eaa77f1fd449953bd8d32201a9ddc34925d54ee61a483b2a76f05cc0a953b590ee1c9a9d9c27704b1250e37482a312854ec62b285630eca115a9d7c31708554eb60c283b2a7570d3c1c153a9877606529d3c16f02994e9640787eca74708f49d0c6bf0c394e7e375869ea73b146429e539b8776106a9ccc29d078d4e5e1a78746a72b0a8c20f532fa65e25129c9c6ab0e961eda9c8c09901a54e3e14e9256a71b0a9c15492c0a71708d4169538982f6020a954c77b25514e1e41781b4a70b0fe49655383887211529c0c6b30f614dfe8ec87d0a5734ae42bb53758c7a117c31952a98ca218e631986390d061b9c954937504a54df694087b0a6f71b9c31953798246150c3db937791aa24f29bac2170c2d4dce21a8472a6e31ec497a83b2a6df22d4469536d8efe19643c986e30efe125c2528632a6d716cc32c8792a6d3147c2b05367837a40b205fc2a5017e0c3a9b2c4570ac14d8e13c8252a6c305dc1d6535f80ba0dbc098535d889222a4031535b8d7a1d7c3e05359892e12643c946158cc218529a9c77d0b66020403f807b0a3e3334915849f0b2e4d4c3ce53338d7a4cca9abc09701954d563ab9241094a1e5a9a9c10b02994d461e98416a69f044c9a6c17102994d2e1428668a69346e49a3c28107594d162e2856485430c3c18882a104ad4d0e0bb8130a6830a8c1e3533f862e10a299ec09701a54cee02e8130a4371ab490d53398d661eda99bc447233d1f7e3ef8804a66b052c40c87e0a6671d7c8f25331812e0332997c7e30f6d4cb62d7879aa6571dcc4a4894726024c2c3998575264718f4987c5990f354bee302853d11aa23ca974c6b10f6d4b7e35e926ea5b34bd41da52c781e2034293dcf3b038a3c7a925c27b048949063ab8794a44f0a0c334521b888e1812905c0ef01a147fe14488eea3f310d423b51df83ea064a528c7a114a107561f881d4a3b71eac90551c78f4247fa8e1c7a123b543be0259322a0bb0cac97d4ea78bea492a650c511194119be33791f89c9f1e8c8e146158bea1852707c5f321dd27e6073932a93db1dcc97449438f524b7a3f2c6b50fc923062f988c0926f06ac75349318f56393a497c7a520b924b602289f88e6717cc399492b809e383a494c28113d9249e3d291de924b1e84987491f809e471a48cc1710759245e366927a921f1e8c9634139807604e2486c4892481240e0bb921a91ef03d491343b58f4a0ed2302c5f10c09) (ReplayFast.packedGroup 6 0x1140038f1e80af1a0c345830e800f364c6c88049008e3dac7a280570c5a18c400387930f2a1614a6a45958d7e479202bc0471e8a01247b58d931b22015c12b8029043e001c2c6923102a1001e3ad8006887b05cca46405780923dac040807d00ae3dc42c284770056054202bc0471e8a09dc13c930e80a7042c0984007887a01247b58007238a3d9a003d1f51e1a01247b585950b0a3dc42b6843d008e3d1429c800714122a242fe83891e7e18041af8f750f1a3d42003c5390ada001c029805706b604a4aaac81711c616728fac43d0eba47d2544c00900a6015c509c59d089a18be45388e08b2b10f40238f4500923dac9268f750b2a3dc4509807f01020544014810b0c5e095a509c5951ee201247b580471e8a49347ba8a132ac60542509c43d00923dac0158029021611dc317cf0d00923dac0238f450c5e1ca43ae91c50eb255547b38f3f0a721804544459580923dac0238f45249a3dd421e817302a2042c3ae91c50f1e1d647868f671ea20e2479f835f0c02284a21ec0471e8a01247b58d931b2210f40b98585092e054401594d10c6211da21ec43d1e76011c7a280491ed6556c0238f4500923dac6c98d910b2a00ac014811504ae163404084768b2b05bc0238f4500923dac6c98d9102a205342c681e1043e3d8412b827504ee3d342108f50887b011c7a280491ed6364c6c895670b1a558431894d1087a1d1a2c6c58d0b2a1d1aab3c0471e8a559c0248f6b043e556c12b556784ea09dc7a684271ea1559641e880f024955860238f45009255847b5523180fe01f49185561a49a5584ab1c1710f3555860a8924d00521e6caafc27704ad5576085816d02a1556e31686310f25556610b823eaaaf03d490b555584860e2413f8634a6c718ec9b18632aaa7187413f91e4aaa305e491c554f8e061bf434f554d8ee24a2aaa5c0290485546e43290f12a8e09d4a8d55498fc6230aa0ac7572829551e36d86550e0d4abe35b87590cba4abaaa2c3cd03ea107aaa1c5f70f06501aaa0c6b92a7f0f4c9fd54078a3e501aa9ec4130f9d1c4611493b48e1f1c44341870e93db17cc4f6553b82de053aa9cc8e7253954de9c09291253954d61a287770fe954ce0148252849f09ac127553182e2054aa97c93b11ce1bc2a96c63d0de154ae9be87ccaa531f8c3d8552781220f2aa92c4410c09548e982894d251554861f9928aaa3f18fc363929caa3b09ec19b551b81fa0cdaa8cd28b0cf20ec2a8bc325056d4a76354929c897712ec15c5515920e2162a89c8ef0fed4ed6a3083452769544630284c9116e23ca8eecd23093e4772a87c49f1a4554362b085630e6e148c9a18796aa171cdc29087932a13127c22b55078ac2158c39b83750f2d54163288798aa07119494b8949117e136aa80c6b70cba185c1bb879aa9ff1c6438987170e9221f498583970aee0e6c2cc8796a9fb240421554fb916e246aa7cc325085553de14683b0a9eb18f418a86f2a9e7102c0e854f1828a401aa77c7390701537631e928b064a53744a4489f84060fe444f928aa9db16fc61b54eb869e479c1c08177026553a635287b4a9cf08f435f82d2a9cb23b448954e3a37e4a2aa70c4192255537e31f8604a9bb239c37954dba51e1f329e7c6bf279d535ea6b8cbea9b3199c1798082a9af045408b94898f165222a6ac1710f1e1e24a69c15129a3045c08a8746a99f023c07580b09017004c00584d9017a119c457880aa99b1b9c18554cb81da076410854c98a72531e08181288b57039c2d58504a98b0d5415383cca98711fc219812729521122a60c175026552fe35f8616a97b1bfc37c869ea97732ac45180ab089e0aac2fe8244a97304140ce8126a96f0ddc09a54b5893e18328f5c7670c39213e45788228c8b0fdc1f483ef1921093e0238037042647ac127884f108a1f84322822ca96711244548800a963128c250808100fe0eb43ae8792a84f01f4a134011828e004412654af867e0a04141879aa95b126423c54ab8e521cdc2b254a99152205a8f5c0370c8218fc8f554a7a88a04cc3ae805ca94b121434c54a381020cfaa50d1e92592527e352949d8e9e1ec2a4dc6c10ec61f22a4cc269006e01140ae925e8233046404883bd033118363068456a92f04643a354958206049aa49c27304a552462ab8132a91f049400580a6a91b16140a8548b8eb2185aa44c7850e8d521e0868132a85750ac0935485820a068c093548389ce16442395481812202c2a3fc09d032520564268814a8fb10d48fc865108b151ee6558804a8f304943dd8148a8ef10d422a54758aa604ca413c1070316052440e8826a8e7023c07580cca5ef46fc8f692f6a8e3225c44a91d7237e4bdaa37c7a528d651b6477888d12924bdaa35c71b0e4651a69459467a3b20ec2a32c27b0485518e13e8240a8c30d141ce8360a5c30104970545f8c26348a960c7692582159aa2ec8df0c09516e04680bca8b30c1420f54578a6e049a3f8c0ef05fa1fc4877464d8fde241432654558a323482a29c6b30e9a1ec29bcc74f26f151463b692b125361ccaa27c11d005d513614882eaa3f3124c8fc544b842608aaa24c2c70481511e1a79395879a4e541e45443853a510ca0a544582f24c92a21c7310799510694087b4a87f02940dc543d86ae0f32a1ac2570619500e94087b2a67f24cc8df9402a3b703cc05a4f3382de)) (q (ReplayFast.packedGroup 6 0x1140af869898b7020403d83370dc20d0204cc0ef019e026462d568781e213b4b42c1f326615a0e37584f8a8bf127ca2f56818c26090aa2bc10502ca0694a2b567f82d61a62b3ec16b0b4559ee01c88a10d320024224535781ea59528e5c0ef26ad000e8e5850480030004001818aacf303dca405677837e56f2b3ac6830d260b4a900c2832401027604f809d0d3d18a604f84b489d318a42748474ace70d440175671805a0902a49c217292529d60b78a748c5f121c29a84bd0c5e11229cbc7ab272d59be37484150fb559b617a80ef21dd4e762dc939cacd712ac2645669864a4e0494886f6accf0c7c37956658e5e1cdc3cb5663892a11d2b30c17504211da62b185610ed248e2188c6b924dd0c26188869306110bae36682eaacbf1d5c3e247c98d161f22b2ec94523ae4ee2b2dc5f90bea1162a6fc6a329bd59660769330a9e74ffca7988391295595e07996558122485aa4ac1592929594e2c8814eaca31adc30b561b874e586c0a354978236525ab27c4c1035e593604380d70151592e03e807904215926109824cac8f00e4243925e8ff71fec0545645892e020aaf8c08d2be1590e0e695f0aadf07e4ab75641892a13ac239563f89ea079ca39563da4be23842d0563b8ef618cab1cc17b075958de0dd82109047052441188e30b4158d692f82db9082082a168c2d10d160b6a960c0230042006401492c0ac671e1c3a3462f8c5e1672b18c62d04ad5596ab2820aac5f12542738472ac5b068cb0f562b893e1162b14c49908ed589e07980b08c231d743085625886a124c22a562381c612fc0545621898202a2b0fc08901512a960ad81bd154a0522b0ec2850105586e4428820a81f075ca075619810e035c05e56178cba1adc3845615892e11cab09d473081e5602b08ccab114613140d68449001e02a2b07c10d28e9529602494a4ac1b00640108082ac17005c00f8082abff57fc099437980ba04ca1b6c37906da1d1aaf0c1ef2bc1582626280a8ac0f01dc03c836b0759581621b8456ac07248447c92acac0304c4affd25500b915462a88454abfb1df43bd8476abf70db412155f9826a0dbc1bd8746abef0dd491a55f58126025434f55e18b065782af9c61308ad556617380ba84e709ccaac55f189b202f2af7c1c905c602eaaf6c1c928b556b601a95acabd700d40b2848d2b5957a60f89356a9230434a4855e7810e12fc055556d8d7655b2af2c5c52bc71d843e255e182e6503aaefc03b01e6020a272c4e509de1a7aaeec3e9125d576e1f6828d25ed57663b883f3073a4c74945549b87ae526aaebc43908b53cc635b88d686033cc418085bd0b722d12180cb550b7e33a217ac2f506021a7aa61c53b298557560f7940eaba715c40a455d1820a0d7c09242bd856202aa15ac2b50ce60af2ae7c1ab0a6e30261058c090b3918463088388ab9b00b412155cb806e057c02284912861572608281a502ca14dcaaad555024d51d60bc9474ab8f13d4239422f84be084c11755c5850a09f430b55c38a3e169c3ad85668133026417a80cea4b7082c92d8126ab83124c27a9372a40303f490055bf8072122492f55bd811a02eaaddc7630ebe090aa5cc6c10e5a52e43e155b985a60b64adbc0f5016156ce34b85f50bf656cc058807901ea090c16948ed91da23e2adac097253156ce34b95b29b1b03646c655b385b2519416b40ad897e038c05655b182b2040c0a355af82d205846d255ada4be204c09355ab9b92067c6b655a9807e00ec16c55a78112029aad2ce25084e384aa32c5f50bf65192ad1c0e901b63632ad0c16d021604caacfc1e7062529b61098a6cab3b36740ce8dc8ab37565c3f6559981be039c6b9548f8d321fb43fe880f291d565e407812a9b4300d401c8da0ab2b03bc17e833eab2735b40d48d9cab23007c03380b0ab1f0ddc8fa4d85808e010c6c25581811e033aa5cd4b90e5a1b042ed87c0a973563c1eb95810e6a1cb4360926f29aa1e4c6f494b91b515616382934aa97352e47365573833a55ae0828626a97355cc2fa85f908b60584ab594811ca614e466e88dd101e52e46e755738bea17e422d95732b0a2d52ab5c68d00f655acab69568ab1f1b0439685df0f8128260378a089c8b367c29c8e44ab1b05d4992558b876606cc417888e9aaf05246ab859cab13043409b55878e6a1cb43ca5585835235eaac1c0d724bd014e0b680528ff71fec10555818e5a1b043e087350e5a176c3cb51f58bea17ec8fa557f804602c26e0cdc71b820d7c6ca557d89d611d2abdc15b029155e60588023026155de39a87410bee17e42cb84e708e955d62fa85fb04fe090a97dc6ad088e4beaab9c5391ca555c672985391cd955be2769472aadb0cd4386556b80de01e407b80fd1d4d55a62fa85f72696489c7b85567920a1fbaab1c39b0855242e3ba83ef134e092c485496192ba2584041495b92b2256c04155618936115a6c9c03d1b2553560bb93249153018c454844e80db25148eb83b280d717d42fb806d00d619a2a46d48d1aee06a46d3548d835606b46ad53cf9b221e6270dce29084e386a9acc6650e0d2a7639a872d09462a72918c7350e5a4d628fac27d04853dc66f48e2b084e387a7b5c32d0e113cfe14283ac9b27043404892989b2317d42fb8a8980fe01f43344a0980f203e40798ea692030f9c72f8901085d18c63b393ce800f) (q (ReplayFast.packedGroup 6 0x8e611c8616a1673ac485a84bf216555960ce9564ae7f1acc9c0831705125cfc49d53af87de4ebabc1c6e1083d5e0640888c6aeff0a2418b9728aefb57d405951fd89f6133a337c7a107ce0d243bb866f23fa1ec2bafc3490e9a5d7abbdc29d07c55de60c293b8aeef19ec39183b0aebf1464baf5775830a2dc21e5c3cf07960d3c1f1577387de2c32bb8c60108955dbe2479634aedb32dc1f78c56aed7111cb35460f8c1e1b0a722ce451c915da6111946085db011c02182ecaecf1cc439c8798aecb16f45b85763a5ea4e02bb0c4ab11dd498693083a6a77b516c0b393bcaebf1ddc8e3575d873a0d8ab61c28d064a249cb6196ecaeb7013c028863aaeab1a7416a4853aeaa27c2126c24d10a6207aa26c31f0d9a5d2ca2681bf085d5a7e1f8969eaeb3303c18b8c52aeaf16f45b64d399a721412b95c31f2e5553e69c092c929f15d5635f8618983b307410547fb8112037c0cf87faaea7041409248339066051aab2c10502c255929dec48f27795d4636586f2ae7717ccb9d41b3884606caba7c0772afd215602e8136802b215400a4ec1805600b4760574d89fa59aaba5c3e905220ed2ba4c53921a14ee61f393b890af235442b57478be61b44477573d8d965cf2ba2c02302655d0e0ed8210ae83525c0cc573f90be0ae2b9ec4fd0de15cee3b98c88a78b21ac47382e90de6091c9e254fd85220c7ca7e83b0ae7318f431857378dc61dfc31a56ebadd6066ab9ac03f00760b42b98c4b70ded185e8f597310c2d5cbe013972eae6710e4b98c49f08a95cbe015819aae5b525c0cd572b87ea080c2175729814a1ad415c572780fa01dc19b572589561342b91c3f50406413c7ce81a31d655c867e68ee3035242dab8fc6b511dd5c761408336ae3706bc85b4437886e12d2437c755024621bab8cc177290d5c5e14e834f07a20f329c7c3d1271d4b4e36592d2ae2b3efc83381a31da950962089424ae27509cb7d5711abea02c28e8d5b901220b6262ec0f501691f263e483cc9837306c62e81ab23a15c3e36686f2ae1b1944b85c77b0c695c267ad90b70386409211cc239005d5bbeaa996ef08a94a8e01392a2ae0f10dc22a5705881e5b42031c06311961412b81c1bd21515c063ac865125525bfeb12861aacab01ec03f8210a3a331740d29048a13f474484f81ab035a3a2262ecf8703423e6260dd0a91f7e0674833486f84060d8c216886f112d2fae62e8beb1835547e07b9654a9cb1a8c31f951f29ca5002b7ed1b92df703e410856f985060d0262ec325062e3172b7bc5bb19f15bd607e834097d70c7c5f556f386aa5aac1e756f197260fbc5d356efaaa6020424f823f0c2d5bb635482b8add7009c29456e986160c4cb73c0ef0681554e30e9553047d5b9698092acadc70fe496a56e187e65532b6fc2a3081e0f3ab6ec0910165518e1a796dd021a479ca318382adbb0d3ca75824100fa09f40998382adb7027c0c956d98d761c32b6bc39505d253be435887ea7171ca4a77429b85364e2ab6ac171029d5b4e31e86f2ada30a8c92b56cf9ea254c478f56cd8216053ab65c1bf1eb95b2631e82232d895b1e3b891bf23da4a2c33c92f2ad8b1aac3a58606ad87067c21756438d9a590ab60c29d05a55afeb5594c4ad7b1b2419295d8ad770c5c1449276ad730a4446192f525e55ade3bc87daad6b1ec449991ed07da1dc4979867926f95a8649986792d4145d68ba8864ad670a6435d869ead63126423956af8da618fcb2156ad8f624ffe94093fead5700940148192aa4f0c64144951505713afe0528ebe812702cc0499526ad53218c49f537da6fa4a2a56dc51115b55a96a4e92f5125d4eb61a393aca9ef0d1ca7b56038be6580aa6cc66529b14cbe352932eacd31a94b52525b82c2496aae7c1692b9d586e0ae961aabf305dcafc550b8a8e542aa83c75d2a0d4f663d193d8a637014498d55238ee2548a509c48314254e763a6939caccf1a94b3456438d4a599a552c1071549584606e9642abdf037cb0855b3811a57baa81c6852b65202e06e880aaa031d74a8053d182164f42a35c6d52a0519d633a946a9d4f1a1475356a78dc65a9aaa6c6c92a9959f6248967c94eb013453a55d182c65742af8c0dd2be10af607082bcaba7057cae955e781ba579aa64c15f299151f624f947ca6d71dec9b5569381ea5a4ab40c27f2d011836251860c89d3126427452c1825a4b02b09c0eb2c2557ee13e95faa92305e4a4855f3893e57cab18c2792c61154624e8550a897097ca254a098d0a2822a5bc177296d27b636889eca9071254a41544387aa510aa24c27b289123063b688c0925b056449647338eda1cca495c275125504e60ba8138920700f448148f7850223daac0c175290d001e0218006a74703acac053738ece4e8a343c49326e5138e24a84e287b71a1c1ed5263842e498a315c4930c55492601f9248aa470ffca919272ad4f1dfc9b15673863e26aca4f532fa65e55321a9c3532ce55a969be954cad470c7caec555582ca55529fac32d27e95a868f683b0ad3f080c21653fb87ae4feab4ec65d0c615a6eb128632ad33197438356978cd619cca3441978502065ab4ac457004e485ab49c27b058e0d02509c15f086615c4509437b82ee4c941bd8378ad2303dc05a568f8eca186ab46c49509ce11e22afc54f0abe1d1ab45c08100fe094c0148150ad13) (ReplayFast.packedGroup 6 0x4e72c5ac8df2bf53bbe2e38eeeaf7b0fccbde58b388124cbac58c31d24bd62be3d7921ab15b0fe4c55c3f3174530ae36a86d718551f7623187dcb05312acc145539aa722522c54c3f3121d629e94087d285af0654a40829d05ad0abe33f82aeb14b0a244844eef814a3bba3f3c4470fcd628eb938152a8db1e8c36a84ab28d95b96b728578a2131e8c1a4910924e51c7e0c2937d0e3e4dc294ac6a30b72111c94a95fab1431b243e9589f8c7e27b2c43c63f23294ba6c4392e8b13b03f428a5295a52a5d32c1ac5b9306a486abd8c7712f61626e380869eb133121c22e57cd8092011cbe658978d961b3462158959276239cb2158938b5e62463ad8796b11f01fc03e86690f35559e3ac9566b11b197438742af855e1342ab3c6dd0ef21852325d5670c95622e24b8476b1130c7c9695441a8825b8a983c77d0f31185635b865d2c2e49fc30a8707260e1e52c43d2912f09066e04b819a913f1b24192889eb10b1ac42df87b4b10715c4844561d89465872c40d28f30fd4cde2dd9336b0ff0c94969587d8ede4b72c3dc3450eaa2482a90c7712a4161e63f187b499871ae466142f184ea08741788252b0ef22fc2704a6d87f22cfa428c25f14d9004640e8851002161d604380bab0e70b2c9ab587182a605343be94d0b0df1d5c3e0586da2763f0429c9130b0d705d491c5869884a4522c0dc165020a606ac33c8130251306e05980b52dba31748ed802300ee04c460d586581ea0d02bd3c2a32f4d47be05286b523dd618e2238d44855302ccb6e82a907996186011807702614e7e151939eaaaf5d14aab585f8dc20a64196985eb0271b8414c832d30260b5ac2fd7f3061961762b1852108ad616e08195acaec75d8c72f5859a50e09cc31a5819a3ae1f8c97986730f614b363d592ccaa331d34a8c571b83525c6ab79c2a72de558460469610ab67036cad9480b8902202abc9c6b72f255f563b79818a7d31d449f457cd8eda5f52afdc74d2f994fc63d393f0a4371d4490d54018d5e50029f6c75b27d9086e10d95faa3e31abca00822923e1615e0b095acaff70d24bfd9098b0ab2fe49fd8c6886971dfc1a55853a3ae4262bc5c77f2f15614663485bb1635610e03f9842adff524cb7f584f85ee5e7ac26c5191a65612e35e8616b093029477258478a6a3f62c22c7eb23a51f9e25587e6b08701dc28a5841888218f49995479820651e2c1fd1d7307b0a441d852d38d4e4b4ac1bd837181d60ee9fd8b04b073304c9fd8c84b06f4fec640583591be1edac19c43508ad16563b28594ab3f07a4acf58318c7a3dae35d86e11ed560be36f84f8b05b1b2437857938db65e4ac15c6b10d562d1aa92c63d2a494f8e36f93e29aaf057c6ab54f58a02136a1ccc047008a0e62a73c63129ea539abb0c6b12ec160a62f886ad304f1e9436b829111dd1d8e3b187c4b04b06145e95823893a15a29fdc6c127f55f2e98b97cab0431bac9f9581f85321b84196830ab03b1b84186469d8d3a0c32c0dd3a502515f9636797e4b0331b5494557b186920ffcbd8452f8a6214bc7ec581785320c32c0ac6890d221c229c3d387111d604ea67830c857f0afc164869e8c6f1b6c31b581185120c64b9452d9aa32061496c4767853a0cda11cc6b70ece08e2c07d69726f9603614892f4b0171104b3552f587624bd43db58098b724cbac03c6c92cd160160f98296b0071a943db58018502493aa75c34f070e0434a7557ffa17624e231cd1e52c4a18e2bfec28d2a455fee125888b10fa0e529bac4ab0de24dd426d53d98a324f621a5c6b90ebe0d2abfcd4d102a95b96b7288d8afef4ba49409296afeb16f499757f3a99e0b529fbd1d70fc64fdc1d857f18b7a5d7a150c30904f20a82bf7c17102a14cbe364932eafdb0a44bf057eb87a6495c345953eafd31e94146971f89565c7abf3c27904b151a60489626a6ff100c36b829128d14786202937f23c15f960c2840500da4a2abf1c0b706255f8636c84ab120d5f7e2de93c2afbb13ec26e57db8d6e4792becc6bb05a95f5e35d82d6afab1b3c956498b851a1acc4c557d38122066abe8c61701055f3e07680ccaf9b16e497457cb87120c32be4d69118ba1c32be3c41b04064302be2d6dd1dfd5f0eaed8858af831ae43e057bf830a080c82b57bd8daa5e8a11cc61704715eee3928542af7346fc42c56cd8daa12aca37569b8d665ad29e0c16d2d99429e1fb943aa027429c80981c31e91211618b93c086971b6c327969b23c908ae1a6834b0fba211411557b7aa1e348c24d8706af6b3f948d98539233d5ece849819d1fc919d63d18674af635a5cb5a57958f4a475cbca57afa1a640f40de9090af5b1b24352937caf57538c49955198b7a1eca33dc1231f5119d633a872719124c144a395188ceb19ec33a57a982463f92bd3c0c50141500e36b83f728064a2a966c6e125995e968b5915d0a723f3abd1c6b326f95e8604380d701555ace37096b2af3f09d419b579d8f521ba4966572d813a5cb2a51c07b29455e6e86b8fe503523bfabccc2032f2f061482c577baef60f3abcad77712415e4e327870a876b0fac1da57919ebe40ac0e190beaf1f126c691578d830a4132419c10302b220caba0c09d2e815e2e3718632a7e31b04a5c93f0ae1f0c7cb875789893a348a3f3c7e72cd55e1e3af86bd0c395e1618f86cd0ded185e020803f0c39))))) (q (q (q (ReplayFast.packedGroup 6 0x6340c7929880d738fc14281f11b220eb42fa85f72696128c035991525c21e443a083750f3a29f447b8cea94fb07c40359915050a364497083ad06ea0dcc1ad85f50bee4d2c251847d0f2217ec12b8dfb14fa399c70f8da101d239b47068da902ca0c944284a7d83e201acc8a82851b224b843c887410f3a55c469449fdaafe4d0a18dcda92ae6373a0f8c79103e2561418d87350d1a1a543a085f7009a012c0288adf09f2165c53e92f1154d0c6e2fb85fb050a095c18d8e0c8a5b12fc6b2431b863614b42fa85fb03e2366c19685f7050a095cc9286650f2217e44fe962b2ae218f45488c031a4a3294c779045075631d26cdc52d0cca1e442fa85f913fa58acc8f452d83e2199414286970e8605dc92798f10662349c61483c718660f9c717431b850a1a5c3a182dd063601dc29698f11a4e0f1cc904d278d2e1d0caa2841895bb07d41e6452d8f2217dc33285f50bf227f4b1595710a5927f63a085f50bf227f218dc5f70cca0a143a085f50bf2493c18d852d13fb115c3ce452d9a4e092c652431b8f2217d42fc852b2c5655c20f8c6650f2217dc2fd828504ae1a343a085f50d0a17e438691070a26115cc5b81f10a5a493c3ce831b13fa2b74125991c95bb17d42fc86650d1a115c3a082850d0a1c3428985f70bf6095c3c89107316e07c4296924f0f3a55c469349fd8bea17e4332868d08ae1d0414286850e1a144c2fb85fb04ae1e4488398b703e214b4927879d323d0c6e6d08e0b1bfe38147038d9b091201240b28539188e168c18d98b111c114b62fb804d14762b7c4fe957704962a9c7058db10ae2381a0f8c5f50bf2199434684570e820a14342870d0a261a5c967924f0f3a1e4431e85f703e22b6c1d694d915aa28e456e8e2d13b22a44aa087750a5a294a0f8c5f90cca1a343a082850d0a1c342898697259e493c2fb85fb04ae0c2c18691070e6a1d0c3968071075645e4aba985f324e64a420d81f1018a513ac94c6970e86103c99883ccb24f1a1439683e30bba1f02c2fc68530bd649634686970d0a0cc418680f10e1956162fa85f709465612c91c2e11c3d64863228e4cb1870a1439a85f50bee1cb49a58dfd3185647eab88c46b23b55c465249db93b2276cc774def9bde36560d4819f1b29643e2fa85fb321d630e34686850e1938c66b68e31097e38d2675ce671af6394c6759571aae236a2c1ac6af306933ae25f8cea9ba735846eb82b11ba537166e28dc7084e36fa763c4273186374a6c0cdad1b02070c6df4e1184f209526f7cec71b2d0cde039806f066d35ae7088def056235aa713c4410acd37d66fa8e2706be367ac8dc5572cb526ae4d588c2ad534e04b5496ba9a2b1b1c3658d149ca3395c72884bf1ae1646610a830cb22f0d1c1b059158bea17dcc89c07b00f219a2c5bc5f70bf262dab2dc49d2cb5386e70d8de6a633042c98c55a5ab4a376ac88c5f50bf60b14c87c27b048164360768210b21718845bb5909868e1d4c146822924ee3ecc1b059078f2e129491355b5822656d2c82c7350bea17dc39682790f2e129433445858dc21612c81c51f0b4a4d163b09344b20316a4a0b58ff8d161a4c38458fdb1fa41640d38ebcb1fb06840d68ea8b1db63b47d481ad1d2163b60d598ecae3b03e4b8e531f89424c7ac76c1af1d795dee42d8866a1370fdc18f912a884b44fc212918887935dec1e44425884a435a7d8d8ed1dfd3b0e01e803b007e3ec476181a9213563ee01e803f138e2aac5418a0f31f308a40918fb0b1ef1afc328948ab06b1d34c1a58f5862e0c944fa57ffaffe1edac79c5a70f2563c61ba83acb1df19943338082b1db435c0d4819f1fca521c849546b895651aac52c6552c755f7635998a48b0b1aec19693150e1a02dcbee443d892e10f42c2802b08e54bfe14492feb1d71dc41f99150a5931acc1fb943b062e0a249648949128a217c3f182b9035a1ed295fca8d0e9a299495f8ad6adff1d6432896feb1d302c405a86bb2be9614e2129156ac8b0144b2254ef849649e4c2988f8a70f02949c3892685df4baca7782eeafc7091cbf158e782e25752c72d15b1f9a14e48b458e398f6168a88cc6d32231638620198df8dae2502c6ec755286d636e2028185239963661ff975ea7770ff49dd58d783523b72c6ac713251562bec578948b1a71dbc94557fb8c7a27b2952c7190f6149e63b992788ceb14643b78674a38f1dd4bfd4723a9ee4764bea4721911a397a38dc5f10d564a9446144d38e421c5438d8723238d132e269867109956346afd88df27d1633e3a596b4a8cf0fb44a0c941319e1c64a3358cfa5161c4c4a058cd87fe5532c65c3eb2759632635287b0b18f17c435684ab0d0144661fd90990496446417454e384fe0902153c355054e0f3a971c0a51d394b2636b92e32592225438994e2b18b409c0e18f5cb1870ac46b052798da249e2c60c75502460d9aa1ec1372b1250f2c5fc3f1040652829ebc5bf0d624f5ab39c3ef2ce5603e048802ead430fb4b4b980f2d421ec2c5ec75d007e00f41c243878eba0e041bd838696fb0c945be56ff8efe1b8cbc596ff0c693f2e7e5853b22b162ee2de8b5e90a3011c42858b9837a10b2b67c0b9028a5b3a964d38125924b8ac5bc49908e94fd635d93f4afdb1e94bf658b5b16a486abcfd1310c0243a2b2cc0ef05f25e7a9cec1d92cb14dde22395fb26ee) (ReplayFast.packedGroup 6 0x5442611c087014d2fce17e95e895d305ec9a34a9382f65d0a53ec17b2df529a6073820a9477023c0574a09862628241874a1d87e6277a185c3f31845085639a872d320a1e520f8cd89037a06fc6bf419b87e20f9c5d7406b80d6066c6c5838b084238345048e1e80d708540cd83e50d1a1a5c1858a0903e230a41898a3b0bea32e403587430e5a32941968bf3321e37ec71f822918c60f7c1c28dc1079d085618594b917e6066c1f2868d0d2e28240f88c2906262cec10a8d7b014a326a185c19b07ca17dc2fd830b04b629f4614430b80d6066c1f287350d1a1a5c396830b17de1e520f8ca391476066c1f286970e8619141fa83cf03e22e9a0f2c1e50421066e0cd8cb693b71a34342870d01f653620cdca1d033632945048d5500d61cd42fa872d0f2a1e5c14186650b6a276c62c992515a9276e39a872d00d61e5431e989313b6317c61c98b5188d276e03587350e5a1e5c2da8795050618f434282f331262824c92832d1496276c5748a93306a29a2652c06b19171cd42fa85f70e5a641c3ca4a098bee17ec13a825687073294027868d0d2e103c9908ca4833701ac34686971a4a374c6ea819b083628246d6830c83370e0c6928dd31baa0eec0cd806b0e86371c64286970d1a4b3c652806b0bea17ec1e88c13191638a45f794e31ad5322e03587430bea17ec3968c8b1c362fbca718da1070a4f446d94c8b80d61cd43968c8b0f2e2fbc6d0817d0b52054c6d94da1884e1a5c3468bef061a085403587430e5a17d42fd94e3070a4b3c1928ec71b4203b40ba98ef17c536ce6d98dfe994b1d0c6524dd38c7a322a6e3d8bd143536861be93d11b4208546e98dc581da59826d0c68d0d2e17dc2fd830d04ae01e403e82111b8a36266d781c91b0528265f78c8a833717dc2fd86970d1a3494504830d04ae01f403c8383143a0d6c6e38da103360d1470282110eea0e7434b868d1a4a0c341238a1d00d617d46c48dd9072a06fc43d8be52a922f72504c383143a34941ad8dc71b420f8c6fa835b00d63dc431e806b0e6a1cb450482110b6a1e62702c5f71a9537d61ad8a1d07060f8c1ad806b073a1a5c3428e292aea5fca6e3c19b03060d6c50e83830d2e1d0c1e783dc83370d6c34b868d1a4a4b3c50e838300d617dc0cd8da106160c3c6e592131b8237d26d0c40f07b9066e1ad86970d1a3494967806b0bee17ec0cd80531b420c3412b807d24720e746e34da19b82372c1828da09b8300f42fd85f9012e0434017419b86b6349450e83830bea17ec6e0819b00fa090c70a4dc186b601ac34686970bee0c3c18692131c09066e34b868d1a4a4b3c50e838300d6066c7128e2a833717dc0a6819b007e484c94c80971b41066e6fa8dc10776066a715d47306b61a3434b85f50bee17ec00c8023019a01e412b82431d4e0c2c6e083bb07c138961ad8d25143a0e0c34686970bee030c70a9213061601ac1ee82110776371270ac35b143a0e0c0358df51c0b3704700c3bb07b9379ebba8bd69bab1a3434b830b17de392a6e1c28d25e936ce1c78db29b3706840ce97fe9a4b355462b4a1d870652e450e83d31b36349420c8beb06723852692cd9b070628741e9806b0e6a34946e18bef2481370e035868d0d2e0c2c186841b1b5b07947b84d25a97234926cdc383143a0f4ca5c806b0e6a1d0c2fa86850bf61cb43e0879526aa1e5c33394e317de0e140bc94752c1a649420c8e4c943b28746c5c06b1c5535aec8c8d6a9a4b321c645c06b2b0d321ec8a96f8943b393450e8c218d0a1cb43e04a1d9aaa321c1ce806b0e6a1cb450e8c2114362c94207935524821e5c5ce8bef040617a439a872d0f2e3dc4ab48dd5066263bc1c781731b5d321e1c194b907b1319e0d48d6297df17dc2fd85ff84f2095a1c1c72d0d0a355471787c300d638942ff839d00d60e0c642492b8bd21e5a1c1c7430d2e0f347128d250bee1cb4c5e8381070607c49098d9a8bff36b42ff8db500d6389469285f50bee17ec20d81bb03da07840fb8dc92b4a376c6c5808d1256036470080bb100e21245f78c871916319ca32874b1be25d8ca254bef8e8617d42fd872d317a0e041c19449263117fe6d6806b1c4a1a5c3a185f50d0a17dc2fd872d071e380412b921304f249141c08df11c762fbc6438c8b18ce17fcbb14dad80d60e747124d25809a013c6924da19b8636b41c78dc69b374f446924d559aaa17dc1258d4a9aab17dc2fd82dd04b63832692cdb5071e380253ece0d32463932035c06b14fa34942d792e49aa717349e84d2980fe02041d64d25acb64b92675cddf1baa18846f34c7582ee63c256fc5f70bf6557a553c5712c7929f656f806b0d0a29f4346870932221c1c07e82810e6a52c42fa92e502fe2a9c56a4adf95be01ac9724adf94fa01ac346868515be12843834adf82fe31d453e806b0d1a1a142fb85fb0bf21cb438387090f860a0407e82572c1a582c179802f2c8a2b7c70686211cb932960f896de94fb29f48fa83731c7d31d60358e74982b0a04b7a4c0386ea5352553ce751ca618046fd4a7d94fa17dc2fd828104ae01ac39a87430e7617d439692e50b6616a498d8e751ca637ec7068e5d0c4218046a94a7d80d61cd434686970bea1a142fb85f91cea394c6fd8e1f0c022b4c6aa8d530dde0c9418f92e51cce305462c817f2962417491d8e0d061a1884abe8e5c83e3)) (q (ReplayFast.packedGroup 6 0x268c037803b008201cc1a08acf0d920c9437b92bfa26212fc76b48c1934600fc0208d5d0eb2186ca24863d25cd0e4601f804123aa24ec98088e711824afc3ac83910c394afe46089a3159e5af451743918f5a0aac54189a3007e010436183910eb2186c2dc863d25ce2992460c041100651d451743918d161a0c3d682ab150614ac4d1806f007e010403983410d861d6430d86510c7a4b9c95f8ad707ca0e4446052e78d924a728c5c03f0082462a96ad3dd11be473a777ca8314ce111c4ea852b007601044c985bb1ddd2a6e35a92e695074fac5158a83110f17144434a83a7d61d6c54193a128325124a328a6113460fcc020803d2b864b5454d547593460fcc35991d50e9e24e4434887d159263ac1238864a5ab268c4c385bf124a24cc8df92d4a8cb01044018ab6a8930104568880315c54e863ad803f00825124a328ad127422752a32c9a30d4a5b844a287e3289f513c3da544993465124b7089450fc62494a27c5b7110d512635486c90ee200fc0208ad12d1e0fcca6e5419807e010492288030c3a1afc4e94e05808a38129f5ca83134600fc0208a25150e200c3ac8a8d0c36187431e86bf13824cd6364929d251e5b824b8c5bf12e12a0e99a93eb1505503e3bd86550f254fae44385b70b8a4e4c55e53dbacca1e729aad8a914554cd651589a30fa31dc449991bf07e61f42990c77b0caa4c663ad93eaa5f7274c43289ce8c331adc30c52f5926646fcb708a2ea5e31b24352952aa48b49144e652e1abb228d2884c77122114b3e1879265061146c60229334a34300ec0208f01234212fc8d852a7807e01043b286b70c39323e2f88c8ea5331ac4c3c52459c5a2b3a913c6a10d561a9430b8ace8ad300f4020875d317a1d142b451f5a09e50647fe49a393462b0a54bc14529fd268e374807100de006400b897f2d6e172c2e98411029e2a5c0c982111346290c5158145040606147f44fa7a18e5d247d34eb98a723ae28c5c7592741417605284471de141561e9918a9caf3a1c7cd819f1f11385e82a85391f09370e5238d5d149d36de5178d5d146936361ea8d389b130f448c54d878d66370a6c1c08701ae3624c3a4d798ea24bea6b8c4fd310d359622391ce9ac71a9495a4d5d8ebe612a69cc2990d8256a269ac6910625197e3ae92e126e60d0435b865f2fa1339eb2684d91a7132e62499832831b06341ab96de925700cc021958291570734ade484f87f20fac619455981ba591a2a4c7a70f560f72047c5490ab21d1a02dc08f109e17ac427808f00b617b46ec84410e5a1d042b094b908d70c04738405b80b65a44047c84f00b60354235892b1156023c6738cb918b9023e01d808f245932e6427805b08d624ac455817b0e8617d42fd8ce728920a0416592209257376422087410e5a15a48ed94cf29720c0473180dd1b1d22ae495884e88d7016c4278cb9115611aa495c7350e5a24aa235c1750e8617d42fd872d08d604c46739449070233ae1658c5c9973213c0ba805b01aa376422087410e5a32e423594c119ce0a0467585df0ac133ae2d6960b0161339ead18d8701ba385a65cc05b11570354abf484f83ee37a2235c03b0bf617e465c405b9af6016c2f080e31ccd016e6bd80e30e6a1d0402d85970b9237d4733405b9af607dc4278ce708d6016c2f28dae88d717946f1405b81c2035c0fb805b00be37642fa85f70bca360c6eb8ddf049a311c219857119d611ac6778d351156111c46d859c99cf213c6bd80e303ee37846db8e571cc215c42ef8e611bb211043a0872d1cc6158451dc4c50a6a339a427c5f70bf258a497241f780be376406f80d920ba28ecacc8d59049a311c6bc8d6523ea35c4219862103ee3574b438d5f020e06f46b1846b109e55ea6b1d1f51ae215c42f08d7483ef037c51d905d2b3209346bc80d91ab2311c6b291f51ae218846b1804b2b6a07da6b1cdd90bea17dc01f8d63159107de51d80df03ee35b26b1c6011ac507de51d80df20ba03646ac8c471aca56641268d7923ea35c43108dd90bea17dcc888d630c0236340fb820717b136366af85f50bee35bc0e081f917b128ee82e80e7244e363451d8e34a44f178482e824d25c947d62758df58bee17e4b31424d894637d20a3c24d028d41760728e1ea08b04140df925a9b4b120492f4da3890a497a6cccda5035235d26b9cd730352368a633d5933222319c6cc4bf381de2fca729c1bb26991fb63f68cab1ca53b1e0dd95309ceb03bcb424e53833e587a717cadf1c5d393614292e09c9737340ce8da69c7f123428293270b3938ee0de8e1a9b7305a40ad8db89c5f01240238e069c570fe447e4e2989825932618c1bf186136360738d8c9c4b62ec6984e1b820e355a08ec285249d023e2fd85f90096023c01787410e86077c0ec811c9b67065c3ca4d8b9b66362a70ac15928f138160ac985a9beb17d42fb8df49bff120cb3f4df58e0a489a2a1c5190a8537667298dd91b17362c9724dd99b66394a6eac0f32cc1374e0af85710b3d371e67285bf1a1d370624e84569b6716bcb2d4dad82de503a62cc04d022631626d0cd971bca06bc6b04d8b8bea17e4a844d89a8f6029a6bfc5b917a9208e0af88229ad712342d04d558e6a1d04692c04d00a2165a65cc04b27b53296ba2921698c7008ca604c5f8096370262cc5fb0bf200ecc074c4784ea0be49534c398d5a) (q (ReplayFast.packedGroup 6 0x57ec49991bf11f924d633b823912b228fc49a8a1f0e9a62ca4acc2390d4a243a4a7c677047227fc503874d3011243e20189a291fb63344ef46778cee08e4352944e918316dc3da4677926646fc9aa4323824227ba11ccab70082200c11c8a0b121e048419189dd135e27c41148121135e1eb401d803f12b20f8c75f432394160c8c4e688c3126646fc299d2bd13690c8e11c8533064623048ea8933237e4af4517432385121b5c48787a300e201bc039807511861c6c49d87af0646029425c91cf12c10c8e4618933237e4af449d885f121e0a2435882bb045227fa11cca0b02420194191823912fe26ba11cca0b121e019419186b10dae08e44e68a47051226ea11cca0b121e019419186b10e9608e44d489b684731d2c4c588c3126646fc95e8a1e80cb019400c8017003a4a9c11c4323869e62f41cd890f0a66048401888fd129e26bc4f489f112b227ac50e88c3127e1fa449d88b50b7e02943a586b12f4626ac21686770daa0c8c1908209099e626426848fd869e62f41cd890f11fa27344c38e4f014a1c4cb9f48fd87ee1b5c1a798bd07361eac48786b10a661d2c47e89ab26fa0c5c3b789c1139e550c4e14a0b8d76282a4f5c121007a01043b795c313d5288e36d98a4921f243c532886914171eb417949a38522637a487c533121e299452a92a70242268c1a798bd07362794530831707ee26aa4d1ca3d0d660a34c7089a29377100c4a049a3824227924bfc9f113c6277c3a5969a921f14cc0908a65121e27a450386d7062e5764512490f94064a9c090874f121e27c49c08229127221c4a3089de921f1d3c95396a914c1230650392a7142114ce46085330e9a14ac09089df07ee01cc00d82530082200c4328a2f14621aac54792b4918314cc51948698d7626ea32fc04110062194564453387e601cc090801b04a61dc43a685330f6624cc8df90a7256227d443289f28a6716f44bf452f868a323a294c4470b724b521acc7590c350bfebe6864882430d6455e812105fe3624716875d1506268c3a692270a522934b5a8a328a53268c5418471126646fcb708a2a88e31d34c64435985fe04841eb8d3885ff271c0908a8313460bfc3a8874d1b6e0d646e19055069e5124c5e835d87360e421acc9a31b6e0fccbfe96c70d921b543678911289223049738a73159e2b2432a88d685ff25fc4e382ff06b20d721c8c3f3064a4c74b70435d938e04843ae807100de019401d803f008201cc5338eef014a2b44a24861b0cbe0c9476b435993462a0c09082ff06ba0e446ae9055148e0d6451e439187e6397c982894d121d0d765418db712c628841acc03b0082417217fc6b302421d74541852b1346006400e8a2b0ee20fccbb198072f4621a45218ab70daa2ac43d5834f14e217dc3bd874724b214a217bc0452c7904865058121138d093e98e87d282430a641ae8a0b15060e443a889a300e200f401d803f00e60eb417f82f71292251c4a2894d0f5e21c443e91d70fd2048451a89ff0d8236344b182d5143e048c18a83ed285210bc0cf8e908243283c4d187710d461b2454187510be21e8c16e803b007e01041a2839d31d661ec1b18533024243ac3028ed9049e0384aec42ff9c5a2a0c01e8a1714660e744c881231f850bde14c8a83134600f401d8019003600fc36496e1146a27fc3d3875729721b046c6896305aa0d6450f812307da0d1c7ea92b1251619d417f82f714621dac513863b0e8e15ec3cb435d8a5e16dc505839113464e4c49c893310fa46fc8a58ab72dc227fc1ae92ef14610d7651093931272234454187510be2268c3d1844731a262d494a863d144611c4513876f0a32150c1ae8c88a297268c3768e2d136226d41f998eb11fa091c97d452f94162a0c1c88071007a0104039852f25ea38b498789b1088e63442dc8fd706be0eb48a552f58a5e4bd42978391150600f402084470b723f5c9d093dd942e048c4c853a1950614bcafd8933237e00f40208391088e16e47eb98d1134601c403996e1075a27fc1af914aa5eb268c5018a65293e24cc8df92f4a61f38b44dd52f5adc228827d5c6c90de514be50592f5157a49145058fab13a6282c54183910ea217c44d187a300e200f40208073075a26d43b883f3068a0e749468947191214bc8a752f593622864922c6c130dd3eae71689d51d571ae4c374a0b8722282c7d5822915061d442f8807100e60eb475589629f572a0c01e803f31f13aae54189a30f4600f401f80410ee20e749da8fab0a6643aa6b1d1bf10d9282e155839100de01cc5058341142e0c945018a830082111c8984a0b941628643ab86b930de0e4454189a300e201cc1d689ff07e6358c50a92b112921ebc755863d2436280a755c6e10e0e179c3cd4d638ef619548854a0b87221abc5418751134601c40398d63142e0eb44ff877107e64df447e86d5142a281432a84711406282c98793769ac72a0c3a89381126646fc4d196e113fd0e4654189a3007e01041c88a111aba200c3ac861b2316286450b863d13621d3436495368723268c01d803f0722358c4e6924505321b247558ad10d820b5418a95d9145d3aae4d192f5293d358e5418755134600fc0208d5d0eb2186c328918b283226ec4e789d50b723aac6b1439193460e449d08d5d28925af451a53a1950629844c3803d0076048c0528e90a5cf1a8435c8a610556) (ReplayFast.packedGroup 6 0x284417986bb066e26c418b979e8c3300fc02086188eff0b04090804110061dfc4fb8ad10ea60bcc35d89d52d7608a442e887128c228d23bfc77f0082200c555884702420b0417986bb109227a429489ae90930b0417986bb138e1d3cb5d82290a52217443894611449211e16082f30e9e0104401812110d2279453096bb04522174438946114411dfe020803d2b861d6c4018031024201c4037801b003a01cc03a8253075a219423b877f108e28e447f8ad4908f01cc160877905e6442c35d863d00e6048400d82530082200c376884711f6197c4858a2e908f01cc090801b04a626d448592fa8eff01cc090801b04a621940208803058200fc4f889df13e6436c17986bb135d1c761f391c68d430484c7a831f135d19de0d4819d1d3d185e3e086c107b114ce1489118895b00f401d8ec4888b1d4c9f742c180620b045614323849649e2160c3230d7261bc25787a70242005c00e86dd0b9e177425a870d066e52e41604323888a221c6ae803100de00740398075095a2a4452a8a8d0ef2173c1918a6b0a2a2a2c23a866909fa18fcc8091a308ca29fa256c0311586173c53880731aba01d43bc83230cd201bc2e78515088a010452c8ab71562111c6b843238b9e048400d801d00ea1b8c19144459aba2aaa19dc6e30efe0c8e2e5847326c50926114984529ed08e6201892e80630484037807300620cfc19d8d5d06461b5c1fb8445063e0924148823911fa51c4217842b0a6612b450845338646092414883f70dae0484037807300620cfc97b8911007e111418f80410d465e7cb87423984920ebc1918445063e0fdc090806f00e600c419f833b1aba1b5c11c87cb007e010420c90e5224e14cc4888617139a5ff46db46178d461804b87453384920c8c36b91bf2bb614ca124c323088a0c7c1fb812100de01cc018833f06761b5c11c87cb007e0104124905511fa370c4db8419143e439489392bd0c0254e2124c323088a0c7c090806f00e600c419f833b0dae00fc30b9735253e092435046178c2e0c8c222831f0dae26c4aec89b48c2f1114191831f024201bc0398031067e44941918445063e0484037807300620cfc19d8d5d047200f401d86a10c2e370c33b89868d430c8c222831f024201bc0398031067e00f401d8a0112ba19de7e08ed72136068c1dd90688c2f1114191831f024201bc0398031067e00fc020979f11f51116090806f00e600c419f833b1aba0c8c01f8041159e11145269055253e285c4e988fb31ea5e7a222c33b1aba00c45678757064600f40208445142e1d4caee8347111a222c09587af11a221c438e876b0ede2a844c895c3151a4f74a1b8367073619dc90d8a64888b0cec01883230dae23f44e997fd14650cee19d8031024201bc01f8073088a0cfc8744445847200c4571831f06450cee11c803115c60c8c18f823900622b8c191812100de00f401f804100e60cfc1fb8fc1088a286419d835f13aa10ac8c5889b15a2239c351979f1f55111601d812100de01cc018833f1dae00f47e0832304722b8c84d87cb007e1d7420c91e70776264c0d19068867708e40188ae306461b5c3d1812100de00ec020807305560a24354822906762b448988ed71c3a1d64176891314ce12e448442ed807e010430b861b0d425b4a159ce03041508ae260912c82570d1c9bf40318646211c1fb822b05121b5c18b8935214e252443582e905da4bfc4a687e90556048419b803d007600c401f804121d23f048988ed71c3a393c21782690566035c04381630352472425c80a90ffa2044424869902561114117493584721dc451a876d0ee208ac15581210d72546c518484784560c8c18b83f70dae08e449a876d108e1ae46ae82ab02420cdc01f951b21d208a456448478dda2b64a2488652d76091c42c90e3108d24d6191822b0556048419b831707ee1bb411c8e4f214e25244a6885f0fd25aec21794491aba12b62568986845708ac11c84af0c0f275435d82f2895f1ae4a09422b86461b5c11c822b13aa1aec25782912a4628d2257c3230dae08e401d803f149e0a746c482d514320c5497044ad807a08042138ec306be3f02115c94f07aa24d435c83230eae61bc4ac822b19aa2804256863d1216287a256c3230d721b5c4f083150493576450f422b8d72253c3ab986f12b224d46ae8323045618f44f0831512d24dfc1a38a0e84570c8c20186d705224bdc475801b00e6048412a803d00822584115876f0eda197c5318a9f2436570c545422b8646100c36b829128de4bdc475803128764dfc4a48719068e4c0450189511422285425784ad0c0e1894124822a92d30c8c20186d7052251c43b595632481258600d8073024209541918961068e4dfc3b6865f0d5a298a4b0ca030d5a28424acc6550ef6551c2f38792929f24d46ae8957110e63ea49ac3230dae0f5c1e989b70522548c4da48fd824201bc03983d7067e5cd233bc63d0c021e642cc85408a67048429989ae847324d41fb88fd0cee08e44a78d89069e62f41cd89590e9a28941c889c092b308e4364966929f226d24a7c9590cee253c2dc8970929f25644a7874f0cee08e4352803f30064ad49978933146228948df9701251a28bc38e844726f2258a4acc67704722954510874d2fea25a249ac2390242279433b89e92bf624cc8df96e113bd23f633b8239024224d44f289e913c6)))) (q (q (ReplayFast.packedGroup 6 0x2f142de8bd48a7f1d6c2b244bb890e123c8c844b98d96239c45f84fd26e912b625586cb09b50d6617282e322290cde7a58f4305c23d7a179c77d0eb663ca176cfcf03523b92152c0270056066212ac75d07a20e020f6c197218210848574197884e61a20a6c489089105260b8812192321d74c3840c783da4d3a03ac037286101ce0af814880e30a9406380a080df151438b853e80cb08641214041802e020c0cb82830f2900fe00b80fd240236ca01ec6e72e1a09ccb80403b8d6e1974a454031802e013490a401d8346574200dc039097e121c9ae40198b9e11ca00bc12113de00640a6803f136e0bcc00b4019802e0bcc00b86ed007e00c40a68121003601cc3e78253136a105c2ea85d725f6270ca7789be802f0484037814d00e200f401d8019002e019420b801d133e259c10881912e45007600e831f00e9007601f801d04aa01044e98a3326e65ae4567407587d2007414882550eba489c03a87b511861ec42db87190e9a60f444691ed11ce2254215839b0ad22a3454386cd05d901962e98030807f053401f83e907de287a01fc03f02420aac19b8317003a00c40a6801b00e60194523874b1356094c50f8359149a1b34a9b863d2e6e211a1acc0730242006c1298031029a1f3c20b81fb18324412032c03f05120c5c00e8121003601cc032807511862b3c1298a2f0a66197a03ac255126624fc8f687e9076210ac1a1839b31790196144801d0d66095403294f90f620e6c49998bd23da0d0c1d84065807e007435982550e321d343a5983d29fa2a1c982839b127e23042b4403f807e0fa4032403f807e010412a875d0c3618f48f586b705120c5c00e86b3029a1e845268a3d0d9a0bb4a9b89130e2a1f8c42d97dd09761ed2032c03f008209548f586b7003a019403a9763146501d601f804104aa1d7430d863d23d61adc38c983d111a19449808a33134e2b5a032c03f008209543ae861b0c7a0c5c256801c8063053400e82550eba00c4090803f008227ec52983e900ea276418b835915a6019430d8ae50c7a12b636682ed2a6e244c38c983e80eb00c412a807100de0104039807526e62b541acc01d029a00c4529812113f65ae451c414d8062053456142c190be24ec3da414d84aa1d7401e803f23ce0f44160814d08261f3c09098f50d42274a0a6c2c104aa1d7401e803f23ce0f44090807100de01cc03a814d12b60c5c4ab414d84aa1d7401e803f23ce0f44160835900e200640a6806f0422005c09080cb0076080c25689af31ea1f3c1dd85271f6a27940e492e2895b0b0412a875d007a00fc8f383d106b2080c0378071042201cc090801b04a600ec18f831725f6274c4da824b0f9e3ab47cb83bb0346411a1acc12113320c5c4cb42c18ba6173c12a806f00e21d7401e803f23ce084409083d1066e006400b835905820954090875d007a00fc8f383d1066e00ec1018999133a0fbc2568e851d9e0eec33b44ad8352067c7de83bb1f0d0d660388019029a0954037875d007a00fc8f38211002e048406583d1066e01cc03a895b12c6254c4b683ef01723d247978f13077606f479142c1832612b200ec2550eba0b040188121007a00ec01f8ae713ee299c1ac801d23ce0f444ea89930d6a0a2418b80a52efe359c6b488592fc2180a00ec4b90582293c51a80730242006c12989f700622b9c2998ad92e6e1944432801d15c512e6160812113ee0c7c18b860715c50d6612a8359058201049b9801d15c60bce35d82f286b3048419b433f85125ca43f5909885e70b04179401d858204844fb831f0dda04840378073067e0b040188ae70ef22b443768121003601cc03a83590cd21b8c9b182c100622b9c2e782c100622b9c00e80750b9611ca1acc2c1146a01cc090801b04a627dc0188ae72e6e2b6431f824b2205095630c863d04aa00fc02084b906b2298225cc2550972299409089e5063e18640378073067e1dfa30cc4b904aa299442482550c320b045339895293d2126090825513c9211e524863f148d0cee3a7980c84ab12e4090806f00760104039885304aa0cfc95f42559092095425c8a7710a604844f3806f00ea1454423807306321bbc4df91a1067623ea429c84904aa12e453b812113ce0c7c03784b9024201cc19f8849097201bc03a8515227109564348121097227d43658619058227dc3a784fd04aa599c4d74255824212e443489f509fa1b2c16089f70d6212ac0378075109214544238619003600fc039889b110e24ec45f88e709b61bc422f863d10a65e2c12a89f30c42437a47dd18b0cd1226e0209196910f1ac4a4e4853824200fc020863d0c02214a434c86909722ada434c06f00ea12e4424851509fa12e4090806f00e60cfc18f91389093173c423c03109722b941608ae7024227ec30c949f1276239cb21863d00de01cc19f803f0082211c1ac8ad2908f00c409089fb05822b9ca4f893b11ce590c18f877f807e0104bcf471b838e073c7fb46198c3200c42e98a1a8c3312e450b812113ba0c7c0378073067e005c065899b0c32281405c8f4c8c3300c42e78a1a8677048400d801d00ea0cea25cc61905821dfc50c87a10242277402088030caa28441798a150e961aec38086d3140626c414483172e7e1c6c25c91308c330b043bf86190242277417986bb066e26c418b91408c331dfc09089dd058200fc020863d0c32) (q (ReplayFast.packedGroup 6 0x25f42df87ad006600dc01a8fe522de3bfc15d90fe8c1703dc28a46099d363bf42b88ef48a83126c28a436787da4a2c4a291d70fc61ecc38c91c286cb13f44e642bb859a0df41f1406f955e2aec03782bb06ca1b044e24365938a61bc2db8037007200d49fd9415141a25f45208755068e0d9c436887523da2354c6585431342173454a42bb80de2a042e2831124de4d6c360861b139626e430488eb11e646fc45b84cd137a173c4eb96e1136501be03782bb156a00cc01b8325056a2174472860915510aee15d86bd24de2a0215dc06f14ae00dc15d920515521f944be42bb806600dc15d836527d21f9447a8863056a0c944c7436586ca4d6c1558033159a291419283d3130a16ec60d8efe86cb00dc01c80350b6e25f452091ef07a623444388a0d0eaa5eec1b342bb8d6a00cc01b828d057621648f68e5f145101be03783111502295c2578eab0b6e00dc01c897d0fca47bc5548871007619743cd8a2906e60d94506406f8b5e2a042d48599006e00e401a806f0ea21abc30588f311aa150428c8a9480df16bc46997890b3200dc01c803514be28d475585b700de261451cc8d123dd28d601c8acd064a44c40198037007243f4b498ef091a716640198037007200d49ad85b70bce01bc469885f056a0c54c468325156928ce35d8a79142a235a518c325006600dc15a46a391da1cca304c6a30c1128be1f997d486cb00dc01a839d068a1d541b244cd806600e425586a709fa1332106c20d041e020a515c9ed25364a5a513c1452572480a34ec69d2d05289632e8f3094430e6c3cd49e588122792304c037007218fc3044a1f9052251250dc6bf053a0f44b8b823d23a1237e35588c311be286a50ec03300725c924fad359050627d250dc03700721d2c30549a985ca26a2090c17103c2048250cc8130035005e00b931e8707005c1c14a17802e630a50ac01731dd284600b95668c2b005c30a4a0f802e4f8a505c01715b5281e00b8a7486a7005c1a94a05802e4802501c0172719149600b85249403005c75349ff802e4a824fdc01723ed27de00b8a4a93eb005c6fe49f3802e39da494c017125127c600b8ca093df005c95b49eb802e48ea4f3c017245500be00b802e8107005c04149db8f5606520edc1db07ca279cb3095811baa05d4b7d807b00f2019c06a80ed01f614ac18885af2a020f6c38793d113be18f432a89db2ada1c3434596ab04ae538c1868417083e0f0c3bc85cf0b96177c2af8479077627ac4f7822b93e208ac89b84bf225d08ae262822a93e33b5476984bd1da127be4f889ef186d27c64f18bb093df27c405c89ef1e2632640a28cee93e3338c6498145202127be05c8e0f192d27ae4f58c37062e2fe24f5c9eb13de2c3418b8b0493df27bc2df831718a927ae8ad89eb206e12fc74c49ef8b7e30424f5c04522b600e48b4848902be33fc130826721c1279e0ed93a913ce03cc07c80fb01da076c4ef89eb083e106c9fa83c522260c349249793242527ae00b81db13be279c07c80fb00ce559c387956d032a5aaca71911293cf1d744f589e713de1de42f1879293df076c4f5841b152626724f5c75d03b648b41dd82110b6a3e543cb49e7802e1d744f398ef075605f492389e98e721e5a4f3c1db00d208424f2c24b13b9278e88f911d09b23d1a4f0cee5056243da4efc6dd2f051cfe00b873f06ae0d5414e93e293bb49e494d97d484b309649d982790f3524862f88753068a24824ecc7410e6e1cf439797f893ab629cc6449d3ab761f0a4e8d27b039e071c80349cf82be15c426c8e3e939b1ac497449c78e9a4b624c9c6cd1325253e024894e9137226ca494249851a09224e1c179294d0cee1a3833a938301246ff4851806e21424dfc6ad2ed50abe33982ae93771aecc0947ed80921fb23bfc19d0efd12b627e84ac936f1eac9cf4559808615624dac6ab319d26c63a7991683370fcc0cd4969831e5e9a4aec75512d113ae4ae95d68037056400d44b381e213aa12ac34f04a901c62598070935f097cb2449a981b259da4d1c6c9312d267e06b9874933b1d749d5499b8eba4e5a1c0c75d070126660bb81790f351006200944c932f1d74a3149938d52549a4c8c09d23bd262e3ae8a50930f1b2ca7a497f8f425d824b8c75323e125b63ae94ea92d30d1ca1b49678ede47824b1c6a92a2d25861f996c692bb1cbca85495b8b7a4de24abc6a72e99254e00b84a5050639da092c1d727a1006e0818124800b12fcb3d87fd01520014007801a92a30b1c9ab494f81ce369249ad0b908464512497c77d280d24663b796a091b322fc46c4917a11e3dbc0e4903a921741040e48f7291ff06fc78e48fd837a4102452c51f114923ee28f85a70a7d2306341868909f12296028804d0b4e1df42cb489b802e1b84909877b0caa3dac13992490eba185227bc4f709e21a7a443c3df07c60ef41c2c75d070921a62c193b690a705c4c3848499bb235bc25f8e46908f4c2448d4843802e58723f6c48500e9023e0bc808f294d1fae01987ec8eff036482246a181b230c2233c809114a02f400784668cef040cae9444d886611fc226465f897e0af2311c27d06ee552ca5b44eb89d6033221cc557093a1e2422a84392bf1186e57086c113a118661448319122e5decb9446078c46210c26d4603802e1cdc3c99665050a4e222b4c01724021c148dc454595ee) (ReplayFast.packedGroup 6 0x363402580829b47368c0df81bd1e05368e7bc81c91e0d2ec655b8bb1038e07147874c1b820e306a6c6cd8d1b46038c06e8e7a9b473adc06b8f369b1b037c07380d91cfd362e82c8f3b0392401a6c4d31b09f135c67b681c3207123960ad88e49adf012c07580829ad309ec14083849acf0c9418f8be688eb127c21a8cb90ca211d26aec8c30e965172061c0c301fd34e684690cf037a40e264ac161192933be7828f8503863dda671c0510926020a666c21f2426487a3c1c783242533260218f1a9953040c0a54ca1808a374a64cd04303863dd264ac16502b2400a649c15b02d23dfa647c0491b453106182949291cb070c4724c318d7e1d648f247bb925a1eeca4a4c1d80724d7260dc38d2c353066243843311e5023e1b8808e83c30784664812098134434130911a889b52a422649d98b16276213ac2f904ea094a513c76f144d2b5627e8ad495472a8c72b4bb19fde413c0e18f26956f2adc0e681c103963c4255bd1f5037e06f478b400d85c60032009c19f033a3a42005c6270a72002c00988f294eb405c80a8e951ef628ee29d84c5035e2d0a234c74721ba5cca1d6c5d30bbe1de43ab87a72f821f049ad87c50d061a1434586c12d6e172c2f285e3155e1e5c3c9817b050a0844b7d91db01aa03b4b0399130e8e187c27583ad07a60dd4a838373032a105c186955b167e11a48cb91ad1df246bc51d903888d32ec453a84692f6a41047b991b3139e46aa53ad19b23263d9c8428fd9091a068c673446994ea40648048f1f206a0ac42344a75947642447f18a75234e068c55b4a3b8a6a28ec5d9814519292ec677f8e9b1d063a4477e8ef11dea14ec4e74b3f967e2ec477f84bd1de12ec625f84c1233d2cfe8cb8ef9098a46ba585cefd097e466a576cf4d09b244d2573c26904da43a2572c487000927864f0912485df092c23282ee95c71ba4b5b4ae1869e2b8c5939773069e2b8c5938ae10e720fccb378b3e95c72b8439c8ae32cde0f9c1f48b0a95c70f9c1f68b3a95c32b841f583e715d92b861a78aef07e22c9a56dc36f24692b6686b81a51f512b5e14686b3254a0ec230ac7590c292b564a484c98d4e239c45a84c930821bc2569c755284500fe3bd803e95a305ec07d8842959f0a344a04acd884249da43fc10d0a350bbe05c86d925d60bbc43f867f30ed005e0258016959712f424380e30a0a231c46288a1195648fcb044219843208fa564c48d10452b0e138803502c6529234ac6950d1a13e255ec035291d2aee30996712be52ade0ac94c2956b014424c811c915f05a4604446988fe10cc26c95e708d222bc40042fb842e0bec24f86132492581415f4ab182265b52557d4d12a752aae2b881032aa924661a3874f123115de373970c8ad715ac216815b02d215da550cf232092070c7f54889845249dc44493e8953f4eb48ec98d2952b43e48a3835f1fa529bea228a6e95271dbc8f94a919f16413c0d48ea2951f1d5c3288a552552479437286868997111c47588591162486c26582af0dde5bb2546c12304523eba10fc21f04ad2a2e09d8fad037a070c7954a87a3b229ea2b3d6650acd2a0e3ab85c50b5e5432304c0a50c112a060d1819f1f3929fe24685a294ef03bc0414a75a07a040c7f14a738522548a13cc04f04f2020a538c77b0f2d215e28c88570a8529be42a94d5264a1decc474a6b8d9a1b2c3638c40948329048584a6796e22cf41ff8b3094cb15c441148f1888a23c48e74a63a0d24234377909494c30ac47704a5f9e7a0ac473e4a598ee20e5252ac77b0ca26162529c63d144129463a983470d5a486c22388eb2a2247b433f83b0949f111c7cf4a4d8daa4a2cbea92b10ee232a2525c60109161932524cc65068a3232181c303262e1a7a523c6b128811f263ae834f07a61f22522c7e32a31290e3a797b09483635c7e2435186a2090251fc347076128f63a38d8b0ac128d6b2e98cc94535eaca8c4a1d8eae16a43be851f3206171496f935327a21584c198596941b01dc1d6438184460e6c1c049d78d920a3419283ed2bb62354a3789112e6127361f9877106922584b4b89330f6919d63aa83470ce9272e1469466937b09fc14283848a1f143c19880c311821c32195c0c30656605a4c5c63d131526e632797da9367608c2b249af86e608fa4d0c37500a5263e0fd93d088db09d4018920f08da5a2a4c2c15f090615c42d0495981c658b249ec3f3238262a247ac3cd298a1d0c1ab8a0e91e7588c25f94b28317041c0e4818a836717d43ac8746828f637409181b280231afca45400d84c2004440380bb001600340a348ef83c64f02472c0d7183a267a46fc403287512863bd86510eb21e5201fc7570caa43c4aa3975b24821e4c250817f007d19663bd865919990bae3bd865521e20bac88548d5851a1b2419297c32dd9234e38c98c889af1ae43ab89591d551006afa921685d70a0c13a8aca802b011c00a89ae85831ac42df82c123a50ba626982910f421a94366831f0f6a24ec499893f10d6239c47791ed0fd20bac17497852e1e5d2c200842f0856037426b8265277921d605980b50046501242ec77d0b5249fa357c75b0b5e186e3bc879685770ea4927406f80de25f415d85b714ae1ac430d8ab511be1ed4554893b144a22d450e8a6e8c371ac401980350f6a24ec49e88b5105e13340dc8a6f040617444d042bb94ae))) (q (ReplayFast.packedGroup 6 0x3d41154119812216bc3d4987307760464b6e81932d6e505408d868d060252241154af38ba601040ca8af30f2242742e980410bc6176c64585cf25463b3cb2f933d0b6a16bc2f095e10f521bb4314830115ee08ac1408da30fb20f0c19c92211ce20afa645c5d300821e3c2d787790f520eec1de96b70d1a5082579c0412bc2178c2f085d30b9e322c374933d0bb61a0cc3787d90b6a16bc1808fb11b462bca645c5e3008257842d785db0ba6173c64587571f0a3b3c0ca909d15ee4cf4180970899175adc2d785e30ba61de402087a90dda1e540ca8f7b19163dc27bdd4971ef53e16b5b80410ba64ea26c8c72d1b221e527bfc0250bfd37f618f8dfc8847108c8954f7b87865074a444ea783523b5a177c40705dd35c66b890ce8977433c77c81a91fbd0b7e25d963505be3a9a7b6cf29034a413256ccf6d15b23f940d08f929eef067483c4d81a156108c88d41f183e236026e7ce711bd206846e74f6d95b206740d5909295b32b6482c4f57835e3a827a4c1a31dc93d1e0d48ea89e6b46bc7ef81a521193c661c9838f22910e2e816900f07164072788c757281128ee7a390630392404218cc1c920f1010602085db2cbe16bc18085db0bc246bc2d785e30b9e174c2f085db06322bcc1808a3b1e2238647c24f118f523ddc47e4af386022bcc8d74a3b8632176c2e985e315ee435c9db8a3a8633176c020965f0082178c2d787a90bc2176c3bc85b506320c046f794cf0ba6173c78c88ff197e3c447bb43198632383a78cc77906021ea47bf92551ce20de2788c0232b6d3c3e3ec869e9d6f3db484681c920713a968118f57039241ca74acbb50b7e2f5273fcf4b202e0724833490b9216424a70cc2fd2415383e7878f109bdf3c1485b4d8b9e62298c0de8d391ba61bbc8214b8b9476416480381cb21812d0e76b8f010dde3be251dca3b20fe07147fa4a3b83824d9a1accfc11fce1bbc7ef4215837e3d82020c0410bb6085437681790ef21ea40478c8b06ea4d1a10ac5e10082174c2d785cf0bc6085218cd5ff0d0a398cc378300842b4f043bc87a902f21bb49928133180657fc1be835900461a1434b868d2cb6645410a80cd016261bc1868bbf167e0b541808b8b16fe0c6470c43598eba0dd43ca422ba35e44fc37791b680831de437685af0ba6173c2f185e10bb616cc2da8f8726b61d5cc3791dd0d061b043ed93b704560ce417e804106b23d2447f8cef176628ec29d8b431d4a3adc3bf8e7e97673cd474a81bf037a3c625a1c53b097a2d0a1acc3591ef637bc57b40418eae03d4ac8804086b333ac5798bb306b108ae3bc986f0d821d5c9ad91dd045529d689f8fc10a7644c2115cf7f11fa362c5df94731f1608ac59f8325160108ae1158a751c1e2d0c0de853b20c93e2e75e8fa9147643226c5cf6728e6362c0d58cee9eff3dfc5d98af71e1f37bc7878fa297672bcc5d985bb17693dde89f86ef1ce2535c8db4bbf9b163ddc79681c31fe92ece5df84fd17653e1e2ed85e10bc6173c2e985af06023e1c9db88fc9f0f0c047bf4f85a76e23fa7bfd1af15e65ecc86b4def9bde3c427bdd0cd1f463adc51d90c49eef06fc0de8f1e95432a847bb81bf037a3c4a7bbcf2f03923fda47ec8fd21ad3dd680b970320cd3d9ec7683589e9323fc67781af0356069474e4dd39ba641a247ec8fd21253c468458fdd033a43326f7c1ab03423e3a545d0cf1fbe06748464937884e453a47fcdef151623fc7d64359926e435a19bc359066e3c448944f3d87960f7a79bcfc1033a41a277bcfdd1dee068c8454f31a45242aa794c1ab03423e22793d005039e3ce2766d0a51d9a3eea791c4c11d2d00360ae800c9d9b06a47664f21869e0aa2782cf051dc6067c83b4f1b808a40ca579caf309fa2bc278bc19d03523a92069c0d31e150d46923835106fd282634b8a089e230b9c8804ed98f52525c76c97409e1f0694829400d871e0032747c179290d33260228cc885bf12ec16f96349bdf2a2c7f94d95893a4e0a49bc9371f22067c7474d5b9bde35846ca8d5b033a357a782c1ad03423a82781c28314ed3a6674c81a91f013bd680290bf0396415a1acc359066d3bc60d481ab1de53bbe91c83c907b90b66342869705b1023e04796009db3104c0c94ed38122066608681989da33f240ce90729d9f3b3cb9081ab035a3a1a767ceb12e363e6a762c49708f13b0e0d18eb681a706a40d58e808137026c0694ec183362e7c1f68ba69a2b1b2468a47658eca52fa27cc9ef09f1360e344975485bf122c242918c855b0ab416f8d829d7f1a94a97949e9d5b1af4aa94ea7a34611fc8ca4cc9809233225d8c3c30e8d2ade5d88ab69d4717e47604e9f8396413216dc0e7008a056cb2382da8b2b09cc2ca83889d2b3ca40e18ff096fb0c7c5be44bb81ce082c41f88410d32253c25d4e57808a395a55bd1f5156e3c840e78fe89d0b0edc3a34e7780721a643fe84c52c12003c9ae48a9806e180424588a89caf0124023900a9b8701146e14e2d80863c72707cf991f0e06f47bd4e039e9a41a40e490189bff57548344dfda1563d340e190189ba742ac0de90189b4727447b090c1038640b2002c4bf2c4600143fe86471142113a509c601142533be6d18cee9b87010c7884db7806a566a307c0e301ce3af2164c2c90c1d23ce24388f29b67204c3ff962c94ef012c53b4da581aa) (q (ReplayFast.packedGroup 6 0x49e28c5c39d2ce50fee1fd97f085d30fa41744d9b87ce366a8b9c6e52e15452ec3f94fb2525439632e803b21ca1e6a727c39d1c9d000e06e800328b5247642f914a90b7244c48e91d710b61fa4b61514ba092474a25cc6a70971451e28c9084a26f185cb2f512d86921d54a1c91fb10d944a62de98d8a1d71cd48754d9b86921a943a7839d2942366c9b851278882255a890c7a10e9a14649df9518a23f1dec3ac9504a1973a2c865476785461d9a842c7552109392e7258de4a23b56746ed51198dc23f2e19696d89eef3f3c7bb90b89e6348748554147868e051ca14406d87da01b43e94eb3a14e5ee4bbf4e899fde0f8a548cee51f9645ba540ca9115023acc0ce8e8896870fa419d4935926a455a2a9d07921723ddc0d08fcf0aa645ba531ca631e62067c5a14a038e8a280a881ceed22560384881400d81b6003205fd265017d1a2634486910e0d444e39787370f29440e895902d1ec245240069116a1fb015c96d4fa5992632547d24f1b84c609b48824e278e5a1d047138dd897133c6c5c483e7170d280e50183cea1f3617496150f382365baa875c72d0e861d0451e423b997208ec67150e584fa08fa7f9d6f5182a0a0e14187989e573cac7af902b039241f2795cff31e56072c78e449b89365c1a871d3170e061bf4b364d898dbe19546c450e1909e3b0286fc49f04f1436e25980272c81433e3c696329e77416479d81cd21814336c299124a1932514bea50678206355a7e3cfc731c929267f38a48a02b419c8b44f27a02a3c9cbc850c58f361e5c3ac950ea09b3ac40d3904c846f1afc11b4fcb835a42e27e3cfcb0a6a14dc7e350bb9a46116c04095cca16f14ec7f14351858e0d42242c491090a46927fcc15f02d63fe2530d0f314c24482294c52916f5426e08395d2a12b15c47e4508f99725e4c8fc45618e6e1582846c76f21171dc45974c7398e632cc9e38be298e732cc1ff840b17552d663a6874b0e9e31ca294c52916b92c0e5818b2d162e5af45ac5087a00a432c2b890d0a10b0d1cbca507399da226c60249cb8d4a1b244e55067a2c215c481250658d66272a831c1a12171150e9b785429fdf0eac7f7505d8e5e1cdc3c95057942a1e4a15dc2bb2685292e1358a4aa0ab509c9a3440181ee1002824c2230075411e85d8946a08b5c5c0fa938ea0871aec95d503b8d121a44386503997ea029465e4e999d324012069c0d31e7140de1fb91c1214d40ce36e96d89fe707340e78ff29deb1214245918e8caf1b8415087088c671b6c32b86329dab3b5477a5015a02a07140e18f5ea02b40ac0e38f1c9dab3b540e281bd20f93b567f981c120553aee76a90a901c23aea76ac0e501be3b52809c021003e012c02681931ab607c44aa43319e822ada197c32f0662020a19ac333066a020a808c1952f31403e5e898ab2561402e370841ca0134a644a25003926646fc97798a919613fde06093f29fe30fa4c1e4fef8752020a7f5c39d127919ee101867a9fcf0d241a38c608a532c245928b4b0a522dca7eed1db1dfd3f6e66b83ff19653d1696882f49e3f5934a3d899e9d0b152474283dc85cb1b243638bde85c3489417082e51e89108e2118fdb0396073478f4fdb9e5a073c7fa44239ec240b40e4907e832f065c2114ea79d4e3f02211c42322353f264968467103d3f16323844a9f7b4f447c24d958226146a6c8d1892082073c7b9473f8e861cfa572c0e315c9275636489d48873646c21c4ce78902339a54dc5bb1535357639a8d908a8f151c6ca49d78d563572164c701059100fe35c803e8a1f1b84287489b8d4e275a027c04f11353eee0ac94c69f1703cc7c54a098d1a2822654c1591951324e0b08c92957709fc55d49af84fa26ba7cbc77d3201198e3318f969f631b349e24faf83765b3a6cdc74f1b351c7e202871e9f5b00d4c0d46078da2181a3f5c0df0fd5339e0718ce69f471d3cbff4f2f9d520ac482d4f13a142403c0e18f448e37404c38d8f13038a3cba7cec1a1033e35da7cdd4b92db93e667cc81949e370fbc1f48b9e909f0fd44274a6d87d629b2779c0491e3536067ed908703463bca0f6c1ed1b0244aa7ccc7ab27cd3c1e74981af1ef139ee73d81af1e0d062e046818a9b67038c6d94f4b969a343c2de8d049de303640728f4a9d173bc47454f6da51a4a3c7d546539972194c8fc476582c2049a11dc23b0ec93ca67b68f9b1e523f327b6cf6d216e067483b435184f60d42745ce8b035a3f6a7cbc23b00213e56a6d86f686a30d441224e819e163a040d18f2a9eaf06947ab4f8fb1fa435c77f819f21253e2eabf94c09e6f3cdc8554f87820a3fd230ed16f1f9e06ac85c4237846e18721acc0dd01d23d32115c359045606945314f85b1da5e6a7bdc30321dd3d1e07080e322710bb617690b8802745cc0098f471f253dc630b876107b93c5e01584568c2f185c1ee4b498d4a1a9c5a44f019d86242c57b4ec3a1263f940d18efe9d1b3a347c78f1720a53a367618f17033e3a32761cec31f4504664cd81948083046402081790b5e521a738d8c52171023e0bc808e9933326486c4c8b9e0243640d48fe69763174c0ca4af3a0320714895478b8fae2ec208cc0410ba6065408c8791191504662e98af30bb617843bc80410f5204644ce8c8b0f160244b6e81932a06525a645c0410ba617842ed8af30232597c2d794810602) (ReplayFast.packedGroup 6 0x5792194cce511362ff2148d2971292239c45f876f09fa12b496987d508c60ca43ef80ba847313f426440cf819e08e462b8c45189230f41f6876f0daa5f544a4894523ae451cbbb8c1f27f630dcbf48be6847308e4067833f1a42344467c86d9309a353c69986b9052223b4c1c429187d20a443d283470eaa5774446888b10d65cec8ba8d4a867f033c11c88df067e100c6978ced10b631dc9fd8c0511db5dfc35a894110b1216e1a395dd111a222cc14887110b634aa201c40305221dbcbea812b128a475c939977708065f544a486d7192e5fa463093fb17e10cfe46f84031a0e1dbc672851911da31bc9fd8bfd062e0cfc64e48ed8f4a44b464e48df9a2e1dbc0958ce91d661bd2430d8110fcf218494946f598e24fec60042399346033c11c8c5719f21a9c18f8d1109fa250448886f50c7a1f9cb7b8d208fcf2504458966b08824ccc69089bf1a8908e611c87e727f630dc44d8be68fcf30f462483ed0ede4a5c4a28c45228e307a11cc9a30522100c18f92f71222237c3f392d3047233b246fc31f0dda4fec19c94e08fcf341463786751a0d1f862f887e68fbb5b0c5fc40cf862217143b087a7037649bc2d7935b226e597c34286c12a0e0ce420c84eb0aca55741b8812f06ea157c3cd877b093e644c13c95092d2a009c06787dd17d61f846568c4d0a6634ea3f0cd1118ae32dca778d4a8fbb0fb4881423999ca4a5c4a291d7186e08e4634465ba1723b940cf9078833342c476e8a41033e066483743ff8eba0ffa321ceed231206bc7ea425184a2196cb854567a6ee4c8cc5a41418ba205021ffcfef0f2d0fee5548cf486170fdc18543b193ee1e4a0a0c5d302820fec1d88d511a62343c66c83ed2faa25148eb8949260232d453d8c110d760cb47b590f10c850ec61d88cdb199e331c6468a2f128a1f8cc428cbc87630ec403592691a6634445638cb70fba34843ad85af281e352c2f986d107fe33e435884ab0ace1f8460945678b5e1d6c1ed86e1065a3dacb6c969d2d66199c3328513141658147f7812f0acd0ffe1d88d33196e1ddc64283dd0e9e0f9c1a48cf90b7e4fdc6c3887b1826454412389ba8763237c1d88ca707fe27321d8c3b107da5f544a287e323ae1dbc36a8ad711860d9c2df83b399e25a745fc43b187da5f544a287e323ae0f747f383b1076619cc8ab87b503d2418a46fcc9d1b8e27321fdc3fb19b20fec6a88d3118aa1dbc46f894523ae0a449398cb48c8718f44f68d488c0b23b430243fb82820fec66d83fb199e0fec6158cc70ede30b41fb8a2919961d6c2d7940f19aa279464643fb8c8634cc6888cb718ae0fec84c875b0b5e2234a0793010646352a321c6431a0e1b546248a73194d190e20c86430daa25fc3b794ed06cd25fe36a876f0522100c46f8949128a475c84c977712fe325a321c6430eb616bc1f6940f04b2445c64e8c3d0496342a321c76f1e96190c36b8366930f111c48cc6e10d760cb47b5870d0c7a13ec61c48f98be616ec28c83490ede1e943568751088e44249e588570cfe222c45993b90346134242dd04931810306432825126d6503c2da89f713e20cbc06090fc8fc30a3493a8e5e8c87310c61d91291849062647c87e3272505062e981411a66050469881410312333c6978d151a5a1db41b383ff8b7e33b20a0c1411aa205040c48d4f07fe336a320c5af0eb61a944f6863d0f261e6c67c8737073616fc9eb8fa31276047c45a91270f390ffe6888d4b196e366c1f383ff190a3514320863d13da23e43f1857529d119063188c1319f20c9442d92d28aeb16fc67c43ff8e96627cc0c88f8828305046a68189028234543b787cd129222fc6a48d0f08ca12b467b41418312050466a8cd70fc2252445f8cc708ca12b465e4141831201bc0a08d0d0daa351c6598fdb08ca26d448c97fd28a235046409739181d05063b78d150d4a2b1494b952b128a1c5c38c874d0fc653a42df9297128e4c2c43e8949117e1dbc64b83ff0732548c33f8cf308ca28ac2ba8579130e190c3208140958b1dbc8d04aa98b7e27320c4c1891a6634c46978ccf0d92329c3b897b12ffa465c3a58c05234e34aa174c76b06cd06260c482e91aa125068f683e92eee5fb2174ccdb1a22353c1748d210fba32da174c6a5158a2b04365877b0eb616bc67c85bf282213f4174893b1272315c473887d0dce1bc431e87992e1632dc1cd82470eee0d241f383948fbb0f9cbf84189831233646a6877b0ede1b243e68949128a475c1f68d0f2eee25043ee8cf692831a9c67b47dd895612e4c1391908313062466b87e1128a1f8c3ee47e1a52e331a3eed4e90b7e32f20c4d19303121dbc1f687dd1a3a343436a8a288fbb1a94364937d159e1d343a58c01234e34620c4d19307da1dec2d7852b0eba1dbc8d186d5252e47344a48947128a25340c4818711ce21f498591d70fc61fa456b88c3235a1a944ea94e9234a250438b871903420a4c1cc856b127a10bc1d0839b0652447c3cc8aa90c7a60b427f8cff0fc21f742ba51ad981e35048d3c23d31ed4696a7485bf192d468e68686c92343371c1b351938ede464c8cbc3ff06922584bd8969712661d3c3da91958b7e31a28c9c91918c146463738c5487f734841fd8c569fef1b9c7fb518f887618a26c1c32d262a607cb5994cf2426360a4c9c5f1132505060a08cfea31b1ddc12583ef2606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3444035829d07a2286cb8b8d45196e063c3a5939306ca24ec6a787af26021aec19191d11a96088c36d96c5248618f426643b188ca22fc98084e12fc649e2194c3f319450a960a38293054a0c042e383b1208a0ca419f43b1869e3414683874d0ede45bca0183d1187a08e4be296de854b051c149834f0a560a94822832911860cfc2db85bf17f233c435993810e2e16bc1d88ced0e264b242568c36876316bc93f950129550cfe4619411124a0ecc23143298daa24cc8df92970a010a961a78dc719ca341ca08876f126646fc8538c3d081e5b7c9c796dd04720cfc77642938526051c6998c851a221eac67c8cb7054a315c207832907c6304c0499848865333e49eb893910e232dca1c8d21196e0d1467c8ac700d61d6c1948d4f0182360a194c75b27ae24ec4739301158e1b2c96984fd0c820c5475f8d4b1fee18f437382510ef60ec2152c39d27ae24fc3f4893910e224ec98088b509561ac42df874f275e0d9419183ef1826353c6a5842b085a0a7435d86db062a0ca48fe96d88527051c14984df07ca0a9436a929709924a2a152c947128a21c43f188c3054a13fc3a793d719e2325cbb4803a89bf0a4c36a84df18ee33b49eb8933237e1406a908ca689bf4a5c4a287e309be13fec428c6889bf4a5c4a287e3054a230c26f8949117e1dbc36a874f27864f5ca9585b7060233c43388585186e16bc32e866307ee49fc3cd915718ea52aa149c29307c6341c5fe876f259230f4207833f22ad0a4e683876f18de1d3c14e8dc7280630f420782931a1a1aec98a981f065a533c02782d4852731bc3a78dc70f6624cc8df829289bf137c2df8c6923aa2fe226fd3c3124a2fb2266c6bb23a212d4a49843b0c6d13263b88ca6895b5b7c5fc840f252e25343f4894726162524473876f0daa5b7452d8cf514ae0c9464b86f707e60e4428084ff0ad610bc1d08cff035a3ba2231c92529d2303a1a6d297128e21f44a488bf0ede1b54aec9151062a091ca6683091a9202dc51584650dde137a19fc3f319390ca605181a928160b52152c2a5310a33d2152d4e9293e4652149d6e1193908e667280a517f9051e2e8803e8283481c6a240cf9f0a55447c7403f8ba600fc66d8147019e00fc0a08ccb199e331c3d1876f0a32335c257823919a6200c01d8687144633542f9846505260f641b98c8d265628ba149c03b04465a746328755276a323211cccbd095612bc28c876f04722fd454d88b1237e28bc64642398ea2111c2dd83d7123231946168ad3119e429a0a3c0cf007e050466d8cc7199e1b2494b8949116a051cc3786c1199632f41498bf4828f22d42db8ccb197a12ac27e8239137e334a067c03f02820c440678cdf19a21dbc18885c50ec21e9c937833f26b6597c34186850d161b04660846317ee3acc61740cf828200fc66383110b8a1d843d3926f067e4d6cb2f86830d0a1a2c360846319b630b465e903919a62fd43d184ab132500fe2e9803e80db5454bbf403f82820a940368147019e0ca4688835b0f4a353cc1c8cf90dc200fc14686b50956352c65b97470e410ca61ad8d111a4260e467c828d064a061a036c147019e01b4194834d095a4fec3d28c0519da34bc14686b509561b8401f8d2d194e5d1c4468a7a895b1dbc36a93fb06b60fb4bea8949128e251445f93012616475cbbb84ad09565fa460789c513921b8401f8c0d17e211944ee89ed11f2138426d927104ca0374247859b0c9912b64a291d730aa29ec64b434d86b61bd46748d1d07da0a3435a86e1007e51b42f98d1a86534fec68686e1007e34146838bfd19ca342c64e828d14f623e4446891d1a1101b60a380cf27f60b740dd83ed065241ccbea806d129225144a6885f23ae1fa43ee42938b764a4a0c3c5bb0fce5ca20a3c0cf028e061a148c76f07da0a44bea4187880616dc0c38d33030e32140c387a5068e348409187551a9e33e437084af007e0f646a5832d0be61dccb0b986310ad061e0c3829318ee34bc67683ed0dc212bc1ec832d1ed65b64b0b863d09f629446954293852631bc1f697d51902252437084af007e4c041ec8c7f306227b2149c1870a321dbc14983ed210a4322149c1871a1a1b8425783ed07b20cb47b58ce52db2585c31e84fb14a234220c3cd1718e234141f697d50e4634744a48c010dc200fc9808f6b2ff6346a0a3c0cf069a100c2db8d331a423214a2a8d110d960b740918755158233e435384ab09fa12846a284ad1a9611943b98755068e1e94b9d888b105617cc09196030e4e215ca89887708860a541498147287263040c38014895b1af43ab84ac8943111c2a189be869b033c0dd82dd080616dc1a683ed099231dc67684fd095641cca5c8d170eae1b2437687a70246133411c887312922574958839b094234b2266cced1a2e34ac53784471fbe5e3c7ec44c987da1dbc94b806d128a31a48a38ce8895b1dec3288638869b341c1f6876f251a34146378291a28e2512036c6a707da5b34149829509fa12ac364876f252e1f544a48043116a13341488187069a01b2201c757226d0a960a082a50805118e2d7950709d615941b8812f06ea157c3cd877b3226150486f959f0bdd0a9606795e524de1a2c34185c518424b7ca4d83110ec21e9c2d7950709d615941b8812f06ea157c3cd877b2a12644c15280b521be567c7c7440382820cfe2e287610c2e) (ReplayFast.packedGroup 6 0x1cd451e8c210d1a1a146018a7b20525bec1088a9b8e1a645253dc3011b9a35dc0d18da694e70054108469d8dd61a72163c2c72a39296e01080690265295e07a98e894a303dcc744a41832a51fc92b4a399f3a37340d68d5e8caf07bc0ca405780ae195a158ceed21f60ac48954a37a07660ba278c4f10dbe13b4b36870c8b17164c2c5899a835342847dc81a91d9528be0fa93a88df71becc4d48319a721234bd7438b87160e34418419d9fa242f40ce907a9457009c35b94b52ac21c3a338c67121a5283678d8c0893d33cec0e381c11e590f163d583c51e1d026e34f84f7013527762c987469393564c6ed49c5868207b24ddd1b903d92466a468da08c2f562417640d381a6427c0e381cf1e0e3c9a069c0d30c2e39ea47cc8f912323a7c7fd429f804a007c011829f141d268e35d86dd2e2203dcab64993a22e3c64816497f883624768608fd5033a41fa48cc1c503823fb247cd0b1203e06f483748ed88fe122472c423fa50e4ccc11f802d08a9237e7a9901f039241ba468c025047d233e7ab8e87034e3e2245cd0cb1d163e840d78eb491671d849ad9364915301e403e957890ef63fcbec4863891a4ca46b5486184ca323a42dc03500723f6242bc77d0b524fe2418c39322191f9e39889e88fbf2b741e347dda29e3f0c0d78eda8fab45bc77281af1f9d1d4e83c8fcf034a45ba393d67905d9137e02b84de8e473f0485581ab227d1c866d58dd1033a37aa170c2e1225644141738f4c8ddf1df4b3285968cfb1a2c8a64671a122067c77e46418c5a384231cc26b115118de7cf81a520a1185e0d681ab1cf1166e07b97108b0b147c2cb4501992614022b5c2c3059e1a7a2a1c39d194508de11b89ee85d73b8c175907689bf0a6426f82d485070b2c47b828330c915066f78f05209914be36096dc8a0332547d2815f1ef113fe377850889bf4fcc9318308899b05a47fc44ad891a33fa250c48d0a0a4c9c6b5400d801a450a221c3f30ee228dca9043b3891a121c8ac43b19da242d21c1d5ab1bb500367a9901f001a443a00ac5cd00290d36a6a9325288a4f3c42a430b87da0c2a194c48d0b3d00562e9801485d7068c7e6418782ea4cea0a0c079141900f60ba9600802b030400a95e5028e50549028141002a579490285d1028e50543d38757095e504c01e868514de061a152c7750da60a92149c03b058a585a147cfe121a206a477d428b8d6e5a6211cc46315b106de1d88c12821356347614015828e03042e8801502120c449ad9415150616bc22084eb2586047c0db823905160a4c94b89490f5e239c1478c8130fe31a2147d1cf051d0a4e1498d2e851f3504b5e8cae851731bc68696bd193908e65f68c0b181e2fc43a996e1068a0e7482341b7982632146a28cb7068a0e744784109818200540a385d1007b30849ad94150f561d5c7558a6f028200f40848239051661442dd812319ea33c419281b68517347468b834d19d108e65fc85bb1801005606087bd0f7e17142db81470ba2505400a82eb051612842568329047231a4676828f192d08e625084ad06521e8c25582391a5a31dc1d99207189234ac1c184428473128425680a506521dbc7598239183e31fc1c1840f259a1b8423291bb2f923b9c1f98c6084731464903828f047232ba194cd1719d2346c3b780a508ca3acc6228383081e4b3437091bb2f920ca477344ad97da3004602828f17e112866728c6f17fa341468392070a3208e4684444390061974966849b0d110a2e6098c851a6633e4690814128aa08e6401803b0882088c51c8ad2802b1ef43df85c50b6e50543d584ad030e00520dbc1b731f1061e2e285b7007a042411c8187051632046978cb3051f50e46b18a2e851716dc2e281090472452c63496bd192d08e636a8c0f17f230142558ad5252d0426084818704723504640920719e908e6192914b19e231a4c7c8123036f492c7e041879a3a345c674929324da4a5a084cc0f17da2fe46058c01180a13f43aa8123094100f66378bfd1a1a08e46828123064a3f0462e8e90802b304c6888c851a9e34cc5608cf91a42050419280a50eaa048c430929328aa061c62b88b3117219f4145828f007a2344438927d1062218c6a58ad3287206dc15a92792e76110c0848014895b4c9409b94d51aba00ac01496ef14dd118e0599861016905066098c8519f20504690406d8d6a0a2403643efab123b3a1d9c6b50be60a24369806c8763029467c40c18ba203021b2c3f707e6309a152c24b07de0d141ce96d68527301463b96bd194d063e3bb852e8183174c0a380c1054a0d3c149840f2dbe4e3c0c78c111aa233dc05980a5196a0fcc776434db1024a5a149c2a51a6235443b78c55214e25244738d0f19ee3acc1498c11053a0f44b8b86bb23a2524c65a89e5067f21946a442a59a62343c152840f0546320c6a8876f0daa33dc2558cb507e628bc4a48947117e21f48a88247067e1b842c2831303e60f2a19fcd5107e60d346a642a599063544698876f1a1e1b5462a83f7214e251c43e8cb513ca45446a4824710ca3544b518d4c852762246a640c1828e0a4c1528d331a2233e42df83650546103c9c78c13067e12ac2df8ac70eba24ec45a92931a9e1b840608d4b0da20ec21b2cd1119f212ac35885bf0f42315c36c836518265dfc144885910be241c49d871526710d9662b8cf90b7e)) (q (ReplayFast.packedGroup 6 0xdd41b9955f0a0d0b6602d82cb82f63cfa126cdd90bea0b2a02dc05b0b5e0934342846a849b176c02d41f78b22054a0f8c1fb2a61016e39a872d0f2e016c20c805b1bb211042ee831b015e1cd42fa86850bee1cb43c98a9d05b22b4cc37824d050a4d2c0b883ab03e2441c6fa81f71c6638dc6ce8db51f8e2aaa18dc7350e5a1e5c18d805b083305dc16cc4fb015e1cd42fa86850bee1cb43c98a9d0c7a0934142934b220e282c4c68d5512f625bc4b5877308ca0b4e2558606859726244ba844712d507de4768dd880b71cd4396805b0f2d01ae6a9955c80b701ac39d868500b643ac07fc7c71551016e342806b282607dcac7805b05b2376422080af0bea171c2958e311c6a35b46f880ff168e2c041128ae481ff376c0b48e3680b71cd43968793059602d40fb81770e6a1cb43c982cb13fa2fbc1ad868500d6504cac783cd0d2e0aac16980ff025a5644a6782bb29b2528c504898f00b503fead0805b80b603fc6fd88511c190b2e346868501ea2a6a0fbc00b25ca1a342fa86850bee0c6c62c81f712a21c34165934a83ef01ac3a08dd908821e743a1921f03ed0c6e6f48dd9063639b207fcdb901fd0f366ec84870912398212fc53519b901ae39a872d0f2e097c035400b9bb239b424480af1bb239b47338da9001635ea035c7411bb211043ce872d0e6a1e5c1e687930bde02bc34686850cbe0eac25085d300d6171ca5c83d319d6321c376935913060cbc20c830b0a59128639687350f2e197c1d583cd0f261a34342869529720f4c6758c87202606549ac832f26a25adc87084a08d2b1d046ec84410f3a171c2f7465f879a64443a08dd908821e740fb45f987e62cb2296cdd9088239247228e47109227e46ee41f7815e376401c84410bea39b4ab88de91bf636a42448165162e25cc5ab81f7044e33fa1e6c72d0e6a1e5c3c980af0d1a17d434285f70e1a4d2c23e92311c5e0f341ad837506e62fbc283cdd9088239b4ab88e671c3e36a40b280e917ce36da250c0af1bb239246cf956b1b950f3634686850e1a1cd4396879314ca1e5a1c1c08b15f50b2e918847d015e37642208e6d2ae239746d48aab1b75097e39a872d0f260a1463a41f194020f8a07fcde302be36ba057ca3d015e03fc2ed8ac1147103fe05781f1147a1cd434686970e861a142fb85fb0bf21cb43c98797070605dcac783cd14f60434afb8c5f158214ac1e387df05b217749e8955f1e82064c6c6808501fe321c3769359065e349c2e596291bb6376471b8169091236146ec803919fe168c47088ad0596382412f8df68597376422089f90a0e394425f84d91ab103fe6c28d8d2b1e376401c868d0bea1a142fb870d01fe4d2c55a847d0596377c6f18dd71b5e425c65042cb9c262f9c6dc8dd900721a6467f87fd059639821e6c72d0e6a1e5c1c181770f2607c434b8743079a0dd479f43838e6a1cb43c980af03e228f46ec84410d1a1d0434285f70bf2272448c8d5b0f3a0eec2ee96b70b8e52e4a9f80150706321c3769359094262dc2e496288943356c39687350f2e1e4c1428dd91c5e12848bc8ab115be36942b6852d1ac237846cb8de3097e0594431452d9ae656bc6338d991bb2121c01c963d10c6097c29644a19bb21cd43a0805b0a02165c2ec84d50d2a311c32f8d611bc2377c6f18daf097e128232fc05b1bb200e46b98c67090e141c22e88c704be31ec7058db1130a381a1c1c68512321cb439a85c72a7e1e4c3cb868d0e1a2992165cd750cbe37e2057c1f1059602bc2d794451d1e0e0a057c2cb03e228f439a86970e861cb43cb87f3079a2b5405785c518051fceac88d92815f1cb439a87970f260b2c0f88a3d0d1a1a5c3a183cd15aa0dd42ee83e313fa02bcb6c99148597376422087410d0a1e7416585db08d761bc23542cb8e6a1a34342872d0f260b2ca5c8bf72f926452165ca3d0fe62b542ee869703e21d0c1e6872d0e6a1e5c3c9868d0bea1a142fb80af0e1a4d2cc8a80b52e2e34a2057c68d0d0a02bc07a88f70596007c9ac8e888fe73e6c51e8ad30e82376422087f294cb17d42fb8d29269512862b884a087075c5c43a41f1947a1cd4342872d158a0e0c5678ad70bba176c3c9879715ba389c9379591299e563c67d8c0901ea600455a847d27a207c45328dc9020e36d2604c68d0d2e1a1438682d3322a02d256ec72d15ae1cd42ed87970f260a142ee8acf070628f456e8a5b2b4205dc0998c030046040460480f530022ad482b847d14ca07c4aca88f894cb38dc6da8a651c65302634686850e1a64540584add959e0e0c51e911d15ba03d41658bf707bd2b7639a872d15ae176c3c985dd07061a34342870d15ba64545fbd4b901692f9e13382611bd92b762e38ad7959e28f46e74ad58d0a61bc39a873b0e5a43ac3c985ef0f2e128c14280f72b220c049278e4a95a759e42f74383947a2b3c51c85db0706356c39a86850e5a1e5c569926f19f52b4e6ad872d0e6a1e5c6018382947328e46b08de5034e36fa567c195158b17340a34ac18e76246453d85af21d529ee39a872d1d1e5c643cb4a3d9bb21cd43a087430e761cb42ef85e30bca30849728797147a0a140bd8a7b01e63e2ca6789e70d2a0c047318e6b1b4e396c6c7853909b2341253dc5e325ca1cb439a87970bbe17943a087430e7628f46108a7b15530c0471c4a7b82f61cb43a087430e76) (q (ReplayFast.packedGroup 6 0x5543bf85ff832a17fa3bfc6bb14f228cc2858fef030304bc0c045ff88360f7c47c85ff017e196a2ffc41b1712455a24cc2090bb21d6ca0788030b6e17fc1e4849919f22ed464b8c690e87080c7f544998e861dfa1e4c00b0dbe0f6c35d8507053a410c7e5841f2de60f2450789ff09311d0e1f18743126642e48df8203201d1dfe5eb8d33196e32143a18923283510265d1840917211d0e9eb939318f917fe2ec86df0eb6503c1ed8803258205543a185ff17f233e45da8c9719e21acc3b9c74b2d5917fe2db85ff200650423a1c00b0d765c5c4c8938e8bff002c36f8bd71a6632dc0a2820307e23ffc7fd8ffd200212fc1dc83d1083e3a4ca6798e914ae02cc04a982f24660c3224cc10d0f390b268289053097e3a72156c10d300908262e3820916da002c15685b7002a030428f95c30efa140c4cd8d4d1a9e32cc4e68cd6855b2db43ad82ad241216dc1648d4d19ea2f4c5238d2e85930ab4005879d0e7a1d6c9048d4f0c36214c5e98d2f0116080c0ca8cd7030a3fa40a28cb2855b0ab43be854d0eb61e7c9088177099a126467d8e42855b153428193c117a6022c0ca87428413171c164854d0a0608242ff85cd05591b1e499869da37e19c6b708b30855b153428185b7169206ec93485d116e21b245af8b45169a61f425584fd1292251473288b5117e239c48484cf09ba0ab496945ff8b8e0b242a68503041217d62e680c08a071d6c3d4877927da133435742098b8e0b242a6875b0412140c2b6879f0efa484426689db1bd639a46e880e7154a01ac6de45038b6e2dc42648b6e8413171c164854d0eb614ac104856d0f3e1df49088177093206542668e6f1bd639547348dd1090e390c71d89a11b791336005817726be433a24cc00b0f56266c99d4209859216dc10481952782106c5c58bd70ee62f5211bcc61049631fa104c5c70eb60b242a685d9278214ac2db877f04120434b6d9805046e2f9469e8cbb040653c211bc2371b462f5a11bc00b25465aac086947f0eb61eac1f293a9083e0f0c37596830e8e57f43bd80810932095c3cd830d0736240c18a968f1ce226ac5ee42099aa24f04a74893b11ce08245c58bd68413002c3a287ab0bb2107c1db87470ef601bc11b82090c7a26643cd837518ea4d1c4548a62846f1b1c6a5420980161eac3a3877b0dd61a943a293c10de61bc494e831501d20c9c60997170bea08dc281802b005213346c590d9236a26b41048cfe899b002c86796290bfe1a7472b94cf0ce2133467f4237a6861e6c1f18131151208dc941477f80161d6c2a687ab0bb24f0429585b70efe0434b5592a30a365b6cc028d8d000e1a145ea8da31ae24ea420f83c322d65a0c3a3848d2bfa1dec040849900de095c64c8f1304ca33fc0b4815f200d1dfe005875b0a9a1eac2ec93c10a5616dc3a2868517aa2efc5c597af106234e430384f5083e0edc307830512621d1c72b8d8b0ef61e1c03784cd141a33fa3a2d395288e043c9a187e685930b242e985c70eb6482416480c10f3a1cdc3c985d10c7a2d245b88b5f168a2d34c3e928f2e790f1683f90c11ec21dfc7ea42c98016171c3ad920911da1e7439b87930e7a624c42985230a56002c31e8af712e660146d193a92db6065442d8501050a2d2439b87450fa62dc4955896f078a0b246fe49738a0234e4bd78a7f11ba203c4b98127292a3e1a4b9cfa91f2606f47c1496fa5562c323e9c7cb0d9217644b9851b300a001c4e88d8d1ae21f4c4a488e71f562d14585850312dd25ce69c8bbf17165ebc41894cf09ea5164aca860f1cae374c4b7c32719fd25ae90588f7801603bc7a242c9850a509c164922083a30fc40e848ed8b8e1e74476800b0a461cdc39e875b0b6e624c3c988530c7a24645ea86a529d224ec47388f69233218c0ca851b300a0bb41dd8da291ef2f5c2e78bb52e7a2f02476c8ed0b8d23d6a908ba08ee71f2c3b994e891db1e7439b873d0eb64824c4987930bf623b2264d4e9126646fc96e987d099123b63e585230b6e1a145ea872d0a366014176886fa736368a342d4e90d0a24cc8df92dd30fa1dc45d0486380262146a678bbe817f02d462e8079017d212694698d321151fce1a2839d10dd1dce49991bf1d821dca342d4e9126646fc34247738d9255343b9928a8f8f3ddc67580128ee71dbc5d0474388362e2a3a0c00b0f0e0dea39fd2912e7902fea6780b3016a0c2401280be8e775c5c790473580262474a67852c8e5b004c303d4cf0c0d1a5e53683ed15dd1a563a697ac8d1b2f0c27e8bba8d0b0fe4c50465f883e3cf2303cbbf02a65d3c0aa4603883e0f222fdc00b0f1a214a2fbc00b0ad65df22facc9b18da2ef46808d03317e2d2a296c3e513d113fe24784fe847708ecb1240ff8d9a03fa283c6bb0e7d10de04a843684a31b9c1284005890e0012250c56d1f5d0ace0b482b288d700dc52544198f5623d21e6c7732dc90dce3978602863703744e742d989063282165c1af159509362418aaa81ff0fa493540af880a2a7a02dc1df27a1002e165800b00b602bc39d85df21d60932005c2cb05b21cec875800b0d0a03fa16cc5df00b5002e00582cb8bc6016a005d2e500b6002c39a872d15a21e5a005d2e50e6a1cb43cb805b05b203e439a872d02f6415c16588f706ea002a16cd2e50e6a1cb43cb83cd00b602bc2fb85fb142e48c471782d906b6) (ReplayFast.packedGroup 6 0x156c2e988530412157400985d3032a14ac4b98af68413002c036854b03521ea400984410b6e1de49f685cf0d5e42742e9896f1336437431e849f0d0e0e6c1a183552d4e0d5c1c186dd1be628440a083e5076e0f04b0280d104121a7c37d86bb160a0c5c4f1435794d62bdc1ab8b2b080e08221abc0b9168a12ac4ab84fd116222ec26e420996564f345a741a98b8e004c5b7801303522dc42db8b3d139a2cc20d4c20900da156c00984410b6e17442e6868716e206a4a078b5f16622d345b583f313ca1194586840f22f906a65a28b6d16be2d340d4987c841301b40098b6f0ab6152c2db87ab078a06245b884c90706503c51284f081871a2c34987068027171c06185d30186172c00940939ad25b9a009c06d0186004c005820900da156c2a5855d0186024c1e584090fae266c1ab44098f9e024e2e7855d01261cb422e8a8a8127156c2a5855d0136002cb55877927da1abc84e96b713363e64b4090552cea024c5f48ecc8797002c36e87a913465f2452b8a2b0165082603680c30412004e0ca85cf0aba1cb400587a900263ddc21b83df0ad61f643748b8912390d5e00587d707950826005806d0186156c2a5855d0f5211042db87790d5e266c86e953106ae0504104800b0ef2266c3d486dd0f9e63a41e5c09b1d0a2a8a104c919176a08241e5895717a50f2e45a893b27ae2e62104c5cf178106a6936895681870f2c03681a9018608221e2c54b0ab606242ec42098b8e17d4295855d0a96156c39080130f8e0624a67841b0bb20f14c1090e081870f2c2fa80c300da10242e387ab0a96156c10444098812171a22ec68d17c110263d585f508110f2e0d4806d097611740d4806d0b8e1eac2fa855d08ea17241e580131eee1f1c0598437145617da23ac5d908ea004a22ec1a900da117425dc3df1eee196c2ae887488bb06a4061806d0b8e17d43d585b70aba152c2ad81890a061f1c5f18b85064a3cda0d4c5f5018601b42e3854b0ab6276c0ca81a908ba08260c485d9144a082222ec5f513b6171c204c55b0a9616dc0c4850317ad06a62fa92a32d5606544ed806d0b8e156c2a5855d01865b7420486ed0bea0624a07806f0bb24b148fc84d5144a1404a8484570f3611f4aaf8e570976322c0d4860f04ca1172281cbd30d0a2f52204d6dd0bea276c0c485d905da4ea494283e300164ea41df92c52dba5aac4ed834f13361dec8fc850308121bac283879b0752557cb74450780162aec86788868a072ef45c28609179911d600586df299e5f2452b908f1181082635d82090a164a8c22b4209a232141cb8b86028313002c2e4877d24220bcc42984750b2d030e0368189037608240ca80c28413002c10181bb0f5642e42e3854b0ab6082443187350e5a0edc4ee4209840642e40c193e507f20fc465b418980da15742e340c388361cd2036c06d16de01b406182090b8e16dc2e785cb10061d6c9f6940f0c7a2dac5af8b4d16d206244f6406d80da140c061450f8e4a0f32281c5c70ba6172c35785032a62148c2a6891917a9026e00587a90f1501b606182090b8e174c36e87a90b6e1d6c9f686af281e18f433285fb0a06148c2a68919013601b45da409b832a3ddc3e396d907bd01b6358839b10061f3c2e785d30b964274036809b1722143c3db93930e322f2c5ec918d1749143e49d930117a2269c5d145038a061e7204dc5cf0ba62f02036c00b0d620e6c1f287a10dba1ea4101850f095617fc05c86d90cbe1edc9c9871500da302c35d903313460a74ab6809b216660049d48fb48cbf080c49d893f10be4c043f4977f08520c54b6c8bf1134e30322ffc5ff2726313a2ffc93b260231244f68c508a1f1ac461e850f0f6e4e4c38c8d13279a327a287c203127624fc42f87e92efe10a45fe83152065030e2e380c3041216dc5b7880330561d6ca078b710f6a24cc8df92ef16d513e652692b1169d13c6c158b710f6a1f8c4a292ef15f25b8c5b040c38bea030a24cc6b70e15106670b9050879361dc49d433da85a0cf442243ab8d760a7420c432f9eee118c32d4249a58a368a061c20907b6030c3be85c72632624c3ad851f03331334ae140c38b8e002c10480c3032a06641ed85d90dbe092435d8a791f9613c4b888bd5083a213c55b93c11501092640183df065e0eac5f28b9b17762f6c5c18bad07da09221d5c7d3083623e2197d2c102aa106c47c8bd48187030c2e3412f888e119486140c3801608241ed85d901861aec14f812f2e2e0f22097c12f2582064a061c2090bb2030c2ff812f8dbe1d6ca0796ab254604bc91a879d0e6e148c4ff9319300a58a4c17412f8f364f6cb14810d300a13e2061c2090bb206641ed92c1069e05543bf93950186197c5ea40c38dbe1d6ca0783db054612641d5879b27b6030c332812f065e40ea1d5c75b281e0eac1ba879d0e6e148498c90572c52143a061c00b07b61e6c9ed86fb025e030c50a465f8016107c32f8ab70d1613c23bfd2c10bb21d6ca0792a32db6064c28d8097305e58a43cd93190e6e1e741ba8bd519ee080c85941998332171a3a2ccef0a722eca2ffc00b07c60f6c1e593950e8a1f9c551814131d1126600594cf14ae02cc3878f7f06190f2e34989df0795066610484990efe0f740ca85d907b6106c3e988f90bfe002c36f86bb14f23f2c14f9711171206623e9d3c113b21e723bfc5d92582)))) (q (q (ReplayFast.packedGroup 6 0x2f3c43986bd0ebe0b5c42f942f2efe2e420dcc5c504f604dc0da85b70372080c104812b19ea325c19283f128720e744388899085104ae091827b026e481ca1f882d1056217c438977f2872309c657812b285d082610187a7190231a46308325014a0fc448c87bf27ca060ca178339183e3abc30c878b0dc608da0dccbed17e20fc43f941b5978a16dc68e8c0119d231c419280a5040606d40c1942f0672328c757839d016a050485141b5814a06d441688b52526173c682412b8d7a1d7c16b408b91da022c0dc820915ee2cf45b8823f27f62c6c26b8b6b0eda04ac1978b0c847f2cf42028b0509ae2dac5988a87256108262e2820917ae2ea45e287a3047e4fec5cc8755068e0fb426b8bd10be61db4141888b10e232244ae85190736215c5e44283895e4fec5cc86b90f4e28fcaee828717224464370832d27e2218c14997cb05a908fe5d48b81051a135c5e88891174508260ca85c5041208fc9fd8283030a1014101904f083a0cbe2ee91188507332c63282030246332c63287550f4e1d5c26b8cd505061df46678a4927b23232141cccb197a1a1493f91dd149e334a11fc5c50412404435c8cbd17ea0fe410180a51d7a430480597c8841316dc66d8d211bce08fc1558209307108fe67c8c1304060a0a104c3470246080c1f5958a837323b404585c52a8209ec0dc820915ee2c1458d8b55168a135c1198b6b16d20fe46b28c4b25610826476808b037209ecaa0832f047e31a40918755176a31a45fc84d7041233cc67883f9256208a44a489470f5e21c4a008a5306d108fe13d95410b8a12a45cc8b81240e2f3c119c65d007643943cd82331a5208fa254c5b70372135c13d84a90246133c90382091a7e0fe410192b1143e50fa267c4d7181a0fe4958894710e250e45f844a9aa821ae43d384d718fe0fe4101876d17da1ad405292b11d6625244a28c1f116a20a433c86e1287e12a43c58eb909a10cbe47685c519d223b413d95410b8a16dc5e28c7118020fe435c84d71a361db435a80a525623acc4a48c45116a19e437084a9099e13ec651868905160d141ce863d12e234620dcc5c50b6e06e45b842d7a5465aacb7741b984f655040dc8bc7177a2e745c2920717ba0826512885d0bb106e61018d21190a06dc09181b9105621c4104408b91da022c16b832f0d2e23b457b85c5032a1e9c5a28b6d167a2d5444d8b0527f62c6c33a8b5f0eae215c2ee85c90e422d341aac4fd1a710d36101978c865f0b5c0ca85c50f4e0cbc5da8ba917a62f1444d83ed17024fec5cc867517921d5c3be834d12fd0cbe1fc97c685af2dc42e2819505ae33141aa8bbc85af2f5c2db82031a42336c6f383eb270e60e415ac3470246562a141c3eb270d022e04588ed056a0a0a15ccb0116265af459442b58b8a09ec09b8b6d160a0abe58d96bd16610a0e5b8808b91da022c2e287a704f604dc14187bd19f22ed467a8ce918d22fe41018123113e3ea43b5868485071714141827b87aa09ea141c1372826171415a413787a65afc15c408b855e23b42e282d707a60f540458bd317322e04b5e8ba28117171416b83d50f7a0f4c3df87a70116080c1fc90c127520ee4141832f2b424c9409b8bbf00ee008c27b80cc865f3ea43e381231e6e0c945f642838406300444f80a5064a1dac75e828321550b5eb5f827b05720cbcb6e861684f75afc360829d288647444e9807904f60b5a15cd20512110ad6345943d1eee14bc17642af91da17142db8bd71a42353c10182af0d820a74a2193fb07aa4744a1e920521765e92157c6a7036e304c192891907a6321409192070372351441688b510be0ae415a8223055e1104bc349199d6231748524909932e2272393c7271eed23e6951862891db177400946a38d46486a1aac20306a9230632a8f6a9163008c9a648a98ece15aa191cb6716762d4c1918b76860f4b1c1838302910f51ac5b5458b81e24cc2005c00b0b150a7e005829e90c7002c528485b801652f237dc00b0df5166e005859a90ab002c4d1403d801600f20c3c00b030d214e005933a909f002c86748318016438a200c00b08011fc60059042811f002c04747d980163e623ebc00b2e211f4e0058f7a8233002c08c478b80165df23bfc00b29a51d1e0058ed888d3002c23441e180160782181c00b06051cd60058aae8e5b002c53742fb80160bea090c00b0241052600581488e43002c42944f7801613da38fc00b136d0afe00582be8e2b002c497470b8016270a34fc00b31d10e1e00583868d1b002cb9646858016215233cc00b25990276005809c8cbf002cbce465b80165aca2afc00b0abd0266005809886f7002c1bd460f8016266a304c00b2be9139600584e485eb002c17a4603801658022ffc00b292d0de6005837886db002c1b645f7801657e22c6c00b2bfd15ae005954e8ab7002c2c6454b80165342283c00b2911140e00587f089e3002c877405d80160172264c00b245d12ee0059242893f002c4c8447580161a7a22ec00b0e8d10de352982c88135e6466544079a3a5cac622409ba83e026a1fec9a7049618f45108a588797600c9c993c3267235046408a1b181d0f1620289c70e9a19cc33c871e8783080c49e43839a3238ac68d4357869e4e54b5f899686ab379c82c4209a87232da0d4cfeb196901b61fe97f08027171c0d485cb001606a435787a900da) (ReplayFast.packedGroup 6 0x62608e85e50e1d047608e85cb19f2195467986cf0eda17345da818919d22d1419882d319ed0cc62e583310b523aac2ef812e86d31ac40cccb590f6d05b60ed8140823b217433281891a46195431e85cb07b61a5c2e485cd023a177c755926902da35446a298b51a4105b631e819906d205b468498b51a1d0da66a498b51a7d05b636a876d02da2da45e78d4305a70fe451441999a3e0e0c5e2416d8d5a1db42f986d5095618f43a8921b088e23ac61c91bf11d2241c95887330c4a0a1c1f284d9048e3d9455c92d70e0223da08ec3310b52084c2e4869703120cc433286550c7a21742e5877d0b520f6c27d85130bba0ffc755926902da0474377845f25f2216c143819905a6352c6a88d451a221b4435887e085a70b4c68486a31a150b4e25586d509b622f4984927d318e1ccc69f41999a363484682876d05a50476691811d2f6a347c5ac836882db177475583310cce282c2d486650efa1a5c42e81891a4619542e5917902da1d24bda83691a3d06263be85a907b61d6cc49851f0312147c3ad877d03311a5e2d483db0b6e13e43ad851f26d206262e6818889f316dc7558300866329742e5885d0c7a2294563865506620f945568ab3150a62bc958433189f217344d2804d00960cc227cc5a9009a014437785cd00ce48b2191c4f90645004e00985ee858f03d416346858b524c1a336c4c10ff5197e29b859c8c8b408c79190248c5342e4b659079258a39c230cc5a90081185e273966280335cbc2e580188c0f06545df4605a4a217944fa87068ae7177c2ed88ec8adf15cc2b7903c8a5f152c0aa4445ad763ecc22245278efa183a1b1c89b06c514963a598c88a3b1a9cb9e4443868e0fb4364839d12c228d42218895317111a623480c08a070c945fc43638d921aa414688d5064a249c4b1842b0dee10bc134848f02ce1faa116d4152a7e0f4c35e95e52e0a0d5a109c09b0bdd050e20587710f421d3c1a2839d09ee4ffc9c088c30f621ecc335866d2516110c4a3894d028621c443e8c890fd251841b198eb2d3e47a41338213045a14c440a876489ef0e743a795d9085619aca948896899f475c3f188d31fe10e063be875b0a3e117215bc93f0fd224ec42f82b7070210aa184c3090527191414944a9802a2b14aa085f488d300543e4814686171cac39e856485270c2c149446781ba136423344299bce336a20ec67d06191066b0a91628813176c04d43fd87ce5d7a1d8d41f0fb10dae04d85af0f5a171a1b4cd211a3633a4367876d0d6254aa127c6d707ee093a1aac6bb09750d2e1f583f119190cfe1f8941b2ebe21ec65e87e30f710cbe491915085af248443d42c99102506a15ac34507e61dc44a48947260221f48a883fd048e0cfa14ac0df115d0a4e61483e718650a4635886ab19e10a0e88c865b262e4c5213dc6b30d622fe2119d3e1256a1dc46584209adc232320dcc63d2e7906d650d8c78826f1df4292860e8137026c2e9812f813623b42e2812f026e2dc42e88b4d0daa2d545a281b5167a299c26b85cd16d62d7c2f997d50522252458d97e9307506d659887710f462d54aa08b1b0eaa135c2e6941504662dac5af8b0516d217cc28c8710826f026c476812f002a5504562412f813606ec47685c5026e2dc45b68b4516aa2cc43b8812f167a299c1a496e11136251c4a28b0510e221f48eb93fb163628d49398755073a19d4a06829506c60564413412f9662505458296bd025e2c6a0cecd672eb104de04d88ed158a0054097d7eb03ea2272095cd651665026e47685c502562d54045809b026e172c5af851915ee2d1435c86dd032a1e9c2db87570ef21f3c50887930c361d042ee8b692f6e18f4a98870d1af2140c3a2412b811623b404d81950b8a1e9c2db812f197a2ed4674818507d6080c1a682b50f7a31a409587790f26186c3a08418825f23b4045809b026e17140978bc50b962f243ab84d70ef2173c508879317a22f045e7863d13da1d4435684470c0904be47687a70116026c09b86b9033a06540978185040606d2097c8ed0116026c0ca81370372171410185cb199e1ae436e875709ae1de42e78a110f263354a568cc719a65edc09741b98b8a10220dac6b90dba17142ee8a112f6e0b220cec6dd10aa5f2209bc13716da2d1457b81950f4e1d5c2e7861b169a1c842ee8354826f065409b8cbd2f322ed209bc13717a62ea42e28bc50f4a06543d385cb17461d5c3bc85cf0f26186c3a08bc907ce2f0428c87770bba13f4896819d07623a345cc92370f7e4fec3c54137832a080cbcb85c5040606543d38c8d0b96333c0a287570b961de43c9861b0e821c84303852682571de43c9861b06d611a204dc8ed0116171413d81370372026c2e5812b161a2d145aa8b0516362cc4144831711120a945b4834b16d504ae13d813702562f145da8b8117322e8c5c8977f1f6650e2095c27b0d721b74be481370b6e06d40958c69192e08fc676412b84f604dc0da8203041204ac5f88c05047f50e428e941a8413080c5f68c61183e31dc18b80a5028a3a4cc518eae836b30046748c711946311468b977f283621e442c409b837209ec0da8af716da359c04d41b9928650bc3df92a30b9e18a432f409b84f60ce42e281370eae1de42e7861b0f26050479f80d102e2172c5df809b0e3506d62e2827b026e06d40dc8bb517022e645d192072872)) (q (ReplayFast.packedGroup 6 0x7ac80c913b02d20e0c0cb81ad019a07d40f98f4d01b2082c41e880f00363f04afb90cc879307ac80c913b02d20e0c0cb81ad019a08044aa85ef2d0e3d3406c820b107a2104655880f00363f040bb95f7120643a4ae59141108603dc76b89e1184507ae89d8383032e06b40668e23018e639c895856d07921d74570855b226a120c390913b035a03340f58f4d01b20aca1e4c1ef15d5005e07380d92272005c7a6438386b6065c1c183c92032044c1e685a92fdd0f360cb83c9203248d47e081ad227e033489d853731ce23ec0f78af4879344ac0cb92351f8206b40668103079224b4ad8856d07260504694910513d605fc89d86770c4e44d489891c52ab647e21e4cfc102c206b489f80cd07910e0e0cb835b246a3f040b081ad227e0334063901907060f2640d8819101e20eca4a8a690a6e44e42f0913a870703341ad8197018e40641f292351f820e6c89f8e211c3a24b4ad88777070614c4c3d889708550e0e0cb80cd246a3f04063901902c206b4a4a880f107a29a489c96871e9a03641054197832e08048de93a903ea065a0d6c2010e4644fc0d09069224a57dc0d68ed7032e0eec76940cd840203346e98af3145e44921b4c48d0902121c89d91352262070627a857f0d0d03360dd8347227607042b68591226a4f447e08035067e120c024833b019a58f219fc0e701be036489c8ed72ade3d32066c3470382164c066911b141a09c457391410c221e5a066c0cd1ca5070606681bb02a9045e2448483226244d421a9482819b0d1c0dd82010056008c080810b02263cdc83481bf03823d34895833f019a13b427a9139226a012408b953102a63f0489d807f00ee032c1828a0d2bd614ac22a986c822f44ec246810b1f8204040158e230ada164caaa854b0a5661b43ac845a819b044c83481bf1e9a08040858f371f82045c08a8101004600ac1a3913b0376388c066807b00ee03c489c848d02a615b42c995550a5661b40d98458868f06ec434433f81aa039c06684ed22710cee0ad816120324f447e0429f8d760a7a198c3310bca44e2198c07f00fa05bc80c817d227605d47e0817b02ae03cc7a68359091a0cc489a8aed0ae23f24a348e02866344ec7e083310a5651dcc364331891a0d6488d9019065e43a41988fbb06b6449491182cd11a10cc640b88e314fd0cbe081949906be619a16bc1dd24310b260ac81031c0a049c12e881719c6238c66e9130850b0a144f342b5a99e3b5a148c02b116508de35c86788467144cab6421391fe0eecb8441898dba1de493f85e1051505263a6811d02921de42e98df30b9e0f940c48213046633b454c8c771a0e333c35884ab14220d1c19d8d2b1b0e31244c38c04846708cc63283fd18c108ce28c83e50e9a14ac3d08a49082e08cc1fe8a2d142208dc1b48c96846f24e4499973b23da53dc65888c117e108ce5d4833f1919084e3a6852b0f421eb42a285b918d233b452e8cbd0a3228441a38cf10be2325c0c7c777059106262e9852b0f421eb408e81890a8a16e46348ced14ba325c28c8a110eee506c16b8cf083131de46f9841107ca173c2e9874d0a5604740c48a232dfe117c1098519031e307c6378b9918c231a425586d901721ddc0a284e111b215e20c7c2910f421edc49d8939117e21f40c7941b192e08cc613418f979e063c5d14233a836327425586d927bd084e6768bc91a0e312469584ab0db202e41e4939283131d340c48ced1a5a31dc6248ca70d621dd4125832f0f6d062628c8189183e08dc6378c7f1732318436c8465028a0f320c4c5190e9a1e840c4821312721ee49c98a5d142233c2109c34510fa5ceca0d8bd083132e8c64b8c9d1962309c3dc84ab08ca1b4405c83c882931d343d0811d2eca613467c8c850d621edc49c81491a9650cc65b414999f21ac45638c850db61dec30a8d45088e256c5b8411d8b5204743cd80250b9a17940bd96fb0e1d00962d4811d0efa1e7c3978d25042605242e680250b521df408e879f0e5e34943cd875d0e920bcc42e85cb0a22144cbc785dd03121ac4c5681f70b725ed48c48233249e094420f41f7978a31c40a18ca2831316a408e879f029217342e480250eba0bcc7cb885d17aa350c68f8cb51a1e320c9e98949056a1ebc62a8d651ed630420a4c5c9004a16a43be811d0f3e1cbc692875d05e63e5c42e85cb013617bc27d8d511a4216e46888d45137e22d449d8368804b172c67c85a90efa04743cf872f1a4a1d243cd8f9710ba172c1ed81890b92009438785110a26026c2e681490b2e2ed40fb841f01a2368a0fbd8ff0e1e0bcc3708f6b03ee493c19888650706162ca2c83011da90e0e9898bbf2736547c76783012e122bc2198c617004e00b4066943483ef09dc128830d0c2e009c259414982e205240fb8633066100960c485a90efa04743cf872f1a4a1e6c7cb8281004a05c45058012804b04743cf872f0b521df42e68597062a06242e483db0c4a21942378025247a0e0c41882f10ad6463c55b8bb4870716a43be811d0f3e1cbc692879b07361d747cb885d0bde551c1b586bb198633f4635990917f5009608e879f0e5e1df42d485970b923494398879b1f2e0f6c00982810a260e0c3b3918f096a0f3c012925c8c4b04743cf85cd0e923e5c42e83308707144c45441898b5204743cf879b03121d74574433199ee2ed467982912095) (q (ReplayFast.packedGroup 6 0x170c1af822f098a275a02fc0cd0415014640b88e310261ffc2cc8005227e000480c91390bde1234260816f0cbe2564007c56d1bfd001602f8001203201342cc85df0135000e08981d7274d00060018001000a177489c400580e644ec246800f1e9a001400190ab019a000404d805114b644d429585711016355a039c0030bb60002007d4cf0096001400180011dae01cc0078f3080e7012c00280032156039c0ad80cd0002082c41d883d103232ac039962322621574b129135000642ac0668001055a176c834909b227501ce0018001011241a4007d60f0135001600190ab01ce00042db815b019a388470e8fc10206001476b8ea70416496c41d883d1082305c40c8cab101e228c456957b2b62006c28c8777068a61ec3aa87f50fee244c46680731e9a012c04d85990a7a121c25f82db2c4602b42d58509001e1aa47e2975080e759344cf9619010e12dc26191ff014d00160018001000a017e2ed913a800b3f0400190ab01ce03340008599091a533c04d8f4d00a244d457690948007177c2f2913900060d647a382b48007179402f913f0bc644ec1128fc1000644e48348005226a0214295807301d6065c76b81a7011202a43fe8c7b1309065e295817501e604e465293fb1c4903ae2608f8b1dad0216246815f20d2041c09d8d570376380c04284c105690216246859d11ba32ac71f84d528e65f3c76b80850103069c05440058bca017c89f85e3227608947e08003000a44c489c848d20d2041c09d80810476355c0dd8e0309ea58fcbe78ed7010a0e0a040c5e500be44fc2f1913b044a3f040018005226244e4246815f20d21ff43fc8c7b182e16740398196800b44e4246815f20d2041c09d85350c5e355c2ce800f0866380c46e91352c7e32ac76b8f47034e5822001d139091a057c834856d0ae244d40018ed71e8e069c04484c101521fe44008c171196065c28285092262135429a88f3000a10c4b589140800715c489a856d02ea41a409d80f32c7e3d341ac8e03000612f405a80eb2261000e2b891350ada12340af8175008a000c26a8687226214d404089e7228218e4874822704e2099488d910506ee1654ac64227808a057c01c84ac8103020412e847308623072112d13f044e089211dc52b2c49089602f9069227e06940ac81070bca44e4093880d1026305c3ff85e322761234aaa856d0ae244d40cb9131097a256476b80f32c7e0d6419882c8832f57043438f4d06b21354af640eb99c6194c11d405f8bbe44fc2f29139044a3d3412080eb2262065c7e095812922153c89d902900be21fc9518ed709820c6c89a84932bf9065e2ef913f0bca44e41128f4d048205640818197002d089612085e5227203b40ec94cf273a3b5c26a96611e8e3f040ac8103052a44d42408225098206bc2829781024d0a5627a939c848314acac08fc10bbe44fc113c5370317178c89d40eb8882062c075986d0bd229d2075c18b1f82040c0ac85e52272090407594cf1dae0b2c112c5df227d03ae2f2913903163f040ac8103048203ac2438039008a0d642828063118e231412e881111423eec227844906b6089c00790e929760892120c4d5273a3d342ef913f032e089676b833105ad065e0d7942b2c9d062e2f2913901d6110402281752b020434c35852b0eba177c2f181dd0ed244ec9b4887f2d5614840af98051dae3d341ac831b226a062c26a847300f659820c5c4870072141403188c7118a09744508cab089e5e842fe82250556090487440eb897e005ea348ed6800342ac00085e101d644ec89880170675000600085ee81d742ac0ad81ad019a44fc2f0913b0a6a03ac7a680d9041620fc63d8cdc81d7178489d90ab2d0e41a40cb82b4800342ac15490ab019a060c855815b227e06b42f0913914d220ec412906901ce19b476b8841008a062c0008f4d009603ac1b4925f04ba27ea08cd4cf1e9901ce295913f227614d489895a120320a5489d913f0ada17242e68017227217bc24681192b0244d4834810700e6206c40f8cab08ce3d34be79473010a3b5c7a38383834e588214ac1bb052a4f4480c4295819a42acac081bb0276380c2e48c632f9d04662f29139091a164480c856d227e0a5408c8fc0852b14dc83341198bca44e42468591203216242c785cd0ada388c0ba805f20d2386c295958d0b1e1d741bc405f823261aa00bc5cd0b9215b42f290ab035a005c02f811720322a9415440178bca42ac066913f052a3b5ca3980171e9a3f0406c95ce852b17948558169035a033489f80df032e0a5410590690a5620f4b438cab1e9a59346bf935b2f1d005e0d6801728e641a47a680d9154a01ac80c433ba27e005c83481eb226a120c2b88e3b19da14ac2dc978f26b634c2154c01720d1065e89f8169019a06b406f820b107a065c898880f10762064a2b8fc100d640640838aa52ba615b489a81eb89ce1a1a0cbc4890a6a57ba00bc19703d60f340cb81ad070607ac1548017018e4064066833b0036203c41e8a690bc244e200bc33b019a2bac0bf912b219a57dc7e083c931ce4064419801b0726203c882883d04ee005c10542a983d60e0c0cb81ad227e0334af081f50bc207cc80c91391e9a056c534883d1956203c714801b1dae3f0476995f715b64e6415443cd9f8216bcb8c43c98eba388c2b68e152032031c2be858722562b8422e41eb8792) (ReplayFast.packedGroup 6 0x173c2e58d0501a6345a14dc4af1a3907de186809f188a31c400a8bc50406150c81b41d596aa0754690809f188a0d5c00a829b03ee347468f831f07aa045a1abc1d51a42027c62283d307a2347c60092c9061b1dc4651429b83aa348404f8c45002a07dc68f83d509ae300468d876d1d6633a20eacb5503aa172c68b41d59946173c68285d3178a027c62280d318e20f4460081d5108a21ac41b4137833a045a069c09f188a0754a0d887d1069027e04f909d1a41027e5aa809f178a0054b8283d3178a2d5406085cd1789027e65181bb16aa034c68e830d2d7e1dc4101889f2dc230044a48945129a239c3f187e919d20e5435397171436060c68c94f31a2e04dc04f829b0d82149468f430d8ee206ec44f8c0107aa0f440fb8d1e81a72d54069874318e1034e06981bb07a60f4468f8c01004a1acc3b98d1881a706ec3e58b55061a0d3c9ca8183040612bc68f802506ae53cc22c80d31a2d1166086899d073624f2186c1bb03ee12bc68f429b89761c7c3738d051a3618fcb9e40d38dc25b441a7875d05461eac35d8355065a4fd4b60829b01a60b2cb09845d0f060c32202c3af037610140c2819520fd0e566388015073a5a7c5e24025978a1eb465181f70ee200946658461069230048d38b552fca346a012c1f70eba328c3b88bc507f2286c60084672a425e8c4a3894d0e2e1c6443e930b0fd20e5468d80251a2e051497585790c42119499a8458804b0fe4237839b004a10bc192811d1a3900963be8201004a16a468e87990c7a4cd2237c3f9072210b468e820100490e56373970d25521dec123860f072a4bac1cd8d170af6447a233c6c50d921b3c68e8d1b1372193cb12963a88c3347c832823b0d9211666828a251a39113665192bd18891076499896119450bce349868b01e213c20e8c77d03a20bca204d38f2e2e1d743d486bb013a1d1a1ffc4cd0a7d074628f875b2422133447d401f803e07420cbc01f032d02b600f80ac8027007c00943fd803e18121e6c01f0ae504de00f8136825f007c097408b803e022a1e4c01f0811026e00f809a86d7007c1b543ab803e0eaa1d0c01f07fd0e0e00f8ad0841b007c1064373803e280a1b4c01f30010aee00f82ba86cb007c82b4363803e3fba19ac01f06690d6600f8e4c86a7007c519433f803e0dca19dc01f12a50ce600f85688663007c421431d803e2852173c01f14150b6e00f95de85af007c50242cb803e27fa164c01f13f50ad600f89f6855b007c4f941b9803e24a20d9c01f13e1034e00f89ee8107007c927402f803e00ba033c083003f260c033801f002a17d456281f52fd5019e4c1801f002a17d444e8ac480971a9c0dc401f803e2692010cf671d9e0eec069401f80ce007c01081bb0326012a034c7e70365019e03480672c6d00fe209803e85531b247ca4295a2220e3c8a2405182ba014213cd18109b245f2026c6e10839012e026804b177d090619c8215000108ee36a9064845f07ec39042278c3208963bc93f8835b1de4a0b40b9817206b210ac31f1619075e28c824b0da617cc1a487a521321c74299888d11160e841d1831d260232244d392ad0ea2118432641d18eba0d4c22e41adb112211c36584ab09fa13720d5cec5295a1e4a0cbc5df0bb604ba0c5d3950835055e1fc8c90829f430410a907e80e31824038411984060614bbc920d03a1045e19c800081d7169c02040cd8d920fb41b1929c815b1d6c2d889b30ac6417472696648153068455240858e521582039c44d024d017e08181ab30ad0146131838f2361005e2798686801f14ac099400586ca5db2000c00120320014007913b02d242ac0b280171f81003e00280012032388c2f190ab02ce058488d8fc10216003c00285e32156000480c81611f82042c0ab8150801f16942c3857d0bed0016002805121560aa4007913b0bc2001402890ab035a0334007913b227e000480c913901ce19b453485831dae20ec41e8841182e228c456805f09aa01cc0fd81f922563d3457688ab2c2a1a1c16e82e7005a10c48989105097a1564243844b0c821424323914080e713540b9814f28e600acb0a8aec80bf001402890ab035a033489f913914d220ec60b866d1dae039ca2d811880a3003c0c5401783c64f42007c0012032003c0358fc0801f1664002913f0002406408f853700a205c400b90ab0bde1c8c066833f022e496cae78105001d005e000901900a205c4002913f0bca078c89c848d002e41a404295c8802f179489c80012032078c0288005227e14dc55880170b9202a2028c005227e0144a2b906900e6017a054d39d06b101ce00080032031005e00090191b5a15b40eb816f0226001489f85e52ca6172489c939d15da38fc260801680bf001489f8537023e16640009019215617bc391833f022e017cc71883e80a3047c00280012032203c41e805121561c8c19f805e80a3446c0288ed7000a44fc29b881711c659f48a088131096000480c816f01e601cc05484a3140e09e412e827f220a43a4023835f045e56fca2585fd22620aacb4a40a9800240640b78005227e205c4719139091a078c32f80858ada054a039d11b00a23b5c2f29139299e0d62028c005227e14dc40b88e32cfa203c41e88931026212c028807301be17948554073a282128c002913f035e000480c805f215605bc07d8a0704f209fc88290e90b82))))) (q (q (q (ReplayFast.packedGroup 6 0xaac36486ed0f9610bc21582010736490408b80010f361ce43b585af276e4a2c4a487af012603fc15c8b032d7a04aa049c5af037608b420d8da317163a3c04940ff87f20334158863d0d922c6458e876f31a618fc4a38b1f10fa4c2c3bd80ff161a1b9c9bd8b112e16117c0a282470af21c9497540ff87f21b240668b1931a62524354832505120b2c07f86e5162903362e480cc85fb1b2444b88950fc646fcc6a9380819b2d340668b0d0596173457b42cba70a499c42240cd85962bdc9c2894910be239c4a291d7129a1fa406686a90fc60ac431e86c905fa1dc4b5e8f9706ba1a143a4875d2a562c8a17ec7ab1f2e2ce48ea945316222cb41a78714819b0bf44b280cd164d0b2e165830596620bf63649521128a475c72f8b3c8597103c15582b10c7a0bf47cb83e326820b2c2d4976685fb0ac431e875d0d0a0b2e1cd839116610ac635483251f561a7448842a781ce5dba152c5d315ed0a4604d80fd0bdd0896b708b2e825f17ac0974215865a0a64bec418da88a563400941198c7a3e5a05fc52b017e59543e487610b5e1e9c08c818702ea04c439b8290823314ac05f80c5acaa16bc9ad90f8817f02bc18880af023202fc44e8014817f02fc2098b70817f02fc2e291e2817f0f4c00a8b6d07a600541ea80bf0826103c1db8beb164a2c2459d8b0d068a0e74222828916e60a945bb86bd0f4e0e0454740bf854e085411296df213a0f4c00a8b250686063415183d50ec20ac45bb94e516e61af47568453123e02fc01780c51a6a25a2158c3d3002a2cec592839d07aa1b9c52a8b7311e21104541422587a600541ea8240842b0f4c00a83d5035a2c2208cc0af113a005411283d5160a22741588215031a103c1b983d5064a00048dc81310231085615883d5113a005410a81170d922bf4aec8afe856322741ea8015160e2c8459b83f3073a0b2c587840f054e452405f89af26920ac2165c7711c9d0896af280ae83ef5c9cb7d41ad8dda173c1d68619013608940d68d2903ed08ee11d958d01350b0600a8b6c8537197424c41f782823cfc28a817b0bdd06ae2ef83c8831f159427585628033173c00c407f874201fc1b240198356335412887792cde1ea42e580190eb616bc9f686590a5e503c32881f7031e2ea20fbc5af31261d6c2ef85e502f60b6c59f84eb07fd063e1e485ef0a2a03c430340198dd21de4b3787db0356335412885cb0f522ea40c787590aee1944954936d0a5e0c143c980190bc62efa0c7c29b175207dc3a4875d199e063c2f88cd283ef1de48ee81f70bc6177c2f2861b167e0ade079922c83ef1de48ee87a90a5e4db41e481f7167e1784a07861b0a2a62740a080f1056e2efa0fbd47303ee2efa15bd0f30d1a11741b686c32c0e0b4214dc7790fb61ea43ab83ad09ae4db429783c926b61f148ee829b0c1614542f080f10c3631d47c2860715ed0a6e2f78b3f0082533c9d48bbf175506ae0d585cb199d06ae2f987792cde06ac3a4875d0eae1d6c0c7d2b3191a2ea45248c65004a14640c741ab998e15b43bc861f03561ea42978465206a2ea40a28c8c822f1bb41928116847716bca2241f78bfe5f4a0eac6eb065504662d7934481ff0fd47d840d381e21f4a012c02502323482012c09f199610740578d1f01a63474352809f1996243c62288c31a322d542fa802481a7034c0ea8d2081a7174c5e2809f1996034c60080af1a3e328c97e9305127e062418093931a31034e0578d1f01fe027c66586bb03aa348436e85d30b962f143bc80d303ee1d741d883fd16aa0c04bdf41f7815e03fc04f83dc83ab04740578d1f013e332c5aa80c131b62f12057c09f1996046469081d51a3a135c08e8d1b16aa345c0a386cf178a2a4c05786f483ab33a408c8d2101fe027c665889b18021bd41eb8b55002a2f142218ca28233328c2e98bc5013e332c2e5811881ff03fc68f81d52cbd03fe07f829b1802328c04f8ccb051a1e9472f888d111621f408e8d1719d208ec68c85f1136a34842e985cf178a34149dd971f048e1b440fb423b813e332c0c48a251a4208ec682429b81fe027c6658ca3053634844da8a431a325a74638429b813e332c65183e701fe1aec3d485d30b96455c5e284171a2e0cb432d8145220e43b40aa902681ff328c14d8d1d0d4a027c66580ff1a42243c62282990d9226d452189611a3231c448894e681ff0a6c68e82b7188a1b3407f42b7813e332c37496b7082a172c5e28ca30233345c08c8b5481ff1a9404f8ccb07d20c7c26796a510ce244c63880ff0de6091c31e86312e6e3464b578d1a8537347404f8ccb18020c944e58d21022e0c9404f8ccb0dd25adc20a91250b962f1465182fd1202080431441f790ca346a0eac09f1996075469081f71a3e3c446748c0111360a6a0fbc5b7013e332c4e68ca283ab027c66585d3178a034c68f83ad16aa06541a640d38bbe0daa04fcb5501a607dc9fd809f188a07540fb84af1a3a0c7c08b41f781a60d3c0ea809f188a347c0fb8c01062e0a2435982c11a420fdc96482b70e261ec2160cd1f1802027c622828901a60d3c0ea87ab0ef20e1c11182c119d108d636e840883ef034c0ea971712da08d450d8d19271e347c04f88c3127e1fa40fb8d210ef2104c3078bc50596101c36e835483ef034c50d8d191a3e230c49991bf013e1132069cca303ee348400a8bc518e2) (ReplayFast.packedGroup 6 0x82c5ff883b107e305c56185e122e2459c252827f2be2019c2138f5d01de4492112c1fb2bc241e410b8fcf2172058401a817303b2039c0a68ec7041620ec4208c170bc21e448b391712be2253c430826f1eba0974888912514ee0be4b45421783b255720fdc1d92aba45ac24190b902d201240ec80e7029a3f3c0ef98e720f23b1c105883d101e515c0f740aba28a09a405541dfa2d63f3c0ef853703df026c8b741dfa17200d48a28427224a05a467f914504c609a488890f7042e497449a41d9a172039c0a6856d0b0616442c9916b22c605a402484831aa63f3c01a81d9228a077c2cf859d11ba0e94acb40ab815643da0efc52b218a5e920ecc58322d616448b18483217215b4073814d044a05342b685830b22458c8b584831aa6026c7e7916b22de14dcaaa81012699039e07380df01b2459c772956f1eb905360a693d100a607bc0fd93c9158905367bb82ed03de365209dd55d1f9d04d624682b12906459a092d4cf1eb902ae8a28e4304c609b41389111224a0bec8b840758092001cae0916280d702ac0358074815717848b3848f0f2245c203ac075204d01ae72181732bc2160c83c85e30bb642e48b780ab034201ac7e78161024a1e243c7877e824b3f3c01b8223228a2ffc1bf82692ba2257c9d24075806e088c24e85e3217202ac721813b008a056c2f0807522ce05e42ed916f0242049483c810d087204d48a2875d271609a43ca9635237a3c0c738412582b6011401b81bd0cda58d4772825d04ce019c07a912482430684a43907880eb178c03a810b8792187203acfcf0bc2459c24e85e32172056c02280370156390c085879122e2151c3c4878f04d601d4153845508ba204c0e281bd0036455c83c835b07863a8a085cfcf044645145ff9499143102ae07380598bc2459a023c6e105ea1c22004d1671dca05ec07c88a7001245c414283590676458c8ae916b097e0aa429a800f8bbe45ba004c8a71012459c77280e31c8606e423e817b0502002487b82b3008e45ac7e795cb204e042c090812522ae41e4007915d0926458cb088f5d03be4d32007c8a7097e1804007844e80133b948b381b9050201640a6800880b3229c3ff880922ce3b9407181b908fa05ec8b18059093a457425f84330552112c29585fd0c463f3cb1680aa80b3458c14080591f9e05361bb936080b345ac40491671dca038c019817b02ca323c4309111042e49748ab8059015741e4055814c80b31ffc4048ee51e920164b0882ab2cb23d720a6d6fb03760764b0c8f5c8157135426c939d1eb9002645387ff01c63f3c23e8497092645ac8ae97a502ca12fc486844f029a02ac2fe8009055656fc92482652221011e45380e3037211f407c826b056645ac0b295cb125601d43f690271eba011c8b1911105f211b2159c47d092e12748b1915d086612fcbb842b1890612248b1843522b90abe6d99484855310cc23f8448854b216cb28422f8bd6026a116cc7b0b41087621a84e90c1a58c4316821d09c611d2112c1bb0565065e0ac8035008a120c55340eb8056571a066c73906e2214a05cc0b901d603343388197040e25143f195fb16dd065e0758b54819b081c0668b4d0d961a9c5bd8b5d0e9a4a54afd822f0b72599c5b9893b0c7a2c2445a980b186103ae05c8b710b5e1d6c05c8b4d019a03ac3be819711f617343388949045a4f44112422d8efa16bc3ad84ab0d961a9c45f88e70972136cc16868f08be18f42c293070b9a1c82075c207169a03341168b65252e51ac4a48b7511ce1dec25c86e701d508b65a680cd045a1dec4438b5e845b2d7c94b946b12922dac47384370c7a1b2c25588bf09b6117c9bd80ea817302e41038b6e81d7622458640b9845a03ac3ad87790f522d3425586cb019a1a9c2e985cb27da0a94297863d2e7a245448888bb09b602e45af8b0d12de15bc00c834b16622a5c337424785de0514232850e845b081c2e3822c845f1a9c39f95fa845b081c116877916b61ea45a680cd0c320c0436586a70dda46bcc21858d2f6a1104bc7966b0eb222dc3c9891b2a5908b65a686cb019a1a9c5aa85b92bf624ec45a88e712ae1bc4220863d0f521de430c879b06f65ed2112d3690c561612103c12b040e61ba095c197075a04aa103c225040e0eb41e4412f8bce04ba112c2250dda610c10387570f8a1b0434187a70dda1de41d696b7044e18643c98ff3045e174c1988af7275203c455083251609089610383ad0c3217ba103c6c1040b2c140498b708257186404d41178d8e527a066c4fd1699024e07f82b1012603343b78b31064a1b241f99521300e0e4417e8949128e1c6413883a3085e217c473887d073228c41539288819b03fc04980cd05620c94364897912ee045c9448b2f07e60e4417e827107460a9c2174117819a24448df822481ff0aac08b830516de1f2c11682ae8127033436483f9012622548df8848812703345af80932d7a03fa049c09305622ce41fc86c931a625143f189492602217c35483250ede0aa4247949f118610bc2158a31040a081c13883a71106232417f925e81ff0fe43b7809301fe1a545b740ff81262dbc1fc86c931a6252442f82b10d520c943b782a9091e5eb4217842b14621c5c38c8205040e09c407f896524c103fec69894710fa1dbc513839919fd024e3e58093032e4d6a049c3f903760334158863d064a)) (q (ReplayFast.packedGroup 6 0x22477281a70982038cb0f87fd18f6024429585a2812345ac2468ee501c645bc260801f20f2069cb0f88011196141426a801d204e1ff440e8107001202440dd95d322c61a1c8ae85350049024683c81a70121029e0e48f1e8123019c00e902729822bdc01181c92f9e3d72044c0671f161d6c03381752af214ac004806722de0074813916b02be007c83c804506b61cec0448147037607a42e881e716be455c7ae857101ba458c98886872d6245748b884bd0c7243dc1bb914504e2306a044d5e322de41e400e9027299e3d740e48e9515ed007e00f806703ba598200fc067003e45bcac0986b0eba002403d80d501f203b407980011eba3b9401984c10bc614ac00e9027008a45ac0af848d0636458c988847708e613540488062803f177c033400980ce002400f808930d656043ae85df26d1022683c800922ba007c8b58489003a409c0af856d00ce177c8b785350b3a02a446e8ee5010332ac040401f8b4a390c092400980ce178c00e902722d6057c2b68067008a029c7728033003e17948b3848d01c60ca42ce80ab11ba23840048cab000202041339079120643da00fc52b00ce390ca60802b00460444ac6877d003d020604485e50bbe459c8b784c101c60202053d16b00ce390c05380a90a5604e4a60875d0efa0172054c0a90ada019c00e90271c36355c83c810103ba146a054c01d204e06eca678f5d10fe0c62053c067091a01d2048c26f04c245c4316911080cf0244295801d204e42e40ad804500aa0f248b780671dca2a4405385570bc2457459f9167090e39dcaf7883d118a082c2828509037a39c426a8327026a41e2053d16f2172015400e902702b645ac2f784fb014e5a1c83c81bd01521fec2b68571098a458c05ec1eb22b9029e00e90272172056c7208e3d1eba39c44728087041620ec41e8c17195602f4b2680a709561b6426382890d024c2426d84830ae222ba033d0b900aa0244295801d204e056c022916f01ce459c2f781790aae16b42d2915d090e12f407a90790aa606f42d5806709aa10c4219841881eb039c8b3916f012217bc2ab915d097a16942d6817921720154295801d204e056c0228067086210cc8b184730ba221fa033c48708923074451825d118a019c28480f5064e0002073d16f2172015400e902701ce02a4b3c907881cf17848b58091003a409c2b6857122c6139c24a84730eb64c42048c01d204e42e40ad80e722d602440899079037a0154552820b0ada15c441f9163035631ec8b785ef03d6097c8ae411381ce026c00e80e70bde5a1c73880912e322bdc0fa8934812342e4089810d2b125c648a283c915221d8c04885f5032225b44a884270001044e07390b920f206840f740e7a17205e407381210bb645ba073d0b91c8617848b380e722ba3a3c3859079003a409c0de815b008a1e143bd878922e201bc05582a681cf390c09285e122ce176c8b784bd090e00e422090b900aa05e400e902702b6011472181331d1e1c2c015802920f21e1408981bd22e20b7c8b185ab04de099426c80e6826b39d489241258b021c2a089c77b311503be00e90270f22493414a40e79eba449413a911081bf1a1c8fc91c528fa556c8b94073a99e0bb202ac0df01b20494772401d80aa078c4348055003a01cc063cee501c601d62f2916680e7007402a94cf009317947ae80dd22cd00768b5805503c6007477293d100aa177c8b78fcf0a6e039c83c8fcf020a031c8a2816b01de01d48b18049090656b413682690156449487b915d06a217f4039407581ce41e4082805501e6031c8a2816b01de05bcb1f8135000e56b412e827113ce45c200ec0c7228a45ac0b580e701de41e402a816f03c600748b18591026a594c477802b02023f3ca41916701d60abc25f915d00ea02acad640eb8a565894bd2401d81ce41e401980c7228a45ac0b580ef00aa078c024848301d6270492f87ef0ffa204c48295a70556044c29593d11f9e5e9400e975321ee0d6ca2f90bb04e645c42fe91110c421922089c0c7228a45ac0b5848300660124075925f1026039c83c805503c652149e88fce81d7039c83c808901de031c8a2805502de078c136827127a202ac892917101d60b5c8b340e780060152063c05503c6390c3908731018e039c07781130cae51fc1e340ef80aa078c9e885df0ea5031e0f19531018e172c0c540e781ce3d7402a81e315ee03bc8ab81cd000641e2077c1e100f248b2073c05503c6533c2ef93d11dca45bc2f285e31f9e459c8b584c102ca14dc07382af0b9236b483c40eba2ba5e9460c40e780aa078c45897ce80ab076485c80e7029a03bc8b1805531ce41e476380eb02e63d740b381610275059e105883b182e07ea075d0b903b20154c7390791d8e07c48ab80e7029a45ac0b4820b1076305c0758f5d011a1a844d4955905ba449488882812a665fba075c1f915ed0156077916303b242e4073814d228a059c075916b026a085c27a81f92b82436ca3993c122ba5e948b38ee503be0154572421781de458c075916b026a42e40ec80e7000e55740ef40eba17245140b380ef22c60764073814d2bc241e4075820b1076305c0b98f5d03f7516c26a843c82e7125c0fc95c7005632fa075d5e120f2125c0ec90b9037606fc65f80eb1eb903be0fd8347044a45140fd95e120f2085c7e790b902c205cc073814d2aca) (q (ReplayFast.packedGroup 6 0x26c2f740d18b5e004a066c0e901c23be2062c36f0abd02f65b68093160902ce31d96b10c6902be9228049015e080405980af04023e1405782011f1e0124ac487610f821ae491c807700fa48d40578201016a00549d489c4816b0124af180b507de150205ac0492dba118c79440b3adba08e2057c0af0b7602cc05a80c5004902d60598049016a48d491c95890ec2578c7b887c107761ae44dd40b581665b74c7680ae816702bc024935b017a3e3cb4880b508c602cc707807b004e12f422b8636817b16ec0668024815f02f405190d7015e012408480cd8092578c05f8f70815f435c05e8049002a0294062935b2caa348c6059337015d0316024986b002a0312063d6550b5e43e205ecfdd21ad01560248131264a00ac29188b280931d743b183d30f821ae40248cd7009202f43ae87c10d721d8c1e9835b019a60dc02a81470baa353a02ac049017a1d743e086b90ec60f4ca4d935b051a33d45e98055032a029410183eb076a4e1c44785bb105e00940d885af023e031c87c96551ecd0336024875d0f821ae467a83ed009202f43ae87c10d721d8c1e9949b019a303c0688bd300aa080c9c38a1d0b760092066c0490eba1f0435c835b306e1d8c1e980bd028e01243ae87c10d722f4c4b38d2e818f5a4405a80f30bdd012605e875d0f821ae43b183d32936034402487cb032a031c1928b8117ea106c2024049819a034405e876307a6526c0ca80492126033406980bd0eba1d8c1ad935b0b760094c1c85af031e0dd411340cd81a202f43ae87c10d721d8c1e9949b064a0332069c0d12936140c05e875d0f821ae43b183d30199034605e876307a62b12066c195018f00048dc8ceb2df63e3a05ed49b018e081405e80c78eba1f0435c8b6c817b173c10340adaa1e5e3c38740ab81a21b7c278406182f6018203fc75d00fd02a63b897bc813b01ec056409182ba0cba044d891218902060048e8080eb1cc4066403f8bae00fa038c09d00e101ce1f984f680d7179c1174067a2f6460c8158fd322ee14e4126406182fa623a02fc38b1325016e46782ea8013533c84980091f1d0166277830305e61392004c0091d8603b40ba81e480ab609466b400980124622024cbf5030a2e02004cec31f1e0024024835b06fa0dd487f914f00b641041c6914f04d2041c0e5961a809305d40768a72805b3b240d18fb6803f05ec1ba801a803b13949d1401b82820842007c00f0036015485c401b801e0124a6780c7001f003c00f801b22d60074813857122c615b4246848900d5007e0048fcf003a409c0ac800f003e016400d805f005a451419790f722d600d402281ab0ea61f544a8800104da33fa016c01b00b200240d585e50ea61f5481482b6801f016400d916b003a409c0048fcf02060564030806700e60974007859d1aae2374407812906b600b4b1c8e70805b002401694cf0bbe1f52007c05900c2006c8b5801d204e00247e7810310460074007802d1ce1003e00d916b0012003c7e7407380b2018400d916b003a409c0048fcf02b200d417b406780b2018400d916b003a409c0048fcf02b200d4022963d228a006c8b5801d204e00247e7815901564574bd2859d11b6237440c880f19520e7ca644061803645ac00e902700123f3c081815900c21234244849109060ac48b3915d22e2458c3938383228a019c0a58821110a57cc5ff83a680cf00748138e43071e08748884059803645ac00e902700123f3c0ac805900ea458c241822d003645ac03a916300123f3c02c801d204e056441f807321722a9410590791ce207148ab8bf30002019c0cb4073803645ac0048fcf00b201cc007c537001d01d600d800900b203ac039c01b22d6007481380091f9e040c0ac8e432aaa049c3dd848d0912124424182b1101a06ec8b3915d22e2458c306881909d232a410e911107260e3c8ab914501a60e0c7384059803645ac00e902700123f3c0818159008a15b42b89163003e049c40980592bd656fc035c0bd22cd016600e902700123f3c0818159003e049c40b88e3003645ac03085a2803f006c8b5801d204e15c48b1856d001214ac06f97a48037007481380091f9e040c0ac8e411c7a178c85c8055003e0164035925b041620ec41e8819101e24b4ad8801b0a321d541a2839f2a6a4514436879106c209ac8b8406b8bc6017e004810a80b3178c004810b003e178c85c8055003a409c0048fcf02b200d4022963500b2007c2f190b900aa007481380091f9e0564240848f090e458c8b8915d086a017c105883b103224b4ad8856d01dd017e2f180090aa2187200fc5e32172015400e902700123f3c0ac8035008a39c40de81c520f2455c00f8bf30bb6459c000916f00ce01cc213869900be4514463852b0a7605fc8ae849d00d61e4487b917104fa13fc6b784c11dc901ce2f190b9003a409c0de9079003e459c7388481090e458c0e0915c80cf09841339111188243da016c00900e5007e00e96871ce1002603380750012007c83c808901aa019c07c800101da3d740798ee5006602448b5848d0152135403d84d922c611cc016801d204e072403c80812b7a56cc16e825322210206033808901e63b9400f907901022012054c01d204e072408395ed100e2074b4495d304de09848b19171249a4442044c0890123178c0334089835645ac246801d204e057c00f907922de) (ReplayFast.packedGroup 6 0xc4016905e807317ec07680f901aa2bdc586833702da39fc018900d1e86072482f403184c20b8c7b78f691e16065c78e401d800a05ec02e83db023a0c7482e853f003a1a7c05886e10db6009c23d85e50e1e06e416384a70076116a00ec00502f608440f1801d00ba00140bd831d0422174c755811d018200c4140810105ce030c0f381e900724d1c666921304b2085479e4039805e0114002817b05020b9c06181b908fa017401c82ab01c234a41ad938f05263f4c7af917f230e44548c18eeb02ca03741328abc807306e4b8e8c5b062500c602e800502f60c7482e853f1d56047410880c1005e1c3c28882e706c627ac13e8865007621dc23c978f00710076002817b03ba0842002c05d005e0f6c08e80d30a261444286809b1d56001432a86670f1a1e1c37f86f90e0a52b4018869f003a5a1c2ff849f00ae3c9cbf38337161a030414788b91d3215c45c7401d81a6144c00286f907b61a7c288809b00ba1e3432e818f2f1e199c01886550a1a0474a5687050dfe3aac1b1802f1ece007401cc3e31f9a45a481291611f8e093200ec65d0cce00741ee82d100ca5f5a00ec65d053a12ecbec843f0436213a002c0d30a26144404d8eab06c6143402e802f023a417429f801d050203f438186fd006211e407597b7007201bc06085d303ea019c0238f6b0009011e12283e3008d01be069851307b614340ca88f91151011e87a916d22d240948ad91611f8e284a01cc05d01a6144c28883630136417429f801d050200c4286811d01fa11e437e80eb007200bc1ed88ff008e1a7c7b38af6808f00bc06985110a26007414080310136410402e836320ba14fc286811d01fa11e437e80eb00721c0cbdb8eab0182174c0ff83e5008e2c345b7982b033224ec4999301237e0c8a023c6fd0e060a04755836307b61bb4196840f048a10041f080828073034c38186fd2f6e026c755850d005e0f6cb43896b013200242e981fd065a0f8c29480671f8e17e200ec0d30136017408e806f2d0e00740fc9530803b00bc00498ff302a417429f803901a60f6c2808fe5013a434485490d5200a09bc0818627218e02b405086b71d76011c00e409d805e46cc0179093020a55cc04e903f227a46740729625154a15c48d4409d8922027480b8f75225e208cb1285712265027613780e50142467a037d8ff00ba026c82e853f0072029c04e4039805e00d401c806f1fae589451140a781a6144c288809b1d560174017811d31ce54c40b881f10182174c4f5815125ae0cdc08a83cf05263f4c7af90bf20fa460c0b286a0813b026c82e853f005e46dc04d802f013a09bc135826521ce013c880409d805e026c022850101a60474376809d1de20284053968d0c3e192c248848b233101160228e2c814f026c77885011de63bd48d997b519fd02863769625015a3bcc2fe84850c99027628090d11b8642a479c849101b658f467f90872c4a3e9a02ec3db02ee017406985130a220b9c13e809b00760d8c08594d480bb05dc1ed811d00ba53543a0925502660ea4a80940f00560b9c22d870f03725bec25385d108f5020e02290f522da45a4771915b1eb6057c06b846a80bb0274990806f0eb614ac0bb802f07b60474041931906ca01740c384cd0cca0354107953b06ee0dd41b7854d263643d4891916122d2409413382d881070f6c3c387790e1e144c288812f010502763ad8177023a0a0407c81b906ca31d4aae965503560c4408e80c1264200bc04291f9202a2d7a017c5b71d5613e408480c5013a03440bd802f03ce5bea04ec0c5021213e42d785b70a261444382836920ba14fa017c109018a0a0418a839b09f216bc990875b0b6e3aac1ed811d01f206e40bd831d06ca144404e93ed0e72021463a8689018655749a391f908a259540968377037603040f481dd0fbe2d7c017869f0dc209645868293221e093c8aa990b22a500be2db80a1005e088412c82dd01c6044c05386451e3e3c52053c57120e2457c7aa84c1014d044e7ac916509823c7a071ce971dbe15c477040c5821213e42d793210eb6038c2db8eab07b60474092817b0226048433286670cba0e0c3c3831d041a0b6c0c7903b0cfa061c39a80d5003e0dbc06283772fae4c6c6c485d91be6076c0938e951d4a04a474b8e7d03923a82094c1a7098241d48388fed06363c92093ccc900de2bdc5828b5f14763a94530832114be0ecc67f813f204219146738e968243042427c85af0b6e0f6c090870e82270424092817b09f216bc2db83db01da0c74089870e824b042427c85af0b6e0f6c2f781218a26044e288808382161d6c35b927f2b8a020ca55410b86c61d6c0c781770c060aec78b8084821313e4c4985af0b6e52ac996866702160b9c0ba811d2aba0604332865d010a58141ed885b021216dc8de81ed07723dc2085c10909f24cb4c49865d0b5e16dc042866519720474a5586670d5e3aac068820d02ea08440768a370bb104262db84f90b5e624ca55932d1d561c1406880f902ea0c72080c0fd10ca09dc3bd82b5059201fc57440fd944621941ed811d0a22143423982f1087615aa07ac537308d03be2958eab07b60d941fe91dd04661a2c1bc8f3d1f8d03ae01d827d10060f6cb0b828b01fa144424d856b06c60afc10c40e784f23d82071c52b09f103863708f6b04660c7206fc5b50b660cd42f0903281a7)))) (q (q (ReplayFast.packedGroup 6 0x4f942f280e680a300541e685cd0016276c0ca80510b7a074404f4051802a007c2e6800b032a276c2e585c9079a04742d4877d03a2027c3a683cb126624fc8df87e900a20184ac497a9190901863ae8797196e0e6cb4f4051813e1d341fc938513aa343200fc0150b9a002c0ca89db0b9617241e68bd517ae2f0436a801f023a07445e9809f0d4a1d343db8933237e1f34021c7711745007e00a85cd0016276c1e681d10a89002e00a801f0b9a3a5400a801f00160f348208043002a15b42e6801f079a002c8209093020e00247b9808d0b96435c06c957b103e202405d82dd083e46241fb80608087424c083856d0bca178c8d78ac92365007e00a800b079a007c01ec0091215007e00585cb0b9217342b6805131fa17942f1801f007a63f40268175034e6434741403db1fa01340ba990d1e59007ec7e804d02ea5bec00080cd00ca15b405b804308463adc0488033034e003c7fa8075001a007c3ae837d20da132420d8ae704aa3cbc8448bf109b204f401e909081233a6c0e48ea880a300541e69473000e108c5df85e50bc603cc75b922d013a42448368ff51e5a123406e8dd502d603cc3a98f93006a14dc081859f01220144136905b20c20004166984e813b06946ea80999f0607247864089800e03a48488f9320da4224796803502ca09b426c803c809b01347c981af1d5101966e881a71af9002e00a85cd079a015c2e5816f2caa592c00682db001601949e8841b0c8502165a080b916a101be00a806e80cf0054033405980b20c1a032c19b1d820fac0ab406187ea5bc2024c3e3002b06ac00a40318062009200ac049002a173c7558080809301240d58eaa8093012467a81ab015d012600a812b009206b2018c0312f6a42dc8cd4039b1221e6ca928084805b0ce460a932c802b029c01c80152caa02b404e80612b1a348c0d58eab005a0192030c5c52bca3dc404480be807306ac755803901a616bc01280ad0f5a02640308b71160a03fc5b640ad8d8206acc374039825e49142f2812f009202b405780b51d5633d428183d900720002056c12f040a3aac5b64065817a2dc2016c049004a00340be802c802b0194053801516e1019604e8065014e005458d8b69015a2cc41a2839d0166505458240b3862200944788447168902b65b694150409019603280a783560122032c0a700ca027400a83ed16362da45b680990ce217145a28949004a1ebc33a921b02322d7a032c015014e0c4401286ed12fa26043ab811d09ae01945af908d16d62cc40eb8b0c814f029c00a8b3c814f027402493fb0b6e171459e8bf5197a009466980a50fca029c66b84cb237e0822053c4a9167902863768240813b06ac9ad4089b0d6031a030c7571d564d6c024808900360034030817d14e1022602480150a561d5c75587ab26b61cb4057808930a219ec5da408980920054057941526b63aac86b820316fe2e5c5dc8bb7064a048c546924b1f7d00e61e9801507aa00e4b25965501f25bf40fb82ad2cc21ae411b926f2e0e06ac016802480730f5462e83d300fa3174044803880fb0f247c2402b87a2003a014c15302aa01f4015802904a602ca04cc049080502262e2823a81075aaca714081968a02e45b640718dd601c203dc7ab262e03c433c80aa80df0f7c007406787ba003a032d7c10d7204bc3e1911907b1018e296814e80bb5ed42b1802480af4f4456c4055800a1aba00dc17b0035014e002879a809b069c0d28e90807b123403185bb0651003600a82112caa592c16d801b001a1abc99285e3002a0eb401e85cf0ef21abc07d861b0f361d640d5801d32261b8c02685cb00a618b49b1404dad560132029c61b0eb21e6c1d685cf0ef21abc07d81ab003a644c37180b32546013201ec015213a06ac0ca8056801b005410880ed2caa592c00d96fb0bc60174c35805302624c94087811124aa00a40068549007a0e043bd825700aa3bbc037841e80ab171402a400d805200549ca841b224a0034129926504ae0c3c3bd869b08b9003618488df0019017600780152df6006cb2a964b04220b6c2f1805d00ca019a037c3e303aa1762033c01507c6599429f80ed00ce137c700804c80cf107c00087dd0842190a032c01b0bc60054b7d96552c96084416d80fb00ba01943ad85c680cb0f741f18797053a0194c4691192fb2090c20f96f280cb1dec3cd99130d7e0b5430993db0b8d01763ab87970f361dec0d587572f824d6cc89405b85c2017c5c3405787ba016a026c3011d85006e00a801a808f2df40004045abfa1e5a016c031005900e60248f8f1f0a562491c876100fa01dc3e086b9068100c607a97b4805b46cc7f181af034a3bf4b2b9090803b001400e9893004a00142ef801d31261e5c3ae8eab031a022401797b4803b00143cd86650cce083408e87790bb10016002817b00ba00bc1ed811d003a143436f8a250b9e00b403d807901f2083c076870f146e19543c687872c5206ac2fd931b031e4a8c10f804d083e0cdc0778f2b171900b60bd85d1042100760d5800500ba00bc1ed811d003a01e428980f901e6083c076988d0e1e17ec32a878d031e00b410f884f283e3c02016c0f9311a1c3c3c6818f0f0e477432a94ad01da03cc1ed804d007200b4018816d0f9e1762018cef70102360467084d9187630d42238c3e805b17ec07680f301f2035419b816d2e2a) (q (ReplayFast.packedGroup 6 0x1203fc6dd04661de406f807e810b004c57b4081a8722bda03ad6e3128a291404f403f806a12a4582403b807e016a01acb05006a2e0401d803907f20094a8c8933237e5b8c9658c050b922ff201dc075170200ec01c8c052dc6251413d987880eb16fc5fc403b80761eac0d581d08077002c01d406992162ae447e40638776003a01ac03501a101562d78054806b2fc42e98b051702080c1f8806f160a00d444b87e3310a2fe201ac34f0ef21d743d4842d085e0e6c18a8035033a104415186e9284a0c3c2ff9804806b1de4307834f0eba062430d800f2226302c01a898a80bf21d400b405b816e00ee033803b00de2cf402d806316f200bcb4e83db169650445b98b3b12765ae43d7805f1619018e02d803b00c6135405c8b4a80b7018c02d8068807701d403186d5167a00ec01782e880eb018c034c4d50101018e59e806907da018c037808501122cdc3528671022e243c4a4894516362c3447387e30dd6230c23898c9195e2cb4389807481132cf4037806300d202141f6834912c21dc44da89cd14865a5c488937f16362c3405f86eb16d201d62d782990f96198c35f91a70c6208f43308b6d0c7a3db421b831509f60b5406994cf041a106c1504069969a173c01c406380de2cf401d802f00b61dac3bd806916a62cec512806316e65ae45864069939a0d9c3678b3480c7143488c405b8ef200ee05b803b16d2016c0318b1b0eba01a42f1879680d300143c883a90b6617b4156870e80c700bc59e9393126647b449c88711276217c3d7803b30560f6c5a18089161a017c582405b80b6143406985b506a601ba02dcb4500b602da01dc7590075016e02d8b4c80bf02ccb648f6a80b71ac401783db167a003c03787b500ea24cc4a08b0d0dc244640598f6b046609fc0d9807e80770f6c401803b0cba49fc24e93190f2a4abc9c1836c808f1de44b7403795c6174c3e78037261a172c2e78cb30083023c5e940378ba6018c2e5804115ee011c02d809b006e3e3a02dc0632e26000418f8b90808f017c2e785cb0082007c0318af72e26065402d801b271e011a02dd7130b9636b498696ab04b6016a01bc5cf0b96010400f8063261a00dc06980f300d236b4b8996ab04b648b402d40698b96010401b80d301e606ac98687a901aa5c4cb30922d0456592cb2a833f0cd21de403440d580c62bda01bc0630bca017c2f281ab15ee00dc56c405f8b960104031805f0ba6026c57b861d1f0a61cc009842480bf172c02085d30136018c98693c110fe2ec4b798af7152257dc12d805f1745018e2e580410b9e06ec00f930d01aa018c2f280d92de65c4c951825b05c211ec6138c3d07e2039a06cc5cb0082173c0dd801f032a035200fc01f1572026a023c5d3008d023e6978c531a1a023c6a340638492018a06bd1491ea2073c80e40d580c63ccc21140cf819e4cf41e740d18092003a059c6e10d7644642cd8214813b00ac58d409587a22c6a047c24b0da6091a045c0f9295d0226114828d29ee2b344d8404d868a5d7201ccb71007203042e68039816615d401c804d01162f5c10190d6809b2f5c101803901660dac2d780252eca435a01cc0391a9e002c0608089009a304a044c0b317ae32dcc5f8c8519f22f5c05985bf282224cc8f697790056336a01cc08f0b5e02cc0179321000a014c67c8d4b0c7a197404486b128223514609893b196e1d2c3d79301134e00e462b812f2231023e00580c117ae34cc0448c1301660094bb293fd001e24e4499887d23da32dca0d9779190a0f4466d4089809a0aac08e84a9036e476c5eb8d33196e3ccc0a28e9a809b0aac6a7832500025bf40628b70806b1ea43bc808e804f0dd400d40178ea62b640268ceb23b603cca67800105560b3416782c30162001c0138095006a14ac4ca80171ce6424c7f28f7321fe1f5c08280db04ce0354044817d1b82155424e82db0bfa5714118914f1096058cc3340899fca39cc29591b31f5a11f424684832762115c8d791ab0e5e0a949294017809a2b6407980b1004600d44ca875323b60b3c6758001299e002c23485e30bca54ec009830b1e6a1f5c916809d002e3fd40449883212100d605f804d15b203cc0588027299e001c3a991db059a0aac675800121263f947b990ff006a036c13380d501a2035c8d981651f5a1fbcbda884d08b617f411840d78bc62b62068c47d08aa467c244848701a103561ad835f0036453a068d1af0bda46ca01bc00b006e11a49e094cf1baa2efc009403788d24f04820916f19d600046ea90d7006e300c49b4037a99e3dcc675800101b614ac00a80f70bc25a4405891b3059a009c87f962f006e099c16c91aa809b013476140cf85464e42066d393300634da063c7a127a9005600a80d0818b00542fa40c1802a0302061c01517d102fe00a8300817b005465a40bb802a315205bc01516dd02d600a8bd4816700546a840af802a3532056c0151905029e00a8b82811b00542e34075802a0f72032c5cb1791018600a854480a3084c793401fa58e2ae42f74009801223fa009c0151d29002e00a801f001617241e685cd00c2014400793a900ca3ef40678da32d0e004a032d4731b2a368a028c01500a201842e58d51002a08040d48c8280c300542e480511a1e172c6a8801f0b9a002c0ca89db03061d741a784c907f2080c9c2894b1072074c05b800f2752) (ReplayFast.packedGroup 6 0x17840398e1900a1008e00890ad00963d3c052802320d606f480d404b802206fc0e1906b258a406a021c0430096013429b9031210607247b2404da05e3d8c0e4908080973c247be81c91f19010e48b85391f023c2c0e48f9080730eec1de83d101520a743d5807b299e00e434880430156472c03c80ef00da03c2021c09b01d60304077838880073d448a480d7039a071c8368003215d01060d2809880730a743d580d5017e033a016c29d07a2495c020841e804b02a43d580ab00f6038200cd5e110dd004e0be800c802302f405a80130032011c0128b9d293e24e44388ba7002202045e34011816a0064023802500262e745d3918b17260a8ca4f893910e21d3c026811f28c2088c49d88e70f5e1eac016801117ba010c01c8bde8087009400c80470f56004c5ce80b5293e24e449d88e7174e462c5c9874f10e25184111804d023e0a8c016801117ba17c43ad89330f421dec128910b0c7a275c22095c3179a54d428b879c807302d43a780c729be145c220879c802302d4352801131ee1afc31e82e5177a147437986f117820c5427d807105aa589c00a402d80260342012c02d00861b2405a86a500265b841f9894526fa1f8c3a78024805b010c00980b5172a1d3c978402580722e5a00cc0670027004c012802d175e32f400c8417006d00b605e8025002602d45cf96e1128a1f8c04294e8804b003c05a805f07a2027c0258025013e0c94000802d0029012e57b804b001e0f4404f8325004a000405380611f1e555c56c4061a6ae521c7c2404b80262ea405a836b001e0f4404f805f004b0c9407980008027004c1d7806680272e8c06680b52f622f5c1f380b500260184269834915ee019401287772241004e066806f013e012c35f9373047a2bdc2208ba3016a004c05187b2809703340738ba3016a60644898bb50b9e2f0402a804b27d9039e06680e7016a230c49991ed075e03ec5d38429277103ee4b08ba281cf02d465797b117b9033605a874b179e2bdc00980e700de027c9b98441047a1afc05a80cd29d22e8c051c0a31769039e05a874f1731028e49991ed25e619cc2df893f0fd224cc8f6893b116a0f9c97993b9050e19fc26880a3033e4bb416a40bd80be02d2037c2ab075e01ba056c0ad008e019a056c39b0d5e1f2c01280e7015a0e7405e401fb03a007a023c6ed008d01d63768074807f00fc00f40f7aa7a007a03fc07f003d023e047801e807700ec00f405f80be007a044c089003d02ce059801e805b1bb4016402f805e007a07ac4a9003d015602a801e800b001400f401d803a007a029c053003d01ee03d801e815702ac00f40f38dda5bf2078d7d9003d0106020801e81df0a6c00f40eb842a007a074c11d003d039e0a4801e81cb28dc00f40e38506007a070d119003d037e14f801e81b71bec00f40d98cfa007a06ac7f1003d0336b4e801e8197623400f40c9944a007a061c353003d013e027801e8183607c00f40bf8cb6007a05dc8d7003d02e653c801e8163441c00f40af8a16007a054c6bb003d029e37691b881370cb400f408b8a1a007a03bc333003d01ce387801e808f01cc2e98037213a011c6138b91003e02ec00798bf026e0eecb8b8c1e80eb007c06183250069008e0a9815500ee008a039c2dd003e186418f800101160a44a57406dad56090a00ec01d01a501063bc82348077026c0694039b10a2bda00fc01f014d00a601d8036803f2db4659801f1a9e102c01480250b5e02bc036839b00721d2c6a0911f19ea351c2df9009256100e600f8d4f007234bc05796e325020102036c01f1a9e0f04659401f805200942d780391a5e32cc0dd86af0b9e0e6c686806d19ae4274629801f094101b601480250d5e0e6c01b83e5007234bc65981450eee0d241cb887b23ae5de45b64039996600a405780250a3e01b40398bd30efa183c64081430b9600e2039c0751a9e01b465980af00e602a462992bd128a1f8c02088c30e9e350450d8c80815301b4207938f058101ce03a806d0052009428f8c0f016201cc2938c8080e701d46a7806d196602bc3a7807301520c540648d0c8163303c6598d4f0ee202bc62992c916d901d60368029004a147c3c0860f058101b62e58cd7196602bc6a783fb16d9010605787b10d6233d2014cb6d008200a46a780a70a5602bc1e2807519ad010601480a700da353c99f804080db029c0dd8cb3005231cc02d80af0b7a00a46a78771014e1d349f0866b05a501060588b63015e16f43a69339180e0334bef81b4805302c4697802900b6029c0578cb300da335a014cb6d015e029c0dd8cb3028a173c3bc909d016216f411f8c531a1a0104640833d0dc600a401a81ab07a24092058c0b10b96353a058c0af014e1d34bab87b3126646fc9c285c91a19029e5e985cd01822db2052c1f32679008e01180ca813f00d4053407f858a0eaa02fc0b915ee0f6c02f86bb011a2ed4c428933237e01fc04f8bc1144a1b7c286829f14f25edc0588b3e80ff2ed402f80b9023a00940a480a500fe2f32052c149014a5a7403f8bdc814b4ddc2b385990009027e08e809e80bf02e4017803f15ee2ed4052805e8173015405c405f811a3bfcb6e805e81732f5c57b8bb526426214940900e813f1b5494b88f48137173c00e408f8e0a022433386650cba0f6c2d780152cca03e43b396610df658143ce40898f22))) (q (ReplayFast.packedGroup 5 0xa5c008800d00aa002a006c41b0016001c1dd800700ae013a005c0070002000c3d580f5005e03a400892c50016008479396dd003e107a005c007000203d407487ab299e3b3c1de803900a201240698015007616cc2da941f14ee01340394003959e001a000c02d018a06ac00880070052000406980030c3a3e14a678018800700b400080070356013a000c0c5000e00a4062800700024e6c0074001818a001c0088017001a05d4b7d800130d6002c01183750842000a011c007001a61ac062810d1481006ec35875d2b0204349888045004e2902005c00b018a001c9628011002e06ac6c8800d1baa5954ac0852b30d61d742f1802d230a46048168eed1ec2130418d800f22fa0dd49888044801b001ca348007018a065406296550356178c003801b14fa599429f92a30019006e0d580070faa0eec3218001003610843ee401b8002001c1df83bb018a592c00b801b07a25aac9678074802f178c0628007035603b404b96612caa4a8c0c9811b0a7e003622a8030800f031400881ab005a008c0038dc5002d001e06281ab0022008c0058f33007a178c0038eb7006a3fd48488f2d02be123400b80dd02ea3754b7d800d1d52000401980870982003c1be905b04ce00aa01ac0110082069c6ea8036805b1794062801100d60144011402b957e0af2014c0470329009605b803500b600fc017829d015200ac00887ab00be01845868059081a022c06180b901be035406480b1017602bc2da8025005a12c422b80290112034c58d95b9035605d40b7808f152a2d541dd804280c31eac00f403f80c200fa02cc05f005601643e585d88057016c02f803500c200bc01f802b16361d3c2e88065168a5fdc5a6406580b22d7a01fc035007d01865988035005e017c3e8892480bf00d40048b7080b303a401ac05b008e00d402f840f161a028405b80591676003c8c5809480b302dc02d803500be103c02c80a080bf02dc02d804700be4e3c58d811716e1017e02d8047040900d602d8035008e2dc201ac035016d016608b809c806b00d40074051818a01449d480578bca06acb3c8a9080a3031400896870bca014402ad3d11b450146b3c85e500f9013e2f780151d1d013628385ee809705d4b7d403b9ad226f4039403781223a0a00fc0a9053202cc04d80e101c60164027801e806b016c049811716360f4401a402980ee01b403f40238376015c4288f8e8013002407b85cb0051002600885cb0f521de401781ab006e008c0ca806700b61d742978008806f178c2f2803a804742740d585cf005e1de402a80110b9600dc3d4804b004602b43ae860f0a5e507c034404b805e004400287912a62) (q (ReplayFast.packedGroup 2 0x36c0479707011a0172002c0050bca00340018007000201cc06280cb001e0d3c9c780830709003e003800128d2179406580c52c960364002800300261f9c1e3804901520b54b798242800b178c0008004801b001c0ba80010bc607742f2804b299659540d5801d00360392005c3c9000203d4003800b021a) (ReplayFast.packedGroup 1 0x1280010006002400540038006001c031800501f2003400187ab000203d401796fb2c9659540be876700a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36506 : (runProg 6 (evenMask 217) (s36506,get4 s36506 0) p36506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h45 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z7196,(R u1 Z4 1)⟩,⟨Z758,Z4258,Z758,Z758⟩,⟨Z1567,(R (R Z5149 u45 45) u109 109),Z1567,Z1567⟩,⟨Z2576,(R Z6410 u30 30),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z173 68),Z3579,Z7372,(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R (R Z4557 u45 45) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),(R (R Z5393 u45 45) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z6727,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,Z3794,Z7574,Z387⟩,⟨Z1165,(R (R Z4756 u78 78) u102 102),Z1165,Z1165⟩,⟨Z2040,(R Z5704 u102 102),Z2040,Z2040⟩,⟨Z2898,(R (R Z6883 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z595,(R (R (R Z4019 u45 45) u78 78) u109 109),(R (R Z7786 u64 64) u128 128),Z595⟩,⟨Z1336,(R (R Z4913 u45 45) u109 109),Z1336,Z1336⟩,⟨(R u111 Z2221 111),Z6038,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3037 121),Z7049,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3428,(R Z7250 u30 30),(R u65 Z25 65)⟩,⟨Z859,(R (R Z4322 u91 91) u102 102),Z859,Z859⟩,⟨(R u32 Z1611 32),Z5207,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2623,(R (R Z6491 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z225,Z3620,(R (R Z7422 u64 64) u128 128),Z225⟩,⟨(R u117 Z1062 117),Z4606,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),(R Z5462 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R Z6769 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z456,Z3835,(R Z7647 u30 30),Z456⟩,⟨(R u32 Z1193 32),(R Z4795 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2117 121),(R (R Z5767 u45 45) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),Z6917,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z656,(R (R Z4089 u45 45) u109 109),(R (R Z7817 u64 64) u128 128),Z656⟩,⟨(R u32 Z1399 32),(R Z4957 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6138,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7075,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3472,(R (R Z7289 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z913,(R (R Z4389 u45 45) u109 109),Z913,Z913⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨Z2672,(R (R (R Z6567 u30 30) u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z315,Z3686,(R (R Z7460 u64 64) u128 128),Z315⟩,⟨Z1104,(R (R Z4645 u45 45) u109 109),Z1104,Z1104⟩,⟨Z1939,(R Z5528 u102 102),Z1939,Z1939⟩,⟨(R u117 Z2788 117),Z6797,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z503,Z3880,(R (R Z7687 u64 64) u128 128),Z503⟩,⟨(R Z1234 u96 96),(R (R Z4838 u78 78) u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2160,(R (R Z5824 u45 45) u109 109),Z2160,Z2160⟩,⟨(R u121 Z2942 121),Z6960,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z708,Z4150,Z708,Z708⟩,⟨Z1484,(R (R Z5004 u45 45) u109 109),Z1484,Z1484⟩,⟨(R (R Z2370 u45 45) u48 48),Z6238,(R (R Z2370 u45 45) u48 48),(R (R Z2370 u45 45) u48 48)⟩,⟨(R Z3205 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3533,(R (R Z7331 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u4 Z976 4),(R Z4490 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1773,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1773,Z1773⟩,⟨(R u124 Z2706 124),Z6654,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3729,Z7497,(R u4 Z346 4)⟩,⟨Z1134,Z4713,Z1134,Z1134⟩,⟨(R Z2003 u47 47),Z5586,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2836 117),(R Z6843 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3988 u78 78),(R Z7750 u30 30),(R u4 Z557 4)⟩,⟨(R Z1310 u30 30),(R Z4871 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2183,Z5970,Z2183,Z2183⟩,⟨(R u121 Z2978 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z737,(R Z4196 u91 91),Z737,Z737⟩,⟨(R Z1551 u78 78),Z5052,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6326,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3325,Z7163,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3386,(R (R Z7214 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u32 Z770 32),Z4275,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1571,Z5163,Z1571,Z1571⟩,⟨Z2583,Z6426,Z2583,Z2583⟩⟩,⟨⟨(R u1 Z180 1),Z3591,(R (R Z7382 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),Z4567,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),Z5410,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6739,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3803,Z7580,(R u1 Z404 1)⟩,⟨Z1176,(R Z4767 u78 78),Z1176,Z1176⟩,⟨(R Z2056 u48 48),(R (R Z5726 u45 45) u109 109),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2907 u128 128),Z6893,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z607,(R Z4028 u78 78),(R (R Z7793 u64 64) u128 128),Z607⟩,⟨Z1340,Z4923,Z1340,Z1340⟩,⟨(R u111 Z2226 111),Z6058,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u124 Z3088 124),(R Z7058 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z7257,(R u65 Z31 65)⟩,⟨Z882,(R (R (R Z4337 u45 45) u91 91) u109 109),Z882,Z882⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5221 u91 91),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2645,Z6526,Z2645,Z2645⟩⟩,⟨⟨Z250,Z3641,Z7430,Z250⟩,⟨(R u117 Z1069 117),(R (R Z4625 u45 45) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R Z5476 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2757 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z464,Z3841,Z7656,Z464⟩,⟨(R u32 Z1202 32),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2131 u109 109),Z5785,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2930 121),Z6924,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z663,Z4102,Z7828,Z663⟩,⟨(R u124 Z1435 124),(R (R Z4971 u45 45) u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z6166 u64 64) u128 128),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3491,Z7295,(R u4 (R u1 Z92 1) 4)⟩,⟨Z924,Z4402,Z924,Z924⟩,⟨Z1734,(R (R Z5277 u45 45) u109 109),Z1734,Z1734⟩,⟨(R Z2690 u60 60),Z6582,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z327,Z3692,(R (R Z7467 u64 64) u128 128),Z327⟩,⟨Z1115,Z4674,Z1115,Z1115⟩,⟨Z1945,Z5540,Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z6814,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z515,Z3884,(R (R Z7704 u64 64) u128 128),Z515⟩,⟨(R u57 Z1248 57),(R (R Z4847 u78 78) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,(R (R Z5830 u45 45) u109 109),Z2166,Z2166⟩,⟨Z2946,Z6973,Z2946,Z2946⟩⟩,⟨⟨Z716,(R (R Z4159 u45 45) u109 109),Z716,Z716⟩,⟨Z1496,(R (R Z5021 u45 45) u109 109),Z1496,Z1496⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z6254 u30 30),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3209,(R Z7131 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3539,(R (R Z7342 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u4 Z984 4),(R Z4512 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,(R (R (R Z5355 u45 45) u102 102) u109 109),Z1788,Z1788⟩,⟨Z2715,(R (R Z6672 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z353 4),Z3763,(R (R Z7511 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1151,Z4732,Z1151,Z1151⟩,⟨Z2009,(R (R (R Z5664 u45 45) u102 102) u109 109),Z2009,Z2009⟩,⟨(R u117 Z2847 117),Z6851,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4002 u78 78) u102 102),(R Z7759 u30 30),(R u4 Z564 4)⟩,⟨(R Z1314 u30 30),(R (R (R Z4877 u45 45) u78 78) u109 109),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2187,Z5983,Z2187,Z2187⟩,⟨(R u121 Z2982 121),Z7018,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u111 Z741 111),Z4214,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u32 Z1555 32),Z5071,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2493 112),(R (R Z6346 u64 64) u128 128),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3339,Z7173,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R Z7228 u30 30),(R u1 Z15 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4290,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1594,(R (R Z5170 u45 45) u109 109),Z1594,Z1594⟩,⟨Z2601,Z6450,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z206 65),Z3596,(R (R Z7391 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u53 Z1038 53),Z4586,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R Z5430 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3826,(R (R (R Z7596 u30 30) u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1180,(R (R Z4784 u78 78) u91 91),Z1180,Z1180⟩,⟨(R u112 Z2073 112),(R (R Z5731 u45 45) u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2911 u128 128),Z6902,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4034 u78 78),Z7801,(R Z646 u78 78)⟩,⟨Z1355,(R (R Z4929 u45 45) u109 109),Z1355,Z1355⟩,⟨(R u111 Z2233 111),(R (R Z6098 u64 64) u128 128),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 Z3098 124),Z7064,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z7268,Z35⟩,⟨Z890,(R Z4350 u91 91),Z890,Z890⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨Z2659,(R Z6538 u30 30),Z2659,Z2659⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3671,(R Z7444 u30 30),(R (R Z276 u78 78) u102 102)⟩,⟨Z1088,(R (R Z4630 u45 45) u109 109),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R (R (R Z5483 u45 45) u91 91) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R Z6783 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3868,(R (R Z7666 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1218,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z1218,Z1218⟩,⟨Z2143,(R (R Z5794 u45 45) u109 109),Z2143,Z2143⟩,⟨(R u121 Z2934 121),Z6935,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z673 u30 30),Z4126,(R (R Z7842 u64 64) u128 128),(R Z673 u30 30)⟩,⟨(R Z1469 u30 30),(R Z4991 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u124 Z2282 124),Z6182,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3501,Z7299,(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,Z4416,Z950,Z950⟩,⟨Z1740,(R (R Z5287 u45 45) u109 109),Z1740,Z1740⟩,⟨(R u124 Z2694 124),Z6602,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z332,Z3710,Z7479,Z332⟩,⟨Z1123,Z4686,Z1123,Z1123⟩,⟨Z1949,Z5555,Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z6821,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3911,(R (R Z7732 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R u121 Z1270 121),(R Z4855 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,(R (R Z5837 u45 45) u109 109),Z2173,Z2173⟩,⟨(R u57 Z2954 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4173,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1531,(R (R Z5031 u45 45) u109 109),Z1531,Z1531⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z6292 u64 64) u128 128),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7139,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3566,(R Z7355 u30 30),(R u68 Z165 68)⟩,⟨(R u4 Z990 4),(R (R Z4522 u45 45) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1808,(R (R Z5374 u45 45) u109 109),Z1808,Z1808⟩,⟨(R u53 Z2724 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3780,(R Z7522 u30 30),(R u68 Z367 68)⟩,⟨Z1156,(R (R Z4739 u78 78) u102 102),Z1156,Z1156⟩,⟨(R u111 Z2018 111),(R (R (R Z5681 u45 45) u102 102) u109 109),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2880 u64 64),(R (R Z6862 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4010 u78 78),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1320,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1320,Z1320⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z745,Z4230,Z745,Z745⟩,⟨(R u32 Z1559 32),(R (R (R Z5094 u45 45) u91 91) u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6362 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,Z7180,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R (R Z7237 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4306,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5188,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2609,Z6478,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z213 65),Z3616,Z7402,(R u65 Z213 65)⟩,⟨(R u117 Z1053 117),(R (R Z4592 u45 45) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),(R (R Z5449 u91 91) u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6760,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3830,(R (R Z7611 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1186,(R Z4790 u78 78),Z1186,Z1186⟩,⟨(R u57 Z2086 57),(R (R Z5762 u45 45) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),Z6909,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4054,Z7808,(R (R Z650 u78 78) u109 109)⟩,⟨Z1367,(R (R Z4944 u45 45) u109 109),Z1367,Z1367⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨(R u124 Z3102 124),Z7070,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3465,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z899,(R Z4366 u91 91),Z899,Z899⟩,⟨(R u65 Z1694 65),(R Z5257 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,(R Z6554 u30 30),Z2663,Z2663⟩⟩,⟨⟨Z301,Z3679,(R (R (R Z7452 u30 30) u64 64) u128 128),Z301⟩,⟨(R Z1100 u30 30),(R (R Z4635 u45 45) u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1931,(R Z5498 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2781 117),Z6788,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z492 u78 78),Z3876,(R (R Z7677 u64 64) u128 128),(R Z492 u78 78)⟩,⟨(R Z1230 u96 96),(R (R Z4811 u78 78) u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2151,Z5809,Z2151,Z2151⟩,⟨(R u121 Z2938 121),Z6942,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4141 u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1475,(R Z4998 u102 102),Z1475,Z1475⟩,⟨Z2365,Z6214,Z2365,Z2365⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7106 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3527,(R (R Z7306 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R Z968 u91 91),(R (R (R Z4482 u45 45) u102 102) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1762,Z5302,Z1762,Z1762⟩,⟨(R u124 Z2700 124),Z6634,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3721,(R (R Z7488 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1127,Z4702,Z1127,Z1127⟩,⟨Z1984,(R (R Z5564 u45 45) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z6831,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3982 u78 78),(R Z7743 u30 30),(R u4 Z548 4)⟩,⟨(R Z1282 u91 91),(R Z4864 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2178,Z5954,Z2178,Z2178⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6996 u30 30),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z733,Z4186,Z733,Z733⟩,⟨(R (R Z1547 u78 78) u96 96),Z5042,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 (R Z2453 u109 109) 111),Z6306,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨(R u111 Z3257 111),(R (R Z7151 u64 64) u128 128),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3572,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),Z4546,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,Z5386,Z1816,Z1816⟩,⟨(R u53 Z2729 53),Z6713,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3786,Z7535,(R u68 Z377 68)⟩,⟨Z1161,(R Z4746 u78 78),Z1161,Z1161⟩,⟨Z2026,(R (R (R Z5686 u45 45) u102 102) u109 109),Z2026,Z2026⟩,⟨Z2891,(R (R Z6873 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z587 68),(R Z4015 u78 78),(R (R Z7775 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1329,(R Z4900 u78 78),Z1329,Z1329⟩,⟨(R Z2215 u47 47),Z6022,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7038,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u111 Z749 111),Z4248,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 Z1563 32),(R (R (R Z5130 u45 45) u102 102) u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6382,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z7197,(R u1 Z5 1)⟩,⟨(R u32 Z761 32),(R Z4266 u102 102),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1568,Z5156,Z1568,Z1568⟩,⟨Z2580,Z6416,Z2580,Z2580⟩⟩,⟨⟨(R u68 Z174 68),Z3585,Z7373,(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),(R (R Z4558 u45 45) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R (R Z5395 u45 45) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3797,Z7576,(R u1 Z389 1)⟩,⟨Z1169,(R Z4758 u78 78),Z1169,Z1169⟩,⟨Z2042,(R Z5707 u102 102),Z2042,Z2042⟩,⟨Z2901,Z6884,Z2901,Z2901⟩⟩,⟨⟨Z599,(R (R (R Z4020 u45 45) u78 78) u109 109),Z7787,Z599⟩,⟨Z1337,Z4919,Z1337,Z1337⟩,⟨(R u111 Z2222 111),Z6042,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3039 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3430,(R Z7251 u30 30),(R u65 Z28 65)⟩,⟨Z864,(R Z4326 u91 91),Z864,Z864⟩,⟨(R u32 Z1612 32),(R Z5208 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2634,(R (R Z6492 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨Z228,Z3633,Z7423,Z228⟩,⟨(R u117 Z1064 117),Z4614,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R (R (R Z5465 u45 45) u91 91) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),Z6770,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z459,Z3837,(R Z7648 u30 30),Z459⟩,⟨(R u32 Z1196 32),(R Z4797 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2119 121),Z5774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),Z6920,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z657,(R (R Z4090 u45 45) u109 109),Z7821,Z657⟩,⟨(R u32 Z1400 32),(R (R (R Z4958 u45 45) u91 91) u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6146,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7076,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3475,(R (R Z7292 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,(R (R Z4390 u45 45) u109 109),Z914,Z914⟩,⟨Z1717,Z5267,Z1717,Z1717⟩,⟨Z2673,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z317,Z3689,Z7461,Z317⟩,⟨Z1110,(R (R Z4646 u45 45) u109 109),Z1110,Z1110⟩,⟨Z1940,(R Z5530 u102 102),Z1940,Z1940⟩,⟨(R Z2805 u102 102),(R (R Z6805 u64 64) u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z505,Z3881,(R Z7688 u30 30),Z505⟩,⟨Z1235,(R (R Z4839 u78 78) u102 102),Z1235,Z1235⟩,⟨Z2161,(R (R Z5826 u45 45) u109 109),Z2161,Z2161⟩,⟨(R u121 Z2943 121),Z6967,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z710,Z4154,Z710,Z710⟩,⟨Z1485,Z5010,Z1485,Z1485⟩,⟨(R (R Z2371 u45 45) u48 48),Z6242,(R (R Z2371 u45 45) u48 48),(R (R Z2371 u45 45) u48 48)⟩,⟨(R Z3206 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3534,(R Z7333 u30 30),(R u4 Z158 4)⟩,⟨(R u4 Z978 4),(R Z4494 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1776,(R Z5326 u91 91),Z1776,Z1776⟩,⟨(R u124 Z2707 124),Z6658,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3732,(R (R Z7500 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1135,Z4714,Z1135,Z1135⟩,⟨Z2004,(R Z5654 u102 102),Z2004,Z2004⟩,⟨(R u117 Z2843 117),(R Z6844 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3990 u78 78) u91 91),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R Z1311 u30 30),(R Z4872 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2184,Z5974,Z2184,Z2184⟩,⟨(R u121 Z2979 121),Z7011,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u111 Z738 111),Z4198,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5053,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6330,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3331,(R (R Z7166 u64 64) u128 128),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,Z7220,(R u1 Z12 1)⟩,⟨(R Z780 u48 48),Z4278,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1572,(R (R Z5166 u45 45) u109 109),Z1572,Z1572⟩,⟨Z2585,Z6430,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z181 1),Z3593,Z7384,(R u1 Z181 1)⟩,⟨(R u53 Z1030 53),Z4570,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1834 4),Z5417,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6741,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3806,Z7586,(R u65 Z415 65)⟩,⟨Z1177,(R (R Z4769 u78 78) u91 91),Z1177,Z1177⟩,⟨Z2062,(R (R Z5727 u45 45) u109 109),Z2062,Z2062⟩,⟨Z2908,Z6897,Z2908,Z2908⟩⟩,⟨⟨(R Z621 u45 45),(R Z4030 u78 78),(R (R Z7796 u64 64) u128 128),(R Z621 u45 45)⟩,⟨Z1346,(R Z4925 u102 102),Z1346,Z1346⟩,⟨(R u111 Z2228 111),(R Z6062 u30 30),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 Z3092 124),Z7059,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,Z7261,(R u65 Z32 65)⟩,⟨Z885,(R (R (R Z4338 u45 45) u91 91) u109 109),Z885,Z885⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5224,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2646,(R (R Z6530 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z251,Z3642,(R (R Z7433 u64 64) u128 128),Z251⟩,⟨Z1076,(R (R Z4626 u45 45) u109 109),Z1076,Z1076⟩,⟨(R u53 Z1874 53),(R Z5479 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z6779,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z466,Z3854,(R (R Z7659 u64 64) u128 128),Z466⟩,⟨Z1211,(R (R Z4802 u78 78) u91 91),Z1211,Z1211⟩,⟨Z2136,(R (R Z5790 u45 45) u109 109),Z2136,Z2136⟩,⟨(R u121 Z2931 121),Z6928,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,Z4114,(R (R Z7829 u64 64) u128 128),Z665⟩,⟨(R u124 Z1436 124),Z4975,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2278 124),(R (R Z6168 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7084,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3493,Z7296,(R u68 (R u65 Z115 65) 68)⟩,⟨Z935,Z4404,Z935,Z935⟩,⟨Z1735,Z5283,Z1735,Z1735⟩,⟨(R Z2691 u60 60),Z6594,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z328,Z3696,Z7470,Z328⟩,⟨Z1116,Z4676,Z1116,Z1116⟩,⟨Z1946,(R (R Z5543 u45 45) u109 109),Z1946,Z1946⟩,⟨(R u53 Z2809 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z517,Z3885,Z7708,Z517⟩,⟨(R u57 Z1253 57),(R (R Z4848 u78 78) u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2167,(R (R Z5831 u45 45) u109 109),Z2167,Z2167⟩,⟨(R u57 Z2951 57),Z6978,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z717,Z4165,Z717,Z717⟩,⟨Z1497,Z5023,Z1497,Z1497⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6258,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3211,(R Z7132 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3540,Z7349,(R u68 Z162 68)⟩,⟨(R u4 Z986 4),Z4514,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R Z5361 u102 102),Z1789,Z1789⟩,⟨(R u53 Z2721 53),Z6674,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3775,Z7514,(R u68 Z361 68)⟩,⟨Z1153,(R Z4735 u78 78),Z1153,Z1153⟩,⟨Z2010,(R Z5671 u102 102),Z2010,Z2010⟩,⟨(R u117 Z2848 117),Z6852,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4004 u78 78) u102 102),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1315,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1315,Z1315⟩,⟨Z2188,Z5986,Z2188,Z2188⟩,⟨Z2999,(R (R Z7021 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z742,Z4218,Z742,Z742⟩,⟨(R u32 Z1556 32),Z5072,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 Z2495 112),(R (R Z6348 u64 64) u128 128),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3341,Z7176,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,Z7229,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z4291,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1595,(R (R Z5171 u45 45) u109 109),Z1595,Z1595⟩,⟨Z2602,(R Z6454 u30 30),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z207 65),Z3613,(R (R Z7394 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u53 Z1041 53),Z4588,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R (R Z5443 u91 91) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z6749,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3827,Z7597,(R u65 Z424 65)⟩,⟨Z1181,(R (R Z4787 u78 78) u102 102),Z1181,Z1181⟩,⟨(R u112 Z2076 112),Z5738,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2914 57),Z6905,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4042 u78 78),(R (R Z7802 u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨Z1358,Z4936,Z1358,Z1358⟩,⟨(R u111 Z2234 111),(R (R Z6100 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7067 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3462,Z7274,(R u4 (R u1 Z36 1) 4)⟩,⟨Z894,(R Z4354 u91 91),Z894,Z894⟩,⟨(R u1 Z1663 1),Z5234,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z6542 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3674,(R Z7445 u30 30),(R (R Z279 u78 78) u102 102)⟩,⟨Z1095,(R (R Z4632 u45 45) u109 109),Z1095,Z1095⟩,⟨(R u117 Z1913 117),(R (R (R Z5484 u45 45) u91 91) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),Z6784,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3873,Z7669,(R Z488 u78 78)⟩,⟨Z1221,(R (R Z4807 u78 78) u91 91),Z1221,Z1221⟩,⟨Z2145,(R (R Z5795 u45 45) u109 109),Z2145,Z2145⟩,⟨(R u121 Z2935 121),Z6937,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4129 u91 91),(R (R Z7845 u64 64) u128 128),(R Z675 u30 30)⟩,⟨(R Z1470 u30 30),(R Z4992 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6186,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7095,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3503,Z7301,(R u4 Z145 4)⟩,⟨(R Z964 u91 91),Z4418,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1746,(R (R Z5288 u45 45) u109 109),Z1746,Z1746⟩,⟨Z2696,(R (R Z6626 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨Z333,Z3712,(R (R Z7482 u64 64) u128 128),Z333⟩,⟨Z1124,Z4690,Z1124,Z1124⟩,⟨Z1950,(R (R Z5560 u45 45) u109 109),Z1950,Z1950⟩,⟨(R u53 Z2819 53),Z6823,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z544 u91 91),(R Z3974 u78 78),(R Z7734 u30 30),(R Z544 u91 91)⟩,⟨(R u121 Z1271 121),(R Z4858 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,Z5856,Z2175,Z2175⟩,⟨(R u57 Z2955 57),(R Z6992 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z729 u47 47),Z4174,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1533,(R (R Z5032 u45 45) u109 109),Z1533,Z1533⟩,⟨(R u112 (R u111 Z2437 111) 112),Z6294,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7141,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3568,(R Z7356 u30 30),(R u68 Z166 68)⟩,⟨(R u68 Z999 68),Z4530,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,Z5376,Z1813,Z1813⟩,⟨(R u53 Z2725 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3782,(R Z7526 u30 30),(R u68 Z371 68)⟩,⟨Z1157,(R Z4740 u78 78),Z1157,Z1157⟩,⟨(R u111 Z2020 111),(R (R (R Z5682 u45 45) u102 102) u109 109),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2881 u64 64),Z6865,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4011 u78 78),Z7769,(R u68 Z581 68)⟩,⟨Z1325,(R Z4893 u78 78),Z1325,Z1325⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨(R u57 Z3013 57),(R (R Z7033 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u111 Z746 111),Z4234,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 Z1560 32),(R Z5101 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6364 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,Z7184,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,Z7244,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4310,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5189,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2610,Z6486,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z214 65),Z3617,(R (R Z7410 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u117 Z1056 117),Z4598,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),(R (R Z5453 u91 91) u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3831,(R (R Z7642 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u32 Z1187 32),(R (R (R Z4791 u45 45) u78 78) u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2091 57),(R (R Z5763 u45 45) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2920 57),Z6910,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4058,(R (R Z7811 u64 64) u128 128),(R Z651 u109 109)⟩,⟨Z1394,Z4950,Z1394,Z1394⟩,⟨Z2246,Z6118,Z2246,Z2246⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7072 u30 30),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3469,Z7283,(R u68 (R u65 Z62 65) 68)⟩,⟨Z903,(R Z4368 u91 91),Z903,Z903⟩,⟨(R u65 Z1698 65),Z5258,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z6562 u30 30),Z2665,Z2665⟩⟩,⟨⟨Z302,Z3680,Z7454,Z302⟩,⟨(R Z1101 u30 30),(R (R Z4641 u45 45) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1933,(R Z5508 u91 91),Z1933,Z1933⟩,⟨(R u117 Z2783 117),Z6789,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z493,Z3877,(R (R Z7681 u64 64) u128 128),Z493⟩,⟨Z1231,(R (R Z4812 u78 78) u91 91),Z1231,Z1231⟩,⟨Z2154,Z5810,Z2154,Z2154⟩,⟨(R u121 Z2939 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z705,(R Z4142 u102 102),Z705,Z705⟩,⟨Z1476,(R Z5000 u102 102),Z1476,Z1476⟩,⟨Z2366,(R (R Z6230 u64 64) u128 128),Z2366,Z2366⟩,⟨Z3201,(R Z7108 u30 30),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3528,(R (R Z7319 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R Z969 u91 91),(R (R (R Z4483 u45 45) u102 102) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1763 u102 102),Z5308,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u124 Z2701 124),Z6638,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3725,Z7490,(R u4 Z340 4)⟩,⟨Z1128,Z4704,Z1128,Z1128⟩,⟨(R Z1998 u47 47),(R (R Z5565 u45 45) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3984 u78 78),(R Z7744 u30 30),(R u4 Z551 4)⟩,⟨Z1288,(R Z4866 u78 78),Z1288,Z1288⟩,⟨Z2179,Z5958,Z2179,Z2179⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6997 u30 30),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z734,Z4188,Z734,Z734⟩,⟨(R Z1548 u96 96),Z5045,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z6310 u30 30),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨(R Z3259 u128 128),Z7154,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3574,Z7364,(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),Z4548,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,Z5388,Z1817,Z1817⟩,⟨(R u53 Z2732 53),Z6716,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3787,(R (R Z7538 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1162,(R Z4747 u78 78),Z1162,Z1162⟩,⟨Z2030,(R Z5693 u102 102),Z2030,Z2030⟩,⟨Z2892,Z6874,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z589 68),(R Z4016 u78 78),Z7778,(R u68 Z589 68)⟩,⟨Z1330,(R Z4903 u78 78),Z1330,Z1330⟩,⟨Z2217,(R (R Z6026 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7041,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u111 Z750 111),Z4250,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1564,(R Z5136 u102 102),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R Z7192 u30 30),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,Z7198,(R u1 Z8 1)⟩,⟨(R u32 Z764 32),Z4270,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1569,(R (R Z5157 u45 45) u109 109),Z1569,Z1569⟩,⟨Z2581,Z6418,Z2581,Z2581⟩⟩,⟨⟨Z175,Z3586,(R (R Z7376 u64 64) u128 128),Z175⟩,⟨(R u68 Z1016 68),(R (R Z4560 u45 45) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R (R Z5396 u45 45) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6736,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3799,(R (R Z7577 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1172,(R (R (R Z4760 u45 45) u78 78) u109 109),Z1172,Z1172⟩,⟨(R Z2052 u48 48),(R (R Z5709 u45 45) u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2904,Z6885,Z2904,Z2904⟩⟩,⟨⟨Z602,(R Z4025 u78 78),(R (R Z7790 u64 64) u128 128),Z602⟩,⟨Z1338,Z4920,Z1338,Z1338⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨(R u124 Z3086 124),Z7053,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3441,(R Z7253 u30 30),(R u65 Z29 65)⟩,⟨Z877,(R Z4330 u91 91),Z877,Z877⟩,⟨(R u32 Z1614 32),(R Z5211 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2635,(R Z6494 u30 30),Z2635,Z2635⟩⟩,⟨⟨Z248,Z3635,(R Z7424 u30 30),Z248⟩,⟨(R u117 Z1065 117),Z4616,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z5472 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z6773,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z461,Z3839,(R (R (R Z7651 u30 30) u64 64) u128 128),Z461⟩,⟨(R u32 Z1197 32),(R Z4798 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2123 121),Z5778,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),(R Z6922 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z659,(R (R Z4092 u45 45) u109 109),Z7823,Z659⟩,⟨(R u32 Z1405 32),(R Z4960 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2269 112),Z6150,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7077,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3488,Z7293,(R u4 (R u1 Z90 1) 4)⟩,⟨Z916,Z4397,Z916,Z916⟩,⟨Z1726,(R (R Z5269 u45 45) u109 109),Z1726,Z1726⟩,⟨Z2678,Z6570,Z2678,Z2678⟩⟩,⟨⟨Z321,Z3690,Z7462,Z321⟩,⟨Z1113,(R (R Z4647 u45 45) u109 109),Z1113,Z1113⟩,⟨Z1942,(R Z5531 u102 102),Z1942,Z1942⟩,⟨Z2806,Z6806,Z2806,Z2806⟩⟩,⟨⟨Z512,Z3882,(R (R (R Z7696 u30 30) u64 64) u128 128),Z512⟩,⟨(R u57 Z1239 57),(R (R (R (R Z4841 u45 45) u78 78) u102 102) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2162,(R (R Z5827 u45 45) u109 109),Z2162,Z2162⟩,⟨(R u121 Z2944 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z711,(R (R Z4157 u45 45) u109 109),Z711,Z711⟩,⟨Z1487,(R (R Z5013 u45 45) u109 109),Z1487,Z1487⟩,⟨(R u112 Z2386 112),Z6246,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3207 u128 128),(R Z7128 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3536,Z7335,(R u68 Z159 68)⟩,⟨(R u4 Z980 4),(R Z4498 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,(R (R Z5332 u45 45) u109 109),Z1782,Z1782⟩,⟨(R u124 Z2709 124),(R (R Z6669 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3749,Z7503,(R u4 Z351 4)⟩,⟨Z1137,Z4718,Z1137,Z1137⟩,⟨Z2007,(R (R (R Z5655 u45 45) u102 102) u109 109),Z2007,Z2007⟩,⟨(R u117 Z2844 117),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3991 u78 78) u91 91),(R Z7754 u30 30),(R u4 Z561 4)⟩,⟨Z1312,(R Z4874 u78 78),Z1312,Z1312⟩,⟨Z2185,Z5978,Z2185,Z2185⟩,⟨(R u121 Z2980 121),Z7012,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,(R Z4206 u102 102),Z739,Z739⟩,⟨Z1553,Z5056,Z1553,Z1553⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6334,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3333,(R (R Z7169 u64 64) u128 128),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3412,Z7223,(R u1 Z13 1)⟩,⟨(R u112 Z791 112),(R (R Z4281 u45 45) u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1573,(R (R Z5167 u45 45) u109 109),Z1573,Z1573⟩,⟨Z2598,(R (R Z6446 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z186 1),Z3594,(R (R Z7387 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u53 Z1032 53),Z4574,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z6742,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3808,(R (R Z7587 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1178,(R (R (R Z4776 u45 45) u78 78) u109 109),Z1178,Z1178⟩,⟨(R u112 Z2064 112),(R (R Z5728 u45 45) u109 109),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2909 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z637,(R Z4032 u78 78),Z7797,Z637⟩,⟨Z1347,Z4927,Z1347,Z1347⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨(R u124 Z3093 124),Z7060,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3455,(R (R Z7264 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z887,(R (R (R Z4340 u45 45) u91 91) u109 109),Z887,Z887⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5227 u45 45) u109 109),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2649,(R (R Z6532 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z254,Z3647,Z7440,Z254⟩,⟨Z1079,(R (R Z4628 u45 45) u109 109),Z1079,Z1079⟩,⟨(R u53 Z1877 53),(R Z5480 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2759 53),Z6780,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z476,Z3861,Z7661,Z476⟩,⟨Z1212,(R (R Z4803 u78 78) u91 91),Z1212,Z1212⟩,⟨Z2138,(R (R Z5791 u45 45) u109 109),Z2138,Z2138⟩,⟨(R u121 Z2932 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z667,Z4119,(R (R Z7836 u64 64) u128 128),Z667⟩,⟨(R (R Z1441 u91 91) u96 96),Z4977,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2279 112),Z6170,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,Z7086,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3495,(R Z7297 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z938,Z4406,Z938,Z938⟩,⟨Z1736,Z5284,Z1736,Z1736⟩,⟨(R Z2692 u60 60),(R (R Z6598 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z329,Z3707,Z7475,Z329⟩,⟨Z1119,Z4677,Z1119,Z1119⟩,⟨Z1947,Z5545,Z1947,Z1947⟩,⟨(R u53 Z2810 53),(R Z6819 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3886,(R (R Z7711 u64 64) u128 128),(R Z540 u91 91)⟩,⟨(R u57 Z1254 57),(R (R (R Z4851 u45 45) u78 78) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2169,(R (R Z5833 u45 45) u109 109),Z2169,Z2169⟩,⟨(R u57 Z2952 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z719,Z4166,Z719,Z719⟩,⟨Z1498,Z5028,Z1498,Z1498⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6278,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7133 u30 30),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3563,(R (R Z7352 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u4 Z987 4),Z4520,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,(R Z5362 u102 102),Z1799,Z1799⟩,⟨(R u53 Z2722 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3776,Z7515,(R u68 Z365 68)⟩,⟨Z1154,(R (R Z4736 u78 78) u91 91),Z1154,Z1154⟩,⟨(R u111 Z2012 111),(R (R (R Z5672 u45 45) u102 102) u109 109),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2859,(R (R Z6855 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z574 68),(R Z4006 u78 78),(R Z7764 u30 30),(R u68 Z574 68)⟩,⟨Z1316,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1316,Z1316⟩,⟨Z2189,(R Z5990 u30 30),Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z743,Z4220,Z743,Z743⟩,⟨(R u32 Z1557 32),(R (R Z5080 u45 45) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2498 112),Z6350,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3351,(R Z7178 u30 30),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z7230,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4294,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1599,Z5182,Z1599,Z1599⟩,⟨Z2607,Z6458,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z208 65),Z3614,(R (R Z7397 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u53 Z1043 53),(R (R Z4589 u45 45) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),(R (R Z5444 u91 91) u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z6752,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3828,Z7601,(R u65 Z427 65)⟩,⟨Z1182,(R Z4788 u78 78),Z1182,Z1182⟩,⟨(R Z2079 u102 102),Z5746,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2916 57),(R Z6907 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4046 u78 78),Z7806,(R (R Z648 u78 78) u109 109)⟩,⟨Z1363,(R Z4937 u91 91),Z1363,Z1363⟩,⟨Z2235,Z6106,Z2235,Z2235⟩,⟨(R (R u124 Z3100 124) u128 128),Z7068,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3463,(R (R Z7277 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z895,(R Z4362 u91 91),Z895,Z895⟩,⟨(R u65 Z1689 65),(R Z5247 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R Z6546 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3675,(R Z7447 u30 30),(R (R Z280 u78 78) u102 102)⟩,⟨(R Z1097 u30 30),(R (R Z4633 u45 45) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R (R Z5486 u45 45) u91 91) u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2763 53),Z6786,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z490,Z3874,(R (R Z7672 u64 64) u128 128),Z490⟩,⟨Z1224,(R (R Z4808 u78 78) u91 91),Z1224,Z1224⟩,⟨Z2147,Z5802,Z2147,Z2147⟩,⟨(R u121 Z2936 121),Z6938,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4130 u91 91),(R (R Z7848 u64 64) u128 128),(R Z676 u30 30)⟩,⟨(R Z1471 u30 30),(R (R (R Z4994 u45 45) u102 102) u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6194 u30 30),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7096,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3505,Z7302,(R u4 Z146 4)⟩,⟨Z966,(R Z4474 u102 102),Z966,Z966⟩,⟨(R Z1760 u102 102),(R (R Z5290 u45 45) u109 109),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u124 Z2697 124),(R (R Z6628 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z334,Z3713,Z7484,Z334⟩,⟨Z1125,Z4692,Z1125,Z1125⟩,⟨Z1977,(R (R Z5561 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z6825,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z545 u91 91),(R Z3976 u78 78),(R Z7739 u30 30),(R Z545 u91 91)⟩,⟨(R u121 Z1279 121),(R (R (R Z4860 u45 45) u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2176,Z5859,Z2176,Z2176⟩,⟨(R u57 Z2956 57),(R Z6994 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z730 u47 47),Z4182,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1535,(R (R Z5034 u45 45) u109 109),Z1535,Z1535⟩,⟨(R u111 Z2446 111),Z6298,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R Z3237 u47 47),(R (R Z7144 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3569,(R Z7357 u30 30),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),Z4532,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,Z5381,Z1814,Z1814⟩,⟨(R u53 Z2726 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3783,(R Z7527 u30 30),(R u68 Z372 68)⟩,⟨Z1158,(R Z4741 u78 78),Z1158,Z1158⟩,⟨(R u111 Z2021 111),(R (R (R Z5683 u45 45) u102 102) u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2882,(R (R Z6868 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z583 68),(R Z4012 u78 78),Z7771,(R u68 Z583 68)⟩,⟨Z1326,(R Z4896 u78 78),Z1326,Z1326⟩,⟨(R Z2210 u47 47),Z6010,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3014 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u111 Z747 111),Z4238,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1561 32),(R (R Z5107 u45 45) u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6366,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R (R Z7187 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,(R (R Z7247 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4312,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1603 u96 96),Z5192,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2611,(R (R Z6489 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z218 65),Z3618,Z7411,(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),Z4600,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),(R (R (R Z5456 u45 45) u91 91) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6764,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,Z3832,(R Z7645 u30 30),Z436⟩,⟨(R u32 Z1190 32),(R Z4793 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2093 57),(R (R Z5764 u45 45) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2921 57),Z6913,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z653,(R Z4062 u91 91),Z7813,Z653⟩,⟨(R u32 Z1395 32),Z4951,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2264 u48 48),(R Z6130 u30 30),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7073,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3470,(R (R Z7286 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z908,(R Z4374 u102 102),Z908,Z908⟩,⟨(R u65 Z1700 65),(R (R Z5260 u45 45) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z303,Z3683,Z7455,Z303⟩,⟨(R Z1102 u30 30),(R (R Z4642 u45 45) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1935,(R (R (R Z5524 u45 45) u102 102) u109 109),Z1935,Z1935⟩,⟨(R u117 Z2784 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z499,Z3878,Z7683,Z499⟩,⟨(R Z1232 u96 96),(R (R (R Z4818 u45 45) u78 78) u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2157,Z5816,Z2157,Z2157⟩,⟨(R u121 Z2940 121),(R Z6949 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z706,Z4145,Z706,Z706⟩,⟨Z1479,(R Z5001 u102 102),Z1479,Z1479⟩,⟨Z2367,(R (R Z6232 u64 64) u128 128),Z2367,Z2367⟩,⟨Z3203,Z7109,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3530,Z7321,(R u4 Z153 4)⟩,⟨Z970,(R (R (R Z4484 u45 45) u102 102) u109 109),Z970,Z970⟩,⟨(R Z1764 u102 102),Z5309,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u124 Z2703 124),(R (R Z6650 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3726,Z7492,(R u4 Z341 4)⟩,⟨Z1129,Z4706,Z1129,Z1129⟩,⟨(R Z2001 u47 47),Z5579,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2834 117),(R Z6839 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3986 u78 78),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1296,(R Z4867 u78 78),Z1296,Z1296⟩,⟨Z2180,Z5962,Z2180,Z2180⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u111 Z735 111),Z4190,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5046,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6314,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3575,Z7366,(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),Z4552,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,(R (R Z5391 u45 45) u109 109),Z1818,Z1818⟩,⟨(R u53 Z2734 53),(R Z6721 u30 30),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3789,(R (R Z7545 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1163,(R Z4752 u78 78),Z1163,Z1163⟩,⟨Z2033,(R Z5696 u102 102),Z2033,Z2033⟩,⟨Z2895,(R (R Z6877 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R Z7781 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1331,Z4904,Z1331,Z1331⟩,⟨Z2219,(R (R Z6028 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7045,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u111 Z751 111),Z4252,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1565,(R (R Z5140 u45 45) u109 109),Z1565,Z1565⟩,⟨Z2560,(R (R Z6400 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3375,Z7193,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R (R Z7201 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u32 Z766 32),Z4274,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1570,Z5161,Z1570,Z1570⟩,⟨Z2582,Z6422,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3589,Z7379,(R u1 Z176 1)⟩,⟨Z1023,Z4566,Z1023,Z1023⟩,⟨(R u4 Z1831 4),Z5407,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),(R Z6738 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3801,Z7579,(R u1 Z398 1)⟩,⟨Z1175,(R Z4764 u78 78),Z1175,Z1175⟩,⟨(R Z2055 u48 48),(R (R Z5717 u45 45) u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2906 u128 128),Z6886,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z605,(R Z4026 u78 78),Z7792,Z605⟩,⟨Z1339,(R Z4922 u91 91),Z1339,Z1339⟩,⟨Z2225,Z6054,Z2225,Z2225⟩,⟨(R u124 Z3087 124),Z7056,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3445,(R (R (R Z7256 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z879,(R Z4334 u91 91),Z879,Z879⟩,⟨(R u32 Z1623 32),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2639,Z6498,Z2639,Z2639⟩⟩,⟨⟨Z249,Z3637,Z7425,Z249⟩,⟨(R u117 Z1067 117),Z4620,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1865,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1865,Z1865⟩,⟨(R u53 Z2756 53),Z6775,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z462,Z3840,Z7652,Z462⟩,⟨(R u32 Z1200 32),(R (R Z4799 u78 78) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2125 121),Z5782,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),Z6923,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z661,Z4098,(R (R Z7826 u64 64) u128 128),Z661⟩,⟨(R Z1418 u60 60),(R Z4965 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2271 124),Z6154,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7078,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3489,Z7294,(R u4 (R u1 Z91 1) 4)⟩,⟨Z917,Z4398,Z917,Z917⟩,⟨Z1729,Z5276,Z1729,Z1729⟩,⟨Z2679,Z6578,Z2679,Z2679⟩⟩,⟨⟨Z323,Z3691,Z7464,Z323⟩,⟨Z1114,(R (R Z4648 u45 45) u109 109),Z1114,Z1114⟩,⟨Z1944,(R (R Z5534 u45 45) u109 109),Z1944,Z1944⟩,⟨(R u53 Z2807 53),Z6807,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z514,Z3883,Z7701,Z514⟩,⟨(R u57 Z1242 57),(R (R Z4843 u78 78) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,(R (R Z5828 u45 45) u109 109),Z2164,Z2164⟩,⟨(R u121 Z2945 121),(R Z6972 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z713,(R (R Z4158 u45 45) u109 109),Z713,Z713⟩,⟨Z1495,Z5020,Z1495,Z1495⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),Z6250,(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨(R Z3208 u128 128),(R Z7129 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3538,Z7339,(R u68 Z160 68)⟩,⟨(R u4 Z982 4),(R Z4506 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,Z5339,Z1787,Z1787⟩,⟨(R u124 Z2710 124),(R (R Z6670 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3756,Z7508,(R u4 Z352 4)⟩,⟨Z1146,Z4730,Z1146,Z1146⟩,⟨(R u111 Z2008 111),(R Z5663 u102 102),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2845 117),Z6849,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3994 u78 78),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R Z1313 u30 30),(R Z4875 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2186,Z5981,Z2186,Z2186⟩,⟨(R u121 Z2981 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u111 Z740 111),Z4210,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u32 Z1554 32),(R (R Z5065 u45 45) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2491 112),Z6342,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3337,(R (R Z7172 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,(R (R Z7226 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u112 Z793 112),(R (R Z4282 u45 45) u109 109),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1593,(R (R Z5168 u45 45) u109 109),Z1593,Z1593⟩,⟨Z2599,(R (R Z6448 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z202 65),Z3595,Z7388,(R u65 Z202 65)⟩,⟨(R u53 Z1033 53),Z4582,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1837 4),(R Z5429 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),Z6744,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3823,(R Z7588 u30 30),(R u65 Z421 65)⟩,⟨Z1179,(R Z4780 u78 78),Z1179,Z1179⟩,⟨Z2066,(R (R Z5730 u45 45) u109 109),Z2066,Z2066⟩,⟨(R Z2910 u128 128),Z6901,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z639,(R Z4033 u78 78),Z7799,Z639⟩,⟨Z1349,Z4928,Z1349,Z1349⟩,⟨(R u111 Z2232 111),Z6086,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u124 Z3094 124),Z7062,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z7267,(R u65 Z34 65)⟩,⟨Z888,(R Z4346 u91 91),Z888,Z888⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5231,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2658,(R Z6534 u30 30),Z2658,Z2658⟩⟩,⟨⟨(R Z275 u78 78),Z3651,(R (R Z7443 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1082,(R (R Z4629 u45 45) u109 109),Z1082,Z1082⟩,⟨(R u53 Z1881 53),(R (R (R Z5482 u45 45) u91 91) u109 109),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2760 53),Z6781,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z482,Z3866,Z7663,Z482⟩,⟨Z1215,(R (R Z4804 u78 78) u91 91),Z1215,Z1215⟩,⟨Z2141,(R (R Z5792 u45 45) u109 109),Z2141,Z2141⟩,⟨(R u121 Z2933 121),Z6934,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4122,(R (R Z7839 u64 64) u128 128),Z670⟩,⟨Z1447,Z4978,Z1447,Z1447⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6174,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R Z3179 u64 64),Z7091,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3498,Z7298,(R u68 (R u65 Z117 65) 68)⟩,⟨Z940,Z4414,Z940,Z940⟩,⟨Z1738,(R (R Z5286 u45 45) u109 109),Z1738,Z1738⟩,⟨Z2693,(R (R Z6600 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z330,Z3708,(R (R Z7478 u64 64) u128 128),Z330⟩,⟨Z1122,Z4678,Z1122,Z1122⟩,⟨Z1948,(R (R Z5551 u45 45) u109 109),Z1948,Z1948⟩,⟨(R u53 Z2817 53),Z6820,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z541,Z3907,(R (R Z7729 u64 64) u128 128),Z541⟩,⟨(R u121 Z1268 121),(R Z4854 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,(R (R Z5834 u45 45) u109 109),Z2171,Z2171⟩,⟨(R u57 Z2953 57),Z6988,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z722,Z4170,Z722,Z722⟩,⟨Z1499,(R (R Z5030 u45 45) u109 109),Z1499,Z1499⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z6290 u64 64) u128 128),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨(R Z3233 u64 64),(R (R (R Z7136 u30 30) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3564,(R Z7353 u30 30),(R u68 Z164 68)⟩,⟨(R u4 Z989 4),(R (R Z4521 u45 45) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,(R (R Z5365 u45 45) u109 109),Z1805,Z1805⟩,⟨(R u53 Z2723 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3778,(R (R Z7521 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1155,(R Z4737 u78 78),Z1155,Z1155⟩,⟨Z2013,(R Z5675 u102 102),Z2013,Z2013⟩,⟨Z2878,Z6859,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z577 68),(R Z4008 u78 78),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1317,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1317,Z1317⟩,⟨Z2191,Z5994,Z2191,Z2191⟩,⟨(R u57 Z3011 57),Z7027,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4222 u45 45) u109 109),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1558 32),Z5087,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R u112 Z2506 112) u128 128),Z6358,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z7234,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4298,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5185,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2608,Z6470,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z212 65),Z3615,Z7398,(R u65 Z212 65)⟩,⟨Z1044,(R (R Z4590 u45 45) u109 109),Z1044,Z1044⟩,⟨(R u68 Z1853 68),(R (R (R (R Z5446 u45 45) u91 91) u102 102) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R Z6754 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3829,(R (R Z7604 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u32 Z1184 32),(R Z4789 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2083,(R (R Z5753 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6908,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4050,(R (R Z7807 u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨Z1364,(R Z4940 u102 102),Z1364,Z1364⟩,⟨Z2239,Z6110,Z2239,Z2239⟩,⟨(R (R u124 Z3101 124) u128 128),Z7069,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3464,Z7279,(R u4 (R u1 Z38 1) 4)⟩,⟨Z897,(R Z4364 u91 91),Z897,Z897⟩,⟨(R u65 Z1692 65),(R (R (R Z5250 u45 45) u102 102) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,(R Z6550 u30 30),Z2662,Z2662⟩⟩,⟨⟨Z281,Z3677,(R Z7449 u30 30),Z281⟩,⟨(R Z1098 u30 30),(R (R Z4634 u45 45) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,(R (R (R Z5487 u45 45) u91 91) u109 109),Z1928,Z1928⟩,⟨(R u117 Z2780 117),Z6787,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z491 u78 78),Z3875,Z7674,(R Z491 u78 78)⟩,⟨(R Z1229 u96 96),(R (R Z4809 u78 78) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2149,Z5803,Z2149,Z2149⟩,⟨(R u121 Z2937 121),Z6940,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z677 u30 30),Z4134,(R (R Z7851 u64 64) u128 128),(R Z677 u30 30)⟩,⟨Z1474,(R Z4996 u102 102),Z1474,Z1474⟩,⟨Z2348,Z6210,Z2348,Z2348⟩,⟨(R Z3183 u30 30),Z7103,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3524,Z7303,(R u4 Z147 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4481 u45 45) u102 102) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1761 u102 102),(R (R Z5291 u45 45) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2699,Z6630,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z335 4),Z3719,(R (R Z7485 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1126,Z4694,Z1126,Z1126⟩,⟨Z1981,(R (R Z5562 u45 45) u109 109),Z1981,Z1981⟩,⟨(R u53 Z2821 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,(R Z3978 u78 78),(R (R (R Z7740 u30 30) u64 64) u128 128),Z546⟩,⟨(R u121 Z1280 121),(R Z4862 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z5868,Z2177,Z2177⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6995 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z732,Z4185,Z732,Z732⟩,⟨Z1544,(R (R Z5035 u45 45) u109 109),Z1544,Z1544⟩,⟨(R u111 Z2447 111),Z6302,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨(R u111 Z3256 111),Z7148,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3570,(R Z7358 u30 30),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),Z4538,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,(R (R Z5382 u45 45) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3784,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1160,(R (R (R Z4743 u45 45) u78 78) u109 109),Z1160,Z1160⟩,⟨(R u111 Z2023 111),(R (R (R Z5685 u45 45) u102 102) u109 109),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2883 u64 64),Z6870,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4013 u78 78),Z7772,(R u68 Z586 68)⟩,⟨Z1328,(R Z4897 u78 78),Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z6014,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3015 57),Z7037,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z748,Z4246,Z748,Z748⟩,⟨(R u32 Z1562 32),Z5111,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6378,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R Z7248 u30 30),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z4314 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5200 u45 45) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2613,(R (R Z6490 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z219 65),Z3619,Z7412,(R u65 Z219 65)⟩,⟨(R u117 Z1059 117),Z4602,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),(R Z5458 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z6767,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z440,Z3833,(R Z7646 u30 30),Z440⟩,⟨(R u32 Z1191 32),(R Z4794 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2112 121),(R (R Z5766 u45 45) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2922 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z654,Z4066,(R (R Z7814 u64 64) u128 128),Z654⟩,⟨Z1396,(R Z4952 u91 91),Z1396,Z1396⟩,⟨(R Z2266 u60 60),Z6134,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3105,Z7074,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3471,Z7288,(R u68 (R u65 Z64 65) 68)⟩,⟨Z911,Z4382,Z911,Z911⟩,⟨(R u65 Z1703 65),Z5262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z310,Z3684,Z7457,Z310⟩,⟨Z1103,(R (R Z4644 u45 45) u109 109),Z1103,Z1103⟩,⟨Z1937,(R Z5526 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2786 117),(R Z6796 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z500,Z3879,(R (R Z7684 u64 64) u128 128),Z500⟩,⟨(R Z1233 u96 96),(R Z4825 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2158,(R (R Z5823 u45 45) u109 109),Z2158,Z2158⟩,⟨(R u121 Z2941 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z707,Z4146,Z707,Z707⟩,⟨Z1481,Z5002,Z1481,Z1481⟩,⟨Z2368,Z6234,Z2368,Z2368⟩,⟨Z3204,Z7114,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,Z7328,(R u4 Z154 4)⟩,⟨(R u4 Z973 4),(R Z4489 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z5312,Z1765,Z1765⟩,⟨Z2704,(R (R Z6652 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z345 4),Z3727,Z7495,(R u4 Z345 4)⟩,⟨Z1132,Z4708,Z1132,Z1132⟩,⟨(R Z2002 u47 47),Z5583,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2835 117),(R Z6841 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3987 u78 78),(R Z7748 u30 30),(R u4 Z555 4)⟩,⟨Z1302,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1302,Z1302⟩,⟨Z2182,Z5966,Z2182,Z2182⟩,⟨(R u121 Z2977 121),Z7005,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z736,(R Z4194 u91 91),Z736,Z736⟩,⟨(R (R Z1550 u78 78) u96 96),Z5050,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z6322,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3319,(R (R Z7162 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3577,(R (R Z7369 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),Z4554,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R (R Z5392 u45 45) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6725,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,Z3792,(R (R Z7563 u64 64) u128 128),Z384⟩,⟨Z1164,(R (R Z4753 u78 78) u91 91),Z1164,Z1164⟩,⟨Z2036,(R Z5697 u102 102),Z2036,Z2036⟩,⟨Z2897,(R (R Z6880 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4018 u45 45) u78 78) u109 109),Z7783,(R u68 Z592 68)⟩,⟨Z1335,(R Z4909 u102 102),Z1335,Z1335⟩,⟨(R u111 Z2220 111),Z6034,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3036 121),Z7048,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z752,(R Z4254 u91 91),Z752,Z752⟩,⟨Z1566,Z5146,Z1566,Z1566⟩,⟨Z2575,Z6402,Z2575,Z2575⟩,⟨Z3376,Z7194,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36506 ok36506)
