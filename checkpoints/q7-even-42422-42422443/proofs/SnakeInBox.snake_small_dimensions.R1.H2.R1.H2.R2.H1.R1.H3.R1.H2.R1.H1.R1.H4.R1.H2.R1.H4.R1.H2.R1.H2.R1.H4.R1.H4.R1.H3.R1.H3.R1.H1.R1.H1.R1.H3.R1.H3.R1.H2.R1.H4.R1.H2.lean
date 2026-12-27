import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s23706 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 15637815465) (lf 8412553066105004310580) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 1022424880303865918) (lf 44535388872717) (lf 44535388872717)) (lf 17248919761)) (node (node (lf 80999653353768227677749252) (lf 1144039658738401380) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702673) (lf 9371900864724097204300) (lf 11879702673) (lf 11879702673)) (node (lf 1531287650886656082) (lf 7010438366023221690382) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 17114783959)) (node (node (lf 84023517546408279848181766) (lf 113255738097692) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124085) (lf 1144052852273938528) (lf 4094124085) (lf 4094124085)) (node (lf 8523620383) (lf 990899681972748336) (lf 8523620383) (lf 8523620383)) (lf 3244301)) (node (node (lf 794655) (lf 8486529181489698734110) (lf 794655) (lf 794655)) (node (lf 13356277955) (lf 140752723329050) (lf 13356277955) (lf 13356277955)) (lf 909421) (lf 3342663))) (node (node (node (lf 1597603) (lf 86870479028254) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 9371972909123995729972) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 124809335324742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974931)) (node (node (lf 96217938911371) (lf 954857684640038940) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 1026933971449757774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986683991) (lf 6936768487716607623190) (lf 7986683991) (lf 7986683991)) (lf 15638143161)) (node (node (lf 12416393367) (lf 126450683035676) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 1022431474018287628) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 1153035866433257532) (lf 827491) (lf 827491)) (lf 3277089)) (node (node (lf 88253503491431971867082756) (lf 9298086849239174463532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276696404162) (lf 1130506871703568422) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1958091) (lf 3342681))) (node (node (node (lf 335889) (lf 9060433974) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 1144031961552699446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 140754334449752) (lf 131405666967695) (lf 131405666967695)) (lf 2056371)) (node (node (lf 401425) (lf 98962086723612) (lf 401425) (lf 401425)) (node (lf 34638441930791) (lf 1035944469373648980) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 7969849208440028119066) (lf 1777753) (lf 1777753)) (lf 1711436586065756268)) (node (node (lf 102265185853578) (lf 810734797969588254) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228341791) (lf 1022435872199081998) (lf 4228341791) (lf 4228341791)) (lf 128108474179749) (lf 3359023)) (node (node (lf 30239724216359) (lf 9371981911925203976236) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 1022431476434206768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2072813) (lf 3408231))) (node (node (node (lf 1006739467) (lf 1144030862645379156) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 9298113878533520130106) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 6936768482219049484300) (lf 14027432137) (lf 14027432137)) (lf 16980549845)) (node (node (lf 12013723795) (lf 954865381221548060) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 9371981935014948159574) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388194831515674) (lf 6936804530807277813808) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17249067261)) (node (node (lf 4228112399) (lf 9371873817837565493278) (lf 4228112399) (lf 4228112399)) (node (lf 140200551768223) (lf 124809334931478) (lf 140200551768223) (lf 140200551768223)) (lf 9076870067985174806694) (lf 3440955)) (node (node (lf 3825541159) (lf 9371900848231422787630) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 140752723574840) (lf 14027399365) (lf 14027399365)) (lf 1958095) (lf 3506547)))) (node (node (node (node (lf 548871) (lf 112155286536199) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 9371873829932193398836) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 138003474792510) (lf 121510062301387) (lf 121510062301387)) (lf 15638077617)) (node (node (lf 112711552868493) (lf 783713199668314140) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 1135019264605634636) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 990876589946519566) (lf 14832804051) (lf 14832804051)) (lf 17249001657)) (node (node (lf 711652314142883974) (lf 963886874261880860) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33539064504349) (lf 124807187226684) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523571279) (lf 7674701319752812838968) (lf 8523571279) (lf 8523571279)) (lf 3293455)) (node (node (lf 794641) (lf 783720899605282860) (lf 794641) (lf 794641)) (node (lf 14161600707) (lf 1022420480512458788) (lf 14161600707) (lf 14161600707)) (lf 909411) (lf 3178833))) (node (node (node (lf 565253) (lf 1144001175831429150) (lf 565253) (lf 565253)) (node (lf 97318390292645) (lf 102261024309302) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1022435876628267088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 111830139851395718072385586)) (node (node (lf 7600770206283894702214) (lf 1026915279751708700) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622771) (lf 1026933971449806926) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748167) (lf 990895282181341206) (lf 119311441748167) (lf 119311441748167)) (lf 1108019664322756792)) (node (node (lf 14564139161) (lf 126450683084828) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 1044959917515800588) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 140752253911108) (lf 1892579) (lf 1892579)) (lf 3227941)) (node (node (lf 99517145063587) (lf 9371900847131911159852) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 1022431475763118118) (lf 56630687899719) (lf 56630687899719)) (lf 2056395) (lf 3473755))) (node (node (node (lf 1187975) (lf 102263641866298) (lf 1187975) (lf 1187975)) (node (lf 26941189349415) (lf 126450683084854) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074416656526) (lf 17181925596) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 9224480056518695862450)) (node (node (lf 11879456911) (lf 102258474139676) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 9371981933915436531796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565912) (lf 1153035864151556122) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 14020088513050675347516)) (node (node (lf 4093878299) (lf 86867458834462) (lf 4093878299) (lf 4093878299)) (node (lf 8523341879) (lf 140752723230734) (lf 8523341879) (lf 8523341879)) (lf 1892455) (lf 3522863)) (node (node (lf 88859811120682653817520134) (lf 837765192095285294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 1044959919931719728) (lf 5973286983) (lf 5973286983)) (lf 15906676941) (lf 3211625))) (node (node (node (lf 10403029131) (lf 9060483162) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 102261024571450) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 1153024868095590412) (lf 5839167571) (lf 5839167571)) (lf 16443416757)) (node (node (lf 12147957907) (lf 1026922976333217820) (lf 12147957907) (lf 12147957907)) (node (lf 94905178115550791936065562) (lf 138546787385434) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16913244372) (lf 1153022671488221232) (lf 16913244372) (lf 16913244372)) (lf 3416479)) (node (node (lf 87421577519247) (lf 963857187716382750) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650795946142) (lf 1022408385213284378) (lf 139650795946142) (lf 139650795946142)) (lf 15638257893) (lf 3350935)) (node (node (lf 7046766629) (lf 1135002771931217966) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1022425979681292348) (lf 15638077641) (lf 15638077641)) (lf 17114718415) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6442680327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 963869282746941492) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849485) (lf 1022431477776384068) (lf 121509793849485) (lf 121509793849485)) (lf 1071986469257216176)) (node (node (lf 112161729912970) (lf 86867861291036) (lf 112161729912970) (lf 112161729912970)) (node (lf 3691405347) (lf 9371981929517390020684) (lf 3691405347) (lf 3691405347)) (node (lf 134704738771141) (lf 990895281644470286) (lf 134704738771141) (lf 134704738771141)) (lf 17248985321)) (node (node (lf 963857191810515078) (lf 117653784674332) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570860061) (lf 1022407284762116108) (lf 68723570860061) (lf 68723570860061)) (node (lf 5839118367) (lf 990899682509619256) (lf 5839118367) (lf 5839118367)) (lf 3277079)) (node (node (lf 3422855203) (lf 963864884029079596) (lf 3422855203) (lf 3422855203)) (node (lf 55531042086981) (lf 1022431475628900388) (lf 55531042086981) (lf 55531042086981)) (lf 109412288176133264657432618) (lf 3375445))) (node (node (node (lf 319495) (lf 963865986829303854) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 113255738097718) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 1044959922079203408) (lf 44535523106831) (lf 44535523106831)) (lf 2007251)) (node (node (lf 1187857) (lf 95661135872028) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 9371972923417646891086) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 990882088310046746) (lf 118211661586583) (lf 118211661586583)) (lf 1024123)) (node (node (lf 50031738724379) (lf 1144039658134208540) (lf 50031738724379) (lf 50031738724379)) (node (lf 1135011022429913260) (lf 1022401787338113038) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 59930430971941) (lf 140752254074968) (lf 59930430971941) (lf 59930430971941)) (lf 3227943)) (node (node (lf 125905692598437) (lf 9371909854331165917228) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 140752723427366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 3318163))) (node (node (node (lf 1253521) (lf 1144016568994218042) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 1144040757645852726) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 6124994649384040972300) (lf 53331750412365) (lf 53331750412365)) (lf 7852564565)) (node (node (lf 14027202705) (lf 117653515976732) (lf 14027202705) (lf 14027202705)) (node (lf 3825655849) (lf 1135024762163773526) (lf 3825655849) (lf 3825655849)) (node (lf 119311441764553) (lf 6936768495413189017636) (lf 119311441764553) (lf 119311441764553)) (lf 9335178535360133824700)) (node (node (lf 1302559) (lf 837756398552432670) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 1022408384944848918) (lf 34638576148527) (lf 34638576148527)) (lf 108203214782563847118798886) (lf 3473717)) (node (node (lf 783718705347707014) (lf 837765194645454894) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 1022421581366280248) (lf 7047028805) (lf 7047028805)) (lf 15906480301) (lf 3457387))) (node (node (node (lf 11476787339) (lf 125351037239303) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1135009369001033786) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916739) (lf 990899679556829196) (lf 14295916739) (lf 14295916739)) (lf 8523800631)) (node (node (lf 12080840850) (lf 954875276826345500) (lf 12080840850) (lf 12080840850)) (node (lf 105015911276699) (lf 1144039658134208602) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510305359) (lf 7969840213335401267248) (lf 6510305359) (lf 6510305359)) (lf 3383707)) (node (node (lf 855771350710796430) (lf 1026907583170691102) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516145) (lf 1022421579353014298) (lf 516145) (lf 516145)) (lf 15638257865) (lf 3547567)) (node (node (lf 11342766245) (lf 1135002771931267118) (lf 11342766245) (lf 11342766245)) (node (lf 6107553867) (lf 1022435875286089788) (lf 6107553867) (lf 6107553867)) (lf 16040927441) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 139647037456412) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 1035926877187604532) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 140752723673156) (lf 130306155323533) (lf 130306155323533)) (lf 974965)) (node (node (lf 81605370651179753903570950) (lf 94561624227868) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550824099) (lf 963883575995449422) (lf 12550824099) (lf 12550824099)) (node (lf 16443416773) (lf 7010456384819777716246) (lf 16443416773) (lf 16443416773)) (lf 16443449529)) (node (node (lf 466969) (lf 1135024762163740700) (lf 466969) (lf 466969)) (node (lf 4094009373) (lf 1022420478901846028) (lf 4094009373) (lf 4094009373)) (node (lf 6510288977) (lf 1153029269363392572) (lf 6510288977) (lf 6510288977)) (lf 3490077)) (node (node (lf 8338730055520019054755) (lf 837764095133827116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 140752723410980) (lf 117111747322053) (lf 117111747322053)) (lf 1941707) (lf 3178841))) (node (node (node (lf 1368199) (lf 837768495797583924) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 116554675683382) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 124809335472216) (lf 114912858300615) (lf 114912858300615)) (lf 2023635)) (node (node (lf 5435957263) (lf 1144009971319816220) (lf 5435957263) (lf 5435957263)) (node (lf 12685058213) (lf 116554675732564) (lf 12685058213) (lf 12685058213)) (node (lf 1108004270019068054) (lf 990888685379911706) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072827)) (node (node (lf 102815008776339) (lf 774706003769131038) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150149804) (lf 1022418280012775438) (lf 138551150149804) (lf 138551150149804)) (lf 107598678076773038304280612) (lf 3391789)) (node (node (lf 1026915284316102818) (lf 1135001672419639340) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7896134315035445444742) (lf 1130506872374657072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389501005) (lf 3457381))) (node (node (node (lf 1646745) (lf 113258758144078) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 927843784262795322) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 1153006176397639692) (lf 14027448525) (lf 14027448525)) (lf 2007269)) (node (node (lf 1269907) (lf 126450682740764) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 1135024762163822678) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 990888686185218086) (lf 14564368585) (lf 14564368585)) (lf 1153061709118619886)) (node (node (lf 253979) (lf 9371864810638310735902) (lf 253979) (lf 253979)) (node (lf 69823216672815) (lf 1022424877619511318) (lf 69823216672815) (lf 69823216672815)) (lf 128108608413863) (lf 3473719)) (node (node (lf 1035923583015338118) (lf 9371873826633658515502) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 1022435875017654328) (lf 13490512069) (lf 13490512069)) (lf 8523735119) (lf 3482023))) (node (node (node (lf 7453250302387237781643) (lf 139647037456480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524526761) (lf 9372080998813587701818) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 990910674673270796) (lf 1744981) (lf 1744981)) (lf 2089207)) (node (node (lf 14228553880) (lf 1026932871938015260) (lf 14228553880) (lf 14228553880)) (node (lf 9224227824150619963546) (lf 1135032458745249888) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523620439) (lf 7674701315354766327856) (lf 8523620439) (lf 8523620439)) (lf 3260681)) (node (node (lf 104464276177038) (lf 1026907583170740254) (lf 104464276177038) (lf 104464276177038)) (node (lf 466993) (lf 1022435873004388378) (lf 466993) (lf 466993)) (lf 15638241481) (lf 3211591)) (node (node (lf 11879653541) (lf 9372080992216517935150) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 1044959920737026108) (lf 13893198019) (lf 13893198019)) (lf 16040730801) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 15637881001) (lf 9371783757939645825076) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 1022431477373730878) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17248919729)) (node (node (lf 81000833945388945089052676) (lf 1135033558995271782) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686313) (lf 963882476886474828) (lf 11879686313) (lf 11879686313)) (node (lf 1531287650685304900) (lf 990874390923231246) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16577781975)) (node (node (lf 118207768879251) (lf 113256140750876) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124077) (lf 9371981942711529554020) (lf 4094124077) (lf 4094124077)) (node (lf 6107619407) (lf 990906279042613296) (lf 6107619407) (lf 6107619407)) (lf 3162383)) (node (node (lf 237593) (lf 9371972897029367824414) (lf 237593) (lf 237593)) (node (lf 13624713411) (lf 1022408385884373028) (lf 13624713411) (lf 13624713411)) (lf 893027) (lf 3440973))) (node (node (node (lf 873787397950750854) (lf 86870479077406) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 90673421238059478307651620) (lf 9371981916323250487348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 1044959921408114758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974899)) (node (node (lf 113810124955787) (lf 963864884028997660) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716799950966136882) (lf 1035941170838716494) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5973401623) (lf 990888685111476246) (lf 5973401623) (lf 5973401623)) (lf 1153056760913527000)) (node (node (lf 14563877015) (lf 138546787336220) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810909) (lf 1022435872064864268) (lf 68723570810909) (lf 68723570810909)) (node (lf 843875) (lf 990910677894496316) (lf 843875) (lf 843875)) (lf 3326241)) (node (node (lf 88255274378863047984037892) (lf 954857685043019820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276964839618) (lf 1022421580158320678) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1958059) (lf 3359067))) (node (node (node (lf 598033) (lf 9060483126) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 6443188278) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656582) (lf 127558584336488) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1859795)) (node (node (lf 663569) (lf 98962489376796) (lf 663569) (lf 663569)) (node (lf 34638441930775) (lf 1135023662652194900) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 990896381961420826) (lf 53332287348821) (lf 53332287348821)) (lf 14020088513050675347516)) (node (node (lf 102264984453258) (lf 810734800788160542) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 124809334865934) (lf 8523341883) (lf 8523341883)) (lf 9003074085041039229124) (lf 3408175)) (node (node (lf 56628540203047) (lf 9372080991117006307372) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1022435874480783408) (lf 1646665) (lf 1646665)) (lf 1941709) (lf 3424615))) (node (node (node (lf 1812045835) (lf 117654187327493) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904783) (lf 9371900854828492554298) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 990888684440387596) (lf 14027432081) (lf 14027432081)) (lf 16980549813)) (node (node (lf 14161207443) (lf 963872580610506780) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 9372081014206750490710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053717709) (lf 7674674293757002055728) (lf 139103053717709) (lf 139103053717709)) (lf 2105599)) (node (node (lf 253967) (lf 954849988461625374) (lf 253967) (lf 253967)) (node (lf 139650796044462) (lf 1044959918186889238) (lf 139650796044462) (lf 139650796044462)) (lf 1908841) (lf 3473723)) (node (node (lf 7046766631) (lf 963865984212058158) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 140754334187576) (lf 14564270277) (lf 14564270277)) (lf 1958063) (lf 3539315)))) (node (node (node (node (lf 155659) (lf 113258757996572) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 954862083492184116) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 1044959920871243838) (lf 114912724082829) (lf 114912724082829)) (lf 17248690353)) (node (node (lf 94567664820362) (lf 837756396002066460) (lf 94567664820362) (lf 94567664820362)) (node (lf 3691421747) (lf 1035940071327137868) (lf 3691421747) (lf 3691421747)) (node (lf 14295916741) (lf 1153006176531857422) (lf 14295916741) (lf 14295916741)) (lf 16577798361)) (node (node (lf 7895918115861830975622) (lf 116554273030172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 1022395190134030348) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107553823) (lf 7969849224932702535736) (lf 6107553823) (lf 6107553823)) (lf 3162391)) (node (node (lf 10625756948515482959888) (lf 6862999537914772619308) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 14161633475) (lf 1022421580024102948) (lf 14161633475) (lf 14161633475)) (lf 909355) (lf 3244369))) (node (node (node (lf 1105927) (lf 837764097751072812) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 1144016568389681206) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 1130522267685158992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023669)) (node (node (lf 7600842263877932630150) (lf 1035922479140667420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996995749) (lf 1035941170838765646) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 1153024868766679062) (lf 135804250415303) (lf 135804250415303)) (lf 1153056760108089528)) (node (node (lf 1269787) (lf 138546787385372) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 140752723214348) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859779) (lf 990910679236673616) (lf 1859779) (lf 1859779)) (lf 3309861)) (node (node (lf 99517413499043) (lf 963864884297777196) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 1022435873809694758) (lf 56630687948871) (lf 56630687948871)) (lf 2056363) (lf 3490139))) (node (node (node (lf 1253511) (lf 1026922978682372154) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 138546787385398) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416623758) (lf 140753059471464) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8389566565)) (node (node (lf 14026940559) (lf 112155286749212) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 9372081013107238862932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 990910675612794906) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 141304224522429)) (node (node (lf 33537051025421) (lf 86867861487646) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 140754333843470) (lf 4228243487) (lf 4228243487)) (lf 65428391796839) (lf 3309873)) (node (node (lf 88859811120685952419553286) (lf 95663954509870) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 140752723509296) (lf 7047028807) (lf 7047028807)) (lf 15906676909) (lf 3309929))) (node (node (node (lf 11476770955) (lf 126452897726554) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1144016568389943354) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 990896381021896716) (lf 6107603027) (lf 6107603027)) (lf 2023543)) (node (node (lf 14295441555) (lf 1035930175722176540) (lf 14295441555) (lf 14295441555)) (node (lf 105016045559963) (lf 139646433230938) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913244364) (lf 7231970450385677025328) (lf 16913244364) (lf 16913244364)) (lf 3449251)) (node (node (lf 105014032031895) (lf 963857188119035934) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228358201) (lf 1022413882771505178) (lf 4228358201) (lf 4228358201)) (lf 15638257893) (lf 3375425)) (node (node (lf 3825606697) (lf 1144009971320176686) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1130512370738184252) (lf 15638143177) (lf 15638143177)) (lf 17114718383) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 9060483100) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 9371909858729212428340) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 1022435875822960708) (lf 121510062301381) (lf 121510062301381)) (lf 1153052362329948336)) (node (node (lf 112161729937549) (lf 1134993975837704220) (lf 112161729937549) (lf 112161729937549)) (node (lf 12550840499) (lf 9372081008709192351820) (lf 12550840499) (lf 12550840499)) (node (lf 14564368581) (lf 1153024868229808142) (lf 14564368581) (lf 14564368581)) (lf 17248985273)) (node (node (lf 204823) (lf 117654187327516) (lf 204823) (lf 204823)) (node (lf 4094074925) (lf 1022408384273760268) (lf 4094074925) (lf 4094074925)) (node (lf 8523538463) (lf 7969849227131725791292) (lf 8523538463) (lf 8523538463)) (lf 3293463)) (node (node (lf 3422871587) (lf 94564040228908) (lf 3422871587) (lf 3422871587)) (node (lf 97926090784102505085681668) (lf 1022435873675477028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958125) (lf 3424597))) (node (node (node (lf 581639) (lf 95666572050478) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 113256140750902) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 140752723771472) (lf 7449747535) (lf 7449747535)) (lf 2007219)) (node (node (lf 1140973581) (lf 837765192095219740) (lf 1140973581) (lf 1140973581)) (node (lf 12685090997) (lf 9371981930616901648462) (lf 12685090997) (lf 12685090997)) (node (lf 135804116066455) (lf 7010510430214329516058) (lf 135804116066455) (lf 135804116066455)) (lf 1040507)) (node (node (lf 50031738740763) (lf 1135033558256893980) (lf 50031738740763) (lf 50031738740763)) (node (lf 138551150198964) (lf 1022407284896333838) (lf 138551150198964) (lf 138551150198964)) (lf 64328477483045) (lf 3260711)) (node (node (lf 125906229469349) (lf 94564443177004) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393167559) (lf 140754334040102) (lf 118211393167559) (lf 118211393167559)) (lf 8389501029) (lf 3514795))) (node (node (node (lf 1384593) (lf 112159246516300) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1144052852273938486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 7010438364923710062604) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7852564533)) (node (node (lf 1204243) (lf 6040240156) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 1144031961552732246) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 990888686051000356) (lf 14564384981) (lf 14564384981)) (lf 2089087)) (node (node (lf 2080595991) (lf 9297996769550045495326) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148511) (lf 1022418280549646358) (lf 34638576148511) (lf 34638576148511)) (lf 108203214782563297027211302) (lf 3522869)) (node (node (lf 8486285992611741450374) (lf 9371783754641110941742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 1022424879901212728) (lf 5973352521) (lf 5973352521)) (lf 8523735143) (lf 3506539))) (node (node (node (lf 13624270987) (lf 126452897726560) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1144016568389992506) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1153029266142167052) (lf 14295916691) (lf 14295916691)) (lf 7986798679)) (node (node (lf 14228324498) (lf 963882476215304220) (lf 14228324498) (lf 14228324498)) (node (lf 105015911211163) (lf 1144040757645852762) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523620443) (lf 990895283926171696) (lf 8523620443) (lf 8523620443)) (lf 3178761)) (node (node (lf 87421510402190) (lf 1035914782559649822) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094107697) (lf 1022424877887946778) (lf 4094107697) (lf 4094107697)) (lf 15638257833) (lf 3227973)) (node (node (lf 11879653543) (lf 1144009971320225838) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 1130522266342981692) (lf 13893214411) (lf 13893214411)) (lf 16040927409) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 774706006386376734) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 1135006070466150452) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 140754334285892) (lf 121509793800333) (lf 121509793800333)) (lf 958547)) (node (node (lf 81605370723245044590043142) (lf 837764092583575580) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550824083) (lf 963883576398102606) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 990876590483390486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248887001)) (node (node (lf 729113) (lf 1144031961552699420) (lf 729113) (lf 729113)) (node (lf 8389107757) (lf 1022421578413490188) (lf 8389107757) (lf 8389107757)) (node (lf 794713) (lf 1153030368875036732) (lf 794713) (lf 794713)) (lf 3522845)) (node (node (lf 1351717) (lf 8412553061706957799468) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1022413883576811558) (lf 125908377247941) (lf 125908377247941)) (lf 1941675) (lf 3211609))) (node (node (node (lf 1630343) (lf 1135006071204577332) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 1135023662652096566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 138003475005528) (lf 114912858300559) (lf 114912858300559)) (lf 2023603)) (node (node (lf 139277) (lf 837768490630152220) (lf 139277) (lf 139277)) (node (lf 16443154597) (lf 1135023662652145748) (lf 16443154597) (lf 16443154597)) (node (lf 9076770979996205891734) (lf 990893083426488346) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089211)) (node (node (lf 102815008776331) (lf 9371720695450234617886) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 1022420479036063758) (lf 1564735) (lf 1564735)) (lf 107598678076771388835266596) (lf 3440941)) (node (node (lf 1026919682362613922) (lf 1144008871808598060) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486430125394151096454) (lf 1022421580829409328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389500973) (lf 3506533))) (node (node (node (lf 1646761) (lf 1144027564110495822) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 9371873833230728282170) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858316945) (lf 990882087370522636) (lf 114912858316945) (lf 114912858316945)) (lf 2007253)) (node (node (lf 1466515) (lf 138546787041308) (lf 1466515) (lf 1466515)) (node (lf 101716906541208) (lf 1144031961552781398) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368537) (lf 990895283255083046) (lf 14564368537) (lf 14564368537)) (lf 9445881521099734106302)) (node (node (lf 2080563215) (lf 7896134291938117009438) (lf 2080563215) (lf 2080563215)) (node (lf 105015911243935) (lf 1022425977131155478) (lf 105015911243935) (lf 105015911243935)) (lf 131407143297191) (lf 3309881)) (node (node (lf 1384489) (lf 954858784554647598) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 124809335210040) (lf 14027399367) (lf 14027399367)) (lf 8523735087) (lf 3359091))) (node (node (node (lf 1155085) (lf 1035953267681312868) (lf 1155085) (lf 1155085)) (node (lf 97318524526737) (lf 927853679464792140) (lf 97318524526737) (lf 97318524526737)) (node (lf 48933972369477) (lf 140752253452300) (lf 48933972369477) (lf 48933972369477)) (lf 2023655)) (node (node (lf 1237015) (lf 1144026463994478620) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 1144039658134208608) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510272543) (lf 7969849220534656024624) (lf 6510272543) (lf 6510272543)) (lf 3293449)) (node (node (lf 253981) (lf 1035914782559698974) (lf 253981) (lf 253981)) (node (lf 1441185969646010416) (lf 124809334964250) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 15638241449) (lf 3227975)) (node (node (lf 12416524453) (lf 98962489393204) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1130531062436134972) (lf 13893197963) (lf 13893197963)) (lf 17248919785) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 9371864822732938641460) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 1130517868430622782) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17248886993)) (node (node (lf 81000834017453136398098436) (lf 1144040758250029158) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879686289) (lf 112156629221452) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237843) (lf 1153003977508569102) (lf 121510599237843) (lf 121510599237843)) (lf 17249001705)) (node (node (lf 118208171548823) (lf 1135020364117164060) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124061) (lf 9372081021903331885156) (lf 4094124061) (lf 4094124061)) (node (lf 8523571287) (lf 990895284463042616) (lf 8523571287) (lf 8523571287)) (lf 3211535)) (node (node (lf 6509797401) (lf 9371981904228622581790) (lf 6509797401) (lf 6509797401)) (node (lf 14161584323) (lf 1022413883442593828) (lf 14161584323) (lf 14161584323)) (lf 893003) (lf 3457357))) (node (node (node (lf 106501) (lf 1026907585519583262) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 9372080995515052818484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 140752723689542) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811059)) (node (node (lf 113811198828687) (lf 94564040146972) (lf 113811198828687) (lf 113811198828687)) (node (lf 11363716799950764785700) (lf 1135020364117262414) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106488855) (lf 1153018271696814102) (lf 48934106488855) (lf 48934106488855)) (lf 1153056760913526968)) (node (node (lf 1515673) (lf 139646433181724) (lf 1515673) (lf 1515673)) (node (lf 68723570745373) (lf 124809334849548) (lf 68723570745373) (lf 68723570745373)) (node (lf 811043) (lf 1153040264479834172) (lf 811043) (lf 811043)) (lf 3178789)) (node (node (lf 88255274414891845003001860) (lf 954857685445673004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964864197) (lf 1022424878693253158) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1859787) (lf 3391835))) (node (node (node (lf 598041) (lf 126452897726518) (lf 598041) (lf 598041)) (node (lf 8707709976289488437388) (lf 139646433181750) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936862535504150670) (lf 138004280344680) (lf 936862535504150670) (lf 936862535504150670)) (lf 1859763)) (node (node (lf 5436219409) (lf 1135006070465789980) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 1144030862041153620) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438565960) (lf 990899680496353306) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1711436586065756220)) (node (node (lf 837756402512576650) (lf 9371756724247253647390) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228309039) (lf 138003474399246) (lf 4228309039) (lf 4228309039)) (lf 9003074085041039229092) (lf 3440943)) (node (node (lf 88858040197222780681601030) (lf 810743596881182766) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 124809335144496) (lf 4899528773) (lf 4899528773)) (lf 1941677) (lf 3457383))) (node (node (node (lf 1812062219) (lf 117656804655190) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 963872580879171642) (lf 105015105872015) (lf 105015105872015)) (node (lf 941365585509941392) (lf 990893082486964236) (lf 941365585509941392) (lf 941365585509941392)) (lf 16443547861)) (node (node (lf 12013756563) (lf 102260621656092) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 125351037239386) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297895628) (lf 7969822198936891752496) (lf 138553297895628) (lf 138553297895628)) (lf 2105597)) (node (node (lf 516127) (lf 954849988864278558) (lf 516127) (lf 516127)) (node (lf 139650796044446) (lf 140754333909014) (lf 139650796044446) (lf 139650796044446)) (lf 57731273498665) (lf 3506491)) (node (node (lf 3288670245) (lf 9371909855430677545006) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1022421581634715708) (lf 15638012101) (lf 15638012101)) (lf 17114718439) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 117656804573212) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 9371900851529957670964) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 140752723623998) (lf 121509793849541) (lf 121509793849541)) (lf 1153052362330144976)) (node (node (lf 112159850864778) (lf 954849988058529820) (lf 112159850864778) (lf 112159850864778)) (node (lf 3959857203) (lf 1135019264605683788) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237829) (lf 7969741115451901263886) (lf 121510599237829) (lf 121510599237829)) (lf 16577798329)) (node (node (lf 963853893275631750) (lf 116554675683356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064438813) (lf 1022399588180606988) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523571231) (lf 990896383974686776) (lf 8523571231) (lf 8523571231)) (lf 3211543)) (node (node (lf 2617548835) (lf 9371756731943835041836) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1022424878559035428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811051) (lf 3260753))) (node (node (node (lf 122887) (lf 1135001673158066220) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 112156629106742) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 124809335406672) (lf 1695823) (lf 1695823)) (lf 2056437)) (node (node (lf 7600842271574581174406) (lf 1135001672419213340) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685058227) (lf 1135020364117311566) (lf 12685058227) (lf 12685058227)) (node (lf 119311441649815) (lf 990896381692985366) (lf 119311441649815) (lf 119311441649815)) (lf 1153055660596461752)) (node (node (lf 32437673631771) (lf 139646433230876) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971885) (lf 140754333827084) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859747) (lf 1153040265822011472) (lf 1859747) (lf 1859747)) (lf 3162407)) (node (node (lf 125906229436579) (lf 963864884700430380) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 124809335062566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1663147) (lf 3539291))) (node (node (node (lf 1384583) (lf 1035930177937129530) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 139646433230902) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071970524325265550) (lf 140754334580840) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8389566549)) (node (node (lf 11879456909) (lf 113254932594716) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 117654187360342) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 140752253567002) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445872513900345131228)) (node (node (lf 4093878285) (lf 1134993975837900830) (lf 4093878285) (lf 4093878285)) (node (lf 8523341871) (lf 1022401787874983958) (lf 8523341871) (lf 8523341871)) (lf 57731273252903) (lf 3375413)) (node (node (lf 127005338443943) (lf 1035923578652377134) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 140754334122032) (lf 5436416069) (lf 5436416069)) (lf 16980484301) (lf 3359083))) (node (node (node (lf 13624254603) (lf 138547525812314) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1026922976333529146) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 7305793435686459179020) (lf 6107619411) (lf 6107619411)) (lf 8523800679)) (node (node (lf 14295670931) (lf 1135009369000722460) (lf 14295670931) (lf 14295670931)) (node (lf 103916399648923) (lf 1035953265466703962) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297895628) (lf 7305757426680649449520) (lf 138553297895628) (lf 138553297895628)) (lf 3514795)) (node (node (lf 105014032031887) (lf 9371909846634584522782) (lf 105014032031887) (lf 105014032031887)) (node (lf 516157) (lf 1022418280818081818) (lf 516157) (lf 516157)) (lf 1908967) (lf 3408193)) (node (node (lf 7046832169) (lf 1026916379263762478) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 1022431477239513148) (lf 5302231115) (lf 5302231115)) (lf 16040714415) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 125353386082332) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 98962489688116) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 124809335308356) (lf 114912724033677) (lf 114912724033677)) (lf 1153052362061512880)) (node (node (lf 1171471) (lf 1144001175226662940) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 954876376740692046) (lf 12148170915) (lf 12148170915)) (node (lf 16443449557) (lf 990896381156114446) (lf 16443449557) (lf 16443449557)) (lf 16443580633)) (node (node (lf 3825410071) (lf 1026938369496236060) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 1022413881831981068) (lf 4094074909) (lf 4094074909)) (node (lf 8523472927) (lf 990896384243122236) (lf 8523472927) (lf 8523472927)) (lf 3326231)) (node (node (lf 11208532131) (lf 94564442882092) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 124809335046180) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1941731) (lf 3473749))) (node (node (node (lf 1171591) (lf 95666572099630) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 1144027563506122806) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465167) (lf 140754334384208) (lf 5436465167) (lf 5436465167)) (lf 2056439)) (node (node (lf 139279) (lf 95663551791132) (lf 139279) (lf 139279)) (node (lf 12416622757) (lf 9372081009808703979598) (lf 12416622757) (lf 12416622757)) (node (lf 1108004270019068102) (lf 990883187821690906) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1007707)) (node (node (lf 50031738707979) (lf 1144040757645852700) (lf 50031738707979) (lf 50031738707979)) (node (lf 138551150198956) (lf 1022408384407977998) (lf 138551150198956) (lf 138551150198956)) (lf 57731139018789) (lf 3309863)) (node (node (lf 125906229502117) (lf 1144008871808548908) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151171) (lf 1022418282294476848) (lf 118211393151171) (lf 118211393151171)) (lf 7315693645) (lf 3375461))) (node (node (node (lf 1646737) (lf 1144026464598868044) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 918836585008037946) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632502259728) (lf 990874390789013516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7852433461)) (node (node (lf 1812127763) (lf 6442893340) (lf 1812127763) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 1026938369496318038) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 990893084097576996) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902529086)) (node (node (lf 2080595983) (lf 9371783745845017919518) (lf 2080595983) (lf 2080595983)) (node (lf 69823216705591) (lf 1022420479572934678) (lf 69823216705591) (lf 69823216705591)) (lf 135805324288199) (lf 3408183)) (node (node (lf 1035920284480454790) (lf 9371864819434403758126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 1022425979412856888) (lf 7047094345) (lf 7047094345)) (lf 7449927759) (lf 3539307))) (node (node (node (lf 11476885643) (lf 138547525812320) (lf 11476885643) (lf 11476885643)) (node (lf 3288719405) (lf 9298185936127558189114) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 990900779068473356) (lf 14430134467) (lf 14430134467)) (lf 7986798647)) (node (node (lf 116560313385106) (lf 112156226453532) (lf 116560313385106) (lf 116560313385106)) (node (lf 9224227824150620029098) (lf 1144052852273938522) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510305311) (lf 8560136023695180660784) (lf 6510305311) (lf 6510305311)) (lf 3211529)) (node (node (lf 104464276209814) (lf 1134993975838195742) (lf 104464276209814) (lf 104464276209814)) (node (lf 499769) (lf 1022425977399590938) (lf 499769) (lf 499769)) (lf 1908965) (lf 3342661)) (node (node (lf 12416524455) (lf 8486529190285791756334) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 124809335242812) (lf 13758980291) (lf 13758980291)) (lf 17248936145) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 810734803405406238) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1144013269855109172) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1022431477910601798) (lf 130305886822541) (lf 130305886822541)) (lf 958515)) (node (node (lf 96217938927759) (lf 918828887084204060) (lf 96217938927759) (lf 96217938927759)) (node (lf 837768498751226002) (lf 9371909873022863589454) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 1153006177068728342) (lf 1761367) (lf 1761367)) (lf 17248886969)) (node (node (lf 5973155865) (lf 6443188252) (lf 5973155865) (lf 5973155865)) (node (lf 8389107741) (lf 1022424876948422668) (lf 8389107741) (lf 8389107741)) (node (lf 794705) (lf 7969930291925018607676) (lf 794705) (lf 794705)) (lf 3178785)) (node (node (lf 55528357437477) (lf 9297996777246626889772) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284611965122) (lf 1022418281623388198) (lf 954875284611965122) (lf 954875284611965122)) (lf 1958115) (lf 3227993))) (node (node (node (lf 139271) (lf 1144013270459334708) (lf 139271) (lf 139271)) (node (lf 8707709976289488486564) (lf 1144030862041055286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967751) (lf 1044959922616074328) (lf 131405666967751) (lf 131405666967751)) (lf 2056419)) (node (node (lf 3288473613) (lf 918833285130780700) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 1144030862041104468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 990895282449776666) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2056379)) (node (node (lf 86871821664394) (lf 783713203023888414) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228341815) (lf 1022424877082640398) (lf 4228341815) (lf 4228341815)) (lf 134705812644037) (lf 3457325)) (node (node (lf 1026919682631049378) (lf 9298185928430976794668) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466154191170060422) (lf 1022424879364341808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315497005) (lf 3539301))) (node (node (node (lf 900812294652559494) (lf 116557292978260) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 97318524477583) (lf 954865381624414266) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 7010510422517748121612) (lf 14027448521) (lf 14027448521)) (lf 2007221)) (node (node (lf 1728659) (lf 139646432886812) (lf 1728659) (lf 1728659)) (node (lf 1531963) (lf 8486529212276024311894) (lf 1531963) (lf 1531963)) (node (lf 977398781112287384) (lf 990899681301659686) (lf 977398781112287384) (lf 977398781112287384)) (lf 1148555360443678910)) (node (node (lf 4228112407) (lf 927828390697353246) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 1022431474689376278) (lf 140200551866543) (lf 140200551866543)) (lf 9076870068535266394310) (lf 3359035)) (node (node (lf 2751782949) (lf 954858784957300782) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 138003474743352) (lf 14564270279) (lf 14564270279)) (lf 1958119) (lf 3391859))) (node (node (node (lf 24740957921293) (lf 1135032459483644004) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 927853679867445324) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610181) (lf 5682272792713718054926) (lf 64327403610181) (lf 64327403610181)) (lf 2023639)) (node (node (lf 84022336846697872777953286) (lf 954876376337989660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227823600260169882) (lf 1135033558256894048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523620431) (lf 990896383437815856) (lf 8523620431) (lf 8523620431)) (lf 3326217)) (node (node (lf 6509813789) (lf 1134993975838244894) (lf 6509813789) (lf 6509813789)) (node (lf 1597507) (lf 138003474497562) (lf 1597507) (lf 1597507)) (lf 1908937) (lf 3260743)) (node (node (lf 15637749925) (lf 1144013269854765108) (lf 15637749925) (lf 15637749925)) (node (lf 927853687049044106) (lf 140752723607612) (lf 927853687049044106) (lf 927853687049044106)) (lf 15906709713) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 102263641554972) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 927840485727911988) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 124809335259198) (lf 114912724082885) (lf 114912724082885)) (lf 17248886961)) (node (node (lf 112711552835723) (lf 1144052852877934716) (lf 112711552835723) (lf 112711552835723)) (node (lf 797232803100295312) (lf 1035940071327088716) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564368595) (lf 7010456380421731205134) (lf 14564368595) (lf 14564368595)) (lf 17249001689)) (node (node (lf 118208171532435) (lf 1144027563506122780) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107771) (lf 9372081023002843512934) (lf 8389107771) (lf 8389107771)) (node (lf 6107619359) (lf 1153024871048380472) (lf 6107619359) (lf 6107619359)) (lf 3244303)) (node (node (lf 794653) (lf 9372080983420424912926) (lf 794653) (lf 794653)) (node (lf 13624729795) (lf 1022418281489170468) (lf 13624729795) (lf 13624729795)) (lf 892971) (lf 3490125))) (node (node (node (lf 303109) (lf 1035914784774340638) (lf 303109) (lf 303109)) (node (lf 90673421238057828838834188) (lf 102260621656118) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 140754334302278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 679987)) (node (node (lf 6420178585566483398790) (lf 94564442800156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447603) (lf 1144027563506221134) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839052823) (lf 990893083158052886) (lf 5839052823) (lf 5839052823)) (lf 1153056760913395896)) (node (node (lf 1777817) (lf 125351037239324) (lf 1777817) (lf 1777817)) (node (lf 103916399665325) (lf 138003474382860) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876195) (lf 140752253845564) (lf 1876195) (lf 1876195)) (lf 3195173)) (node (node (lf 88255274414894044227608580) (lf 9298113870836938735660) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 1022425978204897318) (lf 1630279) (lf 1630279)) (lf 1859755) (lf 3440987))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456438) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 125351037239350) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 17181728988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1728691)) (node (node (lf 9731956877) (lf 1144013269854748700) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 9371972926716181774420) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 990906277566218266) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1711436586065690684)) (node (node (lf 1946378253) (lf 963857187447685150) (lf 1946378253) (lf 1946378253)) (node (lf 4228309023) (lf 1044959917650018318) (lf 4228309023) (lf 4228309023)) (lf 9003074083391570215076) (lf 3457327)) (node (node (lf 88859811084653856798556166) (lf 9371756733043346669614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 138003474677808) (lf 5436416071) (lf 5436416071)) (lf 16980484325) (lf 3539303))) (node (node (node (lf 9597722763) (lf 1144031962157006934) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 963872581281824826) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 990895281510252556) (lf 1728595) (lf 1728595)) (lf 16443547829)) (node (node (lf 14161240211) (lf 102261024309276) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 126450683084890) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832795852) (lf 990893084902883376) (lf 14832795852) (lf 14832795852)) (lf 3195139)) (node (node (lf 17044242358287) (lf 9371900839435329765406) (lf 17044242358287) (lf 17044242358287)) (node (lf 1144019321196232862) (lf 1022407285701640218) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1621353596925313064) (lf 3522875)) (node (node (lf 3825541157) (lf 95663954804782) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1022424880169648188) (lf 14564335817) (lf 14564335817)) (lf 16040911055) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 9060433948) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 963869282344288308) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1022425980218163268) (lf 112713566560397) (lf 112713566560397)) (lf 1153052362330144944)) (node (node (lf 918828891648401546) (lf 86867458637852) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959873587) (lf 1144026463994642508) (lf 3959873587) (lf 3959873587)) (node (lf 14832836821) (lf 6936768483318561112078) (lf 14832836821) (lf 14832836821)) (lf 16577667257)) (node (node (lf 963857191877664902) (lf 1144030862041055260) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570860077) (lf 1022401787203895308) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523538511) (lf 1153025970560024632) (lf 8523538511) (lf 8523538511)) (lf 3227927)) (node (node (lf 2885984291) (lf 927836086473244716) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1022425978070679588) (lf 1613893) (lf 1613893)) (lf 614443) (lf 3342673))) (node (node (node (lf 188423) (lf 1144008872412823596) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1144026463994478646) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 138003474939984) (lf 5436465223) (lf 5436465223)) (lf 2007267)) (node (node (lf 7600842271574514024582) (lf 1144008871808172060) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12148170917) (lf 1144027563506270286) (lf 12148170917) (lf 12148170917)) (node (lf 135804250415255) (lf 990910675344359446) (lf 135804250415255) (lf 135804250415255)) (lf 2056315)) (node (node (lf 50029859676187) (lf 1135032458745249820) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916332548268) (lf 1022399588314824718) (lf 103916332548268) (lf 103916332548268)) (node (lf 1876069) (lf 140752254009424) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 99517413531813) (lf 9298122878036193493036) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 1044959919260631078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9224444023323630321834) (lf 3162463))) (node (node (node (lf 1646727) (lf 1135009369739460666) (lf 1646727) (lf 1646727)) (node (lf 61026184060967) (lf 1144039658134208566) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 7674485122781442850828) (lf 1712209) (lf 1712209)) (lf 8389566517)) (node (node (lf 14026940557) (lf 116553870131228) (lf 14026940557) (lf 14026940557)) (node (lf 3825655861) (lf 1026938369496268886) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210304249880) (lf 990883188492779556) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 9445872513900345131196)) (node (node (lf 1279055281468424204) (lf 1144001175226859550) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8523341855) (lf 1022407285433204758) (lf 8523341855) (lf 8523341855)) (lf 108203214782563847118798918) (lf 3424565)) (node (node (lf 127005338427555) (lf 1144009971319881774) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 1022420481854636088) (lf 5973286981) (lf 5973286981)) (lf 16980484269) (lf 3391851))) (node (node (node (lf 10403045515) (lf 139647037456474) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 1035930175722487866) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 7969876222341210996748) (lf 14430150867) (lf 14430150867)) (lf 8523800663)) (node (node (lf 14295670937) (lf 1144016568389681180) (lf 14295670937) (lf 14295670937)) (node (lf 103916399583387) (lf 1135032458745249882) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510305367) (lf 7674692308155511570480) (lf 6510305367) (lf 6510305367)) (lf 3547567)) (node (node (lf 105014031999119) (lf 86867861782558) (lf 105014031999119) (lf 105014031999119)) (node (lf 516153) (lf 1022420479841370138) (lf 516153) (lf 516153)) (lf 15638257833) (lf 3522881)) (node (node (lf 7046897705) (lf 1035923578652721198) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 1130517868296405052) (lf 6107537483) (lf 6107537483)) (lf 17248936169) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 126452897726492) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 1144013269855060020) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 1044959921273897028) (lf 121510062301325) (lf 121510062301325)) (lf 1153051262549885104)) (node (node (lf 81604190059559036492267526) (lf 810742494416699420) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 954876377143345230) (lf 12148170899) (lf 12148170899)) (node (lf 14832804037) (lf 6125012669280108625942) (lf 14832804037) (lf 14832804037)) (lf 16443580601)) (node (node (lf 5972893719) (lf 1035945568885194780) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 1022418279878557708) (lf 8389107765) (lf 8389107765)) (node (lf 12913288357932064948254) (lf 1153025970828460092) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3244315)) (node (node (lf 11476967587) (lf 1144008871808253996) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 1044959919126413348) (lf 117111747289283) (lf 117111747289283)) (lf 2056429) (lf 3490133))) (node (node (node (lf 1237127) (lf 1144009971924451374) (lf 1237127) (lf 1237127)) (node (lf 130304812916909) (lf 116554273030198) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302181903) (lf 120960775381080) (lf 5302181903) (lf 5302181903)) (lf 2023651)) (node (node (lf 3288473615) (lf 95663954444316) (lf 3288473615) (lf 3288473615)) (node (lf 16443187381) (lf 963886874932985940) (lf 16443187381) (lf 16443187381)) (node (lf 972895731106496662) (lf 6936768489915630878746) (lf 972895731106496662) (lf 972895731106496662)) (lf 1007675)) (node (node (lf 85232590831888008332066826) (lf 1144052852273938460) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1135011022429913260) (lf 1022413881966198798) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 107598678076773038304280644) (lf 3375405)) (node (node (lf 810742502202319010) (lf 1026915279752134700) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127008023109831) (lf 1022420481317765168) (lf 127008023109831) (lf 127008023109831)) (lf 7315693613) (lf 3424613))) (node (node (node (lf 1384601) (lf 963883579015348302) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 927843783860142138) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632368042000) (lf 990876589812301836) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2072821)) (node (node (lf 1237139) (lf 125351036895260) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 1035945568885276758) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 6936768496512700645414) (lf 14564384921) (lf 14564384921)) (lf 141304358953151)) (node (node (lf 4228112411) (lf 918821191845249054) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705583) (lf 1022421579084578838) (lf 69823216705583) (lf 69823216705583)) (lf 135805324288167) (lf 3424567)) (node (node (lf 1035923583082487942) (lf 927837187193028654) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 1022431476971077688) (lf 7047159881) (lf 7047159881)) (lf 7449927727) (lf 3285391))) (node (node (node (lf 13624369291) (lf 139646433230853) (lf 13624369291) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 9371972912422530613306) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 990906276626694156) (lf 14430134419) (lf 14430134419)) (lf 7986667575)) (node (node (lf 14228553874) (lf 112156629106716) (lf 14228553874) (lf 14228553874)) (node (lf 9224227824150620029082) (lf 1035953265466703968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510272591) (lf 1153024870511509552) (lf 6510272591) (lf 6510272591)) (lf 3227913)) (node (node (lf 104464276209806) (lf 1144001175227154462) (lf 104464276209806) (lf 104464276209806)) (node (lf 499761) (lf 1022431474957811738) (lf 499761) (lf 499761)) (lf 15638241449) (lf 3162439)) (node (node (lf 15637749927) (lf 9371972905825460846638) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 138003474776124) (lf 13758980235) (lf 13758980235)) (lf 17248936113) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 86865042718725) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 9298185932829023305780) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 1022435875957178438) (lf 130306960629901) (lf 130306960629901)) (lf 974947)) (node (node (lf 113810124972175) (lf 927836086473162780) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 113256140849230) (lf 1482805) (lf 1482805)) (node (lf 5973401671) (lf 990883187553255446) (lf 5973401671) (lf 5973401671)) (lf 17248755897)) (node (node (lf 1253527) (lf 125351037190172) (lf 1253527) (lf 1253527)) (node (lf 33538661785629) (lf 1022425976460066828) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288977) (lf 990906279847919676) (lf 6510288977) (lf 6510288977)) (lf 3244321)) (node (node (lf 55528894341157) (lf 927836087681400876) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649893058) (lf 1022420480646676518) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 2056431) (lf 3277145))) (node (node (node (lf 204817) (lf 113258757996598) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 117654187327542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 140752723837016) (lf 114912858267791) (lf 114912858267791)) (lf 2056403)) (node (node (lf 5435957261) (lf 963869282075574300) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796967) (lf 1026937269984690260) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 1153024869035114522) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2072701)) (node (node (lf 102265185853586) (lf 9371729702649489375262) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228341807) (lf 1022431474152505358) (lf 4228341807) (lf 4228341807)) (lf 134705812644005) (lf 3522861)) (node (node (lf 1368103) (lf 9371972904725949218860) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1022425978875985968) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941733) (lf 3359079))) (node (node (node (lf 1138699) (lf 116557293027412) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 954865382027067450) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448465) (lf 990883186882166796) (lf 14027448465) (lf 14027448465)) (lf 16980549861)) (node (node (lf 10403111059) (lf 927843783054671900) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399003) (lf 9371972927815693402198) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107521051) (lf 990906278371524646) (lf 6107521051) (lf 6107521051)) (lf 17249067261)) (node (node (lf 253975) (lf 927828391100006430) (lf 253975) (lf 253975)) (node (lf 140200551866527) (lf 1022435872735952918) (lf 140200551866527) (lf 140200551866527)) (lf 9076870068535266394278) (lf 3391803)) (node (node (lf 3288670247) (lf 9298113871936450363438) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1044959920468590648) (lf 15638012103) (lf 15638012103)) (lf 2089199) (lf 3424627))) (node (node (node (lf 42334217805837) (lf 1144039658134208519) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 954875277631717452) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486623812) (lf 6936651389728249266190) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17114783975)) (node (node (lf 84023517438318590189256710) (lf 963883575726948380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 1144040757645852768) (lf 1548349) (lf 1548349)) (node (lf 6510207007) (lf 1153025970023153712) (lf 6510207007) (lf 6510207007)) (lf 3195149)) (node (node (lf 253969) (lf 1144001175227203614) (lf 253969) (lf 253969)) (node (lf 4765294659) (lf 1044959918455324698) (lf 4765294659) (lf 4765294659)) (lf 1908905) (lf 3293511)) (node (node (lf 12416589993) (lf 837768493180338228) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 140754334220348) (lf 1679437) (lf 1679437)) (lf 15906709681) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p23706 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21041de801f165b04940794841893e309a1dfc62d0c6a266c357857f0b3e0934309883b0ada10b461a80c310821a9c620811b0a3e2cb41df8b65019235f2596cc3518820f4c216863f0c6a1274266879d0fca1e2c22b8b2d16ca12ec0648b4b82420172596c3ff0776362400d8c1b08021bac5964841986a210426b805d019210d45a54841986a10b41df842f184d20fe12d81d28e171fa4385483b8b3e16a401a803b088e20ec350883f16ca21023eec7f10fba18a25b2cc35184e10c45a548418c7e00dc01d86350976215c62084a5184d20fe01b8b64907716a401a859f0076111c01b86bb10762d9441f82c517c520fe01c8bb29077210441f8509108d0936357899b189218d43168c4d0d4e18242bf824d1af920c60c5883b0e1d09366208bcd0c7e18d42d5859f006e00d401c803b16ca2d2c5d9826b184e12ec12684a51061312623184eb18911d2e37f86f48e131d2c3d88708989b1a843048be306f22f325fdcbfb09de13c42798a9c97f72fec557850315b52fee282850915352fae54f850f15992e8656984f7154d2a6627c84fd153129d635d8d66943f2c04500cae90a0a2b624dec3bd08991d5e3f387569107194c3efc7e70fbe18a2427c7e50f39213638e87038fd21c0a425c18b0f3a20ee3f2871e8dff1fac37f483981921122416c0c900b920ae3508dfe8d5f20ac4cd863d0c6a167c316860f0c1a1a9470081ff01a21abc02e8d710076157c41688828d5f034431686350d4a07fc1398e0100ba35c42cf863d0c6a157c01d864b0b6618b435282cd0d761abc35e882d109a2214183834306f636e4361482d989a2ecc2a68c269057266c31e86350b3e18b46fb8a01109615d4307860d0d4a15140ff80d100ba35c441686bd17fe0c6c18b8307105606d441c482d8b3e18f431a855f00761af4441884f137a0c0c180882d036a20ea4decbfb174215345f5484b9336167c6ff884b03fe15fc307499b8c6a167c316857d0c1a21f61f386a2909737dc4258bff06ee2f32425ca011bee1af443e8bff06360c1c4cd884b1bd921f65008df70d7a29d443e805d050a26f41818bfe940337dc35e8e0117fe28041ba8be2940315d416c8a0114ea0c0450f4a0185b215d418b83071401380631a862d0d4604a43524df79bee37fe31686350d4e31246fec48f09d12b3e2798ace9bf71c9c37a4df78d7a37da6fcc4cf0df3011c37c879e9bef0acc1994df58236147c6f7c04708ae37bc37b4df387a6046c28f84cf08ae37c63ce8def8fca1e2a6f6c28500b937ae01a82708e531f943944de9910201726f3c0cb00b91dae3b5837a9bcb04a402e414189a613a209fc141002e04fa6f1c2350669378613e85e304d9377e1c48381093537762dd831b0d8d376e14d829907e91d9e3b387710f5937661f38dd7825207fc6eac0d100b9357e35b81311abd374e3b887669ba31d643ec87c49b231adc1aa8d909b9f0edc2ae47fb8ff61d7436ac6b30daa188c1714dcd9a9e1fb26aec6b7067a364269bc6b7068204cc69b82e50b1e357269bc3411a6d372e06480a89b9301fc1c884049b8f11642234dc587e610826e1c6f9008d1d6e3d8875a9b83170c3064dbf8bc6184a3e8c7d10b2136f62ef86d88fdf1a0436c46e98dd21fba6ddc2170b5d1e8e3fe87a29b731fbc3f8876c8223037c088447388e211cc0114db78d7a0d7c36e44bd8b7236c225bc4bd0c7212da1acc5db0d6619c41ac86d49b6b17842d74db387f60fe40114db18d661b046d7cd971b5b1acc33685d30da9154e29185528f9f14a42f383b70d0615823e6c5290a5a074a378c6f10f9a16423d5c59104a61f3c3f887428f4b16443f687fd0f991bb637687aa87ef1fc43d243f587ee0fd40114dab803e04f21c5c0770716039c0114da98f8620026d3c52b0a5a008a3c2c7d90f09369609c8da38276008a6d0c5d11ae9367e35986d49b3b149c32f85c70a89366e052821706b609b26ccc5270b9635d26cbcd8d0ff51d2621b85528ddf1bbc3a44d9586e60b223e1c7e70f85364e10582529b230a3c1714d8f8f4636363fe87ec9b171f643a346f98fae1be26c4c3810775361e0f881950375361611a808a9b07037406d86489b030a4c17a4d7f8cb6197407c4d7d824a01722adc5290ab616ba6bdc195037135e6293852b073d35de0f981f1047935d635e82110b5d35ce2f383f30b5d35c601c81f500b935be06c80f09adb03646b5c12501e135a601d83df00b9359e35e83649acb036415a80f09ac7022c04685d104791c9e3f587269ac307c401c819503a91dde3f487768d931bc43f686c89abf0ba46aec62709c11bae066808c863f067c18f86ea9ab71ae42e3865f0d9d35661f4805c9aab355436487ed1aaf1bc43ae87db05c616343144d558b06161c31482e30f071f7c3f387608e77035c07b46eb8722194403f85210a761edc375873b0f06089e113858f0809354e02884dc9aa317b42264d4f8ffa1d72113c5bd044d34ee29086530b6e34ea6a6c7a308d60e44378879108fd352e0ba825f02e5352629385428edf1bbc3b74d4787c61a8a6a2c6c70b0e0b8a6a1c1b50a4e0e6c2a34d418c9e16ec19086c29a730b9430e8d389a7f1ffc3afc7f10ebd089e03f82269a7b0a341714d3b833e14ea69cc2e70b0e1b0a69bc6b502660b9a69ac2750bb60d341bd86d50ed71dac699c7fd0ff5) (q (ReplayFast.packedGroup 6 0x151a730c5850d81397e14682e89cbb17b42d74e5b84220bd272cc2930c91395e2d9864b0d8102be03880ae9cab08446c04e538432394610d84728cff01ac04545e58cfe179436c4e4f82560bf2726c5bb06361b0a725cd970d85392619184830d861e5c3fb4e478d8637341724e458722390e23f84030f0a1e52720c46f093538fe09282da9c7b360c15480f09c770c8c3614e3987261da402345c78b8e197c366457987ba0f7c35145438af2150a71bc21704e138d603780a69c67195c69a83eb0d4d38c609081089c5f07fc16d426f84da09bc10a81d49c5b01bc0574e2b9b0603c24cdc5b5133538a60da82bc9c4f363c3614e218b761b0a70bc06f015137ce33c86d89bbb14dc6afc47f0f2e1eea6aac4e70d9935166e682e69a7b17a43f74d398b9a138c3664d358cae1a924dec7750f4d266e1c88536908319e441fc5e90db111162d084448ffb0e041de47f1804a21023f5c6b11aa91fa63588d448fcf00d471047e584f6385a3a4c5270e911f8e00989bc8fc30fbc6af47db8d6234e23ecc6b31a69150e29385428faf030c6f945518a4615423eac6bd13351f4635b8d3c8a9f148c2a747cb807220fa3dfc6b11bb91ece09082da85cf1adc17345378a4214da0d1c0270345069601381a48343009c0d0439380520e4a040c0250101020e0128082810b009404240ff805e03fa080c02f020103f601780fc812f00b404b4099805a026204dc02d0135071e01881c6839300c40e441c5806207121cac0290729069e01381a6839700c40e543af80660eba1d8c03307610eb601983ac8e731fc439c46fd8ffa1bf23c6c7fd0f7d1cce3eb87328efb1f5c3c6477b8fae1df23b9c7e50ee51cc63f287308e1f1f9438747718fca1dea3a9c7710ea51cfe3b8873e8e371dc438d47978f661e5a3c3c7b30f0d1c663d987188f271f643e8474f8fce1d3a3bac7e70f251da63b487748f431da43d0478f8ed21e3a3c0c7690f011ec63d887ca8e6b1ec439a472b8f621caa008c7eb00211ebe3f487ae8e5b1fa439646298fc618a23e9c7e10c511bf63ed86288b231f542c846fb8fa61642023c6fd008d1bd637d80468de71bd402346e78de6011a008c6e7002138961c885b50ca2101403d8243033614ea171c6b705c50b9635b82e485d31adc17446c18d621b02363c6b10d8d138635a84e08a73148429c453b8a4214ea18fc5bd063d0e1e01d8386887300ec21c47478b8a1d1a41dc6bb1075372e01a8dca905714a44154e0588b23812700c5c31c01093635c824c9bc308346f04dbd8d7636f23f7c6bb0fdd36160668d849b1300ec6c44d9b8bda366a088c0370221360635e8d809af707c46bd4d65824a35920e8c03903a1074e01c81d283ab00e40ea41d9807207621dec03b07790f0601d83c0877700ec1dd43b980760ee236dc6bb0db51b6635d86d88dbb1aec36e41d78072075a17ec6bd05f906662968198871b14ac1c640ab806a02aa057c035015d15862948560821700dc085410d806e0432087c037021d02b601a80ac814f00d405340a9806a02a2084c0370211151629385448abf14a42af455d8a52157217ac6bd05e90bde35e82f685f31af417c42fb8d7a0bea6a0c6b11a81151e29385468da31ae436846cf8d721b3a366c6b90d99384e01a8e129b9f1ac46e747238b7e1c8a3e6c0390f99388e2d9864b1b61388605380711c3f01cc2d74389877a14ac1c486489c3b169c10d82190c9211de23a8477004501e62d385a500f2369a70dccd719c20b146504e199a0e0de467b45518ba61542709c0cb0876384a70bc20d0196033c1358d61047d10e621c8387870e0eea70ac62f0c6e1a8a709c0730151384601a803904d5383e29385450d4a07ec7034e0b8cb215d43514dcf8d6a1acc57a4d478cfa1784294856d1b9d1f16705803b096d1d2629685a7037608fa3a3c2851bfd095e33885db069a148c0e18c1b0eb21f643a387c50e92095a2a1c6591a8e150a706c67d0cb6134c35349bd80360fec4de4e0b8cfa12dc25c838907751ab627e84f315491aae355862b0d59382609181210d4d381e35186a502520b6a702c5e107e61122701c013002a04f2449c89302f60604495489392fa061c4494e018bc211643094dff8bc2117c3094dfb8bc215f422e860c8d931ac43644df78a46175c33a81c30aa11fee35887fa9ba3192c2d986c38d621b0a6b3c5291acd20ee33c883a9b730d3c61a473d8fb21cf26d7c7570fe5363633b8d549ae3082c6ae46c58d621b1269ec20b1a79359e2b6867b1055313611585ae989331040df827304a531062b685dd0c1d1fee361875d9b1a1fea364c6c90eb91dbe3fc876f06f530d63588daf0d8512a625486488ea3067c3a847b99ba2306a3a8c5b70a42194c189828b059e14e415087b90fb21d42613c209060635723dbc2750f6d306e14582cf05912f8e2d18612979b362c3b147838f0618a23a0c7fd0e812ece0cf8b8896cb07745d7474b8e96011a4cdc25904be0bf2420c0470e96021241dc5df0db520ae2ee855e8f6f081c12947238a4e19642ba85428def134c25a46af8fb21ee22a7c5d30a9d18b63f286f7008d0efe3c7818b0ed21c8a126c3bf13361abc126883b0ada20ac316479d808e37ec0d0478b8f6e1f9c3f9462d986a18b431a80c30d4e31041e9811b0a3e11543c587e50f3a133c2668479093a) (ReplayFast.packedGroup 6 0x147c6194f8d88260f841cf4f8b8506080c3074f898c5e173c7b34769824a03e21cac0470ed20e525c0c415093515e65c086e50af13dce1a18f729f0f2f7c1bc8bc89f0b2e1c29a8bd29bb32f6c1bc8bc490fb2c940a38f4316f515e66ec857910f93e060e18ba290fb0d0c60647b384fa08fa3a4c0cf08c915e619686370b3a16947bd874900b638cc3d98f810af221f42218bea9f0715f4306487d8c6e18bc1f4887c8af318dc31785789f0318dc32184d509713dfe287895e9efb145454d4f7b8c6e16742d28643006e00d401d84bf089a21947b5c50f10b11d26369832b06ca0cb4293852d0e923dac7bac1fb03753dae7b587490c5e173c36686d306560cb42ce85a7047e184c31b859d0c5e105c0678465011a183c76f8f6900d238240b94f6b86563daa5f5c6d317f62faa7b5c6d31eed1d2631785cf0d9a1b4c195832d0e9218dc7bd8d349bb318bc2e786cd0da60cac196863710923dac4a88f751bb234d471987491ef708047bccbe106f22f2a3a4c62f0c6e1a9c2ce85291eee1d243098417019e119402e808d09ae028c3f14f7784fa0d8a6ecc8490c6e16743178f770d4618346ec860e9eef18dc32186a104061ecc25c8f5d14d13dd61958c0d1ee70d245144f7184fa183a7b7c2cf05453dae0bd88e697030cac31b859d17023dac5394f6d825e29a25c0c6370b3a2e047b5892c97032e040988f6d0dbe2baa7b6caeb0c6e167436c4b818c6e16745c08f6b8dbe1b627b4c20305b52e0631785cf17023d9e37286cc9ecb03647b1c0691b4d2e063658b810d960cb450e828d05fe3d8c756836f1ada2f827b1c52715f6287432986370c5e1d843a782a3059a1a9c7b0c48f1d7d3d7e0bd897e9cff04c475646678cce39fa7aec50509e6299a532ca6509f229a27adc6f9098d3bd60918ef49eb3035c0784f578cd23d4c1548e0c9eab0e041d04f53896212cc3244f5183ea07527a7c0d7023e04327a6c195036d34e63308d389e9703340454f498532086417a4f478a8e07f46a44f458ba2090a7a1c1271add22d606680d108491a4e34486930c91222644488b9116a22da444c5df111219e46db4f418cae3a9279fc5dd0ada183279cc5bf1c1f19642ba8e0e9d27066c74948899e72222279ec5c11e770ca474a4e9b88de3a6a41dc35f0c2f1b8c41d46158c2e164c30a4f39830222da79bc6e90d853cd603482f89ae714a46b94f339ba620146cf4f318dc21b3a797c1f9050d3cb66cf858b05c53cae2b485dd0c193ca62ef87ee9e4f1bc439b4f258d5e1ea2791c53708063c863c387ba9e3f0f941d24f1d9ad61a9a78dc8b7116a22e437188b5117219e46de4f19859a13043534f1787361c8a45ac4f311693946323872d1ca20bea6a1c5d11a853c5631d82bc965b0a4c59682bc9e2734cc6cf4f11848a09040d5821300453c3e327830b0d853c3618386c69cff172c73f4ef18afe017234ac6951de1040e00e801702063b32785c10d01c7038c07086489e13019c063808b011a1b54053842b87e617b478344238b261684212441f885616642114411883e10442d743bf81860efc229472d8532086417d41c78a9a071a2aac70b0e5a03f40e28151048e029a255c55509560ef23c0c01d0032050a2fec5fd0be216ba225c7810e291116222844a94570d3419f834514553c1e2e88e8c9e0b123c781cebf01e619746c14f01879618b220cc40b083216ba77fc4dd0cb619ec3244efd887e02aa77dc5410741039607286488a7f0abc07842bb83fa00746c182bb0a7e06ea77cc1f103a13bde24980f29deb12b40864ef38cb21512778c68b0c913bbe06c80f29dd73bac1cf4eed80d20232775c56907753ba6162818d03911c16030809901061bfc382471780a2119229ec48f01e504de06a813701fe1c3c38b44918a7a12441d046d580ce031c05446259a66353c36a461f8c3e1894773cd9f1dcb34fc1714ee383f206ea150c28b059e0a82770c15b02263b4c06a87070e1e03fa76fc363014a0d9276ec7bf1b9a309a76dc999063629c268ec51d1a393b6627c850515c93b5e2c08d9e9dab0a3c5234ed380ca0262768c3d318611cae60f8bab0a9a30f237ac72b0de91ec637a87b10acd3b3e236846915793b3623b84b89c93193c72447fd87b21ff2765c18d03413b2611981b895bf0c04189831511352b3e56f8acf15a93b1e12f80c9050d3b1618d8307062e262a761c3251d8316ec3634ebf824e03e275ec21105f13aee31982fa9b2f365c3634eb99b2e1b1275bc0c701253ad63a782a29d671954758c2cf05160a8a757c1e91b853886192864d1c413a2e2da8e8a9d5b0a3418082e49d57085c17e440587de1012265cdc30f3e132a754c6570d453a9e70e82f49d4b173c19586ce9d47195c3674ea18b721b1a74fc2cf05160b2a74ec5cf0d9d3a6e33486488bcf179c34183b70ab93a660cf86530a713a5e32686c49d2b198c3674e938ac614e2748c20d04813a3e106826c9d1b08342d74e8b872214ea744cdb30b5d38a63338e289d0f387417d4e858b923a0e3338d489c77193c71d4e81823e042273fc1b50a8939f60e182529cf736a46fb4e798a4619d43ef4e7785260bda73ac21b05f1350e3328d429ce70c8c738c64f0d8939be37e87ec9cdb18b43834e6b851e0b92734c7530c51075e0fa81d69ccf0c743634e6585d604fa731c1b50b96))) (q (ReplayFast.packedGroup 6 0x37406d80d3003e2edc5dc871f093a338238fc065016a044c0a98ee1026e13c441843af8aae0ee464780b5000633bc06b8ca10226036465b8153005e0aec069801f075e33b46798fd519d600a41e78fd70dce1c44381903a875f0ee464780b501ae328408980d9196e054c01782bb01a63f8c3888fd7075e33aa2abc3b9191e02d40018cef01ae328408980d9196e054c01782bb01a60f6c1f383e119da33c46758fe31fae1c421dcc00319de032c1dc8c610aae403a1dcc00319de124467880d71942044c06c8cb702a602ec0a383b90a36062a248c015024e0f9c02e43b9875e33ac01480d71942044c01782bb0e3e1c843168fd7078633c40939002875f000c67781d1803e059e7ea8cf28007035c65080d9196e037406d82bb002e007c1e384ab18c207440148ceb0006031c81a400383a2000c0b38cf5003e036c06e83c70186035c65080d9196e054c00e8c8f077233b412284310e0e1dc481183ae877307440148ceb003e0f641dc839d092e33ca1dcc1d1005233ac15d80d9196e035c650801f01b603741e384ab205d074600f80db01ba0f1c06180d71942044c06c8cb702a600bc15d80d3003a2edc5dc86e70e061c2c07e80ff093a12446768cd1191e3b4c7e9842d048e0ee41e081d100b2386c16d80ed0cf63fe2668c0d71942044c017801f01b603741e380c305761b9c2488ced01b232dc2558c61002a031c6688cf1024e3fa61ee805c99a3034c15d80d9196e035c650801f01b603741e38113005e030c37381530a831c2c25180fe8923035c65080d30226036465b81530e16129c07f424580ca3fa20b3c01f01b603741e380c301ae328408980d9196e054c01782bb01a62edc5dc84910dce1c2c0b38ced1fc60912248c01d003e00a40138ceb19a23bec2a080ed0375059e1ef80d30576036465b80d71942007c06d80dd078e12ac63080c30226054c00a801d0e061c2c07e80ff093a40ac1dc8e1b085a35f40b380c7191d0f1e1e183d5078e33d42488cec8957051c0128113205912465db8bb9079a0f4c6758cf1092212ac324503b9da603fc216849d07711a6634786991b0540e61ff901ca06f370c3cf84cc8abb19ec2ae50238a9215348115035a04a33ca816c0c30a3a00bc0af8fb59b861c840c54eff819e3ed234ac49d1f29091634a8cf0847708ec2cd824499c33bfc1de4cd78d1a19222abc41719e50aee8168ce103de33d40f38cd103c2335c0ed801d176e2ee415d855703a940ce00b808aa05b076c00e902d19ea07a466890330cb219740dd503383b600748168cf503c6335c0ea867b20632edc5dc8d82a05f33cc20d8c60a05b2edc5dc868d0d2e360a815c55903a940a61f283a0a04f0f7c1de502588360232811c1d519ad40861f184dca03f02fc2008082a03b018c04145e98d0217a2418c11302a620c407f501b8406017280cc75b0e25405e030901581660262809c5750b7e183a808c0df0219403e03380c701194036216843f19da0dfc25383ac8217035c0b7810aa0171b541ad8fa2a013035c086500790520172802c0d90a793c060198f00a007005402e5001802601727fccff901e53ffe6c180f29ffb0e0c1cf4ffb81e23fe66bf8d829fef106c246839c9feb00cc1bf8e3881eb03d415482b70c913fce1598d6a9fe30acc6b64fef80d601b42d74fed886a3fae0b180989df70f9477d4f4d84a2025a0f8c1f11e993fa6218809882cf059c7694fe786fe15341d74fe582da38d277bc0d91ded22c62e288b08883031c045443b887611042d745e98bd21b723b5c301067e1f42130c67106920b3c3b58d9e84b3096413085ae9fc7129407f4fe180aa014c1d0802103753abe0138117005e0f5c757453d824e14f26a9c0551aa53f7e0ee818d03493f762328fdb8b8610a27ecc07104b202aa6acc0d11ab13f5e01483cf1b853f561f08413092e0e727e9c065012d3f067e0814d02922c3a375c23d0dd6090a7e8c4a516c53f3e590851f16453f3609386a89f9701bc6d34fc99f563d8a59fc0b5167d15e62e7862f0af23f1e37286ce9f63123c7dc4085880202fc0424b659f62305c1e68c308deb1bd45b28b969f8b031c7e1c067014d3f065b7814716313efe1ba8b169f7b018c0404fbb9f762f3c1bb8bb49f770dd41bc8bb69dc7149c2968ee29f73047c06b80f29f6f2fb428f8bf09f6b105c04646f583d2078c5c141a78dea069a7d9c029004e2e327d8c3d507a230423cec18d0f392fa62a68be89f5f02ec0618b209f5b125c20d83a29f57004c024808c9f530ad47ba4fa79862147c61e4fa5806200b459a4fa380ce02aa7d0cfa11792077c5d74fa183da078c5cd4f9f8a3a146c6144f9d82263d645af4f9b81b203da7ccc79f099d3d6608f8f589eeb149c2968f749f2f353c3a64f95822603fa7c9c033005e2d6a7c8c6370c8612e204fc09f08913e3e294852d03a93e2e1bc8bc09f1330b428f8c389bbb0ba42c784e083fb149c29681fd037535e62da83911bb922c614286128db3149c29583a11a7235e22bccf890d9615e4195832d0b9e061c7c585631f1e09f47c886370b3a3e4c458833d0db13e4e19f86370b3a1b6660686d906c53e4629488b3117623ac46487b98cea0d146fb81c30f713e3e293852d0afe06ec2ce85a70c2608fc20b80cf011a005c6b58f789f1718dc2ce862f0d4a3e2c7034c33987e) (q (ReplayFast.packedGroup 6 0xfbc27042a185422372375c6eb00d2090a792cf250a753e76066809287430f8c1d04f559eaa0c6418a898c9b57006c6d54f9787060e727aec35b1ded3d564638313115d33961b7837119c93d1e23584e09d1f09048078e8e8a8f00dc01a8178836f151c7a381b69e8b09f46cd4f418b8617841f98e050886110464784249e6b085c1ad82fc8fc30fcc2e18e050882109a3d4c3ef0b221e4c6e987a90fc13cce03480909e57036459681b900ae03ca78ac5c50c251d6616482531b161d6277cc62b1e290d4e51e835312cd3bde10b8d809c8f047c087458b8ce234cc6a78d9f0b163572311cdd10fda353c699864b0b66391c17386230b16367a29cc5b30c9614e2778c1ab03313b2e2e28ec9842208f2753c01d0e593a96183820b1ba237346ae4e95860e1b0c3f68d4f068619c46ae858b1c950ba63f6858b05d131266248d669d2308342e285ae803b006400e813c80d702440358f349c97392c6cf4257860a095a743c57d1de13a0635e8e869cc71af47534e1d878a3fd2073c11501cd03d609280f49c1f1af470e438980760e2232fc6710cbd20c606a883094cb3d745324de581ae3a0230fc5890c3d171e14785c6848b02e41224d9981723fb26c8c3d11fcd362608d8f9c8e0b02cc38241c783c6071a257c123095d15661ef85589ab7031c805410b823e042a6a4c1271ded33be0ee8eca916707e476445518cda15422a7c66d0a9d1f2e0f987ca91132224459444180ce1102647c3d91ea929fe0638fa288730f6c21c424d8b2e0932373c3d91b11197e1aa8f331b21171e104835505c50a5e14b8cee8b6309f474845879ba61fe436245778cf2323a174cd4f05c50256486857714be29fc04a85c7158a243432f857714be16c4505828d0dce161c1748dd30ff22b0c739890c94ff04c455c46e78b8e2b14370857714be16c4505828d012a243432f85850b0e2ae409882e90eca1bb4270846d1e522ada2d8c5c7158a02542d886e715861b8441cc32d1d291b9e04a85b3157e199e2ba86668aef02542e38ac50bbe08442bb8ac30b6616e455f8a7f1b321b9c41c8327036a398c2078f44907315dc2e38ac5158616cc55f85b10cf21b8c70746e78b66196455f465f860a0c7418a8a5f1586282c33186e11d49171e48680950b8e0c1418e865f14bd171e2e38a5f0dce0d0c6f245c7812a171c53f85b90cbf15a456145c7812a084435e8577158616cc55f852719a22a5c2848ab88aef02542b4c6e51e8102564d285bb15861b9404a4257868604c479982e6812b26942db8abf0b762b0c2de8a7f0b8e02542098722812b26942db8abf0b62025456285df04ab15d430640958b6226942de8a7f0b6e2afc2dd8ac30cbe171c2b48ac1121a2ae46ad82ff0a4e1ae404a8a5f04aa2a5c12b89dd0bc6085c2d7840d0e4515a62b48f2b0826352212bc2750b762b0c2db8abf1ab60ca45058257147109564d285bd14fe16dc55f85bb1586356c17f8ab9121a025452f85270d7216c42f08e0108b20fcc668860d042e15dc41c8286812b16042c3834302620b9c3b18d8b0a12143454b89651c0a380404a80a504e609544ee4de5899219c451c46e7851e28e2264c5810b0e3b9a262c1ff1bc912be257810c856f049407c82b71ffd07461ce81d1074101162628045099103161e980c50dcd1dae067809289330c043b5448b891612643244ee182d2385a741c1b71d0606e270fc0c901563f6470f45598ab20eea737c5e10c2239662cc84488ee71714308439381e603e400b9003035e022a004c0290ee618b40048392875f03341d74e35819238d270dc0cf082e3bb26bfc1551fa51246093849101e5356606580aa99eb08046ac4cf180ee01d42d74cef852a008a676c1951df133ae1c08fd499c3032c2324cd18bc20fcc65bc5c30b5d1dae146876b1f2e0a8a650c5b907de100a647c6e31b79318635e8e588db717ac1b086da9773170c1f98e0504b203243f3477187da100a38fce3b051639ba386c52b0a52190c31b84b50b930f6c1dd416782ce10822abc7f50d5e14ea2a2c52b0a4e0e821d7c0690115059e2e8808b083d000e00180d71941039e16a901901f9000e0b38cf100061a1c67b40038006015c6bf903081cb039c07242bb80c20aea0b3c4a302cd0aee059808283a317242a2416782ce036465b416781a604ac0a98f950e221dec0b38c8f075e33bc15d80430aae40340e88cea8aaf02ec63080fb0006014c5db8bb90aad15be0c681c48aaf005c05580a902ea099c13183c78832023215dc3af19de00bc08980d302a63e543888167191e000c02d82bb003e074467580291b860f141e88ced19ea10fc2b783ba875f00bc08980d302a63e5438883af0e1a1bfc001805b0576007c06188310a3e33c467983b919d63fdc2468c6120720e721dcc029079a370a1d7c00300a60aec00b801f028e318467980db01ba40d40468ceb082e00a467780c3075d059e06981531f2a1c44089802f0006014c15d8017003e02d40b3814718c233cc06d80dd206a02346758417005233bc1d7c3c71b85059e069871e80070aec069801f01b2035c65b8ca1005e054c089800319de0ee464780b5075e33c424880cf18c200942ab8ced0ee23e543888dc3078a059c6754771893a354c2478cf28aaf036465b800319de0ebc6788491019e31840a381270aae0ee464780d71942) (ReplayFast.packedGroup 6 0x350c7ea461b8c4e188430d83071c970d0c174c4c91c960ba436150f182ea01bc0bc50efa17e23bc18e8a7888b7116c04f4ba197f62e82876c65d056e0af2833c3f320cd43ae018810ea1d30f7c1dd49bd8b6a26f44cd45b18b8a16c2873c1871269439627b89069e4313fc5534d5180fe31ea4a4c349129126f67908d5082970e442d98405208a1b0c0a58fd3137a4382650ce570fe61dd43fa878508d60e44650851908fd438e18e86c2a1c311ac1c88482a05b0e448168e8a8c470d0c31150df93361e2c361505d8ce2420a3aec5db04160d5c188875d20b943762e19070a1b719642ef86790a85436636f8d3ca1af110c86ac3dd0779375e33e86a88a8716fc2ba90131c16150c3068dd70d49406e1f4901aa1a70ac4355483f8cf21b7c41f4f678dca34e22dbc5630b6d29be32b85c11ecd23ae4758a6ea1a30f9c22250cf88de134c25c48eb830e23aa3cec6790db9043e0ee879c821308d41d740e3821e042433e80e2a19b195c3664d0f86e2343a865c315126d432618a82a2a18f005c02880f0a127170c79a86451bb641c26e0c4590bc2370272ec2171cb914e629c878b1cad37361828303115d36766e68c268f270fbc3c9455f9b3a07c42af50718d7a41c282ec64d2125412618c90489fc70c1c7f141038096040a745c6511d153a662e1905c9d1b1ae4746499b8ca2266a2dbc5b71d311c7e327871ea18b170c30750a1851e42846b850c387ce1192833c4590885096e12d90669aa30e442284771814a3542228c4510ee1430610582e2a17f0c141838936a17b09f413550bb8eae187a85cc27d0ee539ae1828e6a918b0c1418088c4a16f0e041cf4f718b8a178c7b850b38bc6183a744c5e11d1119a6334849b073242ca85ac7270f912bde35c8af69d6f0d8c0bb408f9d6e023c1fd8448a16703bc02e4e8f841a3a3a41cc5cf107142be2f690aea16308342f1827d04d139ae0988e6aa15f029413550ad82623e8a2ecc2090bb2197a841c28f06aa420a855c20d04d51f4e2cc85a10c1d149629083910fa50a4629282910df9392e2648e4a8b1311ac2c4504b87e6412a57bc5ed1d192a2e57b8391151542a6098896e8fbb0c2415146c98bc24192360c6c905c516263ee85830b123c4c36050a783fe35f2852c0d916590ed61da838c906b070c41a4171806e00d40b84eb59d6a1fca851c2090cbd42860e187610eae0b2284fc46b08d22b3276bc6fd1dad4276029826f813a09ba76bc74d05451f7635887dd0fbe1ffc3f98ed6a13733c40a14f4188b23d02825c5e108b2412c64784209dcf0d5c2ed820b1dcd1636146858ca133171411f50978fe61dd42404ed79dae1b02796cd331a9e3cb284ac5c504813986282896a87ef0fdc3748e611e8d35166a286c4a1270c4436245878616161a7afcf5f1259418e83188e7060e24aa848c76b1f3a184a340c6810c91423e47b8391124d342e6728d0a85570aac3244e7d840e09d473e508d86920d344e5508b869a41fa844d08921151eae29185d703861eaa845c9b9063a229a6aac5131599198e3318d54874b3c7c1d283e10c19418e18e830514e13b6e8318edaa0bf417c50d83151255422618d83191255421e1088cd0a10b178422c86108b1b1acc2c6508389923a52840c0a51c0941fe2ed8d9ea09711648258fd89eff3df42898f7e9efb3df44b54f139e261fb283ec31d0d891f6618e88e68c530c4c3ec461f8ec2187a2c6c58d0c521f7c6e9861f90023cb22c6c58d0c3d41ee1a689d0a0f341d483c85150a1a2a7a83ccaeb0a162aba3e8c17902ea01bc05545878b0e1f4283bc16319253ae62ed834d063a3ae46cf507592fe41ce4b7850912bd41c62f18dbaa0df16ec18d8e4a9d23178c748506d87be12da835c4b9096e11d41dd5069867e27ca833c1f3050d41965dc8e00a0c70c1c18189b8a0c30a344fd505f863a0c5c4615041a0820bf23f0c4590fc136de3408db69b1b11a46c64fd98b8611647ec505d88b20fcc212505b872229b282cc1331fa53fd66788ff49d1b173c2bc8e8ca0af0f8c1d245eb8d020d862f583610db9415602480229fdb16ec7268275040e3fb43fa50538d8a41463a987f8a09f178c1b4504d862e0c74463504b8882111a824c20704ea3f5a823cfef0121411623587f320871dd42414d8d860e1ac419e828f1b191fae147864d0fd540de1eb9036a083084419c503f826213823f5c4690fd540f6099812d1249339e3d78ce685f3085c1ad82f8a0770c7445750398c6618ec3544dcd9b9a39323f5c6770fd540d60988ef099fb00e401d8560909b16b411f4733838a1ccc38841d380b6074a3d7c36f19f91e26426818a8a2f145c3d78788852b148c14a47838d6e0a3c61386770f0540c67638172a05f0cf4735502d9e421012815c07f18cd1f4e23f87970fa50b9e3b382e6a0471e8c7e9501987ee1d7c806c4e10b1e0b9a805c1311fa537763d18d4f1bb93fde00b80f29feb03940a14fed8e7a08927f3c13112ed0a5633987de841f0a541074ef188d60fc4270420f841e3bc27f1c305060622b27ecc3f3084d3f5e03f85bd04490ff602b8051050d023e066808e87070e0c1fe4c7f82be058c63f4fd5824a3bba72ac21105260c9c17d441d864e3952207c40f083a16ba755c35d1d553c9632883911e4a3f4e2358fa298cb32ec0a38c649c4b1abc3c28e249f47)))) (q (q (ReplayFast.packedGroup 6 0x92c294852d053e0b5c0ea86f5052211ec894847d110e2c1c52986ef038627e449b827d0632356a23ec5a70b2a0c6c6ad82431702450223dc527224a2c12148cbe717122e7c1e885351fbe42d42b341a588f21b945cc89e10a4e14a47c083d11e562c245c48bf103d214d423d847d1606293c58285670d8a19d43e487f30fda1c9c73c829105160692795c479024a1b947954f81824a1b945f38f2b8b4e1914777913c9d8b092c70a4b99849616742ca869f17320f9c3064b9982522784125859d0b2a14a4296852b0d3e183430781ff01a207548019001004636544428ae19762153461249e18496312c34f8b9913c201648828ae09b4b26f479a4ae19732278402c82db009e2b846d282b504962fe42d385952282090a6d2c24b17f22e644f0804f15c2169c32285270a5a06e45cb8d5b044244fc5944d5ba076270a5ccc24b03fe2f245cc837717f12e661258c4b17321da4321862f09360acc3658338973316742ca824b03fe18440fd86430b4e18bc11f876909363fcc00b8efe93c327845cc8be9824a44125ccc5290a5a07541258baf1702049459582da970316742d38529006a42f45644b2b8b2a169c2ce805d050a1dcc898823c93c32b8412585a50c86169c32285950c5e049488282db17f2278424d90ef05f624fc6be8f6509d6118c212493f927e221a4f0cbf921de169c32285270a5a18bc4f04ae184961b946254ac9908e22140e1883694832fa45cf4a2f960e0c7449a49e597f21b2c62149e19e560bea3b4c2b30ed127666258c190a6a2e624dec1390276369a4d4c2ff1d8a448249fc31d10311bbe2d38595047a1bbc565831b13511bbe2ce85a70c8a03b46d390ef05ea0bec09d806f04d60da21f4c65121bd092e34e85290a5a080c0ea85630b3a169c293859504960fa443c8afb149a1bbc3e38e8705b207f450e8751137615e413e823d047e09ac80783331c02356a3e3c59d0b4e1654140826b0196184a377c57d0b3a092c2d385290a5a080c0ea826904e203241f48a4d0a4e2bec43c856300ba42c416c89bb0ea228721f4c69d0d42146c61f424b8dde14a4296820303aa26f434e86a10a5214b410181d50f8e0fa43dc8c331762092c3048bca8f73273c1a3893e87d31f1c1f486ef13aa1ee451549d58b4e1914296852b139e20dc19e89d31b4a0bf23e3c69d181a1bbe1f4869d0a5214b410181d50ac60cec1b183690dde1ee62d382030d421a7409282db0b2a1914619860901da441415a823d05f62e0409d905516551bbe2ca852915fe27cc52687b90bae37dc0e18f3b0f8e2c0449686ef063a1edc5cf832713750fa64ea83e9106e27844f9869d0d42276451789e493ab1a743508a4d108e28f44ec8a2f14810fa61f4869d0d4214a4296820303aa158c1b189d51762070c4428ac913b22b84517c4c3187d276634e86a10b2a30cc7c881210c123a1c6ff870c93ab149c2ca852915fe2bec56287b91bee194479d87c1160224b437485b321c50fa6294852d040607541f489bd95fe27cc52683451f010fa68a482d90d3a1a8410185630a4e16544ea8c3307d218244ec8a4f108e28f402e8dff08c628d44de8a2e93b30d1460649d5a2920b6434e86a113c230cc41b852713ee1a7410185630b2a33d41f4805d1bfe118c4ec89bd13a945261018e3e8f73287457f89f30f722932595cb2b105e3a1a8a3c5270a5a44528a2cb91162210045c651438dd237428a0c5a70c8a44fe7b2913d85f643ba89dc59d0b2a184434e8612a2732c645f3840117d9437e2d990dea0ab14b429590549fdb192c7f64b31969a056c598513796ce2dac10f8b0ea243149c4e18a2514f20c0c8908b889703167432185950c5e424420b8b8083d7079c0f58b84a26b2ce41ba8b3aa26718dc31786a90c0a1a9a873d0e715fd44c62d38595048206bc067805ca25f2e1429a8bbca25b10541cf512b8a4e14b40fc8ded037112b6294852b095a0ef2894cb830a6a2e92893c4932235393632585a70b2a39346e882ff062e08f44c651258a4e0c74498476f8ede3742891c987126e05f45805121960a067c4e1511f8146112288ecb0d16ba10045ac4b2b97322f2c10f8b2aa1d314a429590e8a2370f8c2a24af189de2bc288cc0d700f1445e293852d046244560fc81b8a2272e5429a8c149f97037c7e54bbb97a20de45dd51118302061c44a50b3850242ca887c59b0b46183a6f3c3e71bcd443639c87429a5f14746975041a0820bda72cc5931cb1442e2748d26a2133ad4361510789a61a8a882c2b305b5371e2f0803b006a0fcc6e351038ffe1ba472b48079092061c403455d8ada1572828c3231ce641441524c1b8ce20d2460d4d97863616ec1a68d9720fd440601b803b097d43fe1a48daca0fb193c151905120f943f604680930b8a3fba7f4c37706e2345a6cac03b1fd1364e6ca8d928a4b19442924bcd8bae2f3287dc30f04120d5c87cc5db0c313b5e35a846b0caa3b5a864c65521913aee2e7832b04223aec3684da98b760c9436145519b5a36a42a850f787b60ef2850c675214143d61fd80a30899397e18481311cbd1e9629085b30f4a3742772c7ed0d8d3a56326907c8ff7192c74a46198ff6186430e8ee48c33367c30c87fa979b0d446b881c3179a094a879c29904320bf23d5c20704ea1eaa714c6550549350e2dc8e3a8c430c9c72a82931c52) (q (ReplayFast.packedGroup 6 0x3640114553a07a3f9c44a45338b3a169c134824b1815137e12483999172061c4f9424f8dca01941278329034a18dc2ca862f0d9a1a9471986a70afe092c093853d20061f1c1b18c0c849f019412781a517c206943658bda849f093c3728c0c849f092412782cf0731093e0328579065d092e294852d03ef07dc0ea40658c5e1654124824f17ca3f1c0d28bcf00ca0b3c0d2824b0733271c1ad894502f6231a125c6450b4e0bec5e783990a5218bc15e89bd1ac2092a032c4df0a662d540d28bcf0732149c294852d06ca05440b5816f16de3eec89a80650f9602d45cf80970e0e1ca42a98a21144a280c771864b1712367467745538c8a149c296862f057a22cc88c453389be06945e785a70c8a149c2ca85290a5a18bc1628b9f03aa35840fb8d77057a2e245fc898d1442289450185331b39137e0d282cf179d0e6601b80390aad093e127839886170c2c191830914f10c2e49b830b11dd0e661cc85791ea90e6682690cb14490bd65a88b630a9a2d6a15fcb69169a0b145b6424f8c5e069432282bd0a4e14b4127804d037215e449f424f8c8a09242d3824f05f60afc35f90ee857f19142d38249049e0bec31781a5057a0bd453c8579228e3eea127c24f057e0bd66e68579217d0afe32285a7057e274c17a89bd06d10afe0d286450c5e03646d3806f0a520af46b0859d0b4e09ac13891470af229e449b835b02f6261a127cf65063a0c6c45c85b1115d092e6f28556849314a4296824703b209241b18ba30386092c1278be5060e0c0c58385791381093e294852d048e076412483631746070c0d28bd104960b145ab82bf05fe43043b1873d049e2c1c2bc89c1126a412454886e51a723ee2127c5290a5a091c0ec824906c62e8c29381c316063a9412542498492070c1cc42498a5214b412381d9034a2e7416786450b4e093c17d82ff0a4e092449a8931118e175c1938329115e24dc3db91430e850926294852d048e07641278b690c8a169c17d824909be08d40a38b1289bf092432285a7049e0bec88b85290a5a091c0ec8b83004e06945ce82d105a60b3c17f82730a4e137c43f8b03144226fc2eb86750652081c3db8b050e8a1d0c2dd87c30e7237dc2a98225079601f43d844df8a5214b40ec8b690a4e14ac0a38bb1175a2c4c7d691290c0e2eba127c5290a5a091c0ec81a5049e2e745d182eb06ea2e7a127c2470a522b240e189bd130a05ec49a4249848e069429486d9159209244de836917750926294852703862c0c0d285a70c8a0bec17f8249176a2dac1678a23064e0ca44e08b07126a051c7f642498c8a169c17d82ff0a52149c0e18b03034a093c1248275138215e472a8b0714461ac41678b6d09be2bca36cc5290a5a091c0ec8b9b0a5214b412381d9034a0de45ce44df89be1e922abcb55058a2e7a125c8eb0386274a0fdc05900b60b6a0d2c1fb034a092c31b862f0aae07ec0d286e50db1155e1f184cf8dca1a8a0fdc1fb1602061c49b41fb849616742ca81fb099e1a7c30644cf8a4e14ac0d281fb07c60e7c2ab824b0b3a165423184c50d3e183a0fdc24b1c2a155c12581a50b3a149c2ca85290a5607ec1ec86e7191e0e7c22c8611092e07fc2d28595084e03346be43d5899e0f5c1ea8c28899f3b4461e41fb83f60e6220dc3cb079230f21ccc52921cd07ee2ab81fb034a11ec12585a70a4e1654295872b07320f24267841b0c160f841cf83ff082a118c11f8d7d05ae046c37c8d6d06723f0237cc0330dea1f242a68b29172e1be45e447c997062e6c58986f98182087c3f844cf879200cc23d824b03f61bd40d285270a56133c1d183ff0236147c06188771bdd133e1e4803308f2046c28f80c3099e21dc37c46ef8a4e14ac7c6441b986215345d4439988f6092c0fd86f5034a149c2958c23174e2e3c1eb8031004e0e642a283a307c20ffc60e8c2108362c7c05f8df4873307ec5c781a504960b342ce85a70a4e1654295839900b607fc16b839f0c222efc20a823f163e087c4df898d132e192c18b828b1d6a39321ccc4790aae0694293852b07320e7c1ff86ef08c635f2377c7d718390e660d2839909d630822abc1a508f6092c31b86430a4e14a4295804f006e00ec4428879073e0a8c34f84bb1b8e219c27b885a85472b8462541fb8c6e191431781a50aae0f8c31e8529223607ec2698389054614b429381b90af23dd4158847b0496312c5fe8bb1184a153451745579d8a0a8e0fd869f0a5a149c0dc85791eea0ac40cd81a5071e11ec125859d0b2a14a416c82a308fa221c5838a5316022cac1f083d90c221cac13e89f9038614645d4447d8b66192c2ab8e56854714b429381fb037215e47ba82b1034a11ec125852911022c0c5828b2b224a0f645208bf8834b069415182b11ee90a8e0d282ff04960b342ce85270b2a11f452782b317d228840ff828b0c1e1b94582864f20a60a8a2b3c3d107ae304a23ec1a517d20b5c4f0847b225211f4148854d0a52092c2ca859d03fe183c52881a505fe0b3451186e505162c1c83e893488fb16742ca824b03fe183c02d81a50a5214ac34f83bd05663d647c8447b8a5214b47a84291981e14d45c741a5849618dc3178b990d4627842d386450a4e165437281251f52069416d81db03fe07d46b6823d05f626a48908be717120a443278535149e26fc6ce8a76834b3ea40d286e513c2) (ReplayFast.packedGroup 6 0x2f4c08c848f1f6213a45ac86df026e13cc03240b3808a025e28d8c1280fb00d42ab4045857e304c00786370c8601f423c81d9093a12e4880870d096a047c06b843f0766369c59e804509c6025c22f9000812f15e43b58b1d01660094016811f03b6046c7ad8097182e080c67a86051ef1011615f86430c6e003c03e81d9096a1c3421f8b3d220212e406b8da700be10b424e8479182613ac20b8b1d016601143838fea808b213c02241d99826149c11c8c0f093e244c56a81d915b213ac20b826d135a09240cd847c8493149c56a85b30c96169c2ca8243047e0bfc36187f50d5e14dc2b1824884db149c56a85b30c9618dc31783251b522f9c3fa86af0a7614dc0cf856314220acc35441d9922615e4271876b03b22c7211cc5290a5643da0ecc9ad00fe2a0a03ec2bf1826003c31b86430a4e14b47dc84e904da2d6411c84b90af22c7401781d9022e1334431891315aa26b43cf807d1b86076c0ce81b917190afe007848f04da2c7409383e709ba12748028b73030602ec4188fb116b109b620b84e68307051c27384171639003e608836b0186003c5b9815903062d6408981d9069620c438a814702921e8458e8be7068e304c247853d09d21da400b85790d963d2c7bc4183801e2dcc0ac836b006e035c6d3818300ce2c740a3826d0a7a304a136cc110186046c42583468307035c01b8da700be0dac608859d0b4a2cf422484351b32240c3838fb10306213c1a38c12801f0dac60880d9200a304c08d82bf068e1e64381870b001e00dc7e58da7167a017c6cc400f84da036431b864316b212e40078f9486d71474608400f90ca25ac7b18557001e2c721a5c0d503b203fa1a3cc1107a613340ec82bf01ae2d6215fc59d0b4a14a4295849d03b2127c5ac8c0f006e391c1e0911f1b4d09b60af816316b22cf401b8fca84d307cc12e87cc8103018c05e808084a316d4791424f84be3f92124c60b1c2908e61e186370c8a18f4294862f18260f247c8824e83b31274294852b0946129c60990d5181d072601881e30de5025e1e18567079612b4607407984721102030c0671b09003e59e80b300f600b40a8800f012e01e40b58b59022601843838731039207645d2406180c214a42958d99202a304421684370b92303a0e4c0250e5207241248bd283931c3c31b86450c7a14a431781e1058a07243168101078612741d4824f8712303a03cc0d316e603545ac803700f109267f88be71aca35b45c6829f044233ba0e2c1e1058a07120ecc47b0a662f4c1bc8bbc812f16742d3809704e214cc1364097967a300412480610166054404b87070e62003c294852d03b22e941278b5901aa0b1c5b981c503c207745e98d651719093e59e8c010492034c03d803700f200dc60086370b3a1b7403289bd0686092e1a489c8849314a4296824704a2092204bc5290a5a025c7a68247049307645d241a5816a030459b418982a605545974065831201940d28347222225fa0d2c0650312092c124824f034a0cf45018a79062e0b3c1998bce8497092c032833b05a62752125c189068a0192124c18900ca0d141248065067627543dc424980ca0cec2ce85a70a5209246b0826904fa451a124c24f0312019419d859d0b4e14b4295824b083a0cf4124885104fa09b4050802301da1b62125c1a50c8a18bc15e824f00ca0cec2ce85a7049600e4299826d0aae0bf419a424b834a191431782bd049e019419d859d0b4e09a41388035057d09261a3833d12a906261278a5300ca0cec2ce85a7049614cc12489cf04e2211c13e8997228e0c6c1a58527149e0694322862f057a06221a5c645057f155c3ea8334849f092c0d2824f0c0e2f841b78064849f093c03281a517be0dac4f28c4a849f069431b862f0ac61b94352424b834a0194125836f1769092e1b880648493211c032833b0b4e1914515834b05fa26f44a7406580ca2934032818711b906265d989fc80cb137c032824f0492092c0c44249857e0624124839905a61b3443c818110511b3629987c70c6e18bc0d286a50d4e049c74345338a5214b40f981d485a71b3401c82d2857f09240c482bf073214a4296827f03aa069c169c59d0b4e0d6c6f586cc857f01940c4824f034a18dc31786070d52449c12580650312445c124852713ee0d8c6058b8b0a6a3002125c27d066906260d2859d0b4e14b429584df1c220afc0c4853305a60d94125826b013a02847bc8f8700461a6c3028e871f3e03a450e424b834a092c7c346d9834a13a46ec46cd8c8a36920c4c18905a7137c366835b034f44447af418980ca093c26f82bf034a0ccc15c81a703120b4c5e886d906c9069e2b181a50c6e18bc37c8fb28313069419982b90ac618dc293862f034e2ed40f786a9224e44bc5de83d110fe1ec40c48afa8df3449c35441a786f203040f686370ac6069431786a9224e06945e983d10a4e0ccc19a82b9043a2e1c7c2887f034d1b660d285a50236044c0c18bd916a6035c0b78ef516721dc45ea8437120d1b360d28bba857f0a7c127806509be0afc36685270db224c40bd89828db30a7c127806509be0afc366828b05fe194c16791230b66442215fc2bf02560a7c12780650b4e191417e83328d9b0d6c19942bf853e169c2ce84df1c220694294852d1eb20afc13581d500ae35bc1678b6c857f155c5b88265057d155e296852b00de))) (q (q (ReplayFast.packedGroup 6 0xcc134852d0a4e22cc01e81350c162ec209ac00f06fe14a42a68d9111d61de40088b8b06ae0d544e64011801e00a42938529031a14d4008813515d906f60198067006a369c29685271166034c77f81bc83930dfc1d641bd806609a401f804101622e545d68b7b031a054c0d280ab048e097c60382c70e6603f20d2c0fb007e010c007842d087e14dc61080ff06fe1c443bd83ac8067030406181a50f862f040338eff1789003e00791270065011e5eb837517d900ce00785270a5600cc02384972051043e293852d1f4222cc37a40638192093a023c0470ace3ea423d86f4808f159c00780330dde0f54293852b008e30a424b8fad024a2c8c7778b7909563ee45af4047801e00cc37781bd008e147c2b3800f00661bbc1ea810f0392046c16685270a56125c7d681250746018c0ea8b2107fe03ae37986ff03b5011e019800f0a56149c02383ff092e0e8a023c00f00661bbc0de8033001e1bbc1ea8567021e072408d82cd01d6075413686f3008e1bfc3c781db0dde125c092845700c509b60e4811b059a0754023878f04d903ae075800e84db003c37784571641076e0a3901c83ab009c012826c839311ec3d241bd81621ce47d780672049043e00780330a4e125c64740eb8a4e14ac7d640639dde2dda019c033030e00cc007810f07c2151423c8063004a02ec0a3814d18722dec5fa811b00fa3fc45a18bdb005a03ac62183d703de37e2075c033021e051c5bd814d17ea3fc43048dd880c703ac5924033821e00cc3028c468067043c07585290a5a018c02980d103aa00ca031c62f0c6e0f040ed80eb00672c947d080eb0f8600cc08d85270a56003c08783e1073e0ffc2a285290a5a00940e48f910ffa106c3d286f30fe21bfc10e80830576017c03186d91b4e03b406c81bd226d076e01980eb0a4e14a429983bf006e00ec1a38817102a203417a8729094a15940ed8b1e877f18bc007810f07c218dc85386a883b714cc019811b0a4e14ac007810f07c20e7c1ff8529004a02ec0e48f910ffa106c3d286f30dfe020c15d8063168601f45bd41c98176009408d81d900be020c37f8c43175a0f5c0e44033821e00cc3048bc306f230fc34e8bd88067003c08783e10a4e14ac1cf83ff01d62c8c05d83c30dfe0efc0128c3d0066106c3958bab03b607221e1c0830576018c5a0807d16f1076e59185a70b2a14a46c4874505663ea41218bf1172608844554033821e03ac59183bf083630f460f803301760094293852b001e0f841cf83ff0c86151401c83c31682032c03e826916f22f0c03181ed01061ee43808f5903b619a21e1c0bb004a14a429682bb0e0207540edc1db03ea1d1478043bf8a4e14ac00783e1073e0ffc29486e70e1e10b45a081630e09043e61c8c2d001e149c295859501d61694213839f07b20f0c1d184791f12046c08784c70f3e0efc0618b25004a30840198dc303de07a45ed8fa917290efe00785270a5616542d28427073e0f94621410f985a003c293852b0b2a03ac2d28427073e0f641f283c300b601641d184790c6e18bc08786a90a5214b47d481d50de909b65888fa9162d043e24e826d0a4e14b408780250e3a3ea40dd82b9162e0dd458c426da0123e4a087c11b01863e246fc40eb801e14ec07580c3185903ae07587c9001e14ec2ce85a5021e01f477783cb1eca11e401d8347088e09b45a387290862215a136c59d07aa3e242ca861107961edc293852d116609b2087c0eb001e14ec3e488471f52043c07c8f5908f236241ea8f891061043e42382b3021e09165bd814917e9043e2ca862f108e0acc368829f1f52003c29d87c907aa3e242ce86111096043c08d8c38821f16742ca800f0a76184406686450b4e0acc17d862f0da20a7c7d4824510a2043c033900f08820ffc13e80a714fe054421683bf1859043e5998b35021e2cea428c1ff1f1d212e0ff86450b4e0bec294852d16f22d9c5b7811b021e07545b4410f804e00c4087831b060623b20ecc03703b1211e3e4856681d7003c3e486430a4e14ac02c8057009601442a2839f0cd203ac6b585669063310c136cc39172a09b45b047cd87a6114c6f884c68f9330e4293852b001e0f941cf83ff205211e429d87d718591f1e7c58bd68f87030405d8b148f731edc37986ff01062c9220dc41b183e0f5c61147b78236044c5af47a5806600c45d34789823637e23a2c11b02322f6238ec027004a2c42122c02d001e14a40aa87450316091c38e87210e063b4c21686e70f12370c0138b91048a2e3a3c4c1db0f9a1bd23a2c1550f1235fa39cc0c3167d1cc62ce85a5088629fa394cc3d1fa2308a0fec2b903f91c3e21f86e68df3131435246d9806a2d0a218cc310862308a366c42d09fa41e22b3c6370c5e1aa22abc5b30c9630d229dc5270a560f8489645379842129c5b044df86ae0192256ca9917d511f623e849f09462d6a23ecc1f094e2d7a1e5c03701be3d8a1e0c47b0d510ece36584e887533fc4354439987ba12b21c4c0ff06d71c543d084cc86970f4c26643478c6e190c01b803b09750afe11f833884db3abc7cc4249882e13b20ecc0d71b4d060e7fb808a81670b7c16388c8812f123c3b44045882e1daa007cc15008a003c8028096801f003c0598b1d026f033c20b80930af213aa059cb73008a003c03180b307ce049c24784dd093a05640c18c190d3e) (ReplayFast.packedGroup 6 0x1bba04fc45f013d07ce10081f31055111e1f988b501921ff422342278b7a1cf43c2807f044d1d7e35a87928e971a1c3bc46218c9e41420dac6790d4d02f618383431b3e1ffc3af86e90d8a18743f440b986520b7a04cc5cb04220c9c72a81b50c421baa005c00b000202e47368098810302f40ef874b01011ebe2e28f108f53358413547a58b7e06e23c7c5df209d1a0635d86808533190414d829904223a223c5c3e71ba91dfe08a80fc829719440a5477b8ca232820f8c1f119d91de60938f028ee3009c875453b8c7e14ea3b2c6bd1cb91ce62d987fa8d9b1b4c366445b87e6116a399c65121c11cc62da902c8e0b195438243f78c9a0fda2b7c5b51e49156e065855a83930f140e444e18526138223ac1dd0add0ed623a83b48e5f197463042bd8cba0af2395c125024e1aaa38fc6b10e3d162632685888e53170c825471d8bc22ee2387c65d21491c1614687dc8b0f193c2c3470186f21eba2c5c3490b151be60148e1c876319745964009867a39aa002c40100121c040418005001a0ec2119c233075d076e20081da8def0dbc683455d863a1572377c3111a891b7633e8e9a8db319bc72546198cae1b422f6c15519051726237803b006e134c33e84ba8b0b370470084590b860fcc2f0852b0a52003c813838f088e3a6445a8fc304fa11022a1cdc11c02080422c85e107e638142219065019235a431786430c6e135c70484b883e3178c6b0867b0ada3dc40f88d7b0cba150a054c127091e093c0938f0480e3384c05680a908ca01c42f18cb681d710b4366907909e225da023c127008e3c0a012c02501d515860a980fe8abb0c5c18d88968ab710fc054455588de19f437b4541814a17b41ad8e36876f17b434183b70ac21dc487a81cf1b6611dc08384be83b702ec0ed453b824e121c78145378cfa196c88345338c82376c6dd401b8036007c0a144e18cba0c9c15e44df86f2343a262c0cb1df912ae4bf894b06aa2542253c11701fd115e3b28dd30dda1fe427085850d8d112e3d18d4f1a6d10c602e84c504021a9220dc0d119ea1be21eac5bf0aea3bca1e1ce6b0ece3e8a1e0c03716950efe3268e271e8d0ec60148401079a38e21d1d0490e7a1fd4750439f8fea1b1a1bfc33d21410d861058bcc868f1ad43d442f5851a3b9a16fc5c10cae3f1a163c6e510710a461ab8290857717742ae4291841643e2138c30f0c3109b63268391208909a633883072105093e33e84dc83ab35043c58d3a83a716f46e441cb837e359a0e3c67b0ada1a8a0dec5211105069618388c4834719346c6417f872231ca09ac6511af1042e1c88d3a816700e401a85ad0b4209c2055c3d9216d0286055801b003201c4039855b03a60eea030c13905363cd2023c487092a192201fc03f008723bc473804189e6239201fc03f0cb6238201fc65d117611e432b833311da0c5c371910a8067005407840118086003c05d80b5006600447d78b0b0c1209a45948b13007a2c7c1bf854d007e2c3403e8b0f01aa054c02083b108963e52020c03d094e2c7a01fc0bb002202d458580351f96004405d8033016a2c2c1348b131f5e1824594803d163e153401a800f0c6e190c2d386450a4e14a4587811f007e2c6417d88eb05be2c6c0b7810b096a379c0ac81f9130214d4588403f83b2004405d8033016a2c2c1348b131f5e1824594803d163e153400785270a52445c5888535007e05bc0bf8980807f2c3c31b859d0b4e1914293852916360bf40ab88eb1302028436e84df13e9004601980c30162004439c8061006a019c5f68f65007e093c1b68c02807f030c0088b5d0066003c296852711662e4401f853518621ce41348ba900c22fb405885a70c8a2ddc17d8149008202cc6014041840218dc32185290a56097c39890271ad2049c25c403f818614b40198527116600445c8873904d22ea40c6803500ce369c0698047180604d4392803f03b22d7201fc03f008202c41638554826b063402081a3043a3d2a023c033008e07fc061852d0a4e22cc0088b910e7209a45d4818d006a019c6d380d3007e0104058825f049e3b1c053873116ba08740a88d7d03460f7439285411851011e00880c300661ce40308046802300cc05a80110c162d22008c011007b10fc13640118066004470d80350796019c6d380d30c1200f45b0815f034900f631b8643079612fc019806704d202c46e580ab06c2019401e8bad18861534610403d8a5a00cc29388b3001e0e3c01e9113188500f6293852915ba14145764011806a019c6d3803304d218242968527116600f40588645037a04d405582470faa072c13681d501a6003c2948b4d169e2d445ad82f5031a0dfc0e388eb00221cba136c5290a5617220eac06703b1072e0198609039504d60198609026a072e3058c4a826b14b401985271166019c0de842d087e02c40e581590269072e134800f0c6e16742d386450a522da45b38b4d16ea36440c6824f0a9a1dfc36e82fd16e223ac39a806506ae071a09ac52d0066149c4598067037a10b421f86450c6e09a402080b1001e0e3c2ce85a70a52075412786dd05fa04d403280a7048e09b48948535052236445c5854d0efe23ac39a8355039509b6293897109e625e2127c16f04be029a0eaceff16c104d60528033085a10fc32286370b3a169c36e82fd00ca04d43058c24826b00d40338da701a6)) (q (ReplayFast.packedGroup 6 0x9259dc64f22111eae1a287aa912b223c44a84f311212ce60a38b24949f41e443f8a4e81c71ae426b80e2966f03040618d02966b1b1c3269096836706cc1984b3399fe32941618ce8966316942ce844887bb0f741dd4b2f8d7a0bb44de864895ef2bdc597890709e62402597c4f109fa249257bc92d1206142448e4af5901a2bd2320c6410c8a2c2a578c9b7135626ea4a7caf1129e2404287891095e3246c4928503120d2b3e5678ed915e22bea542c6d51f8a403c22083f315ed103e1c7800f04ce098c20749718a5614a42d2859d21ad09ee5478a850a0a2a0a13cc27b04f201722d4c5a9125a25c448d45a9936225c42f54421962e2c2c2cb85a908411ee65fb814916f9172e06c8f430526050a0d8c1b10b950e160ac815f19350a9e63d81471999020e05d808283a3197435082d70562074415342ab85560e141d08efb0f712cb61f783be96573c2c0b948ed9fc6226c18d88ec831306245984adf8ba209024c5cadf0632262a594c6571d39294e5298e1906ea33a224ac49516152c8632e82b30d49271e11a8f9c82ab0554645815b19390a9e32486a5054e381a0aac15502a632122f6c0c908610f8e1f189c70bd915ce2b9805c963f03c47fd801701162c52564c72f15910ef600e8e03027a36cc1de4b1d884a13aa54ecd0506f233ca53cca9d14f1059e0b38c67028e32f24cec305063a0c644ce4b1ba1e2050c0ba4b178b2a16942104b158b2a169421448979e920a6c44b4b1385d60cd256ec6bb01ca2b747fa4b11809e012c26e4b0f824e3bba1f1c9c7193507461f1838503a12c361b88d0c846f08dc6264953860a0c744a94b0b808e0ab456441678292053462b4087810e02240b34b099ade41041994b0782f6061c4114b038b2a169c1214ae18b2a169c120453f824e360c29f804695bb0d7c09e4ad380d203640a1408d82ce0232568c6bb1fe92b260938e2a953b0de41b88d08909b1664426438d804611cc1c64a9982464042511c00f04762c545db8bc9128a2e121dec06f0891058e0b18c7c872b11141fc83bc804f009c29a83d1072920b601a882c831b06340e24a0f941e288c0b0815d18f92a4632e82d70d5102d605d80c3016a313a53ccce306de33e253bc035018e01721f2c3e507023baa529c27306ee386249fc21f127d04460b58110821b1aa426d84d3021925c627c84ef1249211635c851b0a3a21146fe8c2a92db25c44b648458a3a30ba2a6c54d058a2112528c59f0b2e1a6c3084a4f89ea3c82520c5950b4a1092517c16f1bc90abe32e82af0c91225e73a802286072b7c45d8303112d288e64c815b190d283e0ab815502a63202445c6df1e5100161e6800491130ab416f45eb89e62442021c2930bd623b4372863b1b7a0a4c02145eb8526239c1498a0f119215dc47785eb0ffe1ba43df8e571136199c47445eb8ce241fc280888909f2222c47185eb008223ba507c293141e232419d83490c2e23ba507c33b0c2e283a510c3f50849283e19e834311b9280e1548d6c8ecb0b4c3b244838caa120a4fec6e321b51c1633d870493ef0fd46d044bd8c9e12f2299c6450a6509c610482708557197415549f58b7643ea4f2ce7b06b1278601a8de693ab03541e98388893718cc323849a939b1224274425d84ba387a36cc28d0602193c36c49c98cee23721a8c35111b9271e0a9815b1911270628e8cc8937f154c4aa49b78da626ac4bbc977136526c64898505123926b64f1850513cd26ae4d684f309f226aa4d6c9b509de26c24c6c28d131904b6096889121522542096c12d1eda239a096c12d026624724adc4fb12b625fc56d850715d526a66d68ac0931b0a2c5144481851a11ac0988ddd090126167b08f1c8243048407149818ca235347e949778a0a26b22c9c5990b2600d401d844c92e325c427984f9141d25c650a8505142125b650e8a1709de284a4b4c6510caa28824adc95b1aaa25ba4adc50d1cc1253e282850911fd2516110893f8a6a219a462c67d219d0d1e186834689f7231428084fb09ea2b4a462c8c512ee13bc4b648c589f213cc4b448ab8cfa22aa45cc51d0a3634b2455d06d0d4522a6454906914e522a683d835706aa272a2b5c2cd1a690b2633882c88abf19ec2b5855e910713fc27d8a9c89ef12b44b0897f09ee25b2256cf7f0a0213f427c895a853b2fec256401f803e008414e487f8d9a13cc280895c90ef400480181428f63016c02b84dc895b12b45d08aea868f08242de83468d9314d41e887b08b0b0c5413045438a861614364435d86ba185a433c9b7030e22a2431c64909360e3c00748579e263a5217bc65d00ae3ffa14dc29b02720bda428c0d90279212e2788906908f11ac1f783911d1620c43dd85190f0e100a418c3911abe3a2a415c3490ce20c1c147858b8b16132440ac7ed1e19203627c84f315a11fee27c850515d11fc61a18d9f1a7e3ab2252c2b31eb108be067822f078f3fbc1e34117822e0f2425284cc8713045c1c447e985f61cb4322829b1d11196629386590c911f761b790c88b97172c77947d5824e124c81047c982ea3b7c0b947c383f20af23dcc6590d491e4e1ed843f19c11c1632b856d18823cfc67e8d350d460f9c094841a8c4f189c17241f38cf615b462081f31c0d08061958dc11c02080414380c91c0912063c8874d0caa1c1478c848085cf0b9c77846ef8262) (ReplayFast.packedGroup 6 0x5c60c0833104d229bc37284d709a6135417f81d104fe0a0402e882f10de08245a384e7103205c46e3813106760b9c42d41d1866205de0c08a6f09ae19f426a86570dca17b42e086b909a60d8c0bb810901ca3fd459e832f09ce17cc2fc842503a234d2198c18109ae134c26a82ff0662126428a81b1077e15ee13f828100b91456279885c877f14541df84f3134627d44ed4515934e29844ef85db214628ea24cc4d509ae060419882ff066a0a0c13e82850362365415d85151d2e13cc3f6883310d634cc24c451589e621b2198c18109ae134c26a833110c20cfe0d883348663060426b84d506620cd413e866703622204403883710de221c40c8651067e082c3774331866209f40d88807106e221c41e833f0b0d06c61418dec830315dc0d884d30a2a06044b2817b121906060c381811119145626981b1034e145453784e70baa15ec0c08743830e223a2eacb0509e641e228ac1b1034e17543668ae912de0d3c3a187ed1a6614546d68a9f1a8e2b9a3a1c2ff1d2d1b3617f818112ea3a5c3f68d330d9a25746a38973129236b22eac1b1034e0bfc279850d08d613044be850912be193474b8b050fe6255c3ba847f071e0e4439189788b27134c2c98ab90a1a25922c9c4d309e614044b1457b92de05ec48e456b8c9e282a292c187121512661a68dac87e30bfc1f88e970fda34cc2798aa321fe28c21f8c187120906c60d883618d7a134c33e8778855705e41758172836306c453784d305560d841f88ab90a122a5c58284e687e329bc26984fd09ce2c141dac4f315290d8615581b10b821b946208a6f09a619f432b84d705fe0ed41b084e7160a21644818aab153e296425481310902174c23583430bc6406450389d70e860cb44cf8e7d14650d862e086e5188229bc33e84e707e214244348ae70952178c4f38361065a22c424c8a1486c30bfc4d9827506c2290a254c6e50b822cfa1f8c50914d10ed615581b114de134c27e84e7160a13cc0c389008557134c1558ac5030e243a155c1b10b821b9426b82ab10f229cc57583b5155e17845a7860e876b1b9432b867d05fe24b42409035143a1eb41968dd31376309c52642ab836217043728c4114de134c33e86b90cae135c17f83b509ce2c145598907154e296c24086b508d6282451a828f00121d8473c865105562ac21daca6f0dca170433e84e704d20ed419683f109e221bc50b89eb1162126632a856b09310fc62e085e31d1a0fa62048612876b3104278886f15e626d452285d5067a309c3b18d8b1cfa27644f54269830e23ba0d8c1b109a609a419983350cce0ed455f890d14be2b0c55c81310af50ed626983b507d220ac2798a3687d3134c1dfc4f314b90ed626984f3157509a626982ff14c62b2c55e8333066a243c3338ac71ba21fb46a78009147906c626b84d505fe13046e78333066a199c1df8269076a0fa40d88ae9153e29a45728d470686155c57343e985fe13042798a890c9a3a5c3f987ed0eea34cc51383430c3636b453d847e876b0ccc19a866709a60bfc1df826920ae197426b867d09aa13041f883e9076a1a6c254844f0a4a2c045758afb151e09b61368e968a4b1494549818712621dec47d4269960a0fc454384f3154a295c326826914610fc65538a5b156a241c235813108ae40bc51a43bf877e13f42c943bf86660cd433382ff0ebe2c044968a7315d62bec09883f10b660efa3afc4f10a4b061c49241b185fe11ac0d8864d1d2e1fcc3f687751a6611fc1c7872305c20d0c6d685251a8e2a2a292ca7d07222aa2170d05b14a906c65468a7110ea2ab42f08d4715fa148c2e9866d05c22be41ea85bf0aea06c4308845f00b90b862358651072216d44c0852508fe0b843af8794950f2c145568a590c9a09a45194a7b950e351c53d839115412a1e543839115d9289e52b8d4711d636b41a48a269513134c27284f309ae19f426a8aa510da2a245aa85990b7e171404f905715de0cc474383b507221974694860109512d562f0886d169e183c308869f08be01745aa81b107a92d56544905715de0e4468083791a212d3e34d8dff1d0d2c16700869b0365164e2848ae914d219341348a428953178452886110ee639bc2cc85930662028c221829709512a4e2358b05152619441f783910b6a390a0d9c5c3210906c60d881b287d319f417f85e1169a0fa430785c50b260cc402e865d05ae1a925a6c09f0b3237fa1f4c3e9110e3a1a5a4c2d700b927662f18b3e91631b942e085751d0e118c04489d911610aae1ea872316920aaa5a5c03702e52d2635081d11d092cfe862861308c63a1a433c38f03a921562d9886687d315d42bf85631d0e37a41f4885493b3108c2d18fe1047d21ee4ec86090a4e14a43178b3f168600ec151887a8bdb00d42f64b478d7219f426b865701ca10c40098142968719f426b841a967f18dc317847b0d4925861e6877082c705640af8162912b1b2c276456181aa158243fc641112913fe27f89030a16247227fc4f509fe2402320c641125a143448e464189ea140449240eb81d641e443f89608533191414c4005817e0012319c6330c81220e2808882967b01dc0a1409f8bc2027a382c5c10e0907c601c81f08ac3044c2b041dd83ba3ba2311c3151d6515ee18386228a77178483343f98c7214ea0d8c57b03610ed61fc83b488370f9c20d40258176))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec46a98dd9092229443a5439586c61f420b8c7b10ed5041e26d865b020e0e5435c86e50b820a740b885e1169a183c743868b006a2caa1cac5a9072a0934083829d02e217845a68b0509d643f415343958b521a7c0838399053a3eec2f08b0509d6059c3dc900f21fa117c1ca43998d0e1a7c14e8b0509d6376424a815b978e0de45ee41078b52136426d81070dca0b7c69c815b0afe0a745a68e8702f321dc175854682b7170416f86e50c2a183c2f085e30732056c54c836302f1056e54c82aa820f137c083908902b6118c3778e010539118e1b0829c82b7041c26f8486820f137c2e2815b14a61a84887824100d2171426c84db0c2a1f4c8878f710862118c22c8d59047a3d0c0d7810682b7137c2e28c411a923d0c06c82b9064e1e0400d814321aa004c034815a89bf1a6c34384df211214fc80286ef03660a72377cf330e86319a29fc65b16260cd42a386bd137a2c2a26fc6870cb6137c37786bd1d9614fc0328f7b13791bbe00d8f4301b2050c00980690f5d137e2e286870d3e196c26f833301b20ae40a1807500d208fa26fc2eb0a8e2cbc2428156890f196c19a848705d6151c09c8b2f0d1e12bc14e84df1b361c5c2f645458a8a349a083c05d1b2a041c37747d9891e349a3b5cd5309ba365486842958a461f7c14a866d15b51d0e13d807f15e11c5e5998cff069a29322ccc5990b421832380caeb026229ca377c8651ed621e2375c00f071e290211dcae1055e08ea368c62f0c8a190c43146cd832e4452222c3e11f2d0e561ca84451cdd1b262cc85a10c210e562f084491cde15b41ca46979a1633941bc8cfa8cff1a5c66b45f98b36168c308436d9fd233dc1b68cfe81573ff405545ed935a27ca222c3df0889175655b8ac50a0a2ae2288c4ad15b625fc2888aae8b27033c3b5867f0831161e22e845f1af9153608d8113195d02ae05581068a8b053463d44fb8d221a143244431819e3bb21e8c5bb10a900261e880090c5e19142ca86d10b4e2fd483182fb137a256a1e8c0090c8a169c1e882fb137a13ea1e8c0090c5e16543688bf507a210c228ac66f0ce228fa004c2df00110efe1df87d8897f0b645a444a9933a23b224cc2d905ae0fea246d0390579120628d851d1a55118674386a287f7118c230805c878b016438b432383f23a0a088c51b1a6101b60d590ec801300242408323078a348c088829d04f61784578829d00da40ac2d441118b8a084435e895b053a3d1414c87e91cb604443758ca919da128c66d8d67147e2b5c0e189e2878b0c8c844829d0012084424086bd06ce0fec2e286bd04221fa442885c50d7a08443f486eb027236cc0d585a9062a25b2191c3c509020024218829d09f61af42d48323064a25b44d58e550422171409c86eb03563a22240c0090d7a0a7484387e087e31f8414e400980120fc4218c80d15c613bc57a43f180120f141e8c3d114ca43ba1e8c307078b146c6914009943e0ed483183c515b62bac236892d0262115c0048a4c878b20ac521882b0a0a28fa1dfc307060a24aa1daca6514e50e6606590c282bb17d40ae43678b8a36d2013c00f004e1be45c7406d888202443b5806d08910d86275818108823812198cb7d04ff051c593418189d213ac2468e9882ef10643094161951e01fc4dd4071819601c20aec6010b5d056e426823f04260e320abc701161a339a0a9c15302ba056c64a4153995a05846414141828205740a98cc28283326c0ab8cac820f178422640e387d60f9c30a408b801e0f441e28c22807b050407181070026012401e85790116134c26a85450b4a165436584e7084a14b4293804d037219f42ce859502ee1a8430784d509a6151443d41778c5e1a943048170820f041c0a0ca6f0079041e01e84d509a6038c2a2859d0b4a165431784d70cfa1b2c2738107095100f60a0803d01c6003c01484d509a6151429381770d361a7c6218bdb03de04640088181222e2e5488988710d9106066ec80e282ef050462380e282e316742ca860f0d423de2083c8b5086100f601e84d309d2038c62386e302ed00f626984e901c614a4623869b0d3e310c5ed803d006e00e401d8b61175a1534610403d81c6135426b84d309d2311c34f8181137a1b8c03286430a5219f40b8810702e612fc01e815482e313f41f8817083030cfc6ec417781c601942c984f30d99041e2ce8399020e43d46d341558a3a30b2071c36101c50516338834905161622071c1550302135c269867d09aa15dc0bb813f028a06c419a832f0cae1b942e080e30cc617b40b18e0520e905de33e85770302135c26a827f02ee0cd213fc283050a06c44169003200200dc0a18172828b00dc01a8013002a208c0a2816284d300d401d844482ab0d840aa41d18bbe36da0b8c4fd076905562bb817103020cc426b867d09aa195c372813f03a2038c27985ed02aa1d0a0e8c33102e204fc0c084d70cfa135432b86e50bda038c0e8855313822d0c0b1882883a317b440389550862283c140836682e3135426b818103a206c419886b914de08ac0b884d309ce33440c384fd101507460c0833109ae19f426a81778cae1b942f685c10d7205dc2f1827f05023fd45a5805c82e30cc437286570302135c269867d09aa0bfc0b8832d0362206441e880710c21204437417186621b94269867d0cae060426b84d502e22184218828102ed) (q (ReplayFast.packedGroup 6 0x24432850510d101ae05e806b00e615a405941238dca080416f40b3853a0fc4702853b0bc2138c2208f411d32157c3fe407380d602f403981230b820d6c16990710166018410b86bd053a25b46cd85411d1209cc0e781d50a0a28fc0bb8ad683ab290c57381778ba61612091c5c1136e09ec2f690490e6e195c3728d3303e6048c8454073817a15a4035c0bd00e60ce4035817705a601841ad90dd1e9202cc1fa417780d601cc05e897703aa2b6450d89f10cde05dc31441d58b8625dc35e82e104320a740ea828280d701cc05e89770672417c00d84eb052a0d6c0358c6700fe214c0044177859e292a039c0730b8a02f410886bd02ee0b8450f41778b8a084435e82d300c20d6c2f1827d1d2242c470883f5032a08fc0bb841908221b24172c69d02ad0b8614e896d0bda35cc32781231d7101ce05e8073052b0a5450040738b8a084435e82d306b609f47488f451bc242c4039900f070608fc3918d86852b25b42f6864f0a2a3ae2141ca1115b2170c1f88e0509d211040db8e9910ce2b520dbc39b036d07562e187fb053a14144b68e0508b21f841f98441084a13a41c7839b03aa2b9212bc5e31c2214ca0dbc665036d08ae1f98764834734942518caa817b006c05e822b034629cc533866f0cae170437281c704ae29a414a850914b2178422c8dc107e638042bf8449088e0a0a14aca690cae1b940e388eb0a460b7c17f8a5f107227fc514898d059e3b5a12bca7314be195c37281c711d6174c16f85c108d219bc3598a5504ae27fc41c899914523dcc03f829513a2178c84882e50ac615d478f8a6d05c231bc4cd87b50f1a127c2a742e58bc6212430690b30d560ac425f83d51bf60f841ed82e114b20eac6364295a092443473e4257838e23ac2918655145226347348622834708ac05e801b03462b6c5628ecf15d6195c53786e509ce071c57f852304ae287441c89bb149a1e0c328829d15f615d46e042578caa0a3435b85230ce60a5437e87610e9a1f7473f41a3845602f400d865714de1b9416f84e7038e0bfc1a181a3156e2b3456b909f0a1204c480c8a9b0f8237042b1854f074e14ea0d1c6570dca071c09182df05fe141455c8ae7213e148c0d188391366290c3c1865115ca0f542ba90d28347427c1a186b7142a068c204422b876a0c1405e86610dca34e405e801b0dca071c1158adb149a2a3c3808aeb067a0cfa115c0bd0dca1454115883912ee082412b85d315ae1414573425784ae0e82115c0bd05be1b942e086b9065e08ac2bc85e31ee209f41068e910afa184c3f2846521fa42bc0f8884c8457048c4d682f512d9068e14786550c46355c3a641098c6e1b4205ec3b5143e0c4405e8adb03460cec1158109158908ae0d1833b017a0c44526828f05d21fb46a7870105c9068e05e8adb149a08ac0d18ac4845702f4526831105d21fd43f68d4f1ae227cc2f1822b0b7e0f543918f1703360e3c5478227137609f433383331d1d08ae52682e90fe62b6c33b828f0d6e2bec290864b04561f7a174cdd115f63c5c7508a8e839b3c5c57d40bd85d20734091833b062202f4248861d09923cb477240bd86760c4405e42e9839a0cec188801b06c214546b3856d0cf606fc174865d07850ba61cc82e886c3073400d851506760c4432d8422839b0c4400d8515039a121c2318f73092219341b08a391582199c2e983ae890f3dcc24381cd0a2a0c44248864b159e199c78b833509d63452248d05d1492174c2ab906f148e199c4ca4487839a006c231cf730cba145418884239ace15b433d81bf07871aa416683c3081328fc2828a4287870a3c85d82c8839b073428a83111ee602f605e82e9a0ba418417441cd862207341cc905d081107361e1801b0399102651f86d913f507366b3856d0cf6196c0e68e3f0d5102f63278a190ba602f21e1c3110a2a22a41e183110812108c4e589ef20ba174c32590a313da199c4c4442386220a44773875d0b7216cc04a828f145a3c5c52344099ace33b41ea840905223b9c2d98ed48813272c39c89ec87870f0c146828f13f50f0e77382e90c9e27121d7d0a313490e8652190a313650e66326856a86c319343258abe867f11b41e1428588120572141c0a5050d09a6663814718ed08ae2368aea83031af4564417996722dea0b8c5e304fa3c52091c66f0cda2b5a084c7eb1499038e0b08f3318cd006e2bb801a811f1a7c0ab401b8b52038c04781711622354c3d8801b0dca170408482870bc6352c09184dd0f163e0a084c8391d7d006e0b887b11aa6023c0718a6f09ce006c14390810539006e53784e705be04242e086e50d7209f42b48579045608c400d8cd107aa0e840bc83e708463e0a0bccd5309ba048c1ca4171811e123c537408f8982023c27485d5053a287c84f831d02e23f6413d85b9166905c609387b11aa636540b8853b201d023e0bc80e309b6136414e808f03020a9c06682691d0e06c46e08f9c84d3371c7d5418189d6118c1b0408f8bc2136426d86870c1625c413481b106c21f840478167067e1af424a4179961e0e6407184db09b20a741d781811fb2287c18e827b1a4e05e46a88af082f30a0c142817903610ebe1d780cd1dda118e6e381b087332c3c071860b0d0e136c26c829d04d206c484483af0a7e0d847ec86ee820f1bdc68b40e3820e0e64071812709b90e6637284e90d3e) (ReplayFast.packedGroup 6 0x8d40c1848f08410f0e247889487832c5c7e442398b3a165430640a3805a1a841f5869b024e028c0f4c4dd091e311a0ecc9710959028e01685950756383401e846909d2091204fcf6110f900b6016809f00fa028c2b39133001e0e3c31b85a50c8616547cf8425166243a425a801b1c8e11f44b58a8302be4472051c09f00fa00b4294852d1f523f546b68ff108f20b5c2438f511f4a028c0ec86f503d2003c1e786370c8612e400884cb047211f20ecc0a30a5214b404f8d6d1ea200b47f8848705ae3f5423c8fa90d3a18240ec81e9806e3d3c2c3870c83b307642368bca8147027c03e85290a5a3d447d2800f005a3fc424383cf1f523f5423c80291f3e02d459880a30dea1e22051c6370b3a190c34e90e91be612d45f58064813f00b40bc8fc1013e1b2c27586eb014644ca0ecc00f079e18dc32185290a5612e40088491204e11f426540a38b4e16540928fa90566145204fc6370b3a18bc6f986a705660d84081895a805b18dc2ce85a50c8618f4016807d1eca0f2c027803b2202118c23e844d021221941d08f9e805b00b42b391330c6e190c7cf8067003612d425c90e903b2028c59840678c6e190c04f81d91c8e019c25a8b3121d1027e7cf86370b3a169432185290a5612e4813844308fa1b540b1896a805b137c09b809f07863ea431b86430a5214b47cf81e90036127425c8f511f720764087847900be019c24a802c83d3169c32282fb001e00a4293812d16f22d9c5bf8011092a07a429a897910e22b942839036813f137c09286430c6e1694294852b0d3a080c26480911f3e13a4299801b096a0f041ef809f077514ce6f285328787137c15983c31dfe14fe6c2913a8a67190c31b84b90b3a1694294852b0d3a409c6f9844308fa3df403244cb801e00a408d84ca8a2b0ce4717823e89bf18f408487690489132620b80cf1f56406a048c5950c5e15e404882b30d9d131e31b862f0d46080c5f44249849215e4022449f83d62ed224ac11b16f205245f8402d801e0e3c5b28fa5001e00a4008802d1eb61c1c6148d9916811246018802f16a1121e591814d17e111b60f281df170511a631b862f161e11967ea86a688c7005402580f288af1704798445382123bba223c11302322d4a211c2b302ad0fa62e183e90b5d107e0a38c5e881318ec31942c388120b0c1608c51028e325a204c409058a31740a38cb28813314c0a38c98804f1be40138c2284270064009801704263a221f8c5f7046d0f1e2f985ff19e10e8620b874881c70e8407143c3802e35aa1e0c8c50a6e15541ef83c0876b368c44b43af820a3da21d5c67d0cae3a8c1d1c03d0d4d0e860a4814d18b10d2e2cd8be281ef178472c86128123024469c80f685070d2c14140f781f203dc02890328737084484a4383819e0f1a1b0c231020719f47ac88c502050d3620087cc869711bc081433f8a363472188c4b700763b32182c62b0c6212e2043c41f07ea021a16dc10505b50be60a38c6a85d3051c63c402d909e18b42638031005a3232170c3d308a637c41a542d38ae215ca165ca3906922b12059c34301650a5628f89d485073d647b084b8820703e407b8ebf020509ee7a4878084ab0c144c5424b8d2e146453c4231830e006a0dbc6750bae06da115c3d50462404a112c5e31d1a09f42e08a6f0dca0fa20f9c32f05bd07562e6822a839f1b942ee8704839b17841f986b90dca0b7c2bc82371c01024e2df8254812302448638092837b32e40a38c62824716f429182070bae048a0dbc1c3068a0a2c167875882ef0d142eb8e7c82c309d41038222829f0c5451241239e4e4122071cc69028e32fa05ec65d097e1a9a059c34d049501ce30d834308ae1f6c6c7806a803715dc00d406b8c4e403200dc01b136224b200dc0bd003601cc2e6806b0dca3cea035c06b017a01cc00d8adb10f202cc57590930246140c55740b39f3601cc7b3801a80e7006c0358adb017a01cc4dd80b30526038c79a89f3040e09d45808325029e38846e881cd1589053e5758b01064a16ec3fa873d044a140c03d8aaf1d323f6424b84e881c701ac05e801b00e6019443c813902761af414e83f119a2381427482190882008c1cb8e98816701ac5808073137616ec00d806515b602f435e8a1d15d638ec2818aaf19a2086452685c30fe62b6c575846d160228743588677051606f41f88afb036e13a2039c01b017a084403580650d7a334414e401b80e61b940358a8f15d60fbc35a801b017a2b6c03980b31376058407185bd0b82019443c86bd0cae071c57f8a4d0f5627cc10b806106b643cc744829c81c70c64547812b15d611b47d187ad0e36053a059c0bd0ad201ce0358a8f15b602f4580807313760c94575846d01660a4c0718f35074627ca071cb0113760c94547812b1f461bb43fb8ea0816713ac58089bb064a2a3c19c80e313762c0450e83391a860be43fa89f30e7a4122039c06b10f202f400d84eb00e60c9c004407380d62b6c05e8a8f00362bac23684eb160217142dc8879143a350c3f987ed053a1d5c3d182991f4604ac8208a4d067619dc167828b0e3e0b2c2518c3680d702f403580b900e601ac28a80bd053a420470280b3083a05b472a407380d602f405c801b017a01ac27580730526145484480b31e6a04ac50f89b704f63b0403f87f70e32053a059ca1f136e365c2f64073864e))) (q (ReplayFast.packedGroup 6 0x3c1c78b650b4a16542148c4317b630b45928b7b023207bc200880900490236033805f0c16017c016859500fa18640028127004e3b8c007838f0b4a03c40878017019a023203ec00500ca017c016807c812302440f781e3173902465ef81e1175d02060078bed1632076c5b7407d891e049c32285270a5a3d8415e88b303f2451c3c585790dd613b2034c645057a049c895406780ca00b45fe837517c1019602f852d0a523d440ff80050d4204a434f80270c6e18bc03380d1083636540324067800a1a8434f823880cb14a4151881680bf00b4002805f0d3e3eea02fc091005b0014007838f0c6e169431e8595005a0194093805f162e2c5445a8609046a2c7c3058b2080bf00140329117005a009c4e3805f0d36182c0078527185a2e546218b250a6a100447c4065805a001402f869f1bb1017e623802d800a00f40028097024e123c31b862f09ba0fac1d986a4800b009c007838f0c7a01f489981eb000a01f431786370d4e1b94013800f071e16942ca809f1639001603e8567005a18240028dd8805b001431e8109004e003c1c78182800b01f42b3862f0c6e1a9c303800500fa3eea002c07d226618bc31b807d0d4e159c303862f0c6e01f435386cb0ace07f43a28027001e0e3c2d28595002201a40328339005a1094276847901da017c7e780050f8d017e01388111026053402f8da6805b3e7c03e856703fa01a40088745004e2044016800f00523ed40a8806680cb01f42b381fd00d2004401685a70b2a08fc7cf821d0c5e18dc03e86a70d96159c0fe82ff0ac61d14013800f0052149c4958927102216cc32585391b861bcc390872700ca0a7c27081a111ce06440c786c10682062a032c07d0e8a009c4088527124e24ac32585b30a5224a47ac82ff001e00a43228fb502a206246dc83331f8a3aac032407d8c7a0494040845301023fc403e8fa90a4e386c58180b50146385205ac69d0c1202465e5837717f90206040863d02121da404880270b2a186434e85a70c8a1da417d8fa9001e149c5ca8bf5048a310a048cc47010301f47d48527026e024458180810d3a028e30581e91445020603e847b1f5218dc31786a30c12009c09b8091010216543678b030b4e19140aa4091826e049415984c70d9638bc0ec4081801e00a45f88b6f01462c645c48bb7173e0f3c10f8031010101f6048807d0a5214b40928f511f4a03647f88fa9004e003c2938eef08f2027c58180b5030a30cc7e78fb70d3a08ca0c2cb03001e0e3c2d28595084a009c293852d0a5623dc4938813114e451489c8023033a088402f8b230236053204fcf651f3e204a048c027001e0e3c2d2863d0b2a024421281850212027a0c2c0911f52009c0078527057e1a741248fcf030a3edc58182339f4e25141194185805a3ea4092800f00521914294852d056612943658b090672076400887b70f96087437a84910309092615f86e5004e024415f83930b4e191417d82488727049416686450a4e0bfc15986cb1612249c49581d9067609cc3b742bf804e024461984c70b4e191417d85950c5e1b3c124cfa91606003c1c785a50b2a109447b8edb227107ae0848183962e027e7c481828123024434e85a70c8a07ac17d86e5002200b47d48027001e149c04f8fb71f4e08cc122c535125e0c1c47442339726147c5c8409f804e149c294892b124e20444948e570fda353c04f8479077e003c0148bf101462fe42b28df8813f009c473892b1f520494294852d01f23ee414f87b71ea223541df8c27013d07ae7f980170a7d024661986370c5e02440928027102611820f4c377001e149c58c8b89127e2fe20ecc5a70b2a3dd415f41858de61bfc042c00f1f7a02145bb4183801e149c847890c82f30dd45ed410f9606169c3228d6f021e055617d84a8829b00b4013800f00521bcc6fc86ff1852407c591410f9606003c1c785a50b2a10942939139171223e445e819f1139028e08d8bf0813f2e243b88b9e812316742ca80cd0c2501a624f81eb03ca2e1a016c00f079a0f3c6144027805a003c1c786370b3a169432186450c7a1654294852d0a5602441f380a3004e027c7e08b0f01b201f480284d300d21a7c34d860b057a08ec741804d00a6008c3f18fdc80d300b405180271f8240142a2402781460244016814d048a3d9401385c9161d009e016812701220f9c26e84790a5214ac86a80cf014605341228eed07fe00447b280390056003c03482330c12043c583801b030a009a034c0a3005a02440a6824500d2033c2d38d631f523eea0a6c48f0491028e01680a30d3e049c04883e7007a1374247860b1bb1028e016812701220f9c01e81e8812300b40a684d3007a2c3c122802d029a00f42698b0f1f82049c07c84d50146003c1c786450b2a14b4048869f057a0e4c0298e830af202242764091805a053401e84d3161e3f0405186370c5e1a940488dfc829b00b40c181551f8240145fa814d164905560168183013e003c1c785a50b2a1094051863716420f0c0bc8155003505e60168183001e0e3c2d28595084a028c04f863716420f0c0bc859d1cca1e740ec80648307028c01683c103060f2c34f8245001e0e3c32285950a5a123c7b08dfd0f620af42bc8e82879700b44b8859d1be60a721e0c00f071e036480283c0830716542ce80a3005a1844093800f071e18dc31780cd138e) (q (ReplayFast.packedGroup 6 0xb7c19486e50da6038449e81f70bc600b40328943127222444bc831f12ae3d0483c40e185be0ca44a181cf12f624e41038275036e252a016c723005a024a04bc0e112f224e4448897d012e019471087f50f0a048c4ab814b12dd048e7a0907281c324e4448897d012e019471087f50246178c03f8951042e0c9435e85bf0aea1c8c1ea8129071e066c01682270d92255c0f19072812f24e44be85bb11220c9404b897902fe0e7a04bc891127225f4192807f12a237443fa86af012e074c4b540978d7a19f423784d3118a0fa40f080e1012e16dc4a141d38a0a25ba091c93912fa16ec4488325127a048c363417f91221c8c1ea8f17071e066c113895682471fb46998359129501fe49c807f12fa2244186894b0b8e374c3fc8ec080ff24e44488a6f039e25ec29185d300fe138c4ab834712dd01fe16e86d309561b9435c889112720c34104806500fe04b44b782e70a86257a03fc065039e25ec2e982dd05be0cbc37285c10d7224e4359889112ae01fc09183ed12be178417b81d312f20e940bf41d385720f52091c5bd0a46224418682090246164437d893d0e7e1e1c2f18fd703a609cc8098978821b04344ad436b8b722cb21aec01b112102860658793087e170c0504351830e127400d43418226054428f83d3003612741b5810086030ab409042cb86c23c6a14ac4a30529088e3a4843d047101160ba817314fe098c1338158800b3bfc02283a10b8a0012075ca4f01d507de2e0822083e70d5c1a84177807a375a0a6c1f71ea21aa2099c14d1309025e7189038812b11bc330825680cb000c2bb8ac48007217c04b8a5f02ee259400d890d06c207cc561829306522ae42848a970596269409989dd0bb609d418c806507620af4387829b01ae000c0ff903080cb04cc4ee8275040e28e404a819b19da088c3e7873715821d0403242cb8652395409d83cd0e1d07ce0bb8965012e297c51c8671121a0d8409989dd03e6269404c8abf0c963ae20f9c13313ba28e43388d9682ef143455c4133826624341b081f28267025c52f80b9121a2ae40998ac51586025442f85050a12399c55b8a970fda34cc2868965076e0b2c4d44133812e0d7452f4097826605dc562885f14721b8c4fe8abf1d4a025c4ee4177826620ac51c41338266282c32e885f1586170437281cf1d462b0417f8177060219f401e83ab0d460b3416c82d70cc628e41bf83fb1d0e27741408dbe86032adc00d851312c905de56185c10dca243475182ff039e2b04562867914722b140998a0b158620e44d282091aba1d8c6c5817713ba1b6c0f9c17b12c904ce14f82dd068207cc0998341060227742e090cd044a139a180c13306820fc45628301053e24341b089650a262adc2e081cf07562b04166837f14710d061a08ac2812f19e436d809686830a7c1cc8301051a025478787f30e9e3dbc51c4133853e04cc1bd896482672ae40998095068214347568ac51ba61fe478786df15850fc61fc83f1107e2a5a1f8c3f112c90fe614f837a87e3142c55c409792ca025404b8ab886f70d844864261859e0c5c327826106f6160479b876c87d72a0c0c388f287d319f432d846f02410f360d583be878728ac05983c28797154c477808d14d50cf62f0844882cb23bc19e88dc8103059404043c781ca04f209bc5c5026d0f0e4e7833d13a50f0688a82bc85230c1c14843bf8cfa11dc0f042138196385a002c00504250ed600285fc870700141c143b3800a0f1a1c9c00507d10a16002828486ef00141f84181800a06021bac0050cfd0abe00282ae86cf001427d406d800a01b21a2c0050b250576002815c860b00141b34303800a1a4a11bc005046d0bde0029046857f001456e42b7800a3fd2151c00515a10a6600289f684bb001412e4283800a426a138c00505ed08be002822e84b3001486e4071800a01c212bc0050d01095600283f8808f001402340a9800a02a2124c0050db9091600287788473001487e4233800a43b2114c0051d1108860029070843f001467841fd800a10aa0fcc0051d2107be002848a83d7001415b41e9800a33420f1c0050e390786002872e83b7001421d41d9800a0962072c00501c906860028ffe81eb001407a419d800a1a620c8c0051ff1063e0028f52831700147ab4189800a3a6a0c2c0051e11060e0028f0682f300142084159800a10620aac0050fcd05360028d82826f00146ba4129800a16ba090c0050c91043e33e80bc821b001435e865b1c1a04844624109915e35044634097860e025a066c51708a902d62cd85a30c1902ae2f190b881473d241da409f8b7e1842035c13100d5025e2258814812318ec141408d825e26fa034c13100d1022e00281251c7a19fa042c343119102060ac815f193101f6002868d056d01ce10b825680d30c1c03940679c0a02aa032c3451cf9017e12a83028023135400840338b8a0a62016c407088900ae11486cc8017196c0864007800e002a013c651108d00962dd827080230c14455400f8ca220c2002c05f00ce182c02f80650c8a00b401982bd228e0874293852d1166009c00280670d36009401c80910076022c0158037001e40140bc8bf4801f003c0148011088e1bcc37f80851f7e0202019c025009600ca012c05f00ca1914016808d057a001409381f90f16149c29688b300fa019c34d8027004a3bbc26c8068804b) (ReplayFast.packedGroup 6 0x19746a38049125207a46d885b911ed02fe2bb892d11ce00cc41588d481470ec4016408d84f208342e88adf047a02240d78034806700cc4954003800624c203dc07b0aee246a03dc8e3011a228c104807b039e0b7c48b82ff0ba6197c468408d91c601ec04685e10d720d0c0e782df039a1b94163891705fe08ac1f58747117e19b46d6891504720bd440185b50ca63c6c3578f711d26003a03dc91900f6238a046c8ff0da610b44a7408b8536028a03dc82b11a1000e0018924804f1ae41f985e11c0201ec11b832e801f09f410690988007000c007802706c202341b0813f01160b7c19781cd01d5022e87784e9066632f2013c52f0006009c7a08af6804f000c2e1852f15ee116429d8c8f1b8a0734274400f804e1af4001800f042207a457b400f801e13a401380030a5e1ca457b400f804e000c0d386e505be01ec007890680f70754100406b863a053a013c361034d003e27880328007009c1b5800f14c6022c51e828b00062b2c2da8317059e2cea013c3a5072211ac007808b004e23bc1b084830796408c3c84027874a0e44235808b0ca6009c82187a6804f042c1d283ef08d6022c7e9812b004e01ac1b0817d126e139c75d406b84220e442da82bf090639243ca89870656173c7124027825e1902007c2510116003c29a80270f2201ac540846b090501ae01387910e66243c1b0896709ea2b12013c02700d6022a013c08b05ba009c3d1900b00f60c2c136893680f7022c14686530a421ad423586fd04a2003c01387a320160fbc298856300f61bc42a589351392246c2f38af680f7022c00780270f460a3432985210d6a11ac37e900b040a082c78d810b0b9e11ac1288535011614c40cd8653017e11fc3ca8785080a01ec3d940bf8cd6158c2608132804f353c3d18a8111f6397c2c780cc801f003c2c780270f4602fc54088fb019b11ac81f40bf804e022c03581351d1501ae6a787a3121e0d84184835300d5009e045828d0ca61ed43a680271d16243c18482a4801f14bc007846b121e0d84098838a801f022c14686530a421ad405f800f0df902fe04587b5004e3a2c48790ad0ece397a013c74d051a2a0447d83091c51003e0458d4f1cbe23ec0458d4f1cbe1e8c12885210d6a0fbc2da86f1121e0e440138e8b0e62416400787bb07ae12843c38403017e10cc066417d8b6a194c18b86c30fe61dd4399410b8116194c0be890f11f622bc0cf810b0f7a1d4c18982a082fb0d84045817d073e0d8418f817b127505f64ac817d151d09461d08251074b2a3c47d836102fa2562128c99b026b1eec3cb8732811728341288a05143a13c4504846b0a5e25a40458135089e158c3bd8a250b821784372860c84a328145068a1d0a5e25a41c883ef0982130c509867d0a321dec1288a250ac604ce32b84ce817304cc537400381720e941a384f300050ec60c382be874b15dc1d0c90f06c20e7e0bd896686f70dec4ad409f8aea027a096c8bb11c604b447042e788be0aaa05ec0bd00b20b9a1ccc1871e350e363718d3c87170e2c0328afb0ade2a3a1c5c4f512ce25642b7898286ff1b7c594437b86c216a21b5c36b11e10dce2738a6e8297177c0a5436b830e01921a3c52500c90c96697801a857f15dc43f414b883a395432e86bb0b8a087c15f40398072060a009c01302950c3600983be8147004c051410f8026043a05ec01301790b4e00982d2810f004c04342f780261262173c01308c10aae00984be8013004c004429980260fea14bc0130af506c600981b084f3004c13c427580260e32129c01305310926009878a8453004c1db420780263a1a0fbc0130cd1078e0098228836f004c14b41638026394a02ec0131ca1013e0098e80809b004c731404b802611da024c0131c1d00ee009838a8073004c1fa4037802611ca011c013004500d6009805c802b004c24b80ed1441004e0f180490096013401d81b7009e21dc0098015027a058c10386bf007200d401b801b10d20c7428488591b8e15043e784eb0556092466d41638aee078c43c403b806a00dc0fb803b02c600b201dc1b703ee15dc0258049009a013c01d817d200d00ee129833b007606dc10381f70cda174c7118d9f0ffe1ba47398ec302fa209440e86671035094e0fb804b009a01240278577006a00dc507900709e6208201dc1f70aee00ec15d88850a02209a0fbc04b002a07dc079424990e620d44214227803600b2103c1b7040e061c43a4207836e2c1c537820709c6118a103c4e703ef172400d81e3830e06da0e9c5db04a60dcc164408b8b6a022a0dbc5771032204c279880e832b19e436f8ea882ff0c1c18e88c88297197414b8120825b010c0c4412381b20a0a086c44d006a0e32070c5c504fa42ac0ca823c812f1b8c420408b88d60fbc722407f855a0922019c91d0066244c283835c80d31b940344033806621fc3728d3d006613fc01640338aee1b94019806500d311bc33086b90cfa38340458536806724b401988b714de247423c84e70a12420448140338cfa195c37282df039e00f449486a30ac6279446a402d805a15dc4bf402d9122208c016807f12fa25bc18e80690a1214144a8895f12d61af4108803303d2351c1f4895712f6019433685d310ae0dac19d8e4e80ff0b7c0e78569065a25ec4a889430cda174c09687f0805b01fc4a886d3012e1b94086807f12a2)))) (q (q (ReplayFast.packedGroup 6 0x25a01fc091010e138c47788df007e140c03d403f8cf21aec01f889b08f212742378257025a010c1908337012f1b8c0004091810e02442bb88ae8123021c048857711b9024678b8087012215dc4984091810e192c04b8d9d11dd021e01984f3010e1b4c47286bd0b5211bc33e83e903c20242043c03309c6021c2798922810f0b742718087095202361aa828f0ce2162a043c03309e6234a041c4f3006501e601980830066230403c84ef117d020e46384f3118101e62ef86e30fdd01ce372867d05be00f47058a6f09ce07347a04071815a17840aa406d8cba02f202dc5e301c1012e1a48260808b09540c0402f8b8601ca014c22f0689005e26c84db0069001600b802f030a00a46048441000a08d41b88bc6805f0d8400b8005088200a411a8422802706dc009818900da012a002c017088200a475e8005030a2a1435d8b7d18122fdc1e5834f12a500161b08017088200a475e87b9005e05d432e8441018e403c7a7811f1f720014022808d14fe17a41e1404580b613440fb402f9986052468a4029802e110403883611caa15dc1b18017201e00a4038844106c2174412f8263005e08f415a8149153900be00b802900e2403c0b78083014a0114207825f04ca0d84220821d00f200bc0438ca306f20acc653408786c20a7c59b8113010e334c68189611a01021e1b0829f010e33bc159837919a9021e392870b06a21582017cccf19b2327c66e8cdf03ca0304017811307721474388801b093a1582041c01700e211041b087b9046a0acc0ad407194ea0612014c577002e2df40c2816f1936044c017844106c239540a8900f06c61f246a58265081e011465c8b37196a083c6628087198e077c069851d0772006c3888694802f005c014815106c2059c15c82b3196232ec08c8071145e326c0c3801b06f232e4064849d03ce0a7c04181010e261d6c16a4083858a32d412d83270aee3dda038c01700520d840b382b319760dbc6614029802e37940148ccd002e059c5be80a880530e14665851b0059005e00b816704fe28bc01482b306c235ac06e80db033a0c0c0888385005900a605f8c6501620ba400b8a2f02ce0e1406182690052146c1134029945e12dc1ed843f093a0ba408e827f00e205441b0816f057200a425b906b0106035407f85490e261cd405d81dd0142107a05fc0b105d2005c51780c3017e09a406284b70d0610fc37384391fb5031600b8a2f01620ba41c280bf018609a411381110dae116414e40bf802e28bc01480d518ca02c4174811d070a030c25180ff04d21c543c987a1017e146c08b40c380520e1414a40bf828e31d205dc24704ca063420f401782ce005c17c80bb06de319205dc1f517d102c6153816704fe02a620480a78d0e011a018c6350c7e12e200bc01702ce107c1598c6500620b0417c4031814e005c0b382b901060acc63281e7055a09fc01880291f720fa47a7403182a20a7c01840a7802e059c1598c650572020c0f3829f1bca050401482c300630354073401786c23d640a08029002e049c09282e918ca0b0c08184a3128d005e7ac802901aa107c018814104fe0d8415380f901e2037406d80170162032c0648269037a077c1818c65022a0b0c07e881f0e221c2c1dc80c505d2124c054401781b6037400b827f1eb20d8415380a7048e0c0c01480d50282107c1b08c6505861dfc4a087130e6a11d40e281930c421b944a640a9828e31c2041c14718b500a60a38c54801b19f41d140058c7211bc0d0400197fe000428e851b1a42349c69283e70151000600087d9001a32ac0af802d00022ffc00d867d0489000600681a31a4a32ac0af8113005e2ffc0168033003612dc69380011a420f6c6758005021634646348029079e02ec26687990f3e1c2c6e18083020100060068cab02be00b469281a30036044c01789d50682030c1e98cbf099a1e643cf870b094e00046e1808385a202fc683400d801a04cc00d8e46801b2ffc097800d1a3612cc258808308f21cec06b865d01ea1a9a041c12f1a4a046c24e851b010634641e784cd0f3e1df408380e302123482071c0e3001a346c5ff83db019e088c071812f1a4a146c0328083082e04c2071c12f1a4a146c08d849d010634641e784cd0f321c0c0068d1b020e31a405d834d1a4204d421f80cb12063b840714135820e324c83b9016810704bc692851b093a041c04183ff026a348420a84130a8a00ca09ac11b01860b82041c00d1a360e041ec839d092e349a006c12f1a4a046c28d849d020e0e9c1e484cd0f321e6c3bb86ff03920eb468c837d001a04d469083e1010615541ce408387fe10542098c690a8a020a09ac49d020e04bc69283c90236146c266879f0efa04260618454820f3d647a78de517fe19740848d21085e10d468d8c93031e05bc154810682133d3c7dc8bff0212062c68d4109826600cc6f28bff086e324c0b7816901c604241b6413381ae146c693853d1a4904c67ac865d1c8104be3ec8fb8821700140714109a01e11042e8840b045a076c0ec8a7e81f72fcc3eb8bee804b236446e88990ba60092066c109126d02fe4628fd48093033c01a40338aee19041ae80bf11aa15dc4968349006619c433e804908de23140f080fb1186193c18b8e9f1b5e1b12024c35d0cfa02fc46a8577125a0d2401986710d7a2474032864d028a16244618af70512) (q (ReplayFast.packedGroup 6 0xc356410980060cd2083c00313d10406001892281ff000c45640fd8006236a07cc003126503de001890481eb000c27440f18006292a074c0031601039e001893681cb000c53840e380062ab2070c00313e1037600189f881b7000c4e140d580061392069c003135d032600189a08187000c4dc40c180060cca05cc00309d502d600184a8815b000c19c4097800a0f8a04ac99513260254278898e812b025c1c68094812f264c2798996812b264c277899080e70c9c00b406d800602b2034c6bd05260fa472a80690036000c0c3803e80d3000c72a8047007d015611880be804f19f401e806c8023014402a833b0786178c14b909c800702fc00882df0dca170400182b30755000e11880028023007c001c0271116000c03980111145009e0018011114a00cc2798003002222ba001c027000601cc019806912120d1c48790d909e223f2034c069012a02e403c4069804e01cc034891a812b025401386b900e6246c44483e8812b1984039809500f60ca422b409591120252013c09700d2009a04bc6d30b51009e019800309e60d1a001c6e5012e173423c80730d72000c03d867d0169000e06080970b9a3cec01986570d9e0afc0398027000613c447f4003818200cc27980028183025c2e68f3b00f2195c3678073122219f401e86a311a6158c7058751123d000e04b85cd1e7601e423c867d0172000a04bc47906e501ce039809189f200ca039c0970121004616f8011065a15dc1bd401f86c202fa008c073018215a41638011003e030c0fd81cf0775030e2e786e50755030606080110c76191c25d803d05bd030616380c9017d01ce05f82c700e60324462405f803a04f406f83108023017c16385cf0dbe0dfc86c83ab007a065410180bf0bca0b6c00887c480bf1ae41f482c70d7202fc1b080c106e6034c49283470cae19f432a812108ce1b942b482250186017c47280b30cda1632069c2c706c2034c33e800380061b9479c40d3858e0d8404140199caa04ec18640138042006400940cd91061442065c28f0386175c6c940b9853e02e2064c6e505be170432b867d007a0eac1d786a280bf0bfc594805e81731b8435c86570cf202e2061c1cf124102fe02382be816b07ac1d540ad89520322049c2b103ae066203ec1590861018e32e8300807f13ac01f84e880bb344c0a48cc0809f13e4872404782f6028a016ca47030e235a015c5ef0bf604a200bc029002e0a4c30a86bd01a600a400b834b1b020a4c17d802b005a3c5402382930cba1af433e83e901ca02b438740478052005c0168f3d0c26170c2bb80be805718542b6857d02da05ac07b802a805b00a400b86150ada15f4149834b05f636042f080db0f1e05ac015c7c501a9005e014804f00fa017401580b51b02005c3c7801b01aa4014697401780fa0174014802b016a36040318599009e3d3c79e829301ba04dc0238017050e3d7445c908918fe00b2023c029005618342e1807d1e7a0a4c32e80470d4613ac0614047850200a401580b51b0201f402e804f0d7a0a4c02390050cf20c941b4402b80fa1af4077804f00520a4c1038575050200ac6c0857706d2034c06a402b85261af40b1802b06ea0af202ec02905261af417d805d0b4602d41ba809300560af203ec29300521af406582fb0b4602d4049802b00fa0af2065c04f00521af406c8b0f1dde1cac1d980d50279013e149865d0d7a19f41f48121009e095423240bb8d7a384c065822100e102b635e813d1d4e09c43d2821e80931af40f1821b004500a6024865d015a016402882d900ae00a408786051bad015e37181b48053012405680ef05be00a422c80ba805302b416c80e905260af40248057035600a439585f504a60f12014c5c5015a0b6414982bd0d7a17c430480290735015e02b86bd019a17c430486050aea06e40cb83c507260022066c0570d7a1cac30083c500120a1420982191d0502b605682d7009219742bf8dd70526037406681b30d561b8c14e40cd815a0b5c024865d0afe375c35586e305be02fa056c2930d7a02b41f4867d0d7a0642056c57705320b7c05f80498526049c02480dd0491012606682930d1e0af434381f10cfa1a2c33c80ad024e01241f3910f0fa60bec06c878f06d209ac03782130ab627840d484dd0faa0432066c2930d7a011a056c2930d7a10746c08ef7008e1a3c3458687057a0334887404985261af4024841d1b0239dc10d80471a921a2c3918687221e1a3c056404981c20bcc1f3812701c617140d88ec9048206bc02440e38d7a0a4c0238f5d0d0e1a3c06d80cd057903867ae83e705261af417d872d0b5a086c0938047049e03b424984af04ea13140b940dd83fe1f0a06dc2930d7a011c3478a5281ab22e400d40d38d16011a068c127001103360688f2e81930cd4000408582ca0d2404240c5862a0c7450d40c38c6a0fa433c800881830d8403c40bf89d6002205ecf5d19d902ee27680088163170c21240ad824e35bc13d85cb078102a62e28242810f0aa40f7403f807e021c048c577124900fe2bb8087007e0b7404880430d7a0fa4050c91b012f13bc019409189c60ce405080910aba025a050c4e30122157403c864f010e22bc06687f30e9e3c5c498819f0541024601f84e3010e24dc41d8892807f138c01f80870aee24da01fc03f0122021c01984e3109613c444f830f066a) (ReplayFast.packedGroup 6 0x83401c818302f2083c0d5825d109900661ee83bb07be1aa2001c319003200fa000c001020200cc000857709e6039a000c02f000600cc00085ea805f02440014001806600ec46980030ce20d2402480bf00021af400c803b114a004c33e80790c9e012c046828b04e606fc6b3892121fe12f471181c300f623d448f8f1b08ce00bc32c4049817e00ec00180490ce21efc3f68d33211643fc27e8f1b124208a4480404991a600ee0418003817e000401d80490aee00640198073124a000c3f0884a8093000441d80330076006447d85b91d421fd43c2873d009224c44928033000200ec14986bd09de1dec0924049800201cc45786bd07aa16fc391819b035a0e3c0b084511e36241c10b806103c500ee15f80790c9e0064000883b11ba00ec3f9874f1d6100ee03c80191ce100962ef8679054500765488298801f1b8c05186bd004a0c9c175800f003a182c11a83770bee01b401d83bd01be054a00ec0250dc6171435e801d0bea087c4ad803d0cfa017a01dc10300b10076371801d0bc203aa00ec5c50d7a087c3b986910d0a0f1a007c2eb05da0c9c2e282110d7a02ec0c280850b42003c0388e3500a6027c00e9098801f09f400790b1013e361a012c6bd007606142d8802480771b8c2e2803b01be36ac753804901d500ee0518c7f0dc6028c02d803b0b62020201dc2110076360202dc0950a0201ac00c80e680770bc437182110d7a0da43c7827d03f2016c03e877300760d9a04ac0c50065021610886bd060a07e4057408184220c9c6c0808506d1018e2d5806280cf0bac0144047810205d4051400b8cfa134c2aa865b0016011c72083df0aea019a023c67d09a60fa42aa865b0016126c6ef85591ace1b9a020c041008e0002046c01918361d543748e7080cb025441d86bd05960a4c1cc808d13e626242dd801b07d242344f380650a1219344eb8db11a8e27ba039c2930d7a01cc1938029014e0cfa04ac09504623c6a04ac1d101ba03842798106811b004c00d401d803a06ea042c6790295016e10a805a80c7018c11d407b8d6220043ff87df0dd2160c361406d817203ac2068e9880b3033427b404f8cba015a021c10903c202b2020c3610001009671a839a8033009418b831b063a0bfc03c82bf1eba3c6c020835f0086026400c811d11a6247c88183588033009418b831d00f20afc0218013063601041af80a1063a020a009c0190cfa004a021c2ff063a009418b8079057e0c6c020835f060e010c02782fb02560cec7ae8f1b0d7a229404a88af0ce241fc28287ff11460fdc1f488a0809f0c7415f802506360c5c03c804106be084410c821b114a22bc18685051145010617f8d811e92107410d88a5061a228c2828617115d009618e8001804a00cc02080e7000219f4067402d80b2014426b810e804b00cc0208025000219f433d807b005a3c6c106827d017e01b46b090af009d01b62f1820d0c6a1714096800f0d0a04a2020c67900010096036810900820c1c01280850119009619d804100da000433d8024811b000c68a406d8dc601b201ac0f517ed000600080330dc6026c01a88dd09fa233201ac0350082029404683070081029600086e30066029404dc0c1006a000437180850082026c012c0b5004a023476e88ae8137030400086e3005a00cc04d8605108a0004371802d0182026c34d86051e3600cc0fe80b90901026e78d820d04fa171410e85e3010a02ac0d980b901360e0c0ed87a9001d026e2168c09188a2f1c1b28edf03da05445a280b704ee1c2404d40c180021b8c2d48d4715ed02963af8906806b0004371803301ce00d42b684fd09f203dc2f3807a806b00d407e80010dc6039c0168f1b0066010407c85d30cbe428c10280ff0196030400086e3006600b478d803501fa010407380f90ba6197c10290a301fe032c338828f010a187c3ab865d014a06fc2a882c90ac60b340bb80cf89f201ea052c0010dc600b478d80fd01ce010401a85d3214603fc13e85e3006642c48558365014a13f407b40cb84fa171407385e3019608f201ac0010dc6039c0168f1b0bc600cc02082ff016a04642e2827d041a08f401a80cb9ac242c48558365014a042a01ac5c504fa083411e81af0cba16c42b682bb01560f6c06782ab1f9a00d2016c0850082082c01680e701fa176c3388359051e197c40188011b161d5c06581d3039603e2016c041005a0c1c6b88dd30ff220146e88e9706b2243c4988f171d4223ea016c04102fe2374148802d025e16e43f688cb1d2e3c5c467400180da15dc09a8f1b008207cc2e28137060e00040608667005a24c475288dc805b0c1c10582910bb616cc32f802c826f082c07380fd0bb619c41ac865f100620046c587571892032c07c4135849a178c03685c504fa05c4106812d070616c406082b10cba00340f890ab03b604ce2bb829c8083010401941318cf60b4c3524041808215dc477412f84160d5c2ed8624815f02bc71682fc825b178c2e2820d02e20e0c00740138d7a0c9c0094129870602aa092c90f07d2246a08fc51b18750476492818715d5046e2cb85ab047e0422057c217015d036e0f0846f01e9034e08480b5067d032622e82e6807f036c069850f0191000e001803e818b000c06241198006069208bc0031bc501ae001806a822b000c6fe411380064222088c0031399043600190ee8217))) (q (q (ReplayFast.packedGroup 5 0x1435e80f50172001c177801583d20a72003c5c30016022c7a48d8100523be41cb83230bf1000e00580bf1076001414986bd05d605b403380a7000e19f400d8009067e02e47028002800f002c0f08111017e002c1ad8065000a019c0b6816b05d620ec0a882930d7a12040048113093a0fa41198d1f1a4632a464880bd0682153421a83d30712336c0e080068023002c011830d00660022005c00515a6001406c801101e6010432e814300ee01d4037800b002a05741da85370032178422f845d019204c43f140198016001406c814300ee01d400a815d076a0044079853702650056002800b0022010431a863f049a18143058015007202d45fb9005003a02e200ac2b90075002e00280d9028601bc03b833d0042001406c814300ee005400c801101e6010432e800b0c6a18fc01284d31c82375c1f284b4804b02fc422801a8017008400280d9028601dc03a801101e615dc020865d053a19f470684d30015008600280d9028601dc00a806f00ea004407985771fe2359450180a9016a0cf45fb83e9053900662e18426802b00143c080d9002203cc02080b90b860052008c04101de03d402082d9003202d40848021024e03bc32e8057017e009400880d0804b170c06a8a9c8043008430185ff0e55008600c8109008202d400280ef006a0ff42f181228033171400c80410cba00940024019824e02fc2e280111e9e02fc2e2801100360104028800501de036400c80f5023e0a0a00cc0bf0bc617841ca401180820b6432e80050cfa00b46eb81050bde00c415b400b80561aa2002c0bf06c2004415482b3000a045432e802f003203d409084790172165c1ff82f70015006631f848903d50046002836100220454027401186c2001401781150cba1a9c1b0800501ea122401781e1092e03bc05c81150cba1c8c354857f0afa181c10385ef0c0a15b4008845b007e3d3c2aa8019070e0084058814d018e022475b8043016a034c0dc826b057a0814144804701e2039407480e30bb2030a023c3d10d8e1fb46a782e311d629cc7118a6c807f05cc023809d06c500be1b0800501ea03b405c81150c6a18ec2bb83e900d23d3c00d8b1b02e61f241b18d4b04ce098c0178393050a034a005c6bd0b3e1aec126869d0c2203ec05a810d01563ddc059805d0fae3012002c00504620122002c67d00920d8432e803f0096001423784d301de390403f82af010e12342bf857d14ee002a002c0491f7200140b9404b80920d8401f86bd0f720acc08b815a807f00fc024cde5012e028a01fc00506620d840b382b3001705cc7dc8f4f01ae002a01dc6bd023500e60319094806711c407a402f8ba2) (ReplayFast.packedGroup 3 0xe00580bf1076001409c813b0cba000c00381e10036181c00880450031004600582930d7a3d2405380108037001c001800b0036036c172801b00160a4c00180070cba01340028ff102ed006e05f801b0006007434e86050d36092a00ec0bf0016006c003865d003a009401085dd0c22170c05c8022804b002c07a8023808a1202010c00b000602fc003801d0bf23604364801b03c2001409d82930cba00dc01086a90902024c12c80b88043002c00381e100061214047401d80161974022800b0052197400cc3a90009001e0018689000e055c05f867d0d0e006c003860b0901001e34286890cfa000c00580bf1076)) (q (ReplayFast.packedGroup 1 0x8441938017014e003c37180130012005405c40038016001405f813b05261974001801705de0bac02a830d004e003401e8053038e024c2f1828104dd) (ReplayFast.packedGroup 0 0x801f00161af400282930006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23706 : (runProg 6 (evenMask 217) (s23706,get4 s23706 0) p23706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h74 h78 h91 h96 h109 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u80 := (R u16 Z758 16)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s23706 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1015 68),Z5334,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z6570,Z1937,Z1937⟩,(R u120 Z2899 120)⟩,⟨⟨Z249,Z4692,Z249,Z249⟩,⟨(R u120 Z1218 120),Z5671,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R Z2159 u10 10) u46 46),Z6908,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,(R u121 Z3037 121)⟩,⟨⟨Z518,(R (R Z4851 u78 78) u109 109),Z518,Z518⟩,⟨(R u32 Z1501 32),(R Z5852 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u47 Z2411 47),(R Z7663 u46 46),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3375⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z5042,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u65 Z1689 65),(R Z6290 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2721 53),Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4092 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,Z5407,Z1093,Z1093⟩,⟨Z1971,(R Z6638 u46 46),Z1971,Z1971⟩,(R u57 Z2921 57)⟩,⟨⟨Z321,(R Z4758 u78 78),Z321,Z321⟩,⟨Z1310,(R Z5726 u109 109),Z1310,Z1310⟩,⟨(R u47 Z2195 47),Z7228,(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z580 68),(R (R Z4878 u78 78) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,Z6006,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7758 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3472⟩,⟨⟨Z885,Z5146,Z885,Z885⟩,⟨(R Z1762 u66 66),Z6412,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u117 Z2744 117),Z3732⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4340 u91 91) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,(R Z5480 u91 91),Z1126,Z1126⟩,⟨Z2013,(R Z6688 u64 64),Z2013,Z2013⟩,(R u121 Z2941 121)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4791 u78 78) u109 109),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1346,(R Z5769 u112 112),Z1346,Z1346⟩,⟨Z2242,Z7365,Z2242,Z2242⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4937 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1556 32),Z6082,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2602,Z3536⟩,⟨⟨Z922,Z5186,Z922,Z922⟩,⟨Z1817,Z6470,Z1817,Z1817⟩,(R u120 (R u117 Z2781 117) 120),Z3786⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4588,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5549,Z1165,Z1165⟩,⟨(R u120 Z2068 120),Z6819,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z427 65),(R Z4816 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z5810,Z1464,Z1464⟩,⟨(R Z2320 u46 46),Z7633,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u16 Z713 16),Z5011,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1599,(R Z6218 u46 46),Z1599,Z1599⟩,Z2665,Z3593⟩,⟨⟨(R u4 Z978 4),Z5276,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z6530 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 (R u117 Z2835 117) 120),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4003 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),Z5372,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,(R Z6588 u46 46),Z1952,Z1952⟩,(R u120 Z2904 120)⟩,⟨⟨Z270,(R Z4734 u78 78),Z270,Z270⟩,⟨Z1235,(R Z5685 u109 109),Z1235,Z1235⟩,⟨(R u74 Z2169 74),(R Z6928 u46 46),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z540 u91 91),(R Z4859 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1506,Z5915,Z1506,Z1506⟩,⟨(R u47 Z2415 47),Z7699,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3388⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z5066 u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u65 Z1700 65),Z6362,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2726 53),Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4120,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1103,(R (R Z5424 u91 91) u112 112),Z1103,Z1103⟩,⟨Z1975,Z6654,Z1975,Z1975⟩,(R u57 Z2929 57)⟩,⟨⟨Z329,(R Z4762 u78 78),Z329,Z329⟩,⟨(R u74 Z1317 74),(R Z5732 u112 112),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2217,(R Z7253 u46 46),Z2217,Z2217⟩,(R u124 Z3102 124)⟩,⟨⟨(R u68 Z592 68),(R (R Z4884 u78 78) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,Z6022,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7814 u46 46) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3491⟩,⟨⟨Z892,Z5156,Z892,Z892⟩,⟨Z1773,Z6426,Z1773,Z1773⟩,(R u117 Z2749 117),Z3738⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4396 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1130,(R (R Z5489 u91 91) u112 112),Z1130,Z1130⟩,⟨(R Z2027 u111 111),(R (R Z6700 u46 46) u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4799 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,Z5782,Z1363,Z1363⟩,⟨(R Z2265 u60 60),(R Z7387 u64 64),(R Z2265 u60 60),(R Z2265 u60 60)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u16 Z655 16),(R (R Z4958 u91 91) u109 109),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u32 Z1560 32),(R Z6098 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2613,Z3543⟩,⟨⟨Z941,(R Z5208 u91 91),Z941,Z941⟩,⟨(R u4 Z1827 4),Z6486,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2785 117),Z3794⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4624 u109 109) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,(R (R Z5559 u109 109) u112 112),Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R Z6847 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z469 74),(R Z4820 u78 78),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1472,(R (R Z5821 u109 109) u112 112),Z1472,Z1472⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z7642 u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3331⟩,⟨⟨Z742,(R Z5021 u109 109),Z742,Z742⟩,⟨(R (R Z1604 u91 91) u96 96),Z6242,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u120 Z2693 120),Z3613⟩,⟨⟨(R u4 Z986 4),(R Z5290 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z6542,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2846 117),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4023 u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R Z5383 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1959,Z6606,Z1959,Z1959⟩,(R u120 Z2908 120)⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z4744 u78 78) u112 112),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u57 Z1250 57),Z5701,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2176,(R Z6997 u46 46),Z2176,Z2176⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z545 u91 91),(R (R Z4868 u78 78) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1510,Z5974,Z1510,Z1510⟩,⟨(R u47 Z2419 47),(R Z7708 u46 46),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3427⟩,⟨⟨(R u1 Z819 1),(R Z5093 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1729,Z6378,Z1729,Z1729⟩,(R u53 Z2736 53),Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4220,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,(R (R Z5456 u91 91) u109 109),Z1113,Z1113⟩,⟨Z1984,Z6666,Z1984,Z1984⟩,(R u121 Z2933 121)⟩,⟨⟨Z334,(R (R Z4769 u78 78) u91 91),Z334,Z334⟩,⟨Z1325,Z5742,Z1325,Z1325⟩,⟨Z2230,(R Z7316 u46 46),Z2230,Z2230⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z609,(R Z4893 u78 78),Z609,Z609⟩,⟨(R Z1548 u96 96),Z6038,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2573,(R (R Z7845 u46 46) u64 64),Z2573,Z2573⟩,Z3501⟩,⟨⟨Z903,Z5164,Z903,Z903⟩,⟨Z1789,(R Z6446 u64 64),Z1789,Z1789⟩,Z2753,Z3756⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4420,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R Z5502 u91 91),Z1146,Z1146⟩,⟨Z2032,Z6751,Z2032,Z2032⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z4804 u78 78) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1399 32),(R Z5794 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2270,Z7502,Z2270,Z2270⟩,Z3209⟩,⟨⟨Z705,(R Z4972 u112 112),Z705,Z705⟩,⟨Z1564,Z6182,Z1564,Z1564⟩,Z2635,Z3568⟩,⟨⟨(R Z964 u91 91),(R Z5228 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z6498,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2789 117),Z3806⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4651 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1181,(R Z5570 u112 112),Z1181,Z1181⟩,⟨(R u121 Z2117 121),(R Z6859 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R Z4839 u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1485,(R Z5827 u109 109),Z1485,Z1485⟩,⟨(R u47 Z2403 47),Z7647,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3341⟩,⟨⟨(R Z752 u80 80),(R Z5030 u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6258,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,(R u124 Z2700 124),Z3620⟩,⟨⟨(R u68 Z999 68),(R Z5296 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),Z6550,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 Z2891 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4048 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5398 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,(R Z6626 u64 64),Z1966,Z1966⟩,(R u57 Z2914 57)⟩,⟨⟨Z303,(R (R Z4753 u78 78) u91 91),Z303,Z303⟩,⟨(R u121 Z1279 121),(R Z5717 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u74 Z2182 74),Z7179,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4874 u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1514 32),Z5990,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u47 Z2459 47),(R Z7747 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3456⟩,⟨⟨Z859,(R Z5108 u112 112),Z859,Z859⟩,⟨Z1749,(R Z6398 u64 64),Z1749,Z1749⟩,(R u117 Z2740 117),Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4260,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1119,(R (R Z5466 u91 91) u112 112),Z1119,Z1119⟩,⟨Z2004,(R Z6674 u46 46),Z2004,Z2004⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z341 4),(R Z4783 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u74 Z1331 74),(R (R Z5761 u109 109) u112 112),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2238 u111 111),(R Z7339 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z637,(R Z4914 u112 112),Z637,Z637⟩,⟨(R (R Z1552 u78 78) u96 96),Z6058,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2582,Z3528⟩,⟨⟨(R Z913 u66 66),(R Z5176 u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1813,Z6456,Z1813,Z1813⟩,(R u53 Z2761 53),Z3780⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4528 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R Z5535 u112 112),Z1158,Z1158⟩,⟨(R u120 Z2059 120),(R Z6778 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4808 u78 78) u91 91),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u124 Z1436 124),(R Z5800 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2282 124),(R Z7574 u46 46),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u47 (R u16 Z709 16) 47),Z5001,(R u47 (R u16 Z709 16) 47),(R u47 (R u16 Z709 16) 47)⟩,⟨Z1571,Z6202,Z1571,Z1571⟩,Z2649,Z3577⟩,⟨⟨(R Z969 u91 91),Z5267,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),Z6514,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2820 53),Z3830⟩⟩,⟨⟨⟨Z225,(R Z4672 u112 112),Z225,Z225⟩,⟨Z1209,Z5586,Z1209,Z1209⟩,⟨Z2136,(R Z6874 u46 46),Z2136,Z2136⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u78 78),(R Z4843 u78 78),(R (R u74 (R Z492 u66 66) 74) u78 78),(R (R u74 (R Z492 u66 66) 74) u78 78)⟩,⟨Z1497,(R Z5841 u112 112),Z1497,Z1497⟩,⟨(R u47 Z2407 47),Z7654,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3355⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z5036 u112 112),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6274,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,(R u124 Z2706 124),Z3644⟩,⟨⟨(R u68 Z1008 68),Z5312,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z6562,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 Z2895 120),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1016 68),Z5339,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),Z6578,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u120 Z2900 120)⟩,⟨⟨Z250,Z4704,Z250,Z250⟩,⟨(R u120 Z1221 120),(R Z5673 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z6913 u46 46),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,(R u121 Z3039 121)⟩,⟨⟨Z523,(R (R Z4852 u78 78) u112 112),Z523,Z523⟩,⟨(R u32 Z1502 32),Z5856,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u47 Z2412 47),(R Z7674 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3382⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z5046,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2722 53),Z3674⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4096 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1098,Z5411,Z1098,Z1098⟩,⟨Z1972,Z6646,Z1972,Z1972⟩,(R u57 Z2922 57)⟩,⟨⟨Z322,(R Z4759 u78 78),Z322,Z322⟩,⟨(R Z1311 u10 10),(R Z5727 u109 109),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u47 Z2196 47),(R Z7234 u46 46),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u68 Z581 68),(R (R Z4881 u78 78) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1519,Z6010,Z1519,Z1519⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7759 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3475⟩,⟨⟨Z887,(R Z5149 u109 109),Z887,Z887⟩,⟨(R Z1763 u66 66),Z6414,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u117 Z2745 117),Z3733⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4344 u91 91) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1127,Z1127⟩,⟨(R Z2024 u111 111),(R Z6694 u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4792 u78 78) u112 112),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1347,(R Z5772 u112 112),Z1347,Z1347⟩,⟨Z2243,(R Z7366 u46 46),Z2243,Z2243⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4945 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),(R Z6086 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2607,Z3538⟩,⟨⟨Z935,Z5192,Z935,Z935⟩,⟨Z1818,Z6474,Z1818,Z1818⟩,(R u120 (R u117 Z2782 117) 120),Z3787⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4593 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1169,Z5550,Z1169,Z1169⟩,⟨(R u120 Z2072 120),(R Z6825 u46 46),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z428 65),(R Z4817 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,Z5816,Z1469,Z1469⟩,⟨Z2391,Z7637,Z2391,Z2391⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u47 (R u16 Z714 16) 47),(R Z5013 u109 109),(R u47 (R u16 Z714 16) 47),(R u47 (R u16 Z714 16) 47)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6226,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2666,Z3594⟩,⟨⟨(R u4 Z980 4),(R Z5278 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z6532 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 (R u117 Z2836 117) 120),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4008 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R Z5375 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z6594,Z1954,Z1954⟩,(R u120 Z2905 120)⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R Z4737 u78 78),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R u57 Z1239 57),(R Z5688 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u74 Z2171 74),(R Z6931 u64 64),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u124 Z3086 124)⟩,⟨⟨Z541,(R (R Z4860 u78 78) u109 109),Z541,Z541⟩,⟨Z1507,Z5954,Z1507,Z1507⟩,⟨(R u47 Z2416 47),Z7700,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3422⟩,⟨⟨(R u16 Z780 16),Z5074,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u65 Z1703 65),Z6366,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2729 53),Z3691⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,⟨Z1104,(R Z5430 u91 91),Z1104,Z1104⟩,⟨Z1976,Z6656,Z1976,Z1976⟩,(R u121 Z2930 121)⟩,⟨⟨Z330,(R Z4763 u78 78),Z330,Z330⟩,⟨Z1319,(R Z5733 u112 112),Z1319,Z1319⟩,⟨Z2223,(R Z7256 u64 64),Z2223,Z2223⟩,(R u124 Z3103 124)⟩,⟨⟨Z599,(R (R Z4887 u78 78) u112 112),Z599,Z599⟩,⟨Z1535,(R Z6026 u64 64),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7833 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩,⟨⟨Z895,(R Z5157 u109 109),Z895,Z895⟩,⟨Z1782,Z6430,Z1782,Z1782⟩,(R u117 Z2750 117),Z3739⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4400,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R (R Z5492 u91 91) u112 112),Z1134,Z1134⟩,⟨(R Z2028 u111 111),(R Z6710 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z4801 u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1364,Z5788,Z1364,Z1364⟩,⟨(R Z2266 u60 60),(R Z7388 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3200⟩,⟨⟨Z660,(R (R Z4959 u91 91) u112 112),Z660,Z660⟩,⟨(R u32 Z1561 32),(R Z6100 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2618,Z3550⟩,⟨⟨Z942,(R (R Z5215 u91 91) u112 112),Z942,Z942⟩,⟨(R u4 Z1828 4),(R Z6490 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2786 117),Z3799⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4632 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,(R Z5565 u109 109),Z1178,Z1178⟩,⟨(R u57 Z2089 57),(R Z6852 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2999⟩,⟨⟨(R u74 Z470 74),(R Z4821 u78 78),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1476,(R (R Z5822 u109 109) u112 112),Z1476,Z1476⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z7644,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3333⟩,⟨⟨Z743,(R Z5022 u112 112),Z743,Z743⟩,⟨(R u32 Z1607 32),Z6246,(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u124 Z2694 124),Z3614⟩,⟨⟨(R u4 Z987 4),(R Z5291 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6544,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2847 117),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4024 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z5389,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1961,Z6610,Z1961,Z1961⟩,(R u120 Z2909 120)⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z4749 u78 78),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R u121 Z1268 121),Z5707,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u74 Z2177 74),(R Z7000 u64 64),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4869 u78 78) u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1511 32),Z5978,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u47 Z2420 47),Z7736,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3428⟩,⟨⟨(R u1 Z825 1),(R (R Z5094 u91 91) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1734,Z6382,Z1734,Z1734⟩,(R u117 Z2737 117),Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4224 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,(R (R Z5457 u91 91) u112 112),Z1114,Z1114⟩,⟨(R u47 Z1985 47),(R Z6670 u64 64),(R u47 Z1985 47),(R u47 Z1985 47)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z335 4),(R Z4770 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u74 Z1326 74),Z5746,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2235,Z7323,Z2235,Z2235⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z615,(R Z4896 u78 78),Z615,Z615⟩,⟨(R (R Z1549 u78 78) u96 96),Z6046,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2575,Z3503⟩,⟨⟨Z905,(R (R Z5165 u109 109) u112 112),Z905,Z905⟩,⟨Z1796,(R Z6448 u64 64),Z1796,Z1796⟩,(R u53 Z2758 53),Z3763⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4488 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R Z5508 u91 91),Z1151,Z1151⟩,⟨Z2052,Z6755,Z2052,Z2052⟩,(R u57 Z2955 57)⟩,⟨⟨Z387,(R (R (R Z4805 u78 78) u91 91) u109 109),Z387,Z387⟩,⟨(R u32 Z1400 32),(R Z5795 u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2271 124),(R Z7508 u46 46),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3211⟩,⟨⟨(R u16 Z706 16),Z4977,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1565,Z6190,Z1565,Z1565⟩,Z2639,Z3570⟩,⟨⟨Z966,Z5234,Z966,Z966⟩,⟨(R u4 Z1836 4),Z6502,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2817 53),Z3808⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4656 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,(R Z5571 u112 112),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z6862 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u78 78),(R Z4840 u78 78),(R (R u74 (R Z488 u66 66) 74) u78 78),(R (R u74 (R Z488 u66 66) 74) u78 78)⟩,⟨Z1487,(R Z5831 u109 109),Z1487,Z1487⟩,⟨(R u47 Z2404 47),(R Z7648 u46 46),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3351⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z5031 u109 109),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u32 Z1617 32),Z6262,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u124 Z2701 124),Z3635⟩,⟨⟨(R u68 Z1002 68),(R Z5297 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z6552,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 Z2892 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4052,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z5401 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R Z6628 u64 64),Z1968,Z1968⟩,(R u57 Z2917 57)⟩,⟨⟨Z306,(R Z4754 u78 78),Z306,Z306⟩,⟨(R u121 Z1280 121),(R Z5718 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,(R Z7184 u46 46),Z2183,Z2183⟩,(R u124 Z3095 124)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4875 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u32 Z1515 32),Z5994,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u47 (R u16 Z2461 16) 47),(R Z7753 u64 64),(R u47 (R u16 Z2461 16) 47),(R u47 (R u16 Z2461 16) 47)⟩,Z3458⟩,⟨⟨Z864,Z5109,Z864,Z864⟩,⟨Z1755,Z6402,Z1755,Z1755⟩,(R u117 Z2741 117),Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4308,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,(R Z5471 u91 91),Z1123,Z1123⟩,⟨Z2007,(R Z6676 u46 46),Z2007,Z2007⟩,(R u121 Z2938 121)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4785 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u74 Z1334 74),(R Z5766 u109 109),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2239,(R Z7349 u46 46),Z2239,Z2239⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z639,Z4920,Z639,Z639⟩,⟨Z1553,Z6062,Z1553,Z1553⟩,Z2585,Z3530⟩,⟨⟨(R Z914 u66 66),(R Z5177 u112 112),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1814,Z6458,Z1814,Z1814⟩,(R u53 Z2762 53),Z3782⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4552,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,Z5541,Z1160,Z1160⟩,⟨Z2060,(R Z6802 u46 46),Z2060,Z2060⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4811 u78 78) u91 91),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5801 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2284 124),(R Z7593 u46 46),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3259⟩,⟨⟨(R u16 Z710 16),Z5003,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1593,Z6206,Z1593,Z1593⟩,Z2658,Z3586⟩,⟨⟨Z970,(R Z5269 u109 109),Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z6518 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2821 53),Z3833⟩⟩,⟨⟨⟨Z228,Z4676,Z228,Z228⟩,⟨Z1211,(R Z5655 u109 109),Z1211,Z1211⟩,⟨Z2138,(R (R Z6880 u46 46) u64 64),Z2138,Z2138⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z493,(R Z4848 u78 78),Z493,Z493⟩,⟨Z1498,(R Z5842 u112 112),Z1498,Z1498⟩,⟨(R u47 Z2408 47),Z7655,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3357⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z5037 u112 112),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6278 u46 46),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u124 Z2707 124),Z3645⟩,⟨⟨(R u68 Z1010 68),(R (R Z5320 u91 91) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z6564,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 Z2896 120),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,Z5362,Z1023,Z1023⟩,⟨(R Z1949 u46 46),Z6580,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u120 Z2902 120)⟩,⟨⟨Z254,Z4708,Z254,Z254⟩,⟨(R u120 Z1224 120),(R (R Z5680 u109 109) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2163,(R Z6916 u64 64),Z2163,Z2163⟩,(R u124 Z3083 124)⟩,⟨⟨Z526,(R Z4857 u78 78),Z526,Z526⟩,⟨(R u32 Z1503 32),Z5862,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u47 Z2413 47),(R Z7693 u46 46),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3384⟩,⟨⟨(R u16 Z771 16),Z5050,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u65 Z1694 65),Z6354,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2724 53),Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4100,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,Z5417,Z1100,Z1100⟩,⟨Z1973,(R Z6650 u64 64),Z1973,Z1973⟩,(R u57 Z2927 57)⟩,⟨⟨Z327,(R (R Z4760 u78 78) u109 109),Z327,Z327⟩,⟨(R Z1313 u10 10),(R Z5730 u109 109),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2198,(R Z7237 u64 64),Z2198,Z2198⟩,(R u124 Z3100 124)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z4882 u78 78) u109 109),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1520,(R Z6014 u46 46),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7762 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3488⟩,⟨⟨Z888,(R Z5150 u112 112),Z888,Z888⟩,⟨(R Z1764 u66 66),Z6418,(R Z1764 u66 66),(R Z1764 u66 66)⟩,(R u117 Z2747 117),Z3735⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4352 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1128,(R (R Z5487 u91 91) u109 109),Z1128,Z1128⟩,⟨(R Z2025 u111 111),(R Z6696 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z353 4),(R Z4797 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,(R Z5773 u112 112),Z1349,Z1349⟩,⟨(R Z2263 u60 60),(R Z7373 u46 46),(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z651 u109 109),Z4951,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1558 32),(R Z6088 u46 46),(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2608,Z3539⟩,⟨⟨Z938,(R Z5201 u112 112),Z938,Z938⟩,⟨(R u4 Z1822 4),(R Z6478 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u117 Z2783 117) 120),Z3789⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4596 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,(R Z5551 u109 109),Z1172,Z1172⟩,⟨(R Z2078 u112 112),(R Z6835 u46 46),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4818 u78 78) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,(R (R Z5817 u109 109) u112 112),Z1470,Z1470⟩,⟨(R (R Z2395 u109 109) u112 112),Z7638,(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u47 (R u16 Z715 16) 47),(R Z5014 u112 112),(R u47 (R u16 Z715 16) 47),(R u47 (R u16 Z715 16) 47)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6232 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2670,Z3595⟩,⟨⟨(R u4 Z982 4),Z5284,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6534,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2843 117),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4016 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),Z5381,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,(R Z6598 u64 64),Z1955,Z1955⟩,(R u120 Z2906 120)⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z4741 u78 78),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u57 Z1242 57),(R Z5691 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2173,Z6966,Z2173,Z2173⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z543 u91 91),(R (R Z4861 u78 78) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1508,Z5962,Z1508,Z1508⟩,⟨(R u47 Z2417 47),(R Z7701 u46 46),(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3424⟩,⟨⟨(R u1 Z814 1),Z5087,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z6370,Z1706,Z1706⟩,(R u53 Z2732 53),Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4184,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R (R Z5447 u91 91) u112 112),Z1105,Z1105⟩,⟨Z1977,(R Z6658 u46 46),Z1977,Z1977⟩,(R u121 Z2931 121)⟩,⟨⟨Z332,(R Z4766 u78 78),Z332,Z332⟩,⟨(R u74 Z1320 74),(R Z5736 u112 112),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2224,(R Z7261 u46 46),Z2224,Z2224⟩,(R u124 Z3104 124)⟩,⟨⟨Z602,(R (R Z4888 u78 78) u112 112),Z602,Z602⟩,⟨Z1544,(R Z6028 u64 64),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7836 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3498⟩,⟨⟨Z899,(R Z5158 u112 112),Z899,Z899⟩,⟨Z1787,(R Z6434 u46 46),Z1787,Z1787⟩,(R u117 Z2751 117),Z3741⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4404,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R (R Z5493 u91 91) u112 112),Z1135,Z1135⟩,⟨(R Z2029 u111 111),(R Z6712 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z4802 u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,(R (R Z5789 u109 109) u112 112),Z1394,Z1394⟩,⟨(R Z2267 u60 60),(R (R Z7394 u46 46) u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3205⟩,⟨⟨(R u16 Z666 16),(R Z4964 u91 91),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u32 Z1562 32),Z6170,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2623,Z3563⟩,⟨⟨Z950,(R Z5217 u91 91),Z950,Z950⟩,⟨(R u4 Z1831 4),(R Z6492 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2787 117),Z3801⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4644 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,(R Z5566 u112 112),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z6856,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u74 Z476 74),(R Z4824 u78 78),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1479,(R Z5823 u109 109),Z1479,Z1479⟩,⟨(R (R Z2400 u78 78) u112 112),Z7645,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3337⟩,⟨⟨Z745,Z5028,Z745,Z745⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6250,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,(R u124 (R u120 Z2697 120) 124),Z3615⟩,⟨⟨(R u4 Z989 4),(R Z5292 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),Z6546,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2848 117),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R (R Z5390 u109 109) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R Z6614 u46 46),Z1963,Z1963⟩,(R u120 Z2910 120)⟩,⟨⟨Z281,(R Z4750 u78 78),Z281,Z281⟩,⟨(R u121 Z1270 121),(R Z5709 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u74 Z2178 74),(R Z7005 u46 46),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u4 Z554 4),(R Z4870 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1512 32),Z5982,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u47 Z2421 47),(R Z7737 u46 46),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3430⟩,⟨⟨(R u65 Z840 65),(R (R Z5095 u91 91) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,(R Z6386 u46 46),Z1738,Z1738⟩,(R u117 Z2738 117),Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4228 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R Z5463 u91 91),Z1116,Z1116⟩,⟨(R u47 Z1986 47),(R Z6672 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4776 u78 78) u109 109),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u74 Z1328 74),Z5752,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2236 u111 111),(R Z7328 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z619,(R Z4897 u78 78),Z619,Z619⟩,⟨(R (R Z1550 u78 78) u96 96),Z6050,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2576,Z3505⟩,⟨⟨Z908,(R Z5171 u109 109),Z908,Z908⟩,⟨Z1802,Z6450,Z1802,Z1802⟩,(R u53 Z2759 53),Z3775⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4512,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,(R Z5525 u112 112),Z1153,Z1153⟩,⟨(R Z2055 u56 56),(R Z6760 u46 46),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1418 u60 60),(R Z5796 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2276 124),(R Z7518 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 Z707 16),Z4978,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1566,Z6194,Z1566,Z1566⟩,Z2647,Z3574⟩,⟨⟨(R Z967 u91 91),Z5257,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z6506,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2818 53),Z3809⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4668 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1184 32),Z5575,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),(R Z6865 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u74 (R Z490 u66 66) 74),(R (R Z4841 u78 78) u109 109),(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1495,(R Z5837 u109 109),Z1495,Z1495⟩,⟨(R u47 Z2405 47),Z7650,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3352⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5034 u109 109),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6266,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,(R u124 (R u120 Z2703 120) 124),Z3641⟩,⟨⟨(R u68 Z1004 68),Z5298,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z6554 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2893 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5402 u112 112),Z1076,Z1076⟩,⟨Z1969,Z6630,Z1969,Z1969⟩,(R u57 Z2918 57)⟩,⟨⟨Z315,(R Z4756 u78 78),Z315,Z315⟩,⟨(R Z1282 u91 91),Z5724,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,(R Z7187 u64 64),Z2189,Z2189⟩,(R u124 Z3096 124)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1516 32),Z5998,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u47 (R u16 Z2463 16) 47),Z7754,(R u47 (R u16 Z2463 16) 47),(R u47 (R u16 Z2463 16) 47)⟩,Z3469⟩,⟨⟨Z877,Z5113,Z877,Z877⟩,⟨(R Z1760 u66 66),Z6406,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u117 Z2742 117),Z3727⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4312,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1124,(R Z5472 u91 91),Z1124,Z1124⟩,⟨Z2009,Z6682,Z2009,Z2009⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z346 4),(R Z4787 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1336,(R Z5767 u109 109),Z1336,Z1336⟩,⟨(R Z2240 u111 111),(R Z7358 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4930 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1554 32),Z6070,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2600,Z3531⟩,⟨⟨(R Z915 u66 66),Z5181,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1815,Z6462,Z1815,Z1815⟩,(R u53 Z2763 53),Z3783⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R Z4560 u109 109),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1161,(R Z5543 u109 109),Z1161,Z1161⟩,⟨(R u120 Z2062 120),Z6809,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4812 u78 78) u91 91),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1447,Z5802,Z1447,Z1447⟩,⟨(R Z2290 u112 112),(R Z7608 u46 46),(R Z2290 u112 112),(R Z2290 u112 112)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u16 Z711 16),(R Z5004 u109 109),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1594,Z6210,Z1594,Z1594⟩,Z2660,Z3589⟩,⟨⟨(R u4 Z973 4),(R Z5270 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z6520 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 (R u117 Z2833 117) 120),Z3835⟩⟩,⟨⟨⟨Z242,Z4688,Z242,Z242⟩,⟨(R u120 Z1212 120),(R Z5656 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2150,Z6901,Z2150,Z2150⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z514,(R Z4849 u78 78),Z514,Z514⟩,⟨Z1499,(R Z5845 u112 112),Z1499,Z1499⟩,⟨(R u47 Z2409 47),(R Z7656 u46 46),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3359⟩,⟨⟨(R u16 Z762 16),(R Z5040 u112 112),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1659,(R Z6280 u46 46),Z1659,Z1659⟩,(R u124 (R u120 Z2709 120) 124),Z3647⟩,⟨⟨(R u68 Z1012 68),(R Z5326 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),(R Z6566 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u120 Z2897 120),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3996 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R Z5366 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1951,(R Z6586 u46 46),Z1951,Z1951⟩,(R u120 Z2903 120)⟩,⟨⟨Z264,Z4732,Z264,Z264⟩,⟨(R Z1229 u96 96),(R Z5682 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u74 Z2166 74),Z6923,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u124 Z3084 124)⟩,⟨⟨Z532,(R Z4858 u78 78),Z532,Z532⟩,⟨(R u32 Z1504 32),Z5868,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u47 Z2414 47),(R Z7696 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3385⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z5056,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u65 Z1698 65),Z6358,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2725 53),Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4104,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,(R (R Z5423 u91 91) u109 109),Z1101,Z1101⟩,⟨Z1974,(R Z6652 u64 64),Z1974,Z1974⟩,(R u57 Z2928 57)⟩,⟨⟨Z328,(R (R Z4761 u78 78) u112 112),Z328,Z328⟩,⟨Z1315,(R Z5731 u109 109),Z1315,Z1315⟩,⟨(R u47 Z2207 47),(R Z7244 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z4883 u78 78) u112 112),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1531,(R Z6016 u46 46),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7765 u46 46) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩,⟨⟨Z890,Z5155,Z890,Z890⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,(R u117 Z2748 117),Z3737⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4368 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1129,(R (R Z5488 u91 91) u112 112),Z1129,Z1129⟩,⟨Z2026,(R (R Z6698 u46 46) u64 64),Z2026,Z2026⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z361 68),(R Z4798 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,Z5778,Z1358,Z1358⟩,⟨Z2264,(R Z7384 u46 46),Z2264,Z2264⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u16 Z654 16),(R Z4957 u91 91),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u32 Z1559 32),Z6094,(R u32 Z1559 32),(R u32 Z1559 32)⟩,Z2611,Z3540⟩,⟨⟨Z940,Z5207,Z940,Z940⟩,⟨(R u4 Z1825 4),(R Z6480 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2784 117),Z3792⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4620,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1175,(R Z5552 u112 112),Z1175,Z1175⟩,⟨Z2083,(R Z6844 u46 46),Z2083,Z2083⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4819 u78 78) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1471,(R (R Z5818 u109 109) u112 112),Z1471,Z1471⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z7639 u46 46),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3319⟩,⟨⟨Z716,Z5020,Z716,Z716⟩,⟨(R Z1603 u96 96),Z6238,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R (R Z2692 u56 56) u60 60),Z3596⟩,⟨⟨(R u4 Z984 4),(R (R Z5285 u109 109) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6538,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2844 117),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4020 u78 78) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R Z5382 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,Z6602,Z1957,Z1957⟩,(R u120 Z2907 120)⟩,⟨⟨(R Z277 u66 66),(R (R Z4743 u78 78) u109 109),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u57 Z1248 57),(R Z5692 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u74 Z2175 74),Z6972,(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z544 u91 91),(R Z4867 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1509,Z5966,Z1509,Z1509⟩,⟨(R u47 Z2418 47),(R Z7704 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3425⟩,⟨⟨(R u1 Z817 1),(R Z5091 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z6374,Z1712,Z1712⟩,(R u53 Z2735 53),Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4188,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,(R Z5453 u91 91),Z1108,Z1108⟩,⟨(R u47 Z1982 47),(R Z6660 u46 46),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2932 121)⟩,⟨⟨Z333,(R Z4767 u78 78),Z333,Z333⟩,⟨(R u74 Z1322 74),(R Z5737 u112 112),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2225,(R Z7283 u46 46),Z2225,Z2225⟩,Z3105⟩,⟨⟨Z603,(R Z4892 u78 78),Z603,Z603⟩,⟨(R (R Z1547 u78 78) u96 96),Z6034,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2560,(R (R Z7839 u46 46) u64 64),Z2560,Z2560⟩,Z3500⟩,⟨⟨Z901,Z5163,Z901,Z901⟩,⟨Z1788,Z6442,Z1788,Z1788⟩,(R u117 Z2752 117),Z3750⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4416,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1136,(R Z5498 u91 91),Z1136,Z1136⟩,⟨Z2030,Z6725,Z2030,Z2030⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z4803 u78 78) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1395 32),(R Z5790 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2268 u60 60),(R Z7497 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3206⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R Z4965 u91 91),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨(R u32 Z1563 32),Z6178,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2634,Z3566⟩,⟨⟨Z956,(R Z5221 u91 91),Z956,Z956⟩,⟨(R u4 Z1833 4),Z6494,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2788 117),Z3803⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4648 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,(R Z5567 u112 112),Z1180,Z1180⟩,⟨(R u121 Z2112 121),Z6858,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u74 Z482 74),(R Z4825 u78 78),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1481,(R Z5826 u109 109),Z1481,Z1481⟩,⟨(R u47 Z2402 47),Z7646,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3339⟩,⟨⟨Z748,(R (R Z5029 u109 109) u112 112),Z748,Z748⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6254,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,(R u120 Z2699 120),Z3619⟩,⟨⟨(R u4 Z990 4),(R Z5293 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),Z6548,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 Z2890 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4032 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R Z5396 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,Z6622,Z1965,Z1965⟩,(R u120 Z2911 120)⟩,⟨⟨Z302,(R Z4752 u78 78),Z302,Z302⟩,⟨(R u121 Z1271 121),(R Z5710 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u74 Z2180 74),Z7175,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u4 Z555 4),(R Z4871 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1513 32),Z5986,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 Z2426 47),(R Z7740 u64 64),(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3445⟩,⟨⟨(R u65 Z843 65),(R Z5101 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z6394,Z1743,Z1743⟩,(R u117 Z2739 117),Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4252,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1117,(R (R Z5465 u91 91) u109 109),Z1117,Z1117⟩,⟨(R u47 Z1995 47),(R Z6673 u46 46),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z4777 u78 78) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u74 Z1330 74),(R Z5754 u112 112),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z2237 u111 111),Z7333,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z621,(R Z4903 u78 78),Z621,Z621⟩,⟨(R Z1551 u78 78),Z6054,(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2581,Z3527⟩,⟨⟨(R Z911 u66 66),(R Z5172 u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1808,Z6454,Z1808,Z1808⟩,(R u53 Z2760 53),Z3778⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4520,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1154,(R Z5534 u109 109),Z1154,Z1154⟩,⟨(R Z2056 u56 56),(R Z6775 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4807 u78 78) u91 91),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u124 Z1435 124),(R Z5797 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2278 124),Z7568,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3244⟩,⟨⟨(R u16 Z708 16),(R Z4995 u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1568,Z6198,Z1568,Z1568⟩,Z2648,Z3575⟩,⟨⟨(R Z968 u91 91),(R Z5261 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z6510,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2819 53),Z3823⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4669 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1205 u56 56),Z5576,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2125 121),(R Z6870 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u78 78),(R (R Z4842 u78 78) u112 112),(R (R u74 (R Z491 u66 66) 74) u78 78),(R (R u74 (R Z491 u66 66) 74) u78 78)⟩,⟨Z1496,(R Z5838 u112 112),Z1496,Z1496⟩,⟨(R u47 Z2406 47),(R Z7651 u64 64),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3353⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z5035 u109 109),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6270,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,(R u120 Z2705 120),Z3642⟩,⟨⟨(R u68 Z1006 68),Z5302,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R Z6556 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 Z2894 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4061 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5406,Z1088,Z1088⟩,⟨Z1970,Z6634,Z1970,Z1970⟩,(R u57 Z2920 57)⟩,⟨⟨Z316,(R Z4757 u78 78),Z316,Z316⟩,⟨Z1288,(R (R Z5725 u109 109) u112 112),Z1288,Z1288⟩,⟨(R u47 Z2194 47),(R Z7223 u46 46),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4877 u78 78) u109 109),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1517,Z6002,Z1517,Z1517⟩,⟨(R u16 Z2472 16),(R Z7755 u46 46),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3471⟩,⟨⟨Z882,(R Z5141 u112 112),Z882,Z882⟩,⟨(R Z1761 u66 66),Z6410,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2743 117),Z3729⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4328 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,(R (R Z5474 u91 91) u112 112),Z1125,Z1125⟩,⟨Z2010,(R Z6686 u64 64),Z2010,Z2010⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z347 4),(R Z4790 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1343,(R Z5768 u112 112),Z1343,Z1343⟩,⟨(R Z2241 u111 111),(R Z7361 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3158⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4936,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),Z6078,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2601,Z3534⟩,⟨⟨Z917,Z5182,Z917,Z917⟩,⟨Z1816,Z6466,Z1816,Z1816⟩,(R u120 (R u117 Z2780 117) 120),Z3784⟩⟩,⟨⟨⟨Z175,(R Z4564 u112 112),Z175,Z175⟩,⟨Z1163,(R Z5544 u112 112),Z1163,Z1163⟩,⟨(R u120 Z2066 120),(R Z6814 u46 46),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z424 65),(R Z4815 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1450,Z5806,Z1450,Z1450⟩,⟨(R u47 Z2310 47),(R Z7619 u46 46),(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u47 (R u16 Z712 16) 47),(R Z5005 u112 112),(R u47 (R u16 Z712 16) 47),(R u47 (R u16 Z712 16) 47)⟩,⟨Z1595,Z6214,Z1595,Z1595⟩,Z2661,Z3591⟩,⟨⟨(R u4 Z976 4),Z5275,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z6526,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 (R u117 Z2834 117) 120),Z3837⟩⟩,⟨⟨⟨Z248,Z4691,Z248,Z248⟩,⟨(R u120 Z1215 120),(R Z5665 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2157 u46 46),Z6907,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3036 121)⟩,⟨⟨Z515,(R Z4850 u78 78),Z515,Z515⟩,⟨Z1500,(R Z5846 u112 112),Z1500,Z1500⟩,⟨(R u47 Z2410 47),(R Z7659 u64 64),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3373⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z5041 u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u1 Z1663 1),Z6286,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 (R u120 Z2710 120) 124),Z3649⟩,⟨⟨(R u68 Z1013 68),(R Z5333 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R Z6568 u64 64),Z1924,Z1924⟩,(R u120 Z2898 120),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23706 ok23706)
