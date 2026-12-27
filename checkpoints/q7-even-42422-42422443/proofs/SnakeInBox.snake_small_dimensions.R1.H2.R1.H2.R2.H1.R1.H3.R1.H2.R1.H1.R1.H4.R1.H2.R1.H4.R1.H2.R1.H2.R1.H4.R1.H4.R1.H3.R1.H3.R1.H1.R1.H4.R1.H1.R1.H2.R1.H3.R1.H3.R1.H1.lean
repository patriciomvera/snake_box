import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s24168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102258474057733) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 123159664394326) (lf 7046766631) (lf 7046766631)) (node (lf 8781587041621250719886) (lf 999913476418306068) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17114718383)) (node (node (lf 9597722763) (lf 16107217008) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 16845488142) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571270) (lf 990900780679086116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 17046683676) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705583) (lf 15235219512) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 14765654096) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 10478020867438799912972) (lf 7896125300132025040954) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14564270277) (lf 14899314700) (lf 14564270277) (lf 14564270277)) (lf 8855486620552901755048) (lf 3490145))) (node (node (node (lf 1597587) (lf 1135002772535476270) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 126458467762266) (lf 15637881001) (lf 15637881001)) (node (lf 123709085573325) (lf 14765178902) (lf 123709085573325) (lf 123709085573325)) (lf 1085498367919587504)) (node (node (lf 81000833945388945089052676) (lf 138546786959388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825508373) (lf 1022408384944848918) (lf 3825508373) (lf 3825508373)) (node (lf 1008925627905540248) (lf 7674674293757002055728) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1720444884832141374)) (node (node (lf 14429659287) (lf 981902372551442476) (lf 14429659287) (lf 14429659287)) (node (lf 14161584323) (lf 13959454800) (lf 14161584323) (lf 14161584323)) (lf 1013431976446263456) (lf 3522869)) (node (node (lf 122056126677134) (lf 9298140900131284402234) (lf 122056126677134) (lf 122056126677134)) (node (lf 14698537163) (lf 7674638246268285353998) (lf 14698537163) (lf 14698537163)) (lf 2056429) (lf 3506539))) (node (node (node (lf 1171591) (lf 1035945571099918422) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 138553766936676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8855378520966094717072) (lf 999889287967440928) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056439)) (node (node (lf 1140973581) (lf 1080976068271767580) (lf 1140973581) (lf 1140973581)) (node (lf 171527639466008) (lf 1022407286104293408) (lf 171527639466008) (lf 171527639466008)) (node (lf 9224362949183415074970) (lf 114361557975096) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211529)) (node (node (lf 12416393367) (lf 1144052852273938476) (lf 12416393367) (lf 12416393367)) (node (lf 56630687948871) (lf 78074720927756) (lf 56630687948871) (lf 56630687948871)) (lf 9003074085041039229092) (lf 3260743)) (node (node (lf 1335331) (lf 9371909871923351961676) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 127552879132686) (lf 121509793849541) (lf 121509793849541)) (lf 7584194605) (lf 3219847))) (node (node (node (lf 1253509) (lf 15033475168) (lf 1253509) (lf 1253509)) (node (lf 131403519221927) (lf 1022408384273760268) (lf 131403519221927) (lf 131403519221927)) (node (lf 186922882973716) (lf 14765260832) (lf 186922882973716) (lf 186922882973716)) (lf 17114783975)) (node (node (lf 14026940557) (lf 14362001436) (lf 14026940557) (lf 14026940557)) (node (lf 1126003273486385306) (lf 124809335046180) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123710025162959) (lf 1802302) (lf 123710025162959) (lf 123710025162959)) (lf 3277079)) (node (node (lf 12550627467) (lf 9371873826633658515502) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 6936714439023520940044) (lf 1646665) (lf 1646665)) (lf 9076843046387410583718) (lf 3473749)) (node (node (lf 10846892702916925472774) (lf 8855419053356566134862) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535523106831) (lf 990882087907393556) (lf 44535523106831) (lf 44535523106831)) (lf 7584211023) (lf 2953019397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353251864620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 9298194958719975735382) (lf 3825606697) (lf 3825606697)) (node (lf 1712209) (lf 122060555845652) (lf 1712209) (lf 1712209)) (lf 62129856716849)) (node (node (lf 10403045515) (lf 16912449541) (lf 10403045515) (lf 10403045515)) (node (lf 417827) (lf 846758100450377748) (lf 417827) (lf 417827)) (node (lf 9076798002144061472918) (lf 1044956070835716132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 208915598770236)) (node (node (lf 204821) (lf 918836583665713196) (lf 204821) (lf 204821)) (node (lf 12685090977) (lf 15235252284) (lf 12685090977) (lf 12685090977)) (node (lf 123710025212121) (lf 14899937368) (lf 123710025212121) (lf 123710025212121)) (lf 3457325)) (node (node (lf 10805764239) (lf 9371864826031473524794) (lf 10805764239) (lf 10805764239)) (node (lf 15638143177) (lf 81373390077966) (lf 15638143177) (lf 15638143177)) (lf 909421) (lf 3457381))) (node (node (node (lf 106501) (lf 12482723845) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 138553095848026) (lf 3959808043) (lf 3959808043)) (node (lf 132506252353743) (lf 87971265249306) (lf 132506252353743) (lf 132506252353743)) (lf 1085497268139327664)) (node (node (lf 112159649513604) (lf 918836583665713180) (lf 112159649513604) (lf 112159649513604)) (node (lf 1387141673934684180) (lf 124809469149206) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 123159866572952) (lf 11811668016) (lf 123159866572952) (lf 123159866572952)) (lf 140204511772910)) (node (node (lf 1761431) (lf 1135024762163740716) (lf 1761431) (lf 1761431)) (node (lf 1613893) (lf 124809469689944) (lf 1613893) (lf 1613893)) (lf 1876195) (lf 3359035)) (node (node (lf 1297054836503805968) (lf 126456320278586) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8043708269824413548682) (lf 8560117990604973473806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056431) (lf 3457393))) (node (node (node (lf 139271) (lf 14362001415) (lf 139271) (lf 139271)) (node (lf 26941189349391) (lf 9372026979807314968678) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 990893083829141536) (lf 1728595) (lf 1728595)) (lf 2056419)) (node (node (lf 2214731789) (lf 981897974504865820) (lf 2214731789) (lf 2214731789)) (node (lf 34638710399003) (lf 1022425977802244128) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053766861) (lf 14899675192) (lf 139103053766861) (lf 139103053766861)) (lf 3326217)) (node (node (lf 14563877013) (lf 102266258800686) (lf 14563877013) (lf 14563877013)) (node (lf 118211393167559) (lf 999880490532110348) (lf 118211393167559) (lf 118211393167559)) (lf 1892455) (lf 3457357)) (node (node (lf 12013838499) (lf 126457528238156) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 82473304375316) (lf 121510062301325) (lf 121510062301325)) (lf 8389501005) (lf 3441021))) (node (node (node (lf 1384593) (lf 1035953267547095140) (lf 1384593) (lf 1384593)) (node (lf 1071953480082866318) (lf 1022435872064864268) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12618104419557713788998) (lf 6789194542823244169252) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2023655)) (node (node (lf 7674638256168252850316) (lf 14630469660) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 1022431475763118118) (lf 4094124077) (lf 4094124077)) (node (lf 15101321423) (lf 8560181070686570725444) (lf 15101321423) (lf 15101321423)) (lf 3195163)) (node (node (lf 18143888236565) (lf 9371909855430677545006) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047028807) (lf 96766418878476) (lf 7047028807) (lf 7047028807)) (lf 57731273498665) (lf 3178841)) (node (node (lf 11745435815) (lf 123159127523406) (lf 11745435815) (lf 11745435815)) (node (lf 12322920480632667160590) (lf 96766955749396) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7449927727) (lf 102263507337244)))) (node (node (node (node (lf 1597573) (lf 139646903238700) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 9372026971011221946454) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434569) (lf 6789122477532624715798) (lf 62127843434569) (lf 62127843434569)) (lf 13577312605488510992432)) (node (node (lf 13624369291) (lf 17046683655) (lf 13624369291) (lf 13624369291)) (node (lf 1466515) (lf 972858890016981012) (lf 1466515) (lf 1466515)) (node (lf 5973401673) (lf 6789194543922755797030) (lf 5973401673) (lf 5973401673)) (lf 1139548161054703804)) (node (node (lf 10000416900) (lf 1008908577555300396) (lf 10000416900) (lf 10000416900)) (node (lf 12617973920) (lf 1022435875957178438) (lf 12617973920) (lf 12617973920)) (node (lf 123710025179297) (lf 15571075176) (lf 123710025179297) (lf 123710025179297)) (lf 3457327)) (node (node (lf 14966546583) (lf 9371873833230728282170) (lf 14966546583) (lf 14966546583)) (node (lf 6107553867) (lf 6493974567954688507918) (lf 6107553867) (lf 6107553867)) (lf 909387) (lf 3424615))) (node (node (node (lf 1155205) (lf 1144016568860000314) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 126458870415456) (lf 12550758563) (lf 12550758563)) (node (lf 132505178579145) (lf 990895282449776666) (lf 132505178579145) (lf 132505178579145)) (lf 811091)) (node (node (lf 9961593089371192508422) (lf 1026922976333217820) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12013854871) (lf 1022407285701640218) (lf 12013854871) (lf 12013854871)) (node (lf 1558312547386998810) (lf 118759067680816) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3195139)) (node (node (lf 3825410071) (lf 15033172012) (lf 3825410071) (lf 3825410071)) (node (lf 125907840311491) (lf 15235530972) (lf 125907840311491) (lf 125907840311491)) (lf 1876069) (lf 3522875)) (node (node (lf 1297089471455625232) (lf 139650460008506) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 44535388872717) (lf 1044913185855356942) (lf 44535388872717) (lf 44535388872717)) (lf 1859755) (lf 3359091))) (node (node (node (lf 335889) (lf 1035947769988956250) (lf 335889) (lf 335889)) (node (lf 34637770743847) (lf 139654083887216) (lf 34637770743847) (lf 34637770743847)) (node (lf 14698602707) (lf 10737926176) (lf 14698602707) (lf 14698602707)) (lf 1728691)) (node (node (lf 5436088337) (lf 1080977167783411740) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665754) (lf 1044959918857977888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553499295962) (lf 108864268189756) (lf 138553499295962) (lf 138553499295962)) (lf 3162383)) (node (node (lf 7969822190145161576596) (lf 7896125293534955274286) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127007486173379) (lf 990876589812301836) (lf 127007486173379) (lf 127007486173379)) (lf 108203214782563297027211302) (lf 3440975)) (node (node (lf 3020234789) (lf 139651667968076) (lf 3020234789) (lf 3020234789)) (node (lf 130306960629901) (lf 6789122476433113088020) (lf 130306960629901) (lf 130306960629901)) (lf 16980517101) (lf 3359103))) (node (node (node (lf 1646761) (lf 15301640197) (lf 1646761) (lf 1646761)) (node (lf 62125695688749) (lf 15234859020) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653084887) (lf 990893084097576996) (lf 135804653084887) (lf 135804653084887)) (lf 1007707)) (node (node (lf 1812127763) (lf 1144037459110920220) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860077) (lf 1022418282294476848) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070935) (lf 8560226107782356140102) (lf 14967070935) (lf 14967070935)) (lf 3490077)) (node (node (lf 33537051025429) (lf 125356003328046) (lf 33537051025429) (lf 33537051025429)) (node (lf 5973352521) (lf 103363488743436) (lf 5973352521) (lf 5973352521)) (lf 132506789404901) (lf 3440987)) (node (node (lf 127005338427555) (lf 131955220676686) (lf 127005338427555) (lf 127005338427555)) (node (lf 131406606508239) (lf 990895282047123476) (lf 131406606508239) (lf 131406606508239)) (lf 16175194343) (lf 126452763508764)))) (node (node (node (node (lf 1204363) (lf 1008901983103090734) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 123159932829786) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192777) (lf 101165136543766) (lf 62128917192777) (lf 62128917192777)) (lf 132507057856689)) (node (node (lf 42334217674763) (lf 113254932512796) (lf 42334217674763) (lf 42334217674763)) (node (lf 4094058517) (lf 1044959918052671508) (lf 4094058517) (lf 4094058517)) (node (lf 12691792317210438467608) (lf 8560118003799113007142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089087)) (node (node (lf 10256777027746147745798) (lf 1144016568389681196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1597507) (lf 1022435876628267088) (lf 1597507) (lf 1597507)) (lf 123709890896033) (lf 3309873)) (node (node (lf 999887088542466190) (lf 9298122885732774887482) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13758980291) (lf 90169483231246) (lf 13758980291) (lf 13758980291)) (lf 614443) (lf 3260777))) (node (node (node (lf 122887) (lf 13825064965) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 126459138850916) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353737) (lf 118757591285786) (lf 132506252353737) (lf 132506252353737)) (lf 2023669)) (node (node (lf 13892706443) (lf 1144016568389681180) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675349635222) (lf 1022435873004388378) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 121510733373595) (lf 103366441533496) (lf 121510733373595) (lf 121510733373595)) (lf 3449251)) (node (node (lf 5972893717) (lf 16107044908) (lf 5972893717) (lf 5972893717)) (node (lf 1026932878448541828) (lf 5534662810227242549260) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13134568224772871192612) (lf 3350935)) (node (node (lf 1319057) (lf 113263388508236) (lf 1319057) (lf 1319057)) (node (lf 12249124496039062568972) (lf 114358739402766) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1941613) (lf 3539315))) (node (node (node (lf 1253511) (lf 1135026961791287386) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 1022399588180606988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 990906277968871456) (lf 14698569875) (lf 14698569875)) (lf 2023543)) (node (node (lf 11879456911) (lf 981902372551442460) (lf 11879456911) (lf 11879456911)) (node (lf 103916399648923) (lf 1022418281489170468) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195735) (lf 14765490236) (lf 123710025195735) (lf 123710025195735)) (lf 3326223)) (node (node (lf 10404224881745549475850) (lf 8043708253324154880046) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8486430125394151096454) (lf 7674566187574735667212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407143297191) (lf 3342673)) (node (node (lf 1026913085091496068) (lf 8855401038958056620110) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898132620) (lf 999887088138846228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980484301) (lf 3473791))) (node (node (node (lf 1812045835) (lf 1080990363466727526) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849705) (lf 1022425976594284558) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415255) (lf 999902482375606308) (lf 135804250415255) (lf 135804250415255)) (lf 2056411)) (node (node (lf 14161191059) (lf 15435874332) (lf 14161191059) (lf 14161191059)) (node (lf 8389107741) (lf 15235153968) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 14899789894) (lf 14967038159) (lf 14967038159)) (lf 3244321)) (node (node (lf 33537319477261) (lf 131953073193006) (lf 33537319477261) (lf 33537319477261)) (node (lf 14027399367) (lf 990906276626694156) (lf 14027399367) (lf 14027399367)) (lf 132506789404841) (lf 3318163)) (node (node (lf 1384489) (lf 8855419057754612645974) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 107762072190996) (lf 113813078204559) (lf 113813078204559)) (lf 17114718439) (lf 1105948))))) (node (node (node (node (node (lf 90119) (lf 112159112134700) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 125358687682646) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125297806) (lf 114359142055956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16040714415)) (node (node (lf 10403029131) (lf 16107233392) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 1022401787740766228) (lf 16174686353) (lf 16174686353)) (node (lf 8191327264458147414166) (lf 990906278237306916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 208915598884924)) (node (node (lf 7748434236364146507923) (lf 1144052852273938460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 174826577149998) (lf 120958896332860) (lf 174826577149998) (lf 174826577149998)) (node (lf 53332287299617) (lf 14899871824) (lf 53332287299617) (lf 53332287299617)) (lf 3309863)) (node (node (lf 10805797015) (lf 8855355991966666555450) (lf 10805797015) (lf 10805797015)) (node (lf 15638012101) (lf 127552744914956) (lf 15638012101) (lf 15638012101)) (lf 1049465172316979368) (lf 3514795))) (node (node (node (lf 1597603) (lf 1144009971790233646) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 127553416003606) (lf 132505178595533) (lf 132505178595533)) (lf 8892402629997261095088)) (node (node (lf 81000834017453136398098436) (lf 139646432804892) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4093943829) (lf 1022425977131155478) (lf 4093943829) (lf 4093943829)) (node (lf 123159866687640) (lf 8560118009296671146032) (lf 123159866687640) (lf 123159866687640)) (lf 1720444884832075838)) (node (node (lf 1237139) (lf 1035945568885194796) (lf 1237139) (lf 1237139)) (node (lf 13624729795) (lf 15235416144) (lf 13624729795) (lf 13624729795)) (lf 1013430876934635680) (lf 3227961)) (node (node (lf 1318945) (lf 9371927876426256826426) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 999895883829346318) (lf 13893197963) (lf 13893197963)) (lf 1941707) (lf 3539307))) (node (node (node (lf 1237127) (lf 1080981567373705302) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 139653278580836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8855446076609906966672) (lf 90170691190816) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023651)) (node (node (lf 2214731791) (lf 13690830876) (lf 2214731791) (lf 2214731791)) (node (lf 1515689) (lf 1022408385615937568) (lf 1515689) (lf 1515689)) (node (lf 9224371956382669815962) (lf 118759604551736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227913)) (node (node (lf 14563877015) (lf 7600896323561772761134) (lf 14563877015) (lf 14563877015)) (node (lf 98530627489893313900199942) (lf 6051198665889813790732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8707908163813707907236) (lf 3342663)) (node (node (lf 2617548835) (lf 119860458373196) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849485) (lf 5903633724897170210836) (lf 121509793849485) (lf 121509793849485)) (lf 8389501029) (lf 3375485))) (node (node (node (lf 1384581) (lf 15033171975) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 1022418279878557708) (lf 131403519221903) (lf 131403519221903)) (node (lf 186922480205844) (lf 14899478560) (lf 186922480205844) (lf 186922480205844)) (lf 17114783959)) (node (node (lf 11879587985) (lf 1135024762163740700) (lf 11879587985) (lf 11879587985)) (node (lf 9224218816401005428890) (lf 1044959919126413348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862871) (lf 1818686) (lf 140202833862871) (lf 140202833862871)) (lf 3293463)) (node (node (lf 14698111115) (lf 8855401021365870575662) (lf 14698111115) (lf 14698111115)) (node (lf 4899528773) (lf 999889286625263628) (lf 4899528773) (lf 4899528773)) (lf 9076870067985174806694) (lf 3490133)) (node (node (lf 88859811084653856798556166) (lf 119860592590926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920481182758551622) (lf 999889287162134548) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 7584210991) (lf 8925839388)))) (node (node (node (node (lf 1138821) (lf 360453) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 9371981935014948159574) (lf 7046832169) (lf 7046832169)) (node (lf 53331750412365) (lf 14765162516) (lf 53331750412365) (lf 53331750412365)) (lf 62129722695761)) (node (node (lf 11476787339) (lf 16912523388) (lf 11476787339) (lf 11476787339)) (node (lf 417811) (lf 1022420479438716948) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 14765293604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664395965)) (node (node (lf 237589) (lf 927843783054671916) (lf 237589) (lf 237589)) (node (lf 12685025441) (lf 16845865020) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212113) (lf 127557845188696) (lf 123710025212113) (lf 123710025212113)) (lf 3506477)) (node (node (lf 14966595735) (lf 7896134307331279798330) (lf 14966595735) (lf 14966595735)) (node (lf 1663051) (lf 6051207674188580175886) (lf 1663051) (lf 1663051)) (lf 893003) (lf 3506533))) (node (node (node (lf 172037) (lf 12483338298) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 139652607492186) (lf 11745452195) (lf 11745452195)) (node (lf 123709085573265) (lf 90170288537626) (lf 123709085573265) (lf 123709085573265)) (lf 974947)) (node (node (lf 112159850864772) (lf 927843783054671900) (lf 112159850864772) (lf 112159850864772)) (node (lf 1387141674337337364) (lf 1044959918186889238) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 1794139) (lf 107763951239216) (lf 1794139) (lf 1794139)) (lf 140204511772894)) (node (node (lf 1253401) (lf 1144031961552699436) (lf 1253401) (lf 1253401)) (node (lf 5167980613) (lf 1044959922616074328) (lf 5167980613) (lf 5167980613)) (lf 1892579) (lf 3391803)) (node (node (lf 10625756950164750401552) (lf 131953878499386) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1679437) (lf 101164599672846) (lf 1679437) (lf 1679437)) (lf 1958091) (lf 3482023))) (node (node (node (lf 204807) (lf 14362402902) (lf 204807) (lf 204807)) (node (lf 34637904994343) (lf 138553901154406) (lf 34637904994343) (lf 34637904994343)) (node (lf 712787) (lf 990895282852429856) (lf 712787) (lf 712787)) (lf 2056371)) (node (node (lf 3288473613) (lf 1008919572671741980) (lf 3288473613) (lf 3288473613)) (node (lf 33539064487963) (lf 1022431475360464928) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103322218701) (lf 127555697705016) (lf 139103322218701) (lf 139103322218701)) (lf 3178765)) (node (node (lf 12416458905) (lf 9297996778346138517550) (lf 12416458905) (lf 12416458905)) (node (lf 127007486189767) (lf 81373255860236) (lf 127007486189767) (lf 127007486189767)) (lf 57731273252903) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 9371981929517390020684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323533) (lf 990876590349172756) (lf 130306155323533) (lf 130306155323533)) (lf 8389500973) (lf 3473789))) (node (node (node (lf 1646737) (lf 1035953267681312868) (lf 1646737) (lf 1646737)) (node (lf 1071953480082833550) (lf 122055186735116) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122610110882003) (lf 7674638258362913259556) (lf 122610110882003) (lf 122610110882003)) (lf 2023639)) (node (node (lf 1204243) (lf 1144034160575987740) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 124809335062566) (lf 4094124061) (lf 4094124061)) (node (lf 17114603743) (lf 8560226106682844512324) (lf 17114603743) (lf 17114603743)) (lf 3244315)) (node (node (lf 18143888236557) (lf 119858445107246) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416069) (lf 101164465455116) (lf 5436416069) (lf 5436416069)) (lf 62129454243913) (lf 3277145)) (node (node (lf 127005338443943) (lf 125358150811726) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300559) (lf 990893083023835156) (lf 114912858300559) (lf 114912858300559)) (lf 8523735119) (lf 112159112134684)))) (node (node (node (node (lf 1138823) (lf 927837189810274350) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 138552827412566) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192783) (lf 7969714098252183502870) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510795824)) (node (node (lf 7453250302387237781643) (lf 1144052852743716988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1022435872601735188) (lf 12550824099) (lf 12550824099)) (node (lf 5973401625) (lf 999895885439959078) (lf 5973401625) (lf 5973401625)) (lf 1139548161054572732)) (node (node (lf 10201768068) (lf 1080966172666970156) (lf 10201768068) (lf 10201768068)) (node (lf 12617908384) (lf 124809469542470) (lf 12617908384) (lf 12617908384)) (lf 123710025113761) (lf 3178801)) (node (node (lf 14966546575) (lf 8043744288718243676218) (lf 14966546575) (lf 14966546575)) (node (lf 5302214667) (lf 7674566188674247294990) (lf 5302214667) (lf 5302214667)) (lf 909355) (lf 3457383))) (node (node (node (lf 1220741) (lf 13690830853) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 131956428636256) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353741) (lf 103364428267546) (lf 132506252353741) (lf 132506252353741)) (lf 811059)) (node (node (lf 11745239183) (lf 1080966172666970140) (lf 11745239183) (lf 11745239183)) (node (lf 101167016493206) (lf 1022420479841370138) (lf 101167016493206) (lf 101167016493206)) (node (lf 12765696388194831515674) (lf 14765391920) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227907)) (node (node (lf 5972893719) (lf 15301640236) (lf 5972893719) (lf 5972893719)) (node (lf 918844288368394372) (lf 1859804) (lf 918844288368394372) (lf 918844288368394372)) (lf 57731139018789) (lf 3162431)) (node (node (lf 10625756950164750401552) (lf 9372080998813587701818) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124497688531386436) (lf 9529966606) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056395) (lf 3424627))) (node (node (node (lf 598033) (lf 14630469637) (lf 598033) (lf 598033)) (node (lf 34637770711055) (lf 139654889193596) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 107762877497376) (lf 14430134467) (lf 14430134467)) (lf 9224480056518695862450)) (node (node (lf 5436219409) (lf 13825064988) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550600218) (lf 15235022880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520908) (lf 114361826410556) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3211535)) (node (node (lf 1269787) (lf 8043699246124900122670) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 999883789067042828) (lf 127008023044291) (lf 127008023044291)) (lf 131407277777095) (lf 3457359)) (node (node (lf 6778363941) (lf 8043744299713359953998) (lf 6778363941) (lf 6778363941)) (node (lf 8707854109071898132676) (lf 6936696429023057936404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175177933) (lf 3383707))) (node (node (node (lf 7379454317793767374980) (lf 15301910628) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 1022398488803180558) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 8560118002699601379364) (lf 122610110881943) (lf 122610110881943)) (lf 1007675)) (node (node (lf 10134659219) (lf 15301640220) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 882802290632196144) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967070927) (lf 114362497499206) (lf 14967070927) (lf 14967070927)) (lf 3522845)) (node (node (lf 33537051025421) (lf 8855473078959908634670) (lf 33537051025421) (lf 33537051025421)) (node (lf 7047094345) (lf 9395748876) (lf 7047094345) (lf 7047094345)) (lf 128108608659657) (lf 3473755)) (node (node (lf 15503515811) (lf 9298239990318203011150) (lf 15503515811) (lf 15503515811)) (node (lf 122609573945487) (lf 999902481301864468) (lf 122609573945487) (lf 122609573945487)) (lf 17114734831) (lf 229381)))) (node (node (node (node (lf 1335435) (lf 1026916381478387758) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 8486529214475047567450) (lf 15637749925) (lf 15637749925)) (node (lf 101553310987325458780586000) (lf 103364159832086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507057660081)) (node (node (lf 24740957921293) (lf 117653515894812) (lf 24740957921293) (lf 24740957921293)) (node (lf 3422855189) (lf 15234924564) (lf 3422855189) (lf 3422855189)) (node (lf 123709622509769) (lf 103365233573926) (lf 123709622509769) (lf 123709622509769)) (lf 69826975227967)) (node (node (lf 1252047977019793414) (lf 13690830892) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4765294659) (lf 124809335406672) (lf 4765294659) (lf 4765294659)) (lf 8302034753247350751392) (lf 3375413)) (node (node (lf 122056529363094) (lf 9371909862027747311674) (lf 122056529363094) (lf 122056529363094)) (node (lf 14698520779) (lf 999890386271125518) (lf 14698520779) (lf 14698520779)) (lf 109412288176133264657432618) (lf 3359083))) (node (node (node (lf 188423) (lf 13825515598) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 9371981942711529554020) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 14765211674) (lf 132506252353681) (lf 132506252353681)) (lf 2007267)) (node (node (lf 13892968591) (lf 927853678659469340) (lf 13892968591) (lf 13892968591)) (node (lf 135252279607446) (lf 124809469181978) (lf 135252279607446) (lf 135252279607446)) (node (lf 9224371956933029675210) (lf 12348538936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 3825475609) (lf 1135039055815114796) (lf 3825475609) (lf 3825475609)) (node (lf 1026932878649892996) (lf 5903597691702104670220) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 128108474179749) (lf 3547567)) (node (node (lf 15100813457) (lf 8043744298613848326220) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531337228) (lf 118756785979406) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7584194661) (lf 3252619))) (node (node (node (lf 1384583) (lf 1144034161046044762) (lf 1384583) (lf 1384583)) (node (lf 97318524510375) (lf 1022401787203895308) (lf 97318524510375) (lf 97318524510375)) (node (lf 981902380672499858) (lf 114359947362336) (lf 981902380672499858) (lf 981902380672499858)) (lf 8523800679)) (node (node (lf 14026940559) (lf 1026938369496236060) (lf 14026940559) (lf 14026940559)) (node (lf 103916399583387) (lf 1022425978070679588) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195727) (lf 14899707964) (lf 123710025195727) (lf 123710025195727)) (lf 3162391)) (node (node (lf 10404368996933625331722) (lf 8486430111093989425198) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8486466154191170060422) (lf 990879888347234316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 135805189808295) (lf 3375445)) (node (node (lf 125355399856260) (lf 117661569302606) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 87970862596116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999) (lf 3506559))) (node (node (node (lf 5033271307) (lf 15435874309) (lf 5033271307) (lf 5033271307)) (node (lf 11879702673) (lf 1022431474152505358) (lf 11879702673) (lf 11879702673)) (node (lf 122609976631495) (lf 103365099356196) (lf 122609976631495) (lf 122609976631495)) (lf 2056379)) (node (node (lf 10403111059) (lf 16107044892) (lf 10403111059) (lf 10403111059)) (node (lf 68723570745373) (lf 1022431476971077688) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114587351) (lf 127556637229126) (lf 17114587351) (lf 17114587351)) (lf 3277089)) (node (node (lf 33537050976269) (lf 138550143057966) (lf 33537050976269) (lf 33537050976269)) (node (lf 14564270279) (lf 114358605185036) (lf 14564270279) (lf 14564270279)) (lf 132506789388457) (lf 3375457)) (node (node (lf 2751782949) (lf 119861129461846) (lf 2751782949) (lf 2751782949)) (node (lf 122609439662223) (lf 990900779605344276) (lf 122609439662223) (lf 122609439662223)) (lf 16040911055) (lf 138547391594524))))) (node (node (node (node (node (lf 155659) (lf 117656670355500) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 8855473100950141190230) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125265038) (lf 999917874464882708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372026984762097385646)) (node (node (lf 11476770955) (lf 1135039056419192944) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026295952) (lf 1022405086275698708) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061571222) (lf 114360215797796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1711436586065690684)) (node (node (lf 1946329107) (lf 963865983540641836) (lf 1946329107) (lf 1946329107)) (node (lf 174830805049402) (lf 122058407960636) (lf 174830805049402) (lf 174830805049402)) (node (lf 193520556769360) (lf 127557308317776) (lf 193520556769360) (lf 193520556769360)) (lf 3375405)) (node (node (lf 10805797007) (lf 112162668904506) (lf 10805797007) (lf 10805797007)) (node (lf 14564335817) (lf 6936642382528994508814) (lf 14564335817) (lf 14564335817)) (lf 1080992019110232232) (lf 3375461))) (node (node (node (lf 7158066364012550996100) (lf 918836587491065914) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 9298239996915272777818) (lf 3154485291) (lf 3154485291)) (node (lf 114912858316945) (lf 990879889286758426) (lf 114912858316945) (lf 114912858316945)) (lf 1085498367919390896)) (node (node (lf 79174300680324) (lf 11677319196) (lf 79174300680324) (lf 79174300680324)) (node (lf 1387141674337452068) (lf 1022431474689376278) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 119311374549144) (lf 101166881374256) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902529086)) (node (node (lf 14429642899) (lf 1080981565829988396) (lf 14429642899) (lf 14429642899)) (node (lf 14161600707) (lf 120960775381080) (lf 14161600707) (lf 14161600707)) (lf 827491) (lf 3277113)) (node (node (lf 53328528777241) (lf 123157785346106) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698504387) (lf 8560081961807954444302) (lf 14698504387) (lf 14698504387)) (lf 1941675) (lf 3285391))) (node (node (node (lf 1368199) (lf 14362001413) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 131956831289446) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8855446076609906933904) (lf 7674638256163890004000) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023635)) (node (node (lf 3288473615) (lf 1135019264605519900) (lf 3288473615) (lf 3288473615)) (node (lf 1515673) (lf 1022418281220735008) (lf 1515673) (lf 1515673)) (node (lf 123709890977997) (lf 1044956072177893432) (lf 123709890977997) (lf 123709890977997)) (lf 3260681)) (node (node (lf 10805780629) (lf 7896044228741662457902) (lf 10805780629) (lf 10805780629)) (node (lf 98531217785703672605851654) (lf 6493920523659648335884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9003056068993060733092) (lf 3375437)) (node (node (lf 11208532131) (lf 123158993305676) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301381) (lf 6789077440436839301140) (lf 121510062301381) (lf 121510062301381)) (lf 7315693645) (lf 3391869))) (node (node (node (lf 1646725) (lf 15033491552) (lf 1646725) (lf 1646725)) (node (lf 792729753094504590) (lf 1022425976460066828) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1761367) (lf 127554087092256) (lf 1761367) (lf 1761367)) (lf 2089207)) (node (node (lf 14027071633) (lf 1026940568519524380) (lf 14027071633) (lf 14027071633)) (node (lf 1126002723126591642) (lf 15235055652) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321431) (lf 15570108478) (lf 15101321431) (lf 15101321431)) (lf 3326231)) (node (node (lf 14698373275) (lf 117659421818926) (lf 14698373275) (lf 14698373275)) (node (lf 5436416071) (lf 90169349013516) (lf 5436416071) (lf 5436416071)) (lf 1908841) (lf 3539285)) (node (node (lf 10847144907794660253702) (lf 9298140911126400680014) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100949364581849158054887438) (lf 90169885884436) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8523735143) (lf 95666437472284)))) (node (node (node (node (lf 1204357) (lf 1089580) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 131955757547606) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434573) (lf 14899380244) (lf 62127843434573) (lf 62127843434573)) (lf 62129454063665)) (node (node (lf 13624270987) (lf 17046683653) (lf 13624270987) (lf 13624270987)) (node (lf 1532083) (lf 1022425976996937748) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 14899511332) (lf 1777753) (lf 1777753)) (lf 139104127525053)) (node (node (lf 83572884127876) (lf 963872580610506796) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416589985) (lf 15235317828) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212065) (lf 1818844) (lf 123710025212065) (lf 123710025212065)) (lf 3522861)) (node (node (lf 14966595727) (lf 113262180548666) (lf 14966595727) (lf 14966595727)) (node (lf 5302231115) (lf 990874390923231246) (lf 5302231115) (lf 5302231115)) (lf 892971) (lf 3539301))) (node (node (node (lf 303109) (lf 1135009369605242938) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 9372081016405773746266) (lf 12550791339) (lf 12550791339)) (node (lf 132505178595473) (lf 96767358402586) (lf 132505178595473) (lf 132505178595473)) (lf 974931)) (node (node (lf 1171471) (lf 963872580610506780) (lf 1171471) (lf 1171471)) (node (lf 12416606375) (lf 15234940950) (lf 12416606375) (lf 12416606375)) (node (lf 1558312547387064394) (lf 108863462883376) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 140204511707358)) (node (node (lf 1677910037) (lf 14630469676) (lf 1677910037) (lf 1677910037)) (node (lf 6778626117) (lf 14496325720) (lf 6778626117) (lf 6778626117)) (lf 1859779) (lf 3473723)) (node (node (lf 1297089471455658008) (lf 9298239979323086733370) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 44535388921869) (lf 8560136005003482988558) (lf 44535388921869) (lf 44535388921869)) (lf 1958059) (lf 3506545))) (node (node (node (lf 335879) (lf 1144031962157006934) (lf 335879) (lf 335879)) (node (lf 26941189316623) (lf 139653412798566) (lf 26941189316623) (lf 26941189316623)) (node (lf 745555) (lf 999902482107170848) (lf 745555) (lf 745555)) (lf 1859795)) (node (node (lf 5435957261) (lf 1026933971449659420) (lf 5435957261) (lf 5435957261)) (node (lf 34638576115755) (lf 1022435873407041568) (lf 34638576115755) (lf 34638576115755)) (node (lf 1135030266232520908) (lf 12616974396) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3195149)) (node (node (lf 14563942553) (lf 9371783754641110941742) (lf 14563942553) (lf 14563942553)) (node (lf 127008023060679) (lf 5682272791614206427148) (lf 127008023060679) (lf 127008023060679)) (lf 108203214782563847118798918) (lf 3359055)) (node (node (lf 1351717) (lf 131955086458956) (lf 1351717) (lf 1351717)) (node (lf 130306960629957) (lf 999883789603913748) (lf 130306960629957) (lf 130306960629957)) (lf 7315497005) (lf 3506557))) (node (node (node (lf 1384601) (lf 1080989263820882020) (lf 1384601) (lf 1384601)) (node (lf 1071952929991475342) (lf 124809469067276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748167) (lf 8560081973902582349860) (lf 119311441748167) (lf 119311441748167)) (lf 1024123)) (node (node (lf 1543675923) (lf 1080987063388209180) (lf 1543675923) (lf 1543675923)) (node (lf 8389107771) (lf 1044959919260631078) (lf 8389107771) (lf 8389107771)) (node (lf 122610245099727) (lf 118760409858116) (lf 122610245099727) (lf 122610245099727)) (lf 3277083)) (node (node (lf 33537319477275) (lf 9298140893534214635566) (lf 33537319477275) (lf 33537319477275)) (node (lf 5973286981) (lf 990895281510252556) (lf 5973286981) (lf 5973286981)) (lf 62129454227529) (lf 3359067)) (node (node (lf 15503532199) (lf 126457662455886) (lf 15503532199) (lf 15503532199)) (node (lf 122609573945543) (lf 101165002326036) (lf 122609573945543) (lf 122609573945543)) (lf 8523735087) (lf 119855693643804)))) (node (node (node (node (lf 1204359) (lf 963865986829303854) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 139652339056726) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434513) (lf 90170020102166) (lf 62127843434513) (lf 62127843434513)) (lf 132507192074417)) (node (node (lf 1155085) (lf 102258474057756) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 122055723606036) (lf 12550824083) (lf 12550824083)) (node (lf 6510288969) (lf 8560081975002093977638) (lf 6510288969) (lf 6510288969)) (lf 1139548160517701820)) (node (node (lf 1237015) (lf 12482723884) (lf 1237015) (lf 1237015)) (node (lf 12349472928) (lf 1044959921408114758) (lf 12349472928) (lf 12349472928)) (lf 123709890961617) (lf 3211569)) (node (node (lf 14966513807) (lf 8855401027962940342330) (lf 14966513807) (lf 14966513807)) (node (lf 6107521091) (lf 87970459942926) (lf 6107521091) (lf 6107521091)) (lf 811083) (lf 3506535))) (node (node (node (lf 1351813) (lf 13691297868) (lf 1351813) (lf 1351813)) (node (lf 837765199679471754) (lf 138553498501216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556881) (lf 10335272986) (lf 123709085556881) (lf 123709085556881)) (lf 679987)) (node (node (lf 13892722831) (lf 12482723868) (lf 13892722831) (lf 13892722831)) (node (lf 135252279705766) (lf 1022425977399590938) (lf 135252279705766) (lf 135252279705766)) (node (lf 122610379350171) (lf 14899609648) (lf 122610379350171) (lf 122610379350171)) (lf 3260675)) (node (node (lf 2214797333) (lf 15435874348) (lf 2214797333) (lf 2214797333)) (node (lf 8412634141899923931268) (lf 1859806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13134568226422340206660) (lf 3277119)) (node (node (lf 1319065) (lf 7896134317226884448332) (lf 1319065) (lf 1319065)) (node (lf 12248998395249496195084) (lf 107761669537806) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1663147) (lf 3473779))) (node (node (node (lf 79791760605869320014184452) (lf 14630821978) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1022395190134030348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 7674737335355692335136) (lf 14430134419) (lf 14430134419)) (lf 16980549861)) (node (node (lf 9731956877) (lf 1135020364117164060) (lf 9731956877) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 1022408385884373028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553297944780) (lf 990910677894496316) (lf 138553297944780) (lf 138553297944780)) (lf 3244303)) (node (node (lf 50031738724379) (lf 8486421103894734667822) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023109831) (lf 84671790792716) (lf 127008023109831) (lf 127008023109831)) (lf 131407277777063) (lf 3244369)) (node (node (lf 92370051022980) (lf 8412679181188222074958) (lf 92370051022980) (lf 92370051022980)) (node (lf 8117504253868195217548) (lf 7969714097152671875092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980484325) (lf 3408255))) (node (node (node (lf 1138699) (lf 1144039658604183652) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795094032) (lf 1022405085873045518) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415303) (lf 101166076067876) (lf 135804250415303) (lf 135804250415303)) (lf 2072827)) (node (node (lf 10403094675) (lf 1135032458745249820) (lf 10403094675) (lf 10403094675)) (node (lf 4094009373) (lf 1044959919931719728) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 122060556255302) (lf 17114587355) (lf 17114587355)) (lf 3178785)) (node (node (lf 18143888187405) (lf 126455514972206) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047159881) (lf 107761535320076) (lf 7047159881) (lf 7047159881)) (lf 128108608659625) (lf 3490139)) (node (node (lf 15503581351) (lf 138552290541646) (lf 15503581351) (lf 15503581351)) (node (lf 131405666967695) (lf 103364025614356) (lf 131405666967695) (lf 131405666967695)) (lf 16175194319) (lf 1089564)))) (node (node (node (node (lf 1597579) (lf 11677319173) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 125358956118106) (lf 12416589993) (lf 12416589993)) (node (lf 101553901283135817486237712) (lf 114359276273686) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132506789224625)) (node (node (lf 42334217805837) (lf 131948911886364) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094107685) (lf 1022401787874983958) (lf 4094107685) (lf 4094107685)) (node (lf 123709622509721) (lf 11140579366) (lf 123709622509721) (lf 123709622509721)) (lf 1720444884832141422)) (node (node (lf 1253527) (lf 981897974504865836) (lf 1253527) (lf 1253527)) (node (lf 13356277955) (lf 124809469624400) (lf 13356277955) (lf 13356277955)) (lf 1013431976714764448) (lf 3424565)) (node (node (lf 122056529363086) (lf 8855419042361449857082) (lf 122056529363086) (lf 122056529363086)) (node (lf 13758980235) (lf 8560036925811680657422) (lf 13758980235) (lf 13758980235)) (lf 1958125) (lf 3391851))) (node (node (node (lf 319495) (lf 981902375571374166) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 131956697071716) (lf 33538393350157) (lf 33538393350157)) (node (lf 8855446076609906966728) (lf 127553684439066) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2007251)) (node (node (lf 7600842263877932630150) (lf 1008918473160097820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135251876954262) (lf 1044959918455324698) (lf 135251876954262) (lf 135251876954262)) (node (lf 9224371956933029675162) (lf 990900782021263416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3383707)) (node (node (lf 5972959257) (lf 16912449580) (lf 5972959257) (lf 5972959257)) (node (lf 1630279) (lf 6493893502061884063756) (lf 1630279) (lf 1630279)) (lf 134705543946405) (lf 3195205)) (node (node (lf 1843361) (lf 117661435084876) (lf 1843361) (lf 1843361)) (node (lf 114912724082885) (lf 14765113358) (lf 114912724082885) (lf 114912724082885)) (lf 8389533805) (lf 3449251))) (node (node (node (lf 1646727) (lf 1144034161180262490) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 1022405085738827788) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973254165) (lf 118757993938976) (lf 5973254165) (lf 5973254165)) (lf 8523800663)) (node (node (lf 10805715085) (lf 1035945568885194780) (lf 10805715085) (lf 10805715085)) (node (lf 1126003273486450858) (lf 1022431475628900388) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862875) (lf 127555966140476) (lf 140202833862875) (lf 140202833862875)) (lf 3211543)) (node (node (lf 12550627475) (lf 113261375242286) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093574) (lf 999887087601975308) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 9076870068535266394310) (lf 3391829)) (node (node (lf 125355601207428) (lf 9298122896727891165262) (lf 125355601207428) (lf 125355601207428)) (node (lf 8707854109071898083468) (lf 6936714443421567451156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584211047) (lf 3539327))) (node (node (node (lf 1812062219) (lf 15436128358) (lf 1812062219) (lf 1812062219)) (node (lf 16174686383) (lf 1044959917650018318) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068487) (lf 11006361636) (lf 135804653068487) (lf 135804653068487)) (lf 2072701)) (node (node (lf 14161207443) (lf 1144046255204073500) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 1022435875017654328) (lf 16980091067) (lf 16980091067)) (node (lf 17114587343) (lf 999917878491414608) (lf 17114587343) (lf 17114587343)) (lf 3162407)) (node (node (lf 10478020867438799962132) (lf 139649654702126) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15638012103) (lf 122060555780108) (lf 15638012103) (lf 15638012103)) (lf 1080992019110461640) (lf 3408225)) (node (node (lf 3288670247) (lf 9298140915524447191126) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092566125297862) (lf 108861583835156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040911023) (lf 139646903238684))))) (node (node (node (node (node (lf 548875) (lf 119855693643820) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 126458199326806) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092016033906830) (lf 118757188632596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385)) (node (node (lf 13624254603) (lf 1144046255673950320) (lf 13624254603) (lf 13624254603)) (node (lf 483379) (lf 1022407285298987028) (lf 483379) (lf 483379)) (node (lf 9076770979996205891734) (lf 118758262374436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1711436586065690684)) (node (node (lf 1946361877) (lf 11677319212) (lf 1946361877) (lf 1946361877)) (node (lf 12685090993) (lf 1044959920737026108) (lf 12685090993) (lf 12685090993)) (node (lf 193520556703776) (lf 14765719640) (lf 193520556703776) (lf 193520556703776)) (lf 3440941)) (node (node (lf 14966595739) (lf 9298077849736501100602) (lf 14966595739) (lf 14966595739)) (node (lf 15638077641) (lf 8559955861018387841038) (lf 15638077641) (lf 15638077641)) (lf 1080992018976014504) (lf 3424613))) (node (node (node (lf 1089541) (lf 1026922978548154426) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 9372026973210245202010) (lf 3959791659) (lf 3959791659)) (node (lf 123709085573321) (lf 999887088541499418) (lf 123709085573321) (lf 123709085573321)) (lf 1085498367650955440)) (node (node (lf 918813498284261508) (lf 1135002771930857500) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387141674337452052) (lf 1022435872735952918) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1008925627905540248) (lf 103365904662576) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148555360443678942)) (node (node (lf 14429642899) (lf 14362001452) (lf 14429642899) (lf 14429642899)) (node (lf 8338874188302428700867) (lf 122060287008856) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 843875) (lf 3309881)) (node (node (lf 53328528777233) (lf 9298185936127558189114) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698504331) (lf 96766553096206) (lf 14698504331) (lf 14698504331)) (lf 1958115) (lf 3408241))) (node (node (node (lf 1630343) (lf 14362386518) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 9298240003512342544486) (lf 1433647) (lf 1433647)) (node (lf 8855446076609772716176) (lf 96767761055776) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2023603)) (node (node (lf 5435957263) (lf 1144026463994478620) (lf 5435957263) (lf 5435957263)) (node (lf 1531963) (lf 1022420480244023328) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 14765457464) (lf 139103322218715) (lf 139103322218715)) (lf 3293449)) (node (node (lf 12416393365) (lf 8855274920576303972398) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821732469624815622) (lf 990873291277369356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9003074083391570215076) (lf 3440973)) (node (node (lf 11476967587) (lf 125358016593996) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 7969669061156398088212) (lf 114912724033677) (lf 114912724033677)) (lf 7315693613) (lf 3416479))) (node (node (node (lf 1253521) (lf 1144037459580928096) (lf 1253521) (lf 1253521)) (node (lf 1071953480082866342) (lf 1022431474018287628) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 48934106488855) (lf 91270471270436) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 14027202705) (lf 1080983764853276700) (lf 14027202705) (lf 14027202705)) (node (lf 1548349) (lf 1022425978204897318) (lf 1548349) (lf 1548349)) (node (lf 140202833862863) (lf 7674737355146901635140) (lf 140202833862863) (lf 140202833862863)) (lf 3162395)) (node (node (lf 981886983751221386) (lf 9298122879135705120814) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973286983) (lf 7674638245168773726220) (lf 5973286983) (lf 5973286983)) (lf 62129454243941) (lf 3408215)) (node (node (lf 11342766243) (lf 9371927887421373104206) (lf 11342766243) (lf 11342766243)) (node (lf 12322920481182758551566) (lf 7674638249566820237332) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7449927759) (lf 95666571690012)))) (node (node (node (node (lf 1335429) (lf 138547391594540) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 9298239994716249522262) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412361) (lf 127553281785876) (lf 53331750412361) (lf 53331750412361)) (lf 13577312605488510992464)) (node (node (lf 11476885643) (lf 17046741118) (lf 11476885643) (lf 11476885643)) (node (lf 1466531) (lf 1022431474555158548) (lf 1466531) (lf 1466531)) (node (lf 6510288983) (lf 127554355527716) (lf 6510288983) (lf 6510288983)) (lf 1139548161054703836)) (node (node (lf 83572884127876) (lf 981886979388424236) (lf 83572884127876) (lf 83572884127876)) (node (lf 12617973936) (lf 1022431477910601798) (lf 12617973936) (lf 12617973936)) (node (lf 123710025179345) (lf 15571058792) (lf 123710025179345) (lf 123710025179345)) (lf 3359023)) (node (node (lf 10403111055) (lf 9298086856935755857978) (lf 10403111055) (lf 10403111055)) (node (lf 6107537483) (lf 82472901722126) (lf 6107537483) (lf 6107537483)) (lf 909411) (lf 3408231))) (node (node (node (lf 565253) (lf 1135009369739460666) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 125359358771296) (lf 11745452171) (lf 11745452171)) (node (lf 123709085556937) (lf 101165404979226) (lf 123709085556937) (lf 123709085556937)) (lf 974899)) (node (node (lf 9961448974183116652550) (lf 981886979388424220) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12416508055) (lf 1022405086678351898) (lf 12416508055) (lf 12416508055)) (node (lf 1558312547387064346) (lf 114361021104176) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 1148555360443678942)) (node (node (lf 2214797335) (lf 1144034160575987756) (lf 2214797335) (lf 2214797335)) (node (lf 97926681079912863791333380) (lf 15235481688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859747) (lf 3506491)) (node (node (lf 1297089471455658000) (lf 138550948364346) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 42336231399437) (lf 103363622961166) (lf 42336231399437) (lf 42336231399437)) (lf 1859787) (lf 3539313))) (node (node (node (lf 204817) (lf 1026940570734198874) (lf 204817) (lf 204817)) (node (lf 34637904994319) (lf 138554572243056) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 103364830920736) (lf 6107619411) (lf 6107619411)) (lf 1859763)) (node (node (lf 3288604689) (lf 1035941170838618140) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 124809335013408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123160135155916) (lf 107764756545596) (lf 123160135155916) (lf 123160135155916)) (lf 3244301)) (node (node (lf 14564139161) (lf 7600977388355065577518) (lf 14564139161) (lf 14564139161)) (node (lf 118211393151171) (lf 82472767504396) (lf 118211393151171) (lf 118211393151171)) (lf 108203214782563847118798886) (lf 3408207)) (node (node (lf 3020202019) (lf 138552156323916) (lf 3020202019) (lf 3020202019)) (node (lf 121509793800333) (lf 84672327663636) (lf 121509793800333) (lf 121509793800333)) (lf 16175177957) (lf 3539325))) (node (node (node (lf 1646745) (lf 1080989263955099748) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 1044959917515800588) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 96768029491236) (lf 122610110881991) (lf 122610110881991)) (lf 1040507)) (node (node (lf 1812111379) (lf 15033171996) (lf 1812111379) (lf 1812111379)) (node (lf 33539064438813) (lf 15235072038) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612375) (lf 14765555780) (lf 140202699612375) (lf 140202699612375)) (lf 3375389)) (node (node (lf 15944730714125) (lf 123156980039726) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047028805) (lf 999902480764993548) (lf 7047028805) (lf 7047028805)) (lf 13282128667113555558440) (lf 3391835)) (node (node (lf 11745419427) (lf 9371981930616901648462) (lf 11745419427) (lf 11745419427)) (node (lf 114912858267791) (lf 7969840197942238478356) (lf 114912858267791) (lf 114912858267791)) (lf 7449731119) (lf 125353251864604)))) (node (node (node (node (lf 1597575) (lf 981880385338818606) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 9372081014206750490710) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 96767089967126) (lf 62128917192781) (lf 62128917192781)) (lf 132507191877809)) (node (node (lf 24740957888523) (lf 112155286667292) (lf 24740957888523) (lf 24740957888523)) (node (lf 4094058533) (lf 124809469132820) (lf 4094058533) (lf 4094058533)) (node (lf 6510288921) (lf 96768163708966) (lf 6510288921) (lf 6510288921)) (lf 9335178535360133824700)) (node (node (lf 1252013892092182534) (lf 1135009369000722476) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103366442483872) (lf 15235334214) (lf 103366442483872) (lf 103366442483872)) (lf 123709890961569) (lf 3244337)) (node (node (lf 87971266216078) (lf 117660227125306) (lf 87971266216078) (lf 87971266216078)) (node (lf 13893214411) (lf 8560027918612425900046) (lf 13893214411) (lf 13893214411)) (lf 811051) (lf 3178857))) (node (node (node (lf 1613957) (lf 1144026464464650316) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 139653010145376) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579089) (lf 114359544709146) (lf 132505178579089) (lf 132505178579089)) (lf 13651140118577370775602)) (node (node (lf 11745222795) (lf 1135009369000722460) (lf 11745222795) (lf 11745222795)) (node (lf 135252279705750) (lf 1022431474957811738) (lf 135252279705750) (lf 135252279705750)) (node (lf 121510733439131) (lf 127555160834096) (lf 121510733439131) (lf 121510733439131)) (lf 3416479)) (node (node (lf 3825410069) (lf 1144040757645852716) (lf 3825410069) (lf 3825410069)) (node (lf 1026930679425286276) (lf 15571116136) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13134568226422340206628) (lf 3309887)) (node (node (lf 15100813465) (lf 8043708269816829296716) (lf 15100813465) (lf 15100813465)) (node (lf 12249124497688531386380) (lf 108861181181966) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 9224444023323630321834) (lf 3506547))) (node (node (node (lf 1187975) (lf 14630838362) (lf 1187975) (lf 1187975)) (node (lf 91277957880799342247591950) (lf 1022398488668962828) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698569923) (lf 108862389141536) (lf 14698569923) (lf 14698569923)) (lf 16913440996)) (node (node (lf 10805715087) (lf 1144027563506122780) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 1022413883442593828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553499295948) (lf 118759872987196) (lf 138553499295948) (lf 138553499295948)) (lf 3260687)) (node (node (lf 50031738707979) (lf 7896134300734210031662) (lf 50031738707979) (lf 50031738707979)) (node (lf 7896134315035445444742) (lf 6493974566855176880140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 128108608413863) (lf 3260753)) (node (node (lf 1026913085091496068) (lf 8486466157483194499150) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707800064226900869260) (lf 990879888884105236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906676941) (lf 3441023))) (node (node (node (lf 1006739467) (lf 1144039658738401380) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 1022407284896333838) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 7969840206738331500580) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 12013707411) (lf 1144039658134208540) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 11811971120) (lf 8389107757) (lf 8389107757)) (node (lf 140202699579599) (lf 14765572166) (lf 140202699579599) (lf 140202699579599)) (lf 3211553)) (node (node (lf 33537319477269) (lf 9298194936729743179822) (lf 33537319477269) (lf 33537319477269)) (node (lf 13490512069) (lf 108861046964236) (lf 13490512069) (lf 13490512069)) (lf 132506789404873) (lf 3539291)) (node (node (lf 8486285992611741450374) (lf 139651802185806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609439695047) (lf 9932619796) (lf 122609439695047) (lf 122609439695047)) (lf 16175194287) (lf 229383)))) (node (node (node (node (lf 1335443) (lf 11678031918) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 9371972930014716657754) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461164236816) (lf 118757322850326) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1085498367919587536)) (node (node (lf 80999653353768227677749252) (lf 360476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094107669) (lf 1022407285433204758) (lf 4094107669) (lf 4094107669)) (node (lf 123159866687688) (lf 127554489745446) (lf 123159866687688) (lf 123159866687688)) (lf 14093884496544902529086)) (node (node (lf 14429659287) (lf 13825065004) (lf 14429659287) (lf 14429659287)) (node (lf 13624713411) (lf 1044959922079203408) (lf 13624713411) (lf 13624713411)) (lf 1013431976714698912) (lf 3473717)) (node (node (lf 122056529330318) (lf 119859250413626) (lf 122056529330318) (lf 122056529330318)) (node (lf 13893198019) (lf 91268994875406) (lf 13893198019) (lf 13893198019)) (lf 1941731) (lf 3457387))) (node (node (node (lf 581639) (lf 1026938371710943318) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 9298240002412830916708) (lf 33538124849165) (lf 33538124849165)) (node (lf 8265082710607389065360) (lf 990882088712699936) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007219)) (node (node (lf 1187857) (lf 1026932871938015260) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 15234973722) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 990906279579484216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178761)) (node (node (lf 5973155865) (lf 17046683692) (lf 5973155865) (lf 5973155865)) (node (lf 56630151012419) (lf 7674485122781442850828) (lf 56630151012419) (lf 56630151012419)) (lf 9003074085041039229124) (lf 3162439)) (node (node (lf 15100813465) (lf 9298122895628379537484) (lf 15100813465) (lf 15100813465)) (node (lf 114912724082829) (lf 14899331086) (lf 114912724082829) (lf 114912724082829)) (lf 7584194637) (lf 3187075))) (node (node (node (lf 1187973) (lf 15033171973) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 1022407284762116108) (lf 97318524477583) (lf 97318524477583)) (node (lf 186922882973764) (lf 122060555943968) (lf 186922882973764) (lf 186922882973764)) (lf 7986798679)) (node (node (lf 11879456909) (lf 1080981565829988380) (lf 11879456909) (lf 11879456909)) (node (lf 1126003273486450842) (lf 1022435873675477028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321435) (lf 122059078811710) (lf 15101321435) (lf 15101321435)) (lf 3227927)) (node (node (lf 14698111123) (lf 9298086850338686091310) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 87970325725196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9076870068535266394278) (lf 3424597)) (node (node (lf 1368103) (lf 9371909873022863589454) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 7969732111551181389844) (lf 1695823) (lf 1695823)) (lf 8523751535) (lf 1105925))) (node (node (node (lf 2885804043) (lf 15436144742) (lf 2885804043) (lf 2885804043)) (node (lf 132503030849681) (lf 15234875406) (lf 132503030849681) (lf 132503030849681)) (node (lf 122609976533143) (lf 107763145932836) (lf 122609976533143) (lf 122609976533143)) (lf 208915598884972)) (node (node (lf 12013756563) (lf 16912449564) (lf 12013756563) (lf 12013756563)) (node (lf 16912982202) (lf 1044959920468590648) (lf 16912982202) (lf 16912982202)) (node (lf 9371954918371161194702) (lf 118761215164496) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211559)) (node (node (lf 10478020865789331144716) (lf 7600977394952135344186) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14027399365) (lf 14765096972) (lf 14027399365) (lf 14027399365)) (lf 1080992019110461608) (lf 3473761)) (node (node (lf 3825541159) (lf 9371927891819419615318) (lf 3825541159) (lf 3825541159)) (node (lf 8191291231262545068174) (lf 990906277163565076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718415) (lf 95666437472300))))))
set_option maxRecDepth 524288 in
private def p24168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52c7234e598356393672686de9caf0bb448c4e558df206ca6c7c0ed02311c5e13a82c10e461c5a366cd8f0d99394e21d80729ca3010c02282bc8f671ef43d986369c9f1bd4368c7bf0da139363dd86f89c971f043664e49829a391e07180729c8b1b0c3dd875490ef21d443b80729c87036c0394e41829e01ca71fc283050201ca71ec5f704d119fe33f8d1e9c77114419283569c730a541498dd89aeb19dc6ba47318e621cec3bb4e378cee19842fc86a89c2716942d0859d1c261aa23a7c5e1081a166c3a783e29c6b039c0394d738ce605546b94e338e761cc23c9c7ab0f2538c624f8e2f891e34223e8c7d10e521a7e337869f0c5e0b3a716cd650f8538ae308826f04cd1ab62d0859d0d5938a633d86910c7e0b72349c2fd0d25389e3e3877c9c4b1f0c3a6c7d30e99369e2938da69c47196c2f2869c9c4316bc32684c09c3f08b46e64e1d8682153270dc22d1a4d38662e886909abb173404e8d5c9bbb0a342d44d4f8846100268dc38300e51e7633d879d05c6346c14982951bb91a4e33d86930d2a18fc6a746e78f7e1b9a68cc6fb0d8b1b1402a479d8cf616d411882331a311c8e3dd87228e9f1e743e3874e8e4f1de43934e178aae160a70ac6bd0d39384e32382dc9c23177c34e4e0f8bee18923cfc79f0b35383626386930c7a12ea353c6630d4d382e1a08cf89bb719ec3288293052a376c26146b78d6e1f12704c40d0c2536961468db28d7b1f4435e87c31b49381e33d822d05c138166ec85b69ba302ec2014d9d8ce21dbc6e88d9d0ed9380e3e9876c9ba319c425884af0b223742351c66f0d4538061aa8d149bff17ac35147818be61ab23b7c66d0fa21f5435e86b70f861dbc6ff46bb8d761e02696c67b1a5937fe258867f8b1619fa6fec23302c23732693c2fd1a6d1a1633d8d268947172c342449f893e01bc2514dfb8cf60b926fcc12903351c3e6ca870e8aff19ec2bf4df78cf605946e54df58cd604a415e44898252120e2448645090537ce1d1839f004937c6337867f1b6237be337865b0bca1a7a2a8c5270aa137b629585fb06aa199c2b14deb8b921a226f4c52b0a5e07da0dfc1bf058a0c423cdc6bd0f36166a343c6870b361f0c3e9879a8e171d2c3c1870a9bcf09f418947758d761dd26f2c5cb1bc719bc33f8de18f861af43b687d11a89377e3e3876e9bbb0e9c6edc3a5004937661ce83990049375e34e844388861dba6eac3911a3d374e6d487d69ba318b434e4dcf8a5a14bc0124dcd8cf60a341724dcb88a213c42614dc98cba1a726e3c7cb0e931eac3a44dc58996176434a4dc38b8210341c6809d076d370630887a78f8a1f1c3d34d9d8d7a36726dfc5df1b7b19bc34f4db78a5219542ea854098a331445fb817516e51a1634287c30d7a36da6ddc0bb1b7308b41344db78fa21a726dac1bd062936ce3358129056d36c66ca87d09b5f0adc6d6c651091536ae14682fd0b5136a63de879084ab089413882549b4f0d042a84d558b361dcc3d5879e8b5316b42d482dc8d4b35543524da58ce21a0a124c58d0b32184c12483e69b4716f46d0c66d0cfd367e228866b09e204a4245469d8cde1a726cec7c30cfd366e25683b71b331db43e987449b2f1db46cac7d30f851c463d587109b270b0402a87250d8b1e9436240fd8522194c07e82b69b230c741ac41d7806a083c0eb4d8f8f821bda6c6c4510979362e06481a881f303e407b8652822700cc0894d158cd234526c4c46b08e2194a62ac36706e231526c3c52b0ab216da0ebc1c503ad36160238323072e0d5a1fbc3f71b0a0d741ad83ed063a0f4a6c2c37706f20f4a1fbc3f71a25360e0a783891afd36061cb85b69aff01141098072821b03d40864d7d81ea051c0864d7b873616da23ec47d08f6194a6bcc37907da1112632c04706fa01ca052cc650c1a316a001c031014900060038003000201541a186bf0e7f1efc39f442f885e01ca6bbc6bd0f861a1a6bac6010d5135ce16a863509651ae60e982f50d7135c633a85d50caa1a426b7c38700e51d1e07981108d730cb404e85250a721e1c35c87070e8e34c42cc83b89adb019c2504d6b8e96166c35d87a088d3112c24784689ad3180c2034d6782be058c0124d2588a219e469284c3074a0d626b2c7d30e51079e14782c303ce0ad26b1c1b5023a067a6b0c40b1a0535066a0850488871adc3ea443d887a01ac2214d5f825206826aec40b071a0eda6adc2fd1a51345e68b84c29ab3102c283472b8cde1cac39786b70d761f543ba869d0b2212c2698c5cd1a61355e33783010bda08a43518d559a6a0b4a695c5250b8e34aa6a9c28d1aa319ec17e86911a9f169416e4d4d891e141229fc5290a7d352e36f87bb0da9352633586529a8f19e41cd84c09a8b19bc2f583910d3a18b42564d4385ea074c0858bdc9a8334743bd4d3f8cea1a4a69ec67908a213b41d084ba9a7719e422884ed0742130a69cc5cb05ee1a0269bc67b051a0b7269ac7d51a671f1c3954d31813a0912697c287059d34b6146822d05b934ae0e985388b1319bc3b6876f0d7a1adc3e187d50cfe162434e4d298cf60594693c28d05bd34961d084510985348e2cd87d50f8e1e72690c6770d59347e338844d095934763e987d09a37130432882e29a33130468bc45708b2009268ac52b0bfa07d42b14d1386460d7a2bfc6650d5d15f62be80710afd) (q (ReplayFast.packedGroup 6 0x1c4780c06d09513bfe39086368b5318e431f85a90d513bf603583349df7019c2234ef98bae0cda77bc58b1b413bd61138ef3850e0b52778c22705a5391611382d4883b391420e4eef8faa1adc6d04eed810a000a775c44d0b1136561cd8d949dd30d541fe4ee786420cca771c6610cff17e435745898cfe162425687d51dc53b9668e84ad1dc7164434e4ee18eea12ba76fcdb10d013b760e481d49db7042c17c84630d023b663b187cc9daf0c741ab445f8b8a123c225832d08be0ecc3a487609d63132c7584ed58712157262bcc5b18ae0f845ca4ed39bbe12b2768c2f90d013b3e2ea86550d1d3b36116826c9d6717547594687871a1a1a765c42b0a413b2611085849d8f08043614ec5828e043a761c22d05b91c6675e84b081f303e408746c18d821c6413a4d178b8a345a760c4210996147a75fc7d51bbe1efa75ecd970d013aee2e586808cff377c35b867e9d731ac43694eb782323ad636d86b49d67195429f4eb18bb21a3a757c5a30d1d3ab6210839707f909ee13d827700e53aae3008d209d5317246d04ea78bb213243474ea59b2e1a0a732c2291cc93a8e17e8d709c1b17247068ea19b2e3682748c3a1098e12ea732c2f30d0238b671682d29c8f17643484e1d8bfe1a9a706c44f1b370e3c2564d95898a12ea273c5ff09ce1aba343c66d04520bcc3434581843e16026c7c391095935ce3af87709a5f1364692c4510975345e19685348fa7087c2c247c7844a1e1a1ffc5ab07fd1f0618e835a8f7f0e3c68f474f871a1d3a124c5ef04911ef63388d9a894719b425147bb871e35ca33fc66d0cfd1ee633c8d168f6f197c70e47b58cf238321fbc04707ed1ec60238d248f57149c74842e58cf60b923d4c6731a5d1e9601d8d8e8f3f149c7324799843a391a3c1c66f1b2909562f1825485a719cc16945358a4a14d22a6c5270a990cbe017832e813f00a404f40a180520282051c0290145046601d8118823700ec08d41178076045a057c039015d02c601c80b083c700f40f141e1807a07820f2c03d03c90d1601f8344868f00fc1a34343807e0d0a350c66f0d41153e293854e8ebb1f1c3ae46c98fa61b22004c7a500111c063d287008eaf1e943cc46d78f4a1b5a3a0c7a50ead1cee3d287408d671eec35946df8f761b7a390c73b0e411c3639d870c8de71cec37947638f061d8a3a5c7830e951bc63c186f08f0f1eac3cf47798f561ea238ec7bd0e391d7e3de875e8eb31ef43c347398e721d623a1c7390e851cde3bc87368e331de438c47038ef21c0a358c7c10d611cf63e0873c8dd31f0437447338f7e1cca37ec7bf0df918de3dc86368f471edc31b47a18f6a18da364c7b10c6d166e3d1859a8d8f1e842cd40558d920152360c6c700a91afe36080548d6b1afc02a40098d6a0022359c6b300111ac635880088d4b0c042f6866f02aa08a43524e8d8fba36f26ffc66f1bfd0b3e33982ce85af19cc16b42d18ce60b4216ac67305a912c633884b0895b19c425644af8ce212ba259c671096514de29285368a73149429c46b98b9a1ae2191c047064539b62968e8c8cef19dc7364e6b8a5639aa604c42318113a262e98e889c77011c71d47818cee1e0270cc6751c311a9e33b86a69d3f037c0014d91808e36426ddc6031b75371633a8dc49d3b17ac6e44dcb8cf2372a6c6c6791b1935f60198d7c821b00cc08641f7808a07da1adc04706b50d7e023835e86b3011c1ac4357808e0d5a1aec04706b9344e0238d128d5719dc35546a98cee1aa2357c6770d5d12fe33c84be897b19e425e44c38cf2130a25dc6790975130633c84c0815300c405440a78062029a0e5c52f03950c9e2968326822300cc08840bd808202f22b1c52b0ac51d1e0198746815700c4055410f8066043a2a0c5290a81151629485448ac314ac2b0455f8a56157a2aec52b0ab9075601a81d483bb00d40ee41d9806a07620edc03503b50cd601b8334866700dc1994339806e0ce219bc037066d0cee01b833a85bb19ec16e42df8cf60b7a170c67b05c10b8e33d82e29a7319b469c45438a52150a2a3c5290a8d1a5e33a86968d2b19d434a46918cea1a42347c6750d1d28b63368a2c9c4319e47104de9808a37a274dc23d04722d9274cc08d0b6d3a5e329810301253a56229845500493a4e6278cd30a06335a049c5b10b5e024c6e74e918bca153a191c32306b132762e381d304812ece1468df4945b19c43378a2c849b2ecc1268c9c9d1f30b40b58b689d1b0dec1c083269d1705a40ba8b50981317d41cb840296fb30240ba8b7c9d1317d421186249d0f17d421686248e5319b43944e858452389e1808e848f8b389c3e24e858bda35de3368d769d07170c340c66d0d013a0638f87098f561c2273fcc7b17ea0a8465c4e7d82de2aba73dc5f50c411a0e33686829a5f08a46974e7997b62d7c0b78c289cef17d421486249ceb17c43104d95889e12ba6bbc6810fa336543e847538f561d4a394cd770e511e263c487ab0e3d39ce3c387bd0e0d2bb60fd8aec85cb09741724e718212364a737c4230c3d39b62f986a89cd717c42af476d8eda1f4c3bd85048f2317dc13e86208ea31e443de87509cd31eac3c44e6789d21482732c5e50a991b0e3dd86c300a9391672280549cc708146c94e618f0e1ef43e44e5f828201ca72ec46f1cb711dc0cf47698ed21b6e3df86da9c8f) (ReplayFast.packedGroup 6 0x418e222843f20c3174c1ed408b8116097405e505f86ee0fec76b4d6f81ce35ba82ec25f03ee006c05e505b80fa02ba82cc4671555415e0448dcea0ab2ae42818ab68edb11343b650538a062bf2828c0c314f5413e54281391599413609680ed022d2bb6321864f057a3944091809295672acc5768ae2a09704f409a8a929f3b3e740d45049819201e404f50478a5214bc7b5504587020cda821c6430c9e1d1c15b4ad58792029a559c20704022b52545ca8b02ee05b45414a8b951605a4559504181920344533503f879e0ce2594c177165140f658f8503165540ee04080bc965305e452b47558eaa106a58ecb1d0a062ca281cca930a062a3a81bc14f206b0dec25450338f0e1cb416a5031a0162cda817c5190d1d40b60a28112a05703d4088502981821b12813c6d1015d409636681aa9f3b3e7437a4b138a5214bc589471b9aca1c6a811c12f0231408601f803b1545407e05a8402a03b35cc230501b961a1174597501982aa405e22784aea02b14a42968336a0272cbc591850315a540461e2837f0669403e321864f056d40365718a9905422bfa805c5290a56402647988fb0ace23e2803c1470225401636183249f03038421f415f82c6057c6e74b1384320762554cb131652119c5544e178eee38cc1684bbf872212c25ddc0e708892ede32a8696976b17fc27e8d208e470df4391404b8076012c5c74a818b3a1694134404b807e2edc025855b1775012e3a38b89007e2edc22e8bb506ee1d1c5c4803f176e0c740254723842a385a29ec31d066d012e025803d173e0abc5d5845d05422ed45cc853d066d012e01f8bb70096156e0a1847705630dec252404d8742100a025c04b172a062c5df404b97760ac401e8b9f0092012c02682af17560b0439183258df206c2158c03d173e00fc5db8a8114fe140c5dc8bbf06f20fb47c0847f06ba0c942ad82b0a00707140ea5001851a19a415b4fff8a8e086c29f4ffd829204327fdc0e501ce0c4a7fcc61b0c2e16da7fbc043008206827fac1651fe3376c7f84ff38736131425f4ff182ca3fbc6fd4ddb8ca2376a7f7c5b5046208cc3dc4535865a14d27f6c5c91b423f4e7e987c29fd70e6c25d4589889e1622775c65d1dd53fa676f869c8c5338fc313c6290b3a189a7f3c5d30866187a3dbc5270f6d3f962f98f309b2f36846cb8d8e8edb1db46c74d1f8f661dc468f4fe38f961de43074ddb89860e9c6ed4fe188ae11640b28dfb046208cc0124fdf846234da7eec3550cce12027edc1f3057139563618e549fb337dc0b285b51bf53bbe2de8eee9faf020c1704fd582ca0b7a7e9cd1d1c453f461cd8dca9f9f0e841fe471589b23652244c4f9091109ce0658273013e392c38a4fcd9b7a164c167445b8202116a7e5c6670ab93f262b885f10c3d396e72d83fe836f06dc24e85209f8f17cc3534fc5857e36d27e1c1d30f4239a429b4fc189c63b8a765c7870f4106ee0dd8eca9f7f39a43b945358a6a0ecc7dec74b0f153eee26e86ae9f73086c0ee4fb787060cea7dac3411d3a1f643a983e29f673af46c74fb18f9a1a227d7c5ff0d513eb62ef85bf082e183a7d5c227059d3ea62b2826f0c213e9e33486529f4b0ca41ed47af8e1a1eba7d1c2ed0d013e860a484a09f3f07cc15a46d98e861b621eec5fd04cd0f562ce85ab07ad0f461ee85a307a90f0e1e883c30b6d078e2a581e29b030cdc19985d71b013e7636d81169f3700a406686b49f3316942da83d88dcb16142e78582880b1d0c37243ff87fe10127cbc0e108893e562ce85ab07b13e4e24789269f2305342534d118c1a34427c7c567065d37062de8dc09f1b0da43614f8b8cca1aaa6d6c66b025236b46fa42bb8cd217f40fa855e85670aec32382b29f13119c08c4f8787de02f27c2c7930f4103fe07f8652839307240ec4f8388ca1282158c2b10ca53e061f6847f06ad3dfe04180a69efb01dc05880a11ef7392c3694f79852200927aecf5d0da91bae078815b02321b7c37546cb80f2027c0ad86e70d951a7e68e8d650d3d3dde327864305713dd63398f711ee71e1c39687d90d3d3dc631586331edf36f469a82ce9edb0e8427984c29ed7085c0ec4dc19b82368268dc0371a353da6338866f14553d9e31782ce9ecb03c408b4f63818a030c6224f6180fa02c27afc0d1018e2e427aec6df022d3d6e33485629eb30dc458f4f579d2a12127aac65109091f061bb87c09ea700dc01883d69ea319ec1468d489e9f052408941cf8512073c1544f4d9b621a0a7a5c48f0216112c2304f4981ba02aa7a3c5fb03e6158a7a2c0d501553d0e2f68dbc9e831a342db4f3f8e3a0a9a79ec10b054d3cee10386c49e730bf43424f3785f63aea797c28d1e5e3cc278bc5c51e2d3cd608584628ddf380c3774f3383ea0af2798c6650d513cbe2d68dfa9e5b073419485469e5717ec33383550ab93ca608588fc9e4f074c29b42d78d42164c31782d69e4b0bb43d44e138bda1a8a2d4c2fd0b52384c3484f238cca35d2790c28f03ed3c7e2c686809e3b074c1524f1b8956134278cc44d095d3c5e196853887d30e442f783e89e2b0b643294f139be616da788c6670ca53c3e21083971dd317ec77445958b2a12b23b3c75d0ecd25ce2f689729e1b199c2af47c78bde1f1a785c23305c13c262b2855e879b0f342db4f0785f21a0a782c6c90f85346668c81a89e07))) (q (ReplayFast.packedGroup 6 0x418c7a951a78ba6108c8a251a582a63c628d1c42323430e5c1eb519f86fe0cea8a9d0d322a53e9604a8fa4a2a3439c1c49150a33b17e42ae519b87020cea6b5cd6b21951abe33186010d5d466632a85d50a8d1abe27d86aea32f00dc01a8546a32b0e443c34103824e115408151938cd20ad28c8c5710575463e321828d1b9a0584728815d1b9d458e0b29162a287450c16a514f898a453a896c4e9225946362fd855ca31719b422591489f5307c47d4432f8a660cba8c4c32d2195461e3018402a30b05946e6512d884244b28c1c38d0f0d1a1e2e485ef0d0d46062f78786a2ff05545df517d808a011c2b1470183c21c04370517b82a6387a8bcc1650afd45de0e281f6a2eb0e341f251739c9e06aa812c079019205ac8125171805600bc231516f8bae150a2bfc28d0afd45262939148a2db103486551578736455a2c8c591096502ce05980e88ec71d8c3d1516b8a4e179c3c3516982aa44cc8b3c73105a545962288652a2c7137c7f9516189ca37e28afd06f051e37d28a6c5e1229945762cc82d4a2b7180c1d085b6a2b3020c0b35091a122146a899c1552265455e21084db0c060ff23d7c7af0c2545560688e58a2a703fc0b3515180da161a8a7c4df1fe610d46b346ef8dde05fa39bc7370dc54536206860ea1d743ac899514b8e8e066a8a4c65f0f653c260ef8f08a28f0e04199513f871e44fa89ac39722690c861908383066545161cb83d8a28718cc3c34d7b8ba635ea8a0c09d0b9a090a89fcd55226544f65f88b6d02ea312a89dc5cd0f0d44e60bd8c4aa26f0e442594e098bc2382289ac42108053fbe7f78ddb05c515fe6fd85ad0afd44ce2269131871e12ca897d075014d1b263648784a25b0e5c6e8512b81be02aa894c59d0b560f4a893c5e30c21449602a87390835448e0238353004944861468db31766447e10981f69dab12941588ed4a23b16ac261511b81c242f21eec1f507b93cce3348f32839717f40f881cb1f72157a88cc043222f01040cf51158b0a1502889c4a50286053c159510f9ffe01c41c1910ea2233944012510f83aa1502886c5c104853fc60b284df1fe1442e2749109817606727ffc5471ffe0752883c5d30bea0e5c60483fd09ee14f41eb4dd18c063742882c22d1bf5166e1c7859b0f0e38cc3b987ba9da737242278ed30fa9440e3ba84b0a203020c05450ff98fa08fc5b94fa98bfa099c7d4855ea1fb02d41ff443588ae0e9425d442f886a10ba819c673206543ee1108586a1f337747984e2b8bfa0aec0fa85651c5543de68a82bb06fa0d5a38ac4510e293f5e2ce86390d511ed634a85a30f692d8604e82f516c1021605480851fad43d617b822504e234e4876cc9d0f9f1c343e74e538872394a86ac1bd06253eae14382e91f5541ee097907aa14f143c86a474f8b7e1d3a3dec38f0f7942862eb90ec9cb303c472c4fa79bd23e9a839c0f121413ed609790a69ee317ac7da458f8b1e3dc2710c3c91c4138760638e1c9f1304cc7c4505d81b241727bec0c11ef9078e10081e28dcb0e2437241b789ca06da0ddc4e9037519fe330867ea093143c8394fc982d641223dbc5e70f6d3d8e2e78fc89e8f19a47a34f5f818e3d8a748c0d31ebd1eae26d8e908f4b196c3d5479f825a1e92389c65b0f3d09d60628275204e1c4a27bc08109ed40ee0a2810c809700e4025453d86ee14f206ac0d5207543ce1c090149daf0ddc76b4d9186ee3642878c603017609b2877c155096143b62b88fc9078a14fa875c73105a943a62218dbc8cff13ec33f50e7871212a2720c21d1c81439610b81d4a1c7087c2c350b1866642c419b50e181c202aa86fc38509493a661bc83ed06b9022e06c80bd01163a6286ec6030801436e09f86c2a1b3037c85e50d781c20f247bf50d588de129a18fc31f066535be10f8d6ea1a7024404785b6a1a30fcc867c0db087d43362fa83970ba616da865c38d076543263d386129ebb0de41ac432581860c92135cf6101e23d72132c26b0b5a0992863c5270bba1e6a5dbc5d5176d43163ee86a29c4319e41e580831c4241d277ccef907b1430e22884ef0975430631f82b6a17f037485ec08300053f863288fe0a177000c1e850b98be2157285bc4c1030e12ea692c4f11a4942d627a86aa8ed71b143b5849882030ccc845831f07f903fe08080fea16701dc85940f781ee36ca859c0c1014142c62eb8540a10f0c6c84350af83860782856c02f06d61b12812d025014142ae1bd80729c3b01f470e50a180520344097803b214142a601f8e5495ab038456a50a782d206aa852c5172147053425450a18d8a427e3708116a13b10141a3509b9eba416a7d3c01f03ee0a447d35099896a134284bc16f211142561c18336a1270f3c0535091829e0e24252508f81ba029a846c0dd0005422e18e83770665422603c80a0a10f0d941a14e59825e396408c5085822e0b04393c7270dc5420e03b80c101613e3601f8f8ca103003400a8072a0ff002c0098072a0fb019c03584a8a0f700ec68c4005800a028283cc2210b0541de2fd855ea0eb021404385b6a0e70e140a18473094141c612980aea0df083c8014e1d87c202c227bc0d50005098e27b8e1c84bb097413185b6a0db008c1a881f6a0d701b403785570b0941a6037810ea0cf00b4099803b06ea3cea832c12f01e2396408b4d6d80d635b2802c0cf2009) (q (ReplayFast.packedGroup 6 0x159c520445f88160e3422f4fbf8f7e3efc78b52c586f60d6a750c5c90c5a3a846cd52c38bd63b4a960c3a124fd1ef62e6809d0f794afe2058d4ca57b13ac7c552bb823a0b1415b520789be365280ec5651e4d36c66ea810b089a40726d6c22b22b5357e6d88ea88f3304a433584f90c0602ec6af819f240e36b40f781e925723d5c2448485011e0d2432882690f320ada95cc14d00e60dec95bc38507fd36b627c8dad1bea43c41a7822f1ef1481e05d860301ca038c90352b588aa059a277c39b09dd4ace00d801f02cd4ac605d84f90742359c1a78d68a55f02ec20047ab88a21eaa956c077015d03fe32980ff096e059a955c0c31f6a393c82d52a999622fa422e8caaa54f314c62e845d17b50b8e054910104660b8a952c77522654a8e3bc872ca527174c94952218a524882831d16320c50cbe1b7832ea27305d489c515b8cf2456a6bdc6791af546a62e791a8a4b3197492c4f118cf23c422a8c65b0aa1468e2e991a2a31f16c48c74f278b8e3c9a950cc6500e601041ff529f80d2161a4bbc96712ee0d044af527da37e03640cf4c5f8b8a49f25becb7d18bd4a763308d748f0313d43c0529b8cce17c479586210c3e1574141834d087d4676330919ca533054c38d4fe788660f641e88f95073242547f3529789be4a561cd85d9099212ea949c4330c494a463b887770f6638cc2cb82d4a51f108c1fe528d89ba3652945c2e912814a260378440a50f113422589fea50b17548cb527d865a49f2941c5710a854a06033843ea4ff02ec6b44d6b871a35aa93ec40b219511060338440a4f71784209860ea4f30ca42b28eb29f8f138c7e342cf84520b3a704c5bf1c11497e333925e866b0c7419a52778826184a93ac5df0c1d46a62f891a8917f17242e188be9e2717d478951838b92460a939c6730bda08a43c34fdd89f23f72796cf2d1a6149c633982270b821e1a937c1531ed949b621484e90a3d3afe75f8dbc9f9b3f3492c526b8086047c72952698852148418b8e770c4e168c77486e584421b92933c2e905d622723dac4c70f6949960de910aa4c709f46da524f8866493a930c5d11ced44c60aa9130a4bf0d542454e6f8bea174c737525d8826141292dc5d10f213abe25e84bf0c7a3aba92cc5eb1b79492e2f6924aa4af2fd45ed816d02f22f3c7bf8b4aa1ab131486a5255a1be053c28e52538b4616ac31052518cce17f42af524f8ba6383a86fc51d21be147a926c17316bd492e2f5895e836f13940db8521093638fa924c5770cce17c41a6855ca1ab10cc28f502784fa4352787c4e11e1d0f9681383e4835f019c0d7524785ea49161128271228149062ec84c90d293c462958f109f9717f47e544bb89761a3a153c10b05d60a9a00ac015248147ee2f891faa487448c2b1524180b2043a91fc067050948f611d8b7e9e7f3cfc3e44f1188a23c4225dc63d09753f0e2e38fc2a433171c90c523b82161c6a0d7c11f036a46fa0d6c1ad009e06ba6c6cdb11d39130e22884c3247636327d4c22b1f5148ee1cd84d6a3f7173c8fd5239870e10fa91bd02b02220a5416f513b8ce6089c89d4d2587361324692513b871a44ea6edc16509e2376c7ec523589ea3fd2919ce952246121c873855ca46309c45f4515f8caa151c8af8ffea45f1e0c916c4431b9148ae2ef8dc8a453171c36352278756133a912c27d1d11488e8698166a20f108c883514385de089c2e09142a44314ac2be8b36a43f16ec1388f271ce632728c6c66923194876041908ea4370a1c154521983a63c9c3c482a8a42f3a5424346978bb21a5a38dc287044e074c16a871b055148560e982f517b9484e2048e0f84fa383a908c3011e85483e8168314a41b13cc3dc4f6f860217b41148f6ea41711447a852098e82106a6b9c4611ae612b2903cdd1240b16d41344ecb8cde149c2f28ecaa4071f5c71152018ba21a528ffcd650f0947f6117826ca3f715c431051f983460c528c0c391230144262799108a3ef02ec0cf51f59c9a046a1d2c6511ef20e9426151f38bd61a728f8c7c90ebe11828f7d02b180d0cc619883268aa317942a851eda36636ca713c2f1044e172c7134ef79bbe1adc77b84b0a3d734b47ef81f6a35f19948d751e99d423752716ce2d0d05479e24290370915479614391e384520b528f0c1551e31477e1118e2aa3bb0bcc34151db85e23aea7d1c2871e0a3e8a88ac5bb0f0d443e0ea910f22294176108905ca3b3084414251d78cd6114409484f109093de61478f78a187430c2d586a68a8319542a051d5a1c244ac31251d1874247428e9c5d10d1d474627984bea39f13c46c644ef88a213bc26151cd8dae02ba8e5c5eb071a3dd28e4c0a9220208cc6e651c79bae1efa7dbc0bb04c90cee7db833b06fe187a677cc0b1a0e117467751c582ca44128e1cc3b02d2302a34bc4c90d2d16566ef8594a22317d421186228c6f19bc31b50638bb20a341cd918502ca13241198231097e1304279864508ae11648319110a38302ec6044e6b8cd239aa7e6c4431b1d18de2c786370f6638cc3eb8fcc8b1f165c2c751bf833e066c04480bca37b335c667845d17e946ee1c084a8a37318f424551b78242439a331c66309de1aaa8dac665216946ce8038c0aa3633184605817516fd46be27d86aa8d4f13bc35351ad89ea34828d5c2db0b6d46a62b88622a0c7019401b803100be) (ReplayFast.packedGroup 6 0x9542a0869705ce17cc51b81cf134a0a1c31b8d25140115062c58a1904aa13bc51a84c90be628dc47781cf134a18f46a38153050e0bac1688e330fba1bba1d2d2f91e22372c1d383a484ab23bc0e789a512620bbc11384ef146a095451985d1138a17cc51b8fab0e5a38cc38487dd1a6237bc0e681d3146228bc2b8854084ab271449885bf0be628dc2ef88ef039e269411382ef013a1a7c8e5870513d24434698827112de073c4d285f3146e13bc51a858b14323eac0e98e33145e1f7429485d51b7e09548ad45f986f20d6a2f9c58b25a50c6632f831889df1b1c98388ef039e2694179878b09de271434487c30d8e162c50c867304522ed48d689e90bf217cc1c68a31218e28ca277c6c711de073c4d282f30b16286443185f90c0228c44b7822923ba1f243e18d65050e0b548c5815309de2802431c58b143246b436346378896197431b48619f5634d492c485f889a1eca1d1c3a30172101a3d8c2eb0f470554779479584e23822394c5252229162e0e789a502421dd48f088ee87771ca416a43b58776162c1da45838a5614a42c146c78d8e1e2e2e589308d8f073c4d292e50d8e28cc51b81cf134a1e2c180896f0f2a28c47e986888f2b464415d8931145e159474187cb1cd23c9a3c5c85f146d1b1e51b8931039e269417886c70faa1adc75d46c7839e269417882270bbe16f46bb830112de073c4d285df0b7a2a243e587791c4628c471582551c210cc671b81f682430cc40908a18866323bc0e789a505d61e2c51b8795060225bc1988a330bbe1b1c3ed87ad0e5e219443081551b920b5450082230b1a1e6471589e91462196c8f9412191de073c4d282eb0f1628dc3ca830112de0cc451985df0d8e1f6c397812102a60b541138930824321944308dc91402475c6cf84f11b960dec3d881f524a2154c2da81208f2b1cbc0e78bef13491e2e36381cf134a19cc7c58e37146213ec27a85271402286432f844f0f451b1e0e7828713491a9e2de868086631cbc3e681cf134a0cc450c86a7145e1b1c51a828705da3c7c39781cf134a218c16a471385e2172c7d846c7839e26946b882e7050e23bc49881551c891a9e6d387cd0f16073c4d286a7138a24c43898a3505e21b1a389d01d24b51b1e2e286808d4f0cc450c8da704fa073c4d28e8913d20e4468b89310a4a19cc11392288663369c3c589310d8e27142e987910aca0cc47938a2e8663369c36389c50ba61e442b2839b17a627a413e85f70f2a2194430852923f635ec518822b0f6e28043538451146e1c4c19e833125d91b1e6d38bd313d2345c0e789a51262089c13e86730b9a0e345c286c7145e149c8fd8a309a2f17ac2f38a37253a28c25e9c1cf134a24c46d3827d0f9a3a244e285cd1a2e17445e98a349a2f369c13e8e89138a24c4397878b0f22345c115822f0742073c4d2822710ca218414382e905aa054c9064d178aca456c2948d17145d369e4b781cf134a3f9451b83010e5e2fbe7d5893097a70bc43404b858a4a17141c686c69513073c8ed89a490c705544774293852608c46fd42ab85ea3cdc08587c90e3a0aaa42fcedf0ddf37fc35186a11c4627a42f6865d146225bc7008a008633179c6d3425784e2095a0e7c28d039e28d449888ef1e6e1f0c68e886510c20c6491a91c51bb628dc4b78a010cba4b4218cc8ef0216134418c91ed14010c6650c8a35126223bc79b87c31c0637544f48bb51dd628da0e7c93110ca218417e85a91fbe28dc70d8dab0d0a0a347ea816102a605744778a19004a0c6417a923702160c9450081cf0f06025c3774325851a04a43359121257648ca0e7ca89143211340a98a370cde218c42f8a01093e19743c18bef17e61dc4249818703261c743d98bd3170a073c14586b306494c2608582a8a547020c01251658cf24592090c26704f6048416282b284ab16b432d8a310cba280432c886510c209544b78d1503ea08ac117835322463de409382bc84ab196c51885df0cb20c0413892a303be095438887d90d454a8e2e0855f0aca3eac9518610a60f3c8c4b75305946e123c50a5303833602240cf4425884a407a8dbc1d70ac646dc2af4f098bc616f46d087cb0e2209c412a8f091b8135ae2928d6aa51f0e5c94753019fca2892974c52525d14bfe2e191e887a70e6c26283d2a5ef4bdc68b52fd8f923aa297dc61f0c42039c21f5075a0ea000a97cd1d71b3e0dec3d852f79cc23aa297ac245019609020bec1a702f94bce9788507019e032412152f181a6033412152ef837a0c42976c39b1ace372a772ce031dc9110e6ea844323e54bae1c78ed2a5d3171c3e349438bd617b44a14fdd89f23f72973c65d11c14b9617988ee9dd30d5492f8ee91e8e049c6f94f678d461a842c98f66a30308a48c04ebd9d7a37523aec75d0ef935ae19685c51ad54b8e226832d08c54b8631e863909ca122a7b9c66f0bd60e347b94d6b881635aa6e3c30112c916ee2dd832d1b8e3aa296fc48d23ad4b7624784f31a114b6e2ef86a29a9b104c6d087c51a99371e6e3916ca5b3345c7308680a5af123c65852d5a36a288a969d1b5143144768d684f522394b462f6869ca36f0df410d85869fbb3cac7ee91b724bd156e799855b1a294b3e2f687d184520c0417987d123b90d3e1a7848aa1d343a43c152cd87224b0a965c4eb0d554b2626d8d9492c317842f18960a58f)))) (q (q (ReplayFast.packedGroup 6 0x388a23dc4d511f62dfa008c129051a009c7998d2d002201946d2866b060e0c246dd835908f622fc406897983a621ca45fc033006200d45f287ed96ca05d4621447b806a00dc03287ed1d9211ec2a247ed8b9e11ec8cb467f9c36009e013881e8b23018402f8033006a01943fe8d4310ed157627281bd237d009e406802708670bd43fa4027844a003c5d98da5042607dc33f8de912de054c1468fd9004e28b43f6885b112634e43e18e030aba3d4421984490b211576094866b0ab9009e6d2800f1766084c0fb8037025219ac23282fd1a4e16948af8d5308f61c8c1aa805f006600c4013800b006a00dc05e804b175e2fd460d8c7b199e2dc466e80c1025a1e7c103836f1d691fb62f6866f044a36945d9828d1fb204a433584330abb003c10981f700be00d401b865708f6155c2a185d70b9e135414287ec88f718f40308065090e4b842544433801e2ecc6d2821303ee017c1468fd90252157421983070fda134423d84d48fdb00c401a8c8b247a32ca23dc4e51e1e46fa219cbb31b4a084c6f48f51001e07dc4b7815300be01941468fd9025219ac69b8ddd0b4a16d423d919721f61fb426884d508663d4a3f6c033006200dc89e83db16061fec3f687eb117e44fa2aec309037a134466c447b8aba3cac23d91be92df36941468129220a0b7c184805f00160b2c05e819692733cfc34049319ef2352247dcc6102ea05ac605810d187523be2288fea910717d40238041072e353a440c38d1ee121961c88ed290c70dec1c283fc8bf337442fc927e8e2f0be43534713825213e46e682930466448474a925e8e1f0bf43da4697813a18060858b4a8be7010c023848a89fb04cc37542cb89f2066a131c0472155096612c89ab04c6288c4418881246a05946ed8fe114a224e45068f6d0cba27c416585eb05ce0bf42518a4e8597098c51182591a5226aa12cc25911f61a5c4e682cb09fa29441318a230a02220c44085f3060225e43cc91d709e23d3c4f8843d0216102c60045f384b21a5c4e682cb04c6288c28084f10be627c421e8d608be713f452885f30faa34cc47d82cb04c6288c69d81530c0224e234bc69704c6288c69282ca8d2f293c47d82f30d2e0b1c17f8cda8d2f0b2c13184f114450b2e27e8a510ce6098c51182590a02283432e8697093e123c225870f149e2cb43898d070fae1f5425a87b30d6e30e416586828e1f1a5c50682631446096438b84c9139a1c4c3ed86bb257e1c3a38bc259141a123c280849f1a0d1c4e34b84fd14a228341318a231d3a1c3e27989f08d2f09645068501093e38bc12c457f821630122a0c2090e2d13f696a826391f6150413185a91356055478c87771c661a5a131ca4f04c61dd43e68f0711f5098e2a0826313563c640a984fd0afd098e2a088fb02aa45fc4f88263202e28322a0c70f11f615048f089aa8e1f23ec2a089ab02aa1ddc719893924ce3bd234bc8fb02aa24e41778ef48c030bbc778454194a223ec44188810a8225e42f689390d2e293c2e582fb1b3a378c70a815313e2196432d865d0c0237341498a45141a08cc1aa8e9509f2122a34bc9790bda0964280888311020bf46938f391b563f7c119815302ba48bc1928a0c8a8323bc52842a58fae1c743ec87091cd2171c113828705d2074c7938241054a4bd4154853906de082c73844fd89fa37544f84259830223ec12c92bd14a1096649c8863144609644d581550a82293c2e587130eea2efc4f88697139a44b44bc83011cc91a5e95287128a8315044e6822705de218c51181550b130a1c875454185de218c511815509963b3c91d8a3c84b3218c511854114a209644f888fb12721a5c6f2893884b323ec274854114a2218c5118259037a3ce48b0819b149e2834300858884b313a449c82590d2f219452742599272054c2a08a51126225e42f6886314460bec12c922f141909664988979127208940de854114a217b45d9812903be067c05686971d761c3c12c49318a8229444318a2311df220c4408d2d1c3e054c17e8a4f127234e43e18e030f062efc506879913e1219617e8d711b8a28f435c89cc90c7220c4408ff10f16131c52784c5139a172447d89ab05e61a043e4871d037a1f7614382a7057e1ebe17f83108f17137c68646998c8a194495d44418a3e437c1c284408a831a64332854089c7138c7c546ef896a1332363c7d51bbe2efa34bc97903261a5c36389ab06023e2c52846c78326054c0b28dab1bba288c49c8a4f1a721f0c70182e70bb63e2c5288bbf13e217ec522865b09451a5e4bc8193031e054c4408d2114a20c044d58165051a288c49c86971a4e293c69c87c31c062efc3c189f1141a02d43358db31bea4aec6bf834909161224224838509660e2c1fe4697927223ec16d82f50326061427b88fb16de31340ba902b17e51806528865d025228322f9c6a30d4237bc6ff85ed0cba29144f889791c0228322c5c5931b7915069658a5089df113c89b4255872e461a0e7c5bf0bc609c43d791408303162c50c8121236a28da090c4ef146a162c50c81211d4e13bc51a858b1432048426488ef0216073c4d2893105de18f432a8d47253228ba090c931138a1734477809d039e26941778255060225bc2778a350b162864090874b0de2042c35c817f030228bc0a981a30baa44244f4838d1b860edc9098a3284ab162c50c84ef146a) (q (ReplayFast.packedGroup 6 0x405419c853d00de0eac086905500f205ac05086cf166e3e345888503161d2cde584820d20a5028e36680a29637088468d4adb96262acc56d8467055e2a7a531ca5f1626298a584c20d040e2bec5898adc81e7010c0794ae7807e00f45734ad1827a04ec57e4acf83f237a45594acda2e6416a564c0d120a127ae55e8b1f155645544ebcb2b20b22c52466c3ab067110062008ad314fe063459a441d8c3e40c2200c41d08022c3480a837f0a560f7c6c8852d0a5242544668c1f2015233658f83e1162915a65198840880310744eb8b0d17de2c34294852d212a02b42d385af0c92100458a85a70a52167c29588cf0ad223324ebc41d015a2c342d385af0a5214ac19e89d713d62fbc2008b1f119e23342b38c1f11a12b16294852d06722c6c1d583cf2166299a2c0c5290a56160255dc36721b5160630e858093af107419e85af0b4e02b4204840111a5118e22584628ad3159c30f88d0883b2c345e9841d0ad22b3c389c5290a5a40fa2b4c039015a169c2d785290a5a297401489a5018243cc5678acd146a19248038c55159610045648339212a2b141f083ab15a204fc2b4441d97a62c34294852d180a1c4c51a8649083a425460f89d7161205cc53849d78616275612c878f966e1e3c59146498a5214f220eca5b018200a45868713146a2adc01c80ad0b4e16bc2008ab507c2107480a8b0d006e190c326864f0c9218ec02e8e9703162aea20ecab5146a2adc8798ab906e2190c32685290a5614b419c90950e8e0eac55e8487153a04cc23389d5083a275a60fc5a70b3e187a602cb0d01ba2ccc1e780aa93df169c294859f0a5615f44f7862497a72f4c59a47138e264052600c5290a5a020c1e78efd21252bbe02180fb15dd2fbe1bf901497a7061c56949eb8a5214b484a45698a5214ac4f689eb083b159c2b4841c81eb03d48349014813f3dec04f4bb38c8619340218047090d2e16127827481e703cc6e74b038b3e2c0a596c3c921c12c0e31d868e95df14bc2968031254525be108825f1bd11fc60408e9e8693169c2cf896f06921fc431043498b3e1e44707821506912a262b3825894a318443d386a6949f1bd40d449e993d24a2c4d94a3d95422aac2a58aa2946f28dc1ba8373163128de7ac8b2a946b14a4296901094672cdc577854b162d28c659b8b0d0a662b92517c15d02c2373a511c70d0489286679391ff1f5528361c489ee934b2694500c17502d62a0a4f8c221069127be10f858293d30bdc72b49cd8b864b624e2d01b153526ae10a81f6934b39f4542496f8a5614bc4b7421384fa084a4b7c28104fa07da49cc27d062923ee321864f050209f46f482b4917f190c3278db32576129a428c2a115bd201e2ee85e113dd1fc610a8de88f1f183457c47138b5e14a42cf852d06fe0f6419c46c781f6415a2a7d07d070a1112244c10b0ff9114e112921e86930e1c2c143258216240212bc0c9026a05d40d442138bee36e2013cdfd1766009c109828d02523ccc0088da50cd6394412b82df0e260c248b08197017a01ac192811302050c9625487f084af009c0ae825685572fdc5f4824f1711095e008918f176607cc335828d1ca23a547a8812922464b8401287f104263ccc19284a90b5639b2109c0110cd60a347288da5176604a40a7880702c205743f840279766369410991eb05fa095c01391af14a5009e12b828d17663694109802702a647ac0088fd9025219ac15592bb061246bc515893f1a721f0c7018bbf13ee13e4242848b033e02d413142ab976600441468da50426009c0b0866b1ca23a540f7844904ae47ac6be815305ce0afc0ef8fd902520c1c18491af111a25f45268901112228ac49f810b055617a477b85cb236624e45e48be917b607443c78edb09a218bc097854f06de1404802425788a6096412b828d17663694109802702a647ac17380110cd639447ec812925760c2436384f9033e02d403983490912126c3d2c4d11a191b1e32d86e513ea28a436391f28dcb196c2f285bd1fd1114e12b88bf1b4a2ecc10991eb051a009c6be82e70022077c3358e511fb204a495d8307061241bc22987110c4e159437290e70f4a39dc3c78ddf0d6e1a0c4fa8dd51451114e0ef8465180e32c44288c87183e3174015812d0f3e080c067863d08a600ec37088fb0d8a342c1b0836f216233b245fc28d0cd64aec6d28bb3042647ac18388bf11f7077c2b287a51b52480a45fcda51766084c8f5828d004e35f4008866b1ca23f640948465061241bc3138e5309a2343c6598c0b1842318464583750406033c015812d10b31e7c01d8eb490a3121c19e85508e230e1472984a888f70e1472142579496095c1468bb31b4a084c01391eb05b60b9c008918f0cd63f6433d92bb06121a0c3e18e031a3a288447c8d4513da4334880847a84af29146d28bb3042647ac14682e70022077c3358e511fb20c242ef8129149624d435387cb10a21c4427c8799033e25d4056822504ad214612c8a4b13da28842de8de28aa3388c6e98550900f36940a3814f00222ecc109866b051a39440948dfb004e040c11987f18cd607cc89192168edf318468385031a0119fe08581d317c9009e882829303ed00461468fd9004e1abc008885b02523ccc428865b0bca19fc42c8d2d05ce128c40340118cfe04a414680271e661abc4b7815300221fc43fd87fd0ede) (ReplayFast.packedGroup 6 0xf6a219c033006a20d40e9843305fa1fd4415810b105a21542648be0886710cc0198035146a2f7250dca1b111520fe008883e946b042c3fa4a1b8c9221cc3fa86b9101927ae01d8eb6919b09f46dd48bf845a07d487848698c5a384242dc5250f6521460e98b609063385c25745918b7a3532244c4890ffa192443a8033006a018c0e985910d7220dc5f084c910b620b417e8830905b0bd40aa871a904f3c8c44747f1904e1924416409f80ee030404f92ac8ed72a0470747138a4a1e6c3828c9c8e030cb469546ff8b7a37c2324c6552509182e02280430ca2191415e4581808a01042da85ab04d914d618d80550e863e0c1a1441b81b2476219ac377066910160ae829522090ce6014803920510b9630683730d81078e10882b282af04bc7ce40f39c9a06a2075c1bd0b9e10a40db8e7680a7171429a404f870a22fa024c0530002032406183390092410452a840112de29bc530804f14ca0c6c2a580f314b20b9452d80f101d6055c1a384052045055e0278a6508ca119c5368a690a1e0e147d040eb809203240798a5900a641040618a55067225bc530840114de013c532854b02ae000418d8041017e295c0f1846714d20e1407542e5832629b20f1d09d0f3d055e00085290a5600d4434853314bd03ce02480c9018629540ca8a6c80930ce402487f115910126061804914fd03ae720900e809f0fbc29e40498092190c57783390c9e25bc15e4049808200c40408dcf067225bc200852f0a523dac02480bf0c9e013c20d80bd048e0b94079853d024603ac00085af0c9a14ac54e8a9f15422a8c51e8ad503860c6c0f189a90982055c37f453d8a5614b47ae40f386720204027803108022aac0798a990a5e14a47b58ae3054640341838b068837020402080311b9e0fcc0d181230335055e000802f0a5214ac0e185330d62055c50d4401870e1602027c339010201040188dcf0a5e14a47b580eb15aa013a028c31b0685013e19c896f009e014405f8ae115d6070c20080bd048e1c0408b440187e62cc219cc0cf15f107661b286c481eb0da43624001961a43cc58685290a5a42545868b330a5214b481f800103b2100407a80010672081c0ec81f9041614f402882af083514f65898ad6883714ac29781f7048e25bc5898a8714be2a7c53b92ad1a964132200cb1315650ce607a800103b22c345998a35080240f454c8b1300a210045868ab3159e2b8c1238203055e2bd4555896f209a29f437092ab0dae2af49568c0114dd03d600081d9161a2ccc51a84010a5214b481f8b13028e14f4559810d055e0ce420d903d14de03d44f5441b96262acc1578051040e2c2452f8adb153e2ac4281816b1cb10ce6595820715bd00060ec8b0d166628d451b84010a5214b40008b19067240fc0a38a69021a2ae48398747154d0ce600086491622182c2008b0d166628d458c80d1165614a4296904b152600ac7c686f906720f3c20d8a688c172c345998a350802068c8094001961a2ccc51a84010ed6100400081d9161a2ccc51a8a370c922144305813d0a5214b4389802b0d7e392c19c8b0d166628d42008503163a04f41d583cf14ce05d45e990b3032629ea389c4010002140c0ec8b0d166628d451b864910a204f415f85290a5a40e481f814706722bec5318a6707561b1e35f8e4b1589000658685290a5a23345868b33146a10043b58b33161a28d451b81d90c9200044288401027a0afc363871314c629c435f8e4b158a29cc5468d7d156929ce51a8a73028e043455f4a73951e2a0c1f08a7303262a5a389c71316191b1e5998b0d146a28dc0ec864910a2100409e85290a5a00ac36186f9083640fc538441b880205d40d9400190a2100409e82bf161a28d401b85290a5a405419c805d00de0f3c8208a630d7e0154725873908362c3c5338ac515f62adc0ba80a12166000453d84670d8e2a92562c16b2111298e016802914c5214657382af20411dae05f8ac920820204849460b961a14a429e8401161a2ccc51a8b1f01a240f409e8a37162a00fc3058a6f005203d472a460b961a1c4c59941d9961a2ccc294852d158a0764305903f14dd182e5868b33158a07642008ad1146a28dc294852d067214f41d583cf14ca29a4533803f0a0603440c084cb098a1dac3a38a5700562144594860a8ed7299401f8a690c8619342438a5908ce21143b54ac5958a082c106820715e2411c56c4ac595fe08241028af5208e2b8a0ecc1d908022b445868b33146a28dc56280f5080203240148b0d0a5214f48548b1481eb1004586817502d62a6407a8abc958b07642008ad1161a2ccc51a8a37158a10040648029161a14a4428816b02f214f40c08a350a5214b480a833900de0eac26584c515f6182c01f90210e8e2a32305c5290a56015439c841f0836182c57e8a2123d2292a57ed2c70ace3af450e4afb951e043455b485190a21002562c1d9080203240148ad1161a2ccc51a8a3702ea21463fb8e5483b310045868b33146a40f459b9039158a2bf458685290a5e405403881d910a12b162008b0d166628d481e8b37207205d4064802915a200dc2818afb041a2f4c3248b0f1f1a1b3c562901514f60174363900e8c9319245864bd3880205d45868b33146a032482a8bd30c922c3a5e9c079005214a42968f8d0d9e23340504b37880203240148ad1161a2ccc51a85290a5a))) (q (q (ReplayFast.packedGroup 6 0x2aea41ac5c5231120ae32e90e8904b19c48c04433881a10ca411c30711f510961cb8424904313c497c471b85d21c6a028c36300a1106e12f841a903f07ec857481b89e64b02408c0c320b5203e2ef8960901b030495641038522040a0f4c27703d20992404c673228520162e98fe69007196c76541cb8456072a3ffc671227d1ff680a8d808ff719b48c142a7850e0a9a3fac387214d1fc62df916c83b303440ec43b1876215123f7c325127e240490a8a428fd70bcc71647e98b32165c338844d1a3d1f966ca8ff30e2a3b5c71d837906f60f4485f851a8fc71f048d147cf80163de46fa479b801603f470247518af239d239bc081211d1b1e01486c68687030c56640078dae1cec058800706851c9e1b5802f01a204ec35f4713829246ea324c1170e6e0c0a308c66b0252121a2c2c06b00d216122a6c54d0ea20f8a2c3c2b31e420ada2b3c0bb0c063b322a2c0c9158912261b5837319d110ce1c685e107c50f6e1608727023509ce2e0822504e20902032cbf502ea2dc2031c01d0042059a030c16b1b15017e06d8f86806f00b479d400d82d6003201ac133023100ce11682668023002c0218e5e801f174c2f884310aee187a006c029019241ea005c0110866017c007800d0016207a007c035006e15147eb85428017017c00780630866004471b81f70066002a02fc0111c6e09cc03180650b0900ce6728253193d00360088e3700c221f42b388728017002c02f8433001a02f45d8800f00c610cc0088e3703ee002c02f800d017a00cc01a8b9d172e2e1c12582a305422e945d68307175101861398258806316d41eb40118022223a006c01104e62ed444380610062219c408800d0022224c2de84331046178c69c90f50f9621d43bc86130c22105c2b287e3106d01860088433104609c44084031801a00445da88930866208c030805f006200dc031806507b620dc210839707ae20442eb82f7044a34e4876887687b700441398bb5110e003400888930866208c40887cf0ff909ce0088fe5111d003600684890c9210cc02f800b001e00d401b806300ca09cc63d8ccf0cca3f942c38e37199a1aa466e81f70bfe14cc64d80bd1036094c5d7427387b61224324843300be00c4005800f006a018c03282a316ca19947f2817b0b0e38dc3548c7d191e07dc2ff8c67017a08041428b9918de093c03b879b04e50f6e00684890c9200cc0188035006e018c0328bf917ca2d2c5fa823f1fca161c6078533101100363fa84890b5220ac006864910e6203442a86b907b620d2006c4890b5200cc018800d001600d4255815502ce30ac5e78b55054205d461783091851122600884891021166e338859a8c03174431244db8b8e1c4a1d7c5f50852136c7e743ad86021ea2008c80d075a0ebc008860103a61fa2300c05f0866018c1428649006600c401a886d101209c46378be916d218041508ca7194a0c243f78175188d18060198031047e0a8c5a24011802218041d7843300be00d4031828518dd004600883af110a1f941d6460180220ebc44283ad0c021f96138880e8d3f05bc6164601802200cc018860117d22da4407823f194e0a8434f8ca48c030ebc219805f00c60a121d7c011006600c440683af0fd61fec3f2823b0c011f963f580110fca1fea3f5c3af101a0eb400880310f361fa411d8b7105fa074c3f8830116e51fa63fa87e5806a00cc0858be48f3700c401a8e9a875f20341d782e905ea1fa440683af05ea0b9c1d68031006a1f943cd868521fe1fac1518c6f16ca0c3462181351b161bd436d904d182a0abc6338253031e2e623f5c033006200d45f2823f16951f960198035053a0a7c5f2479b806600d463a82a317d90ebe00883af11151a7e01987fb02160c1c5f443af901a00d432483af12f231ea1d7c64910e619bc1d685ed101a089417e8031006a00dc2e3879b0d3e074c3898b65075e31fa3cdc433001e002c406866f075a17b411285d105fa08d433a85c7006200d401b81d30e2631bc572838b1ff20f5a34fc3ad044a17b44128c9d06021a7c382467d850e3dba1d6c4330ffe10cc00888210c92206c01980350cfe1f92008ca55100a0eb433e85df002209c46e0856521ea1e6c3f1884f1dd620fa3f1c035006e45ba3cdc0110cfa16f42ef8271075a20146d187cb0ef2184c2048031006e0e6c1eb85a52309004633e8eef0cfa1e6c0088804875b19f452a86070866017c0198063075a200c14287eb24610eb633e8a551d521f2c3bc87090b7a177c303866f0866017c01b806310760a143f1822504e20bdc3098243075a0ec45798786907719f452a8ea90f961c24923880c8f9f34e43e79246900b10cc51e881e8cfb096452f8a590cba196c423887d0cfa20d4406880510e6173c51a467d8a5610cc40f867d006200dc2e991a3146a20ec439865725fe21549058a3c94bf1f5435b8d39101929669688a558866207a51ec82b259e1fd251bc3011e4928d601a803725051fae08587ea900b0cb44024a1b82520aca413c44d1f99201669c8e611a551e6e91588048867203421985cb104e19bc018803705ee1a043e587c31cd21de468e8e2310fa0aec2b28f2710e6464412c85df24563844715860f108e18ac11185a50b6a1024700879b07ae20ec1c6883488672034219888a87b71764018803707b510ce3248a1b086621ca1edc39b0992) (ReplayFast.packedGroup 6 0xe442f78acf0f0e1f2c69c4acf8c62365a566c4130bc20e441f18e251b45183e1bf84468abf3d1c1a581f300e6157c11082b4876716fc3bc8749076649e4307447b808211ea564c1c703a91266078837109310d161f08e1d0db20d1229dc53b03ad2b160769022957f19b47d14abd9e963b647834abb865a24ca55cc06d247d1fa632e82870fd22aaa55bc1d3193a39cc78b4ab5891e35049154ab38c064aba558c4c71d5d2aae0aa82d50e621e0a531d0fd14c505460da8150954f14ec7dc40d781ae036418a4aa5808601141594aa39fee06840cd80d700e5202604e85c1044e0e3c89981550ee61ddc3a487091c660edc8a0860910112a86293865b0ce12a7e022821500e52a7677f9308952f29c43ea8e229527333c8cf8cd2845b05541759103045929de62f832d14ed2a3e0bd817917b12a360c2831291db10ac21380729197105c20588d0917b23b445e840d11952a1e5b78bf302ea31323c4cf1d0f1234aa541c06b00e20a12539cc2d186e183461e423f85de29ca04fc23f013d29fe0aa922e8e5f05543974a7da0fe42040b34a7b80e201b42504a73844e17342cd482d821620b2538cd331bbe055487784af0b3229ca534c2eb0cf9288e3eb89738ebe3d2a4adc6b71e0d2236338877085a708a418082d28f8b141c3e2868891130bd448c487f82ee2d7a3f7c2fd099e480214ac29502ba0b7a118c2fd1ae20bf42d48d270462076c91b87ee839f08940e746378b3618cc87545f9850e18da14dc06f1df507be2fc85b510da07bc878429790fe0a5c14d8bf290ff2f8c14c8c78845707d4115487b87da13fa3b4c5e50bbe25ca3a7c02901961b1224cc13309321da401a44ed8a4e0d043a7435588a213b41aa483181e2056a397cee103951a8632e865b10f50b963b987771c662022136c20b05c908ae2fd8f5b06a202ec136822f045628d401281231e65072e0e58ce08b170de41f790ce85af11bc27f422d82aa08b2168c4ab099d08b63ed872f05a218d42c541cb8fb61a8435185ed0cba37fc0e582d7045a37bc4f6897510fe1e64503422d911a29a40aa88d311c2380445241cb83960b9c3ed8def0e5e3d9c35086a30cba08b44d48a7b14e1072e3e682e70d060b5c0a987db1bde1cbc7b38dff0d4617b44c681cb1c3e256a0e5c1cb12b9196644f8fab11690b5e28084ab09a220c416b82fd144508b628082fd1e35072e96d82590a0212ac2fe852b045a091c33d8dff0d42196432e917d11121a2c41984cf073a21d41cc90cd2142194c0e5802508aa276a511c7db1bde26a46ff86a10d4619745118a7094f738044cb4a718bda2522418c2d70fb620c46ff86a10d4619742f6888d14d32524511c9971c022632446c5ed1a5a009c4b24889942625ec70089f490630b5c3ed8e131bde26a4696897485af1f6c39782d70fb61a8a2c5c83105a618bc2c5487b804e281a438c2fd1b89214e8b38bbe8fd705543f54839841e45da419c6750be217442db4829a576358c05c8a34903b4c0c51a442d885a407a405cd4b210520060f685791cd51f8695d887289030e1c22343a38cd217ec8be83a286ab3cac6f6821503e60d5433485fb22fa29a4240925f024e050c436847b080d0e8e6f68355025207cc1d1887d091502de0948d1503ea17f47998353146a02dc8fe43b5813a1d243848f2d07691f7e0dc81b500e51d8e16a872f0eea3c623acc271224d170e14386730a4e197c27345398b7a3b7c91544e79e96112c3b144638f921a021e9ceef1c450ee629c887b10e20f4c42284e3111a196c42287df07722224231875b0ebe34743e491f31b4620e4005825888c7211453888530e2a3fb441943d387722224017802b07a620e4273888d1d3a1f5c3af846289cf20e42e1875b0ebe380c3e48dd51d52214c419928d0c8a42d21e9c3b911120f4c4298a710ebe1f2469c880a87a70ee4444853910e21d6441984210bae119496483d30c8a1f042739157111a458c40e87f3259e20a23acc5c30ebe4bf22e1c02f0056118a2dcc02d00560bb490d4539877222242e185390eb21f2440583b91a7222221dcc029005a00bc1dc88710b7220cc6e282e705fa202c69588290b8e1e341138a228b730ee4438880b0d721fca1dcc6551d9e3ac4263883310a60e3c014802f14e21d843ad87491c060ee42dc85cd0d221f8417e9133100129de7de8d2a94e718d416a4a71889a45c2537c2a91d02091229cc02d005e14e2536c4c9240103ae07881588017002c075447b801611ea517c00b145d1c46005871084c7002c1314931801624c21d2c00b074929a60058ee894cf002c9584629801618a2532c00b2571298e00592a094c3002c7894a5f801649aa52cc00b248506de00581b694ab002c7fa4a3d80163fba51ac00b1ef125e60058d6692c3002c6ed48fb8016453a217c00b085d224e0058e52911f002c720488b801635ba0afc00b02bd221e0058aec910b002c7ab487d80163a5213dc00b04f5024e005809290ef002c7244875801638e2439c00b1c7d1e76005879c90db002c6f94867801637623dcc00b0f71217e0058d8290ab002c632402580160092039c00b00e520ae2f6882a875302441d4479980161e62427c45708a20d7a198cf230661211e00583851c6920fe09881169077138493441d9807e0762338c67110bd018609d806082af03c40ab4837807e)) (q (ReplayFast.packedGroup 6 0x34046058cc71966304c0cc802b0412104468c419998763d845de4121960619d4006907d062a0534254838507023bb40018f4922520e742ec85b6823f13e408f8198801b3d3c0064061a3e21a22006c4770d9a060c8e7806118d6003426690e7029a3012006d07d07a20e042548b5b029a050c05e8a010d5e04846308d01198e32cc5bf8c3b18421064104800c80c31b340c188bb07560f440308381214531ae36686071d9e31aa45dcd01182222ea635d15117491b361c290a3062901865278c3b18c2302c6638b7f212e1b340304c679dce422c2454c6581ca1112080c381020123c67598db707023c0476e4121824223c2625c19708e606720c1c183030a0c52532c639237123be6018c85054233022a7cc0d189633220c1c18309e223bc2a7921d0629153e0c18d3d09e223bc7fe8607087a0da40a690e71749060e83e90bd030511de27c8d0c830741f40c184f908ee0534254805d00e2299223bc183023e13e40cf411f89f2047c23b92b70951060e30381831d9e45442a78ba483073ff42328c6507be0c540c1880a98cb181c2a78315168b05348738b9c90172dfc6058bbd1842202c3cf4a57968a295a23cc47108f2067a62ec63f1b65316633d8f1485b319ec16c4beb95fa06a409d8bea85b30b64517865298ab04a40cf483180fa20c23fed1451f2a16843fe4b95972a3df45af4c4d9efe46c2625c2a1191930c66818d1119692d465a88bbc97c33b3c1c08be123352fc6301920521b9099e2ce85a504cd2f2e51a9192968f2fc45a38bd702da2f2a5a3cbf102ee2d1a5f8cbf1189605a46184c45826a2faa5bccb7918b12ffe32e867c96f32ffc0ba8b789887006c0014c3d9dda0b82612c1cd04e5308e6308b7f02d630ea3e9c3890fa52d965b28c4697df031c0698ba6975b2eb47c54bc9819603346574b1581962c52032c065189d2c365f780a495b739e456d8b0d179d2c265a781751791293e5278b08983f05e40bb8b4a9833145421e4c13826a04ec5f644cd8c0e10f42664c119876302c0b78b7e980b181c21e836898030e141e84bf39e4607da5f7cbc502ea2ea25a0c0c301922d025f3c17516d12f8e86c831496b3316c5a1cb7b02ea300a1b4cc6116fe34045a18c0a83b3076472a836916b12f861e885d91d9e0f641cc833697bb05a40bb8c3297a71b342a24bd1825a04dc60c454b8a9632da5cec4d117492db60528a7316da05a45ce4a4f819e293a5e3c16f02e22dc237cce370df12c360ba8b548c1b308c60b860d1839152e64b854b19592bfe5868afe899b13345d24b519efa2dfa0b9cb5102e6312a5e2cb69170618345bd46f99e461be25d8c8cb1a092ea65d48be8975b13ac24f4ba9981e18346014ba59a0232cc3068d0e9743470c6304b8799062e1c5ff4b9d97d218346074a01940231825b6ca73014a05a46014b6597d205a461640a5814a311a12fc25f05650f0e77683c28ffb0f447cc839707021ff418e83fc8063169401843cda1e60f325adc3d1003a0e7477c4b5196a22db40b58c3096a305b45a84ae39fbe0a545714b4782e230925a1c17511750da60ec83691ca9296e0388a5a94bb01ac03384a494b701b42524a5796862d946348207194528067458bcb02d62d1a4d2c9a514ba280452b816914b52d460bc8b5082e72d6c0b98c248147028c6c54b2991fe0bb445a4b0f96522c3c5eb4b29a27a05e40bb8b46961f44e45ad48cb8c0e402245ecb0f165122ee30388bd1196104c45d4b9786f60d723cdc28f0f352e4e11390329723071c0ed48078bbe201a570cae103012e3609a8d1886d30dbc1b48ce6970f0a8465f4b6f97ce32841508c6a96c316f47f186a696af4b1c5254b1383aa07245ab4269855a194c2d8826894732c4c51c4b5999e20d8c6754b2996522f0c0988bd096872d945b04b13819e2c4a51ccb1301a6032c5ac456d805600b40148b4284d309a46f4456b8ada15ac51c4b3d967a08141068c888df319942c3448980fa02c20ecc0d103561be437d86c303b21222586c0cf16192bfe57f8b0c961f04d45874b67825e47d40d44aff81a62bfa5b2c20b040608245a28c7296c32d1459f4b578a5e194a5a2c1f9200607f259fc205041a31b259ecc71040e331259dc045042201ca59bc03917192cc606680d116bd2ca609b8135025a30421d8cc2d16d20ec46554b1f808a01ca58ecb1d1a0a0da46794b1d86e60d9467d4b15818203345d04b13962603240688b6696272d5c0668c4490db21b46b44b0996122e440608b5696232c4458980cd018e2cea589cb5901822e4a588c0c901a2030c59f4b0f827604bc5e24b0d9ebe3a445d04b098192030c59e4a518b7a2942583c5fd22f904e609a813895ff03145c94377808e0ddc0394afd826a06a2527c0c501962cea09cc139025a304a058c0b10da2293a57dc12f027a2f1a07ac03f01e92a063c8827d15012be60a184a69083119c42046418c96190415b4af58db64132579c03b01a63ada578c59f0b5e0f5a36cc3e11c3a1b640284aed819a1ad436186d10d9e420c20580a083fb2bb4578820b03fa3262578caed192208046514aed83fe08341048c9495d706a472780ae95c73c2c0124ae184b2105c20989b895bf345487b8ed700463ffa56dc16b02d22d2a56ccba707c232b256bcb4107c22dda568cb8907c22ff234fc69f16d12b3e2e582250cda) (ReplayFast.packedGroup 6 0x336251ccc6102ee302a517d267116527a631c90c091e3499c17a891291df48ac47048bd8b7a170445048a787360e8421e486b81c23dfa3fec06b253d1f960fa82b28f4b28d47ed40b1818602c217bc7a505ee1dba365caf50de90bde17b8431086e1ff217bcde710d61d0c3f29201095643840898b47114e33646058c3b18c22dfc07780c905ee1b2a453c903114e22dc47188d5118a2284337924b060208a424792590b9a0e345928d2290d747443f2cde70fca1d0c086815324024384587886b260a27a466a486b965222946ab88b4903b0dfc1bc83268ffb1f4c18847e589e634323e9c2c5058601ca364c5250ce60a1c3648d2a8f4b05943ce475d891e3352282c75d0a091e6e21b843100e51d0e03792808913030c24446ef92f60c044d746bf8b4616ac31243d58b62193c5178dfa810f13dc05490e1010e100a1d3c3a707aa454a074c43701d105d60ba8bd916ba05bc613417582ea2f340b58b4882eb05d40b48b528ccf169c2cf89ef0c3d188e1c483850c45101e2fa84068ca70e241c286268b5f0e04600458185860c5212ac5d304a9057e2d7815f1b9515ae71990c48ac7010402383fe897307cc01243d1889a35ca1b4c3d50c3d09fe0aa885284f309e413f8072866f207415b425b8ba6444212ac3d50c49081e6f08682809f34746a240378bd635aa018c5eb0b9a089c7d58f731c6618ac746400d946621aa002c00d000a411c294852b0c0e0c1c18592210ad6013c000802f0c0e11945728b0115a648845918207027601240c084170d7e1f9459a4005806200143a1800d0c0e0da423b86750d1a13e43018037099e0e8412e804c806f0e5c12e82548063001401b8f4f006211bc2398743001a181c1858ecf06d245447e583cd0c0e3b3c8a883d104b62de45d8425b8c0e2b82018c03709e2181c006800506d20bf41838675006e11c43458d890d1a0c2c2398743099e096c478833700620f3686c83c189ee065a19bc38107820cdc12e8063189500c61ea83d7006216043cd425b88de11c423583890fa612e42fe85630782096c1e644b9843e1f4c87186670a8e3b743294399825249f2046c5fd22a500de68680050c0e00341b486750d1a22f420d825d011a133c01b84b924a22082046c005117a003434686750c0e0da412e808d083601041cc87ce806f133c0068607000a0da413b838921ce1f4c87181430cce00da1cec4d31845035e1ce80bc800b001406b84d708ed035e0028397001a0c2c3a184f901ae02e474f87fd09a237dc17f436995062ae425440d789f2396a002c00d06161d0c002912b01ae1e941b481490e8e04340cd436989ae0da206bc00d000a44ac185874308ca397462588bd08e61bbc7fe80d6917b00341858c5481af2ef467b8d0107c2202a002c00d0e860c2c00280d70f4b11cc0c985b3184231846808c3b01a23d3c5d0815681af0034183830b000a035c3d2818f04be46fa3d2c5b31a191d662d5859d098713441ec4005898611cc006830b032e3ff4006830b0e864364588846f08e60eac1838465117a1d640029099236100160028b948eb32c4462b800516862b440ba8ad689871e94261816505fd1d3e2de90c90d4d1d0e303800d070a2eec1858743095201b427c80e7033e02ec142474382860e14254424d854231ba100c24d0496093c5cf400d840200340a690e6868b0d941a2469f97ee2dcc0b78c348c1b1a7c5f445b38e86135a2d0c1ed05650e9e2d085b307ad00de6338036840300343ac90e6806f1a2c34680370a8d077622884ce8353372c69d83a70179001600281a8814b2f9c5f440058dea1bdc36d8e4b014a42cc0028b8e814b2d2c3cf8b4e806f3b748b2400d806e00341c284a9029e429418a4037806e003483e81dd14ce02920eecf7f0402133a052c00d0c1a00ec2328bc509ae0294852830900e20d841c08a571d6607747a78ba9025a1e7c37086db0e9e3e6c5b740a5978a183423280a5147229647fe8ba9158a1b6c37a8256806f04a40068465186211ac2388b15079e13c4306803b20fa2e747a786750d1642f47598ba9005604b43cf86e10db600dc8528309031a01c41b08a5716261ad45f788ee806f2ea40528b6d0dea00ac01b80cf03512c566188bc500520034306803b08ca3d3c5d4812d0f3e1b8459f90a5061206341b08a57162a1b1259fc4650c1a2ea43cf86db0dea2f1412b80a4960713dc85e81a095f7080c64740078f3e001c37047439fa2134235fc03f0d7e015439e874315f507f6103820d03fa075c6344aff96ea05d45fc4afb86363e3c1a34a7397fa05d45bb4a6788e630c2100c0a7010e372a01bccaf196e03441b986b5006e0804637906f192d001637a86f70db6392c002811894b302942328a7302d6183409780f101e6046245dc0f1204520ce5e98d8a8fcb11bc58b4759829e0c521e8cbe107a11b3651a82b6874b13c41d246c794ce34ea216c5f508591abe2e087588d1313143f245e78b7a49ea0f1c2c303c515361048b3e899b04d457d44198a5620ca208c5f5251d09b627a91788333179c2a6418381921b1a069c0d304d9047e3338a58801b00340a7811e8243067c88c80fb0049047e87384a9070a2e92006cf4f023e13dc006411f824200340c191cf0c0e047c5a28607030600340cc811f870a3e5c254814d023d06665d08aff18c22fac37a86d10096))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc4d38f6308121ef448b44338ee64ba448b4415889e19747e643e983ce060407f825114a60fa4509924b0cba14cc4af82eb0d490fa64fe865d0829079e0c080ff04a2079c1f489a313220be42b043e9933e265c4a1886513190c6618c825307d1079e219849303ce28522dcc6310c5618cc5a341e783ce27da249c43304a228aa219c2f30866081c249895704520c043f5449385e61974352895c886709444fd896b0cba0bcc33e43d38cba26dc352894e84a30b341288a5304a210cc4c78999037a137c1e989a90926382a219d24b0866137c1e985b913ba259c4df8a090602149c17587a90e5a44ec49445b9837a137c1e9849313ea16e4180897719f116e666f85318682292a128c2cd04a110ce26f81bd21a90b066af8e9c84a30b0433684df037a43541e989a90926149c17c8251131625144c0838d0b923aa43e587c7121910be162889284a3149c3368251129a26444c4838d0b921a043e587c71231094621785c91286149c4c6834119be252434087cb0f261fec1288318885f382c4bf42c185820b3617f902685830b044b284df037a435496789df13821a1c29383d314150b06160897d09be06f486a82f30cda25742f583d3092610bc2e4838d12ea112c29383410d02337c3e587c90f0e0b348a4442f9c162552169c30105a50b0626f81bd21aa10bc16083d313a21a1c2938a4c87a706f41e98067023a46fa1e9c5f10cd245f440083d2885f4b3c4fb43d39daa224c29042c18bde1f420f3c2f31d4a13ba07fc181257a10cc50a84330582284a00dc8fb0036481c32686450c7a137c7f984c5037a1a640f3842f0a36297407f84a4858310cc1608531132a0f4c4d445318a6228147e991dc8a63281c17986e4886710cc2988a528ac33a946ea4531858210cc12c89b10967293432f85270b7a112c55f4433858214c421989f30bd626b40c084b3144a14ce91684ee896727cc5238341096510ce29889af058214c440384330a663a743ea8ddf09de28a2299ca7f13c910ce0c082c10a6227d4525834109be3a743ec87530866273c262868919e914c65a282588967137c0de8cf909272e5c1af8d1306ba213c40e8520858306041608493145a14c45088a171336277c4ff85bd0bc20bcc0aa83910d061f2c3e187791c0612cc31888250f0e477c4b44531942614c44fc899513b20bcc10345318b7a14c44c98de3131514c617989db040e27ea249c4931422285c4cd89df0cd216f417986810f921c743e58749109a0a9c15f85311382481c47d86511f3d14c66e1892a8927284c12c89970cd2137c0de91190926481c26288fb0d12194434c81e703e60ad421790910ac1124e17985bd1d0a2bd43e5877913b626f420692750aca0aec4b242c18582060220aca6912d90b061608a53058210544d7449194d225ea20ac2c113ea3a743eb87d51bbe13bc32e866f1452112c175828709be1ecc17f8b04858329444d88a5113ee096417986a70f921c742f085bd0a920a1c2dc85330a62112c08582a72612018410288910922124c6c982c1082a1c945b087570add14ce17986a70f921c742dc82870ebe17842de844b02163cd4153930900c208144488a430922124c2998d93082a2d82528ca5105f226347a68e9c94a3096417985388c6b468c3e084108b3309c452844af8d021f0c7018155096212bc2cc863507752bc61808af0968f2d1c2594b6d86523b6a5aec2fd05be18fc70c4b5b89a2469a2cac7d70faa165433842bda23e0af2229c2f508a529560b28ff714a92d4e7a28ada83330d040cc4aab889e2d1c3c1459382aa2aac2c9922e96a309f47078d1503ea162c1324b49850e2d1e339929089df05542774b45a4561f5435b87169687112c7c24b3f8cda112c78291dc964b0d2c8c64b23a0ee46340f9835112f10ea601183a890bf14ac7ad90b921a6217c5624823860e09f4411922301f63e9c159487f82f621fa563ca8b158d2c565fa8c4f02d230ca589c10b00c12c3e7478c4695eb0bcc35342d385a64962543cd8d1b4505de0bb8a8695e33d0c169cd3505a52a3e26b8c4c947302946234679947233620bbca8f16ba05dc5a444b78aae41b4962425f811203640c7825f01790cde88c833681ff0e0433c839b217603fc25b8e6d14692b865408a9f1f6d2b5e127825319252b4e2d185ab0c3d15361bd84a083fb15340fe8c730406328a568cdfb05fd2b2633c85a30b560e6c8974ac5954a1b32533c4cd02722f5252cc37d20d62a7a0fec20b03f9295e000832915e1229e6248bd7054230fa0eac21903a921ee5af850316f50c7e1bf831e901701f45c2479d9dae3614830448181ce18742404173966605cc0c044c1891e23820b9c76f062605cc0738311043a1d1c008837f19dd05ce686817309fe13040cb83f30edd130626081911a1913068158d0d02e613fc0c983df09820eac3ce8b0f16a11e7688d876e89831dbc0b984c109fe0f7c0c9887b1a0e308467b846710151306435876e85ef119c003429ba0de2b2487840a38192028a0b9ca5902e60bdc3b788a7098218f469f41738ede296417b8679114e130425f863d0c8a1e745a380f900de019c14d844507e2299c0b9479d94b21e7452b4a679c42000a52cc76f14b20bdc686924109e610f252cc76f06220bdc88d8a5914ae34b47fd831315061f4a52cccd918c205e45bf4a579652) (q (ReplayFast.packedGroup 6 0x1eea0bac38f047e0bbc2dc401f803e13a40de8ec105a610a42e885f524c249b429091d51e9e0a042e884ab0cea05d40bb83190d16208a169c25909d206f4760801f062e24fc16989d0862f13a40de8ec10bbe29fc49382d31379007e18b801f145606ec27481bd1d8202ac12c84290ba2383c290896b1e9e0c046284317898e474427481bd1d82147418b822a8633018c22d431790d63dfc52e851a803f007c13f89fa85cb35f4188401f837613a40de8ec1003e1474055822a803f09fc303801f05ca28aa00fc4e9037a3b040dd80ab0cea499456d8f4f0e8e04440899007033a148400f801915720fd41f783eb046a0c5c5548f4085cb197413f81bb09d206f4760815305ca0b9c57880fb12d50b968158f7f03d106ee52e81ba84ff13a426383a123a24a5425d902b0b3a021c0de91b0845746c47fe8c2280c3060495e8061045626c2121c3291e6908ae03089970302003c030822b259a2632115c99f098e1e2a110c5c104e20894121406183024af4007818100c208ac13f82e513ee0bac110815522fe1ddc719828705aa089c49f4221944e217411042e580c208ac13f831913b617ac1728155089a45fc1d682eb16910eb6114924f04b10b960de89f9107a0b9218cc061045609fc17582870b26112c32e867306323b3c1fe431985d60a1c225810b0cba19cc12c85d124c6383c15f90070a163cf454a8efe8443174492d92631c1e088421742e58ba209f49318581085e383a13fc06109be131c0de831924aa498a115c27f075a08ac4fb427f80c20eb413f85df077627ec0aa917f07220b9449343bb8bbe0f4c53f8ecf07763714173844b0cba19cc14383fd925a28741f4c52503a62a721e9c5df099629fc1ddc673138624b411386b909da287451085d50caa2b7a13fc3ad04fe276a169c2ef101109fe14382eb0b26278a115c5e11456285449f815507220b9427742298c5627ec4de823f124d01861e9806112fa25ac0aa82eb07d101861e98061045609fc2658dc51d9e0b9c4fb822905a605548bf87771c664792169ca27143e24bc40282870216074c2e3809514dd09fe11482eb145605542c489d084570f4c1698dc505ce0c04114822b04fe0eea115c3fd0456274a169c3d305d60c0411483ff05a605545ff89fa85a70c04114885305a627ea1ffc9e322d226e21e9c4df098e06f418c90df23a618e431f92ba80c30eb403083d312fa25ac0aa8dc505ce0fa64b2865d050e2aaa1e9c3d3099628ac0aa8ecf127e290c192871a87a7132c1808ce0877727ec4f18861125901861d6806112fa203c1e9896b071e44cc3b987750e921f6c1dd840d106a0ecc4b843bba456255a030c80f00c20bac11489d10b7e0fa44f3892f248e1c2c6e1406185d60c04114880f00c216fc8e583ba80c301841fec155060208a4415885313b5018603089ba87d3055431b43d392a629fc4a843bb8b1e0eec2df859b0bf2274a1ddc06113690eb6303831989be131c0de851d252e1102179c22906023dd2030c3d31d3a1f546ef8d3309de0eb44a9400f80c2003c4d7401b8cba3afa007c00f176a006a166cc4f16e205ac61941e9a4ae21fc032401b801e006c0c080fb81fe03ea05ccb7f19b205ec605401b830206f40c0800f0036109c21584e922321f4c3d7401b80c2006c0f4404da26a3ab42128250803706040de800f030213a4030852109d2013417984e90ac6006c27480b9033a3d3c5a940b994ba3dfc7fe8c510dde294a026c3a10ac617ec3348ed5009a0ff408e814f01720d443d282cc85e713a428b91d1086a061496283fe859b25e43dc425186961f4c128422b8cba29a20f4ca1314a625ec51486ef02aa20aa030c00f176a0182080c577164901860078061020206020f3c411220e30247b184f70fc5040621484e9037a14841668a5b02021044737837b096e444a080c42909d206f42908a5b24da158c2fa84d502020ebc1bd82b122260bcc836835a80c3079c4d8825903ce018205ac65d132d01862de8061135207a46d0406185f2060400784e9037a44642de86a70f961de405a822b132611340858edb00c20ca424682f321be148421084d485e719a416288290d32358c128839f064d08ae775899e816b17ec334911907420c64591856524ea10241fe804d0696094405a87d281ff19a407f41e98cb61f0c68e8e1083cf003c0c081e703d2105450a41e984b208ac07dc4e9037a446405d860301f607a46b188ed009908ae17985bd1d0a259432e83e883cf060400781e709d206f41dd41e78cd203fc17981bd03ce08ac35387c90e3a1f7220ac4b304b10fa62de89750896149c55f40fb89d206f488c926523ee018c07d81ee877747743e18d650cd203fc17982870776478c4be43bb82a605545158319833604747b684570775079e27481bd04b23bac32e866901fe0bcc2de85df1d0a25ac1d082f30b7a19a488c828706320d4441483bb02a6079a1ddc5fb0cd244647b6819d0ca2116405c80b50abe009218cc5fb231a0ff42b2840916c1094605a80b90cd20d441a58829179607b4039422ba59e258a0f3c2f3167e165c1dd40ff960e08aa007c0ff1fca03fc0c082cd030203fc1288a2d03ce0fa44d989a11332113c4a5898f082a003c4d4834108661dcc3a98793063110ce6ea898e801f20bc2f88433130e003c949887305fe06fa219c3911b36) (ReplayFast.packedGroup 6 0x18d20f3c4f314aa0bfc05d823f19b505fe11f80a90a0224ac50b85cb02fe4c149438b1282ff02a428084f314aa4c140f340bb82fe02ec05481ef03d9051e17386750a02480470c8d710c76127c2678f93219a220c7448e6f17220a041418c871dda0a7415191a31986301c0a38d1a83db0bd432e824d125902ee054817f03da07bc32e827f0426096405d9225049a0c1205dc5d10cba02ec22787e9122a0ac44c285ed0f7a484c4a440bb8ba2215c4cf8a6912d602ec92d827d1f6e383c1c382151d0e2b843ef82c5062909fe0f7850105fa084c12c920116ba336c24f84cf030e108c749425b925a287442889c283df140424f92dc83db05fc13f80a90a020a2417a81ef05fe0a2c0f68397064209648e0827d0846174c12d8fb71566155c26883f6864348ac29c87d5145229c44d741ef85120bd41098259119a1974144824d03dd0a264968eeb127907be514828912d505fe0bf8231064a0c8451589b103de24fa0bfc0a914a605fc49f4321815213cc52a8321091e4a540f3c501093e079c17f8cd6864302a41a584f314aa0c82192c2eb11110c864e889b1127e0c9404e82eb044e0a1c7a586b90b9a29bc3ad8a43039a35942ea86551b6e151c16a832124dd0d2e05481e709e6295417f8501093e135c3ae431785ea089c14381550e560b52145c65d05163bac182c99f14d225aa181c997146e259205ac9fb060618b405a8dc70e5d0c0e4cb8a6912c90bee515822520310ac64cf92eb13090a2e24889ae851317b4251427f89e6295417f82778486336a139cea11c2909362278ee50eb63d2a11fc2f9047d090e17a82eb05f2245a112c9730ee1084e511922a83e33bb45ad41ef850e089c0aa82d50e62405a0bfc17f1a7107b62698cd883cf0be417d41bb8846079a0d8c24d194905fe4b987c882bb018c552816702461b32095c041008e101a083c4f3062d03ee70f8962810f021c17e800e819b137c38740a98302021c00781bd05fa21c491b8085037607a2043c003176a007a026c5f509ee30240434003803e003c0c081070302007c00780cd04b2060400f800f009a0c645298003025628a2001c0cd1bfa0a3427481bd223217ec33492bb0152159407d815d236e1ff4001817f147e283c49d8f2703a61e145b18c411c0605ac3c1417f89d206f488c828d0cd24aec054856512f624f42298a4082bb13a40de91190aea15cc4768a6305621482095ca1312f6113c91587d51bbe366c3eb875f0fb21de4384893d139e0bd42e0822504e21abc120856516ae07342eb82430a85041e45f810682431294290409b80460d6a026c181001e007c06682590302003c00f80cd009a04ac0ae809b020e048204dc4e9037a446407f809a82bb0c644fd412b8302003c00f80cd168a0132083c4e9037a446408340cd863213a40de842924da079c26a404d801e060400f84e9037a446414680cd01fe19a495d80a90aca01344b48a1105f224ac2f18598809b013412c40cd801e060427481bd22320334083c405017636ec30181ef04ee358c1cf88ed0805013600f800f0302041c02641218ed20be43508e14819b06040078319145628544be844f1e0e1f243e587790e1219b41ef812122920a2c14485e91e0e1f2c3bc87090f860be433682590772224449f85bd044a09c492282210d5e431c3098097019a0dcc1ca817e82430be452489370b7a43d413992450d5e28ec0e689cb0aca175c5b6854281370be41ef8a1512ca211442489270bbe1c5c1388dc10e9e1f2c2b283730e12491c04d812b0151041e27481bd2232101405d8567221607c40b0812106a221b2026c181003e013400740a98cd237f48c6907701520d2c0f6815d02462a8a054c669231a41dc1a884b8809b17ec1ef804d0152041a0bfc6b30ea9041e775897c81530b1c77585e30cd216f449f82f90e2e3c2411282710e9e1f2c1828dc10e121cd41b9924725e24822026c31909d206f488c85fb12d61c5c3e58709125a491c02689c2803f060495e801f14a602a40078107030205fc255924f09aa10140de821324c613dc7628b7d032628020bfc01f142602a400f800f020e4b344f985df22f648ba083c01f14a6007c50980a9003e492c43289f5003f02a400f89f71baa1dd43e68d39127d007e0548eeb003e276a054c00f030202a407d410585ea0fa207dc319145102a6007818101520c6451540a9801e0604054831913f63a744ad87d481530604007831913a624741d689591a721f0c68e80a9249e48ac4f040a98302003c18c827f0302003c18c891d0b963b443e686f101f625640de82c71bfa387c054815316be2dcc0bf8303020e041439986490dea2d3c0d8818f16810eb60c0800f0bda0c6448e85cb13a6197413f8fe88633137c52a431782ca28f217dc2f51281026e35387cb0e1209c411082730e9e026c0e8912484ff279417d891c847f0bd449440fb936e027448e401f85f2081a007c061176a007c4d8801f132e060403080fb0302003c030801f09d206f4760823f085217442fa926d0a424754263848d1e9e261434b890f071e042c1e8423f89d206f4760866f037602ac13f823f133a251c4c18913071e1efc2f68225013a17345358d54847f02ac11f898505a702745c0423f8bbe242432e91c7121d006e2ef801a803f01845da8061001e007c0c04177844e45043828e031aca))) (q (ReplayFast.packedGroup 6 0x3e61bc8444819b122c05acf0304c502a606f83c2813b2fb4617816f16d502160428c32810f051407c4085978e2fd2033c14f094101860e985c70489013e362804d8dc220fa00fc4130a0e1df43bd8ddf009d003e00f8067001e06040438dc5009a01842e886910c7e0b8c0de8313246e0a0c0f4400f80ce3f94007801f013a02144cb409d801e140450a801f001e0a1c175810b009a276c2f580670ba206ec4b2827d0f22383c1c3809d086e249c2b2828710964864501857b039d0276033801f0ba2383c3c88387001e042c02689bd0e863e040898b4b013a249a053c16516b9019e007801f009a019c03080859d460bf47ef923703b602a2033c01f00ce003c02689fb13b6212442282591b62042c24a8dd5092e1dc43bb871d0de602142d4899705d60a1c0aa82a7261205f47314085801e01344ed841313f60e442f08dd50ee61d4c1f380ad0216140427f8d6302263032033c085001e007c085804d13b609642098501093e019c26480cd1815019e280843d19fe34046818c03096a40b40888113186e316c00c806702d6029c43d4085809a060418c8060801f007c0078085009a02d47f28e370b5209642098bad0202041433982870256288432f80fa8203140427a9295087a123c67e40b5801e02d4042810104b102d600f800f0a0201342e880b505fa08c47518b5d1c5248dc337865d093e05945c884ff052e04fa05ac00f010a140402680b509fe127c7b48105050e0bec32e813f891e2c9c27341058256267a07dc1ed144102d600f800f010a140402680b5027e03ec7a5844b0ec21d240a389d10cde19744e3891b130a0a1c082414788be357449940fb8be217442b88f630caa4bec1bf853e816b007c0078501093e021405a80fb1e961d843a489c91aba24d205ac00f016a021209fc01f001e140424f80fa8177104c55a4085803e0214007804d1c6e16a44c685c313d90216026800f0a02021425584ff1c610216042804d13c6003c00f8501093e02ec07dc4c907360334753863d1a8e42dc3b7911b23610336815811108b2351a05dc04d13720134007848f0a02127c05d8f4b0eca1c843ad8d1d021627dc4c6866f0cba484414382a712ba139c15f827d241e2a4205dc501087a0964280849f082e123c67f4085803e0bf491b800f0a02127c026808509fe123c2bf40859ab6007a007c00f003e02ec0428391258608c2042c01f010e35c40c08dc5001e03340de8fdf062202140ea825a8177007c04381811b8a003c02681bd010a48dc48f82f500c9007e05d801f142502be4468dd4803f04fc02680bb13b6007c0e880af1fca3c1c3e18e03177e054c8bf814701f62652057c39105f219b42f085bd0e2e104c5668fb30f8a1f2c5b0874f0c62069c0d287530ef2082c3c383e7049201fc05786d5108a3e320e8c1d103de3f944fc41ef8f0209620e8c9fb05f217842098b610aca1c5c3e18d650b7a181c27a826d1dc6281c544899714060a1c3568eab12ca478c0a9911d0c7a11245b6853e828f2b3c49240bb827e01340a380bb003e07440f78dd50ee61d4c0f886610cee09646ea87771c661dcc3bc87530722178420983e3135e0cf4175919d0f4615942c6927a83df07bc1099301003e1e0405a8a468427007c080c413091e04020f7cee309ea28a20e8c01f03a237543b9875303de07c60f882079fca09620f8c3910bc2104c29883e283df198433b82590ef21d4c1c885e108260f8c19e919d0aca49ec2e0893c83a309b45144147809a02ec4fa413f828e284c026801f028e3c1c3e587c31cd21de468e8d65027e28544ed8e23140e0c0c15d89270aca3c9c2f38a032322096209fc01f1e0e1f3435d87c31a3a1f2438e875f0f961c2417c8a1513b617ac103869d13f62124422862d0c5e461449382230b964bcc08593091e7a11840e8813f092a364a0f6c52709cd051e026801f03da02ec0a389f483db02ec52941e78b4a16b430f41bb860215ac167417f85fe0c4a0a3ca231d3902d632f8341016904ae1128dd4820314147a540bb809a2af400f40b59e961d9c23440a982fe249a026cbb5009902567448283110619ec1ea81f12199013605d8095020202a4280804d02560bd40a38423244a127c0dd81e7016a140424f899b13fe4c140aa8c39021647ba0f3c2fd16ba061c7494147815214043f78146839f1f4c3ef8314828f28544fd8997137a0e3c18b822d0d3608a2095c04d020202a428081470256243417e849f1f26335a095c92b1242055454b8d57124603fc482404d820213cc095804d124e0b4c4de4101942a040449382f5039e27ec4cb8155152e355c50380ff12c9073e75182fd1fbe48dc0ed817f9a86280a080c0a9124e05fc17a810082ff13cc94a410189e629544938259132e26f42e0810b050e089c04e8417039e1ae453789651406073440d85d50caa422c2a34095812a02ec0f3817f047e249c50989fb109607b478388cd0f961af44b28e691c4617b45038273020219a44de828d0fc2108c73791a90aca3c9c50140958176079c493823f012a07b650989fb132e172c2574095815202ec0bf81e703da0e5c493823f0a02284c4fd82591e0e172c2ef87cb1b3a1c240a98dcd1c3e16944b2827104421d3c04a8409098507b6280823f09a6336417f91c916fe249c04e89bc825713cc02683a1085a04ac2088c0904a2) (q (ReplayFast.packedGroup 6 0x18c85e90d90106446c02b831310fa0bfc33a81470d161dbc0c04085801e009c0028103029e035c00784f909ca13c427d816d03460c34184812b049a0212081c00f004e04ac0b6800f09ca0014184830d0346035c27c84f109f60b0c0818145010b05bc04241459c32051431e8610820700140b6812b0612035c081416d81ae05760958ada81af035c002800f09ca05b4184815d029612a41c280dd061a194c6b8908d003a411427884f909f60b5c61e81a309ee11940b78cd118662ebc66986d9199d0576002816d211a03740078309187a0c3400e8f490316068c0ae84f901ae391c2ec86390c7a1a542438b2d079e01ac00784f909ca13c427d816f2379035e002816d001e1394184815d01ad05b600781290781057627b80050e8e3b1400c908d032d04fe6038c0f20ce2f92095d0070009042e57f8c5281230a846474087810e4934614408782da05e45aa406b8c4e18941be85f106b10016002800f00d602440de8087021640ac97790d905fa46c426381a68217452c56d8ba1099644aa07ecbdd02e230a2043c091001e04fc9774065810e0192048c091037206d403581d1001d02d60e780b514c9035e2d980cc8123003c094800f000a01ac6fc91192606067c3358db3051e0a440f6825e810f307c5af817b17b501ae002806b001e13c427280870cea035c18582fd025219ac8078db305660a4431f8211083604440cb8be302ba46c4048808f0d1a133c2db80fd04c241f414240f783fe027206bc087001e13946d983110c7e061c07b409582da2f3a043c00f004e0bfc00781291b6618fc320900f0cd613942788311030e021c26880cc800b003c18a81bd036a06e40e8830f062a06f4035800f012a001412c4095862a062c0c3800f09e202540de866b1b66194424380d7099e3d2460840d7812a08ec18a818b056641bc03580d71b6e07f40d881bd037235e419e81df001e36cc3278187031a13e433a81b5235e17640959075211a156403a8605048e06140858ba8830b291413a85511e522e2207bce470d2234fc26785a31b9503366058c3b02e2336204ec13113d5025e04e8cae812b003c18a81b501ed01ae0078129012a003c04b80cd05020a0c03581b5061638640e7826314c901ae066827d0502025403581a5001d051602381b9036a21543ef83790c4d025e04a806b001e025c0a2804708ea11b41bd8185050209f44398877035e0c440cf85f507de0fe417f8667044a0b642e78656830b025c0a2837b008e0c546da8f030fbd051604a800f019a09f41418145037a157493683af082213520a2c0cd00d60a0c13e80971ffa02540a2818524fa10445474145812a067c066830b1a1a134452a8276819b025c18a8db50ca6428a04bc09502fa003a04ac06b001e13c4272818717c602540668ffd099e46c204ac00f09e201ac0c38311012e0bf403192b30ba219d418a828304fa0a045f18193032240ac04a80cd08f209440fb85f110bd03360358191001e061c18a82810506025c81584f106220bf413e8151049229f204bc06b030e051418840958ba6011c237815106ee21543cd836880d7003c04b828104fa0a0c066804109ee06a404a830b037a06d40c681890fbe07bc924902d020617446b892011c32133c8838a650f3601aa04ac097019a0104140800f012a13940db8a5f0335025604b80cd04fa003c04a86750ba209441a48129059641742f8808a812b003c04b80cd062213dc02082ff12c20e7402083d512c219ec27b827d0ba6025404586170eb1033604b828304fa0a0400780cd036a09440948b3b04934924116410384860212066c229001d025e0078315037a06d404b818d031206e40664097801e08ec0818097001e0c540de81b90492133a04eccad174e32ac36c8c2c812f003c18a823b037206d4128809d012e040e62e91d2813b496c3b58431153d025e18a823b205a003c0818251008a36cc1478867037204a40da81bd019a41bc2e8860704b604ac3cd81f9001e04a4232869f013a183413489070426025a134c2ab049e2f441ed8b8e84b73bb41e484191356189a128ca1b001d093632984a88477003c09f830e81ef03dc0874097849a025c11d8b851715093659c880b169909267e88dcb1a761afc91c9252836306c45f441a5825219ac01381a50b0e49f41aa80628467155c4d54137826e04ec6224137989204dc5eb41ef85be191c17082331c0e3fdc0d081ef0179057e0af8dad0d8d08fe6e5815f159108b63358586845304a40cb42258cf646aa110ca5718b20e9a09cc4cd0271084e09883da83e340dc6cf41ef9fbe0a540f6c02510fa0d3a0f4c483008e22120e8c1290199073e31c863d090906ee1b98af2834f018c0d2c1290cd60cda092d119025219ac09241398272299c0998bc281af29642ab858480d7364406b83d700d60c8a092d303024905f6335817c81af468406b83d6819b19ac6d9817d0ca20332092d2b3110a04940b3408d8a5602320bec1291eaa36ca0b7c2f505d623c4192890b121e007c48840fda56606443358db305662a940ae80fd22a6194413082110b0e219c0478d870c21051e33582c312621f3c2d38268828b003c09fc02705fd04ae27c84e50cd6040c6d9828f154a194443383d72376121c6c885a106ed044e2818498820b018c1ac83791b2203ec1d341019f4e1f3a07dc53d14ad) (ReplayFast.packedGroup 6 0x1ee00288ff000a03a4285810b07560f242808c631a122e0409e80c9014606b481285cb0dee368472587c30142380c03d84b08003000411240a9800202a209fc001126104e60008a6081170004045412b80024332092c00104b9048e00085b6821712ac26a40e9827e001407484c511d103a608580050a42048c48184e909ca03a2091c521000a13a44698dd50eea1f34090cd39113d042e2758520820b04948b0410386360d1a080c38d0fe210343a2874d07cd03f62de85c9118103a647192cd11a9038e0aa8174804b3f7c01240df881a45d206cc8b50602229206bc7a7229902562ef85eb11a1024e2f682f28123469c3ce406f82d63df202cc3bd063d01060178534802700e4576400d81862baa000cb330c861934000805d0082004c022800d00de145c7c885f3030e4234443400d8002016402e800d095201be0008bb301b2011c02280430a562cbc5568a3310822c5a006c00101b2011c02280430c861934295800d0be601bc28a8aa90ad101be000800d0c9a190c2f9805900ba0482006c50b00020364284805d0cce01bc3c78047008a411c006406f9766036402380430a5214ac421886f10f22a244eb40559c3215f2000c00116690126073806e800301540028049208e00041948529146223ca037c385111d012602a86430c9e14a4295857d00920c341a482b4809301542008a0d0092404c0c0405580de015429585290afa035c821405580aa01be00285a70b3e1884818405581fa0e242c18215009214ac294857d012a41e47bb40498092142c59a404982560124037859f0c760154348406f829601242cf863b0d2214840378091028e0c1c0c8900e8123148404881950246024a048c59f0c761a444d2816102cd01be265912b028d01260de804880ab0c2c0a3404982ba01243a3900f200e01260a2850101222bbc0718101020614a429781671ed6015409c89ef00de087c157804880ab169c2cf841c8093037c294852f1ed6169c2cf852b0afa2154303810509ee47541d5805500922b2c0638a7480ab015408581b30df61d0420f80e880ab000401780551caa1ce420f8aca82cf00042d385290b3e14ac312857d20162cac22e8a988123051404890d9062502460a280e30b4e167c20e852b0a5215f4321864f0b3e14bc707809082c30c1c8074145828a057652b813e8297401c82141478b4e14a42cf852b0c4a15f44ea41458a42140432185a70a52167c295814721b22bbc31286a90afa1e3c2748144828f16c43278ad0828b139429585290afa14b4001835f2016275c46f413f8a42137c26a400d80020ca4294852b1462003209ccae515360a84580412b8a122cd2082c10512de2b9a085cac103f62b0a082c03f007229e2081c00106d60db458c4101a096413a07ec0010652271207dc501000503a657481fb15b9038e5638a8b155e05c454240dd85de05da04ac5a70b3e025206bc5a70b3e035c31040d980ba016c2c140d793e21892069c2810f3502e63a38196816b0f1426b409588e60252059c0e3050902563118af881230af415b408f856640040fb408d962a03f404a8bda810f0dfc21f4085879210f2041c091199501ae24f817280cb021c16640578cd60ae2007c4cf0d2900160078065000a0c2403590070171003e03281b9037a0014184814b00ae003c04181290cd602d48f38e4703b9020e03281bd000a003c041808c804b2b8c0b0802480d7019406e800500ae003c0de81290cd6009c8f3845108aa182c8ac8c430342020443e406580ca01ac115805701a6003a032c00f000a015c035808f010a19d40a780650936145426384cb01ae04a401382c322c24c0c53e91190626018c959816710fa02cc345810081af3d1462a406580d63d3c007800500ae023c03282fd025219ac0cd930303e24ad48f34065801e015c03280d389ee3152047c00f00d6001402b8085004e05fa042c14f043a04a433580270336067c98180d904c6367c95a848a810707c4268406b801e015c041806b01120212041c15d00ae003c0478083010b04a4335802723ae0212047c0571bf2003a046d1d709a101ae007805700d5021695981e880d7009c11491d70249015e0078027001e139402b8005010a061c6be907d217a01ac002800f09e213940428d7d030e015c0a784a920fa42f41c0838508e211ac18982ff23621a2c3468221099d01ae183806480af003c00284f109ca13e40428d7d030e064c02b80d705fe0c1c3358675256607548d88a390d161a34267806b01f611f40829153055a02342a982011b6e25c433f890680d7003c278800509ca02146be81870326015c06b82ff060e01ac8d884cf0d1a1a2c51c804b0b0219ac5278675256607542b681910272119430886510c9a182c43e8df522a6023c074824707ba443c2be80d3078a042c9538b0914e6046c1b186e1027e1b1410187ec81a728e42b68b59161a2c740698afb0d8103a600784f109ca00140428d7d030e46c426781910272119488f85490aaa03a41e2810b254e2c24539811b06c60c6c84e40e9800a02146be8187161a0962035c00501ae0c1c17f800f09e2139427c8085030e064c02b80630ba2160416280e9099e3b3c347863d0c7e18446fa806b06f21c8c94d835881d303a453e805d0862189c58d825481af003c00284f109ca02140c3819300ae35f40324057a566)))) (q (q (ReplayFast.packedGroup 6 0x10fc1f68cb48027311c09d815303f201a4657805b0156311c5b48b0f0025013e0208ba7009601a40d78c1701e2013c0558b68809f06c40d78c17026201a400a803f03f201c401480c1009e32bc21f83df2116420c65586d5003206a4361404f818200a40d881af182e04c401f81f9009e016e1b581b2808300fc0d881f900da00547a2858b16d232bc0148bc90082311c0d78c17007604c4078883f0dc242b43628cab06e246ec6584041807e00542c58caf1e8a2da40fc8cb5032a305c0d39072807f32b402081d1185a016c62381b1035e305c07881dd0dc21b5c01f8b6919661cdc5968ba71c3a32ba01fc1d1185a00a40d88cad00b6311c0d78c1701e207743708131008201a40388015007e2f24060843f174e0fcc65a403f807e07e40348071002a03d43628cb706ce0d8c1b28cb1195632bc8cd857b088d07760d7883f182d016e0e88cad007e06c40fc813b00b62da474780290192077465783651a310776038806900da07e40d88cad00820744616805b16d23a3c0ee8ba7002a434465a41dd819200a409d81df03ba32ba0efc3650025077601f8015087e0f7c7b086d50d8620dc1b18cb1237632aa052c157182d016e65981dd03a201a402d8015165a08fc65781810a0602920eec041002a133a0e8c1dd008232b40348f7f03a206fc62341d196d2305c00a80c903a2305c0028b6683bb06bc0eac1b1057e47e46234041808232ca0e8c46508ce029653d8cb0808332b401f81b103f201045b48029014a311c0d78c17026207446578bc906ca1b140df86e1185a03c441f41d18362029462381af182e04c40208b69005232b41e28cab037e30b407881d10182070c5d341d186c600fc0fc80150d8a1b847c481191962119453d41bf830e32d2052c04116d200a41d58cad007e06c40fc806d027603240df8caf078a32ac1b18183185a04345f480a5171906fe656803f06ca060c7cd8c2d0da206fc841805f80be2e9a0dfc05f15b101061d58cad007e06c40fc83c9079e32bc655836b005e0744623813b01a206fc02086b518de0f7c56c86fd0436083c06a8c970a96091c0f241d1995a06c40d78c170262073c02081c317dd073e56c81c3831a32d20dfccad063600bc1b5803f036207e4036806900e204ec06887270d6a1cf437e832f196e2a7c64b81c300820f7c56c80d5048e06fa020c03f06d600bc0fc86b50e7e01b40388015210e449402092d6837f07e40f041b185863292087cc2d00bf064c65a4019835e305c00c80f101da30b481d8be8803306bc60b806d00e2039454f8c97043631bc0e18029026200ec08b86e30dba1c0c40f82a1048e2fa481d810f185a006403c8ca90d62094c18d8ba700be32b20d7c18b1969063e1c38a9e802b00546594169841a03d200ac015037e32c2021cc17031e0c5200ac015182e010c24681af0005005608a81b119660054657850b0a2a445c0014015839e05a40d88cb3002a000a0d5c6cb035505a60b48cb1039f32cc0dfc509196905a65f481b1188e03442048cb30a0212341b8852102d230b40c98003174e011c6568ad905ed05a62468be901a23ed40b486f51cb21b442328467255232b40dbd05f1dae2e9c5f783df1ec106ce8458caa836332cc0d7c50d1969063e157818f1952325c5d3826504a622920d4c36f196d069e1b8836506d632c46568cab07f611bc76b40e181c20f1c05541a58bee224c13c862483431efc3b8875f1f7e0a8c97140eb859203aa009c0770072032401480131ca9067e127800c8333090c5944185800614720bfc3ed1eb902a6054912a82f7172414382ed0ce2118a0bccd99106905de1d291d7104218fc2ad4175853641bc10b8fb682e700140b641718006146a0b7c8011c1e2d443cd81b5058a24e20b6cf3905fa34b41188ea302a61a4c45284c70bda05b446d922f11c905b617e8d27046234b445285ed0d26131c1118f3902a621c446185250b8a1ffc47441679c6e23e40b3889f0a4e19cc7f282591e623c8c2ff88a5050e0ba446991af11c2197c225816d0f6615944658707184a36da0b6c5270cbe2d0c3db41678b5222d2057c287015d05868d788e082bb0804654414ba5ce24020a3c49b093a21ca082c38915a6218a074c5090005025613e8e0f03ea099a018c2e90061009618092730c5636fa001c0250006131c07d4025a57a001400184cb098e009404a8105120205140a388c325ce17443df87750fb64844452926301d2383a0a3c8ad259a22aa0a2c4291ccd025601280050006132c26380951186096408292e70bbe471a07fc0ff15bd04162728104812b001448040258006132c04a828d0ba23a8c17e8dab1a4e0c4c6a88295037e009419d85b505020a0c31e8893064e215430f4095800a000c26588c3071e009c11892e7051a0bf479c831306223b0c0a9821d050a039c04a8520821716fc2e6889c812b13a425880951bad03a621d84390fa5000e07480030a163e2a001c003000a23fa03dc65f0331000e0748003085210e421d850b00f503f647088c30582234a03dc7d3127236d48df811d10e5000e03d8003098a03ee00288e88007000c8eb84d4800701ec074850101f61314210800311ce23644758a87119103ee08580fb01fa03a46d087cb0f861de468e82590812177c309826f11c20c5474e8581058a23b4469410b81f62402051c30705b9) (q (ReplayFast.packedGroup 6 0x1a6022879880cf0114449405f808a223a02ec0451115016e022887c80a3011413d404f808a21da026c04510e9012e0228872808f01cc022c0050ff1007600382650402229200cc5e124ed005e00b801d0042008c11a80188087137425f84bd0b5619147dd403f8dae416a01ec7730fb221a42564039828e127424d862924a6145469740298ee61f646a240198cea174409c40158cd638ac0fa8d150bfa3ea41178353023e28d40938f32802700f4763400780522e9c0878029174e010c6578007188e00fc5b480c90032392c0098cb10072305c097801501e205ac2a283ab0b1632b40798f88808700fc00c8e4b002632c401c8c1700522e9c0038c47008a30b41d8811308ca119c65a905f195900fe0098cb1000e311c021803f195d010e0148043174d0116014805e80331b740038c470072305c0148ba70032043a009cf4f00522e9c0038cb503262d940038c4700522e9c0098caf196a064c61680d100720292009c007188e00e460b8029174e004c23d814917d2413436d86f504ae13dc5b4404381022b54659403980522e9c0ca8cb4805b1b2c57e4029807200140168c2d000e010c0168c2d005232cc0028015196a12d4022804716d235b485e4047a44e3df2022c02d185a32cc25a8115005202b4009801507be13fc71b8b9715b232bc37c838500cd0106079879e805300a401cc465005a30b465a8191182e001c623800501862d9a014c02d185a001c6238cb3008232bc86b8b6900ee32c409e8005016200b46168007188e32cc0208caf21ae2da403b8029196a32a40c88c17096a32c409e80050072004c00a83df09fe3c8c4528e3704a63a6464b8cad03ee119c0e086f911ba046c6be833f0dba2fa407686b08083001c6238cb1007f00542818180805b00b40a980ad000e02e2016cbe9000e311c09a815316ca12240038c4717d2054c5b280c315fa00b42f783df17d2001c623815316ca00fc60b80ef00fa02b457b86f50dee1b9c725815902b612ac226819d00822b646579049255203846c78b690ee6151489d8fc88083005423f84ff1dae38dc5cb92a8807f001c623803f0dea1b6c00c403f97d2001c623815316ca030c57e402d800e311c40886d50dbe00b400c8c16805b1d1c0038c4710221b4437a815301862fa45b28afc803304bc7b24007996a06345d38ca9000e325c13282530013001445240078032001c0208cb0800f0064004800708ca06bc60b8cb5030e30b4078818d0266119c65681f5022e0d7437086d7007d00660048247000e06bc60b8cb5030e30b4078818d174e0064658813308ce32b41bc8caf17de426a00cccb5031a0024791800708ca061c6168ba700fa06bc60b80f1002a0e141bd8caf195a2fc470e84ff0da612ac374800502b5002665a818d174e061c6168013001232c401681f70a9201041c2838106f60062020c00708ca00547c8402d801232c40038465035e305c65a8187185a03c40c68ba70076005401181c1038a31bc01681f3258a32b47c8807d070a0e046578cab1c3a0c6c75c4019995a32bc655831b0689002665a8187185a06bc60b80f10266427c0038465035e305c2338cad001232dc0998cb5030e30b4078818d174e004c00a86d7007e00641bc8caf17de419c63781c500810066078801900830cc408b86dd0dd213fc2558005106100fe5d383df07da3d845f78cae8033008c0f9835a80130df411985570135001e0098cb5030e30b40d78c1701e2001c65880350dc21b5c0c68ba7001232bc70e8cad008e2fbc654807d20e2325c82d824700321f7c1be834d196e20e48338c6e803332d40c38c2d035e305c0788007196200d40048caf031a2e9c37086d71c3a32b40db902d2551002665a8ca9031a2e9c01f8009008a0062004c00900261f7a004c03f035e305c65a8187185a03c40038cb1006a1b8439d818d174e01f401d8013002a0d841c3837f06f232ac656802f06360144081800907be15242a581c117e613fc255800509f900fe0d78c17196a061c61680f1000e32c401a86e10e761b5c0c68ba700fa00ec009801509f200fc02e8361070e0dfc1bc8cab195a00bc18d8103001215242a581c103ee1844123887d101a08bc5b48e3d010a32ca01fccb509e203940d78c17030e30b40788007196204cc654818d174e004c0da87df163e325c1328253102e1f9c0aa8648800f32d40c38ca9031a2e9c0098015091a053401f8007081203940398b1f192e09941298819102a13c427c88170eda204a003ccb5030e063401f8013000e011c3ef4007996a06346578bef035e305c0c38ba7002a32b404b81cf06ca001c3898be8807f0e141c0837b012d006664b826504a62052009c013185a06fc0ea40138026311c0d78c1701e206c40fc8c1702624212009c019002600fc1e48cb2807f00fc0208caf002a140c65a8cb108de29ea020c0150301006600983ab02a606c45b48019188e2c3c09d88328033070c5b48013007e06c40fc8ba70082311c0d78c17026203c400c8339009900660d78c170262030400c8caf06d60dc46558cb104d60f7c76b846f1969006600c8cab078a32ca00cc019035101065d3804b16d2004c1d5803f036207e40368069002a04ec037902503060f7c2078caf01f2174c3a88d9119560dbc1b68cb719621fd465a4013807e06c40348071002a01045d3804f0026) (ReplayFast.packedGroup 6 0x333c66e802f006e416c36a801300fd00360ca81911866313c0468baf00fa03846688f4f17ea04d40068ccd033e329c0248cd307c21222006c0e119a206446198baf028602340068ccc81c3050c06b85010252153206bcc4f011a0c440c88c33199a06545d780d7026a1d1c5fa40d7868600de129807e801b01f46278cb902761224006819f07c2094c6538cd3006e326a049ccb9040a024c63d40cb818606545d7408d8e8e064404640bb9ae2135a027c36d06ea0d9c0278ccf19ba334466d83c5066a0fb40bf848123f610f204cc0c309ee2eba049ccb903fe083464d853b19b9010e0fc80430432086c10780071972337464d836f01ee06ec0658cd307922dc203fc2af1935013e1b3836d19a20c746674043842e013a008c21d06fe039c0084037842201ca00ac03711fe005433688d3071a178407085bf075603f475485bb00fe1f2c2b287490ea61de486583b70c260cac065820b113e1e5404c8237114a45ac47c856f1f961e5c19e83e4802b240401b80430756005426b407f8b7e035c7544043806e23fc46980e1075603a475487cb0e921fc4194804311d238340b040438c0e340402190c325122eb40868cee807b401c677403782ce006601e88d30bc203842df89010126060405d88f318be00dc19687450e921d2c0808d1d0efe1eb403f86a324ba356400c8497033d02ee0c080bb11c20e342f083ab176e0ecc267877f25be4972049c0ef176e23cc19680f111d22edc47986950f6a168c26c889f0296238422586c9012622d2078c1791ba903be26388e91ae237540bc88f28127003c697816c807b03841d58607007a1a2c049843d1a01024e01e865511a60e342f082e705fa03c201ec0e10756181c079868d007a014c07c403d91a603841d58607087a059c173838d0bc216fc4808b211a060bf445a889f012644ec452803d01de13c447440f99a063064817800281e70b9c469838d0bc20bf40748ecf01e322d444f88f30ce6089c143872909b61c7c1378fc51e3903be48087f70fe6227c2f0814b11c21a7444082a511f223cc2ea80fe81d30eac303843d1a02038620688d2810b02a41f8808481bf053428884a881a717ac8ca40b7a0c6003a058c519000502be09482ca812b380c6b2915d21dd02262268f3480c744c439887b080b7074c7df400f801e03ec11885df000a01b402d400f800a0bf4007887104b23f7c474823100c601b601392e680c70bf46b888f3089a08c40c0866f16ba48dc0a981db113e009c78c81d3093e13043b88bdf18ee0a6442d405b84621a743ea8ddf234a3ce2007c02705fa34dc2d28173001d014e28680e080a313940694039800a230a01bc66f006d00560de91af175a000a005c02709361274005805100d2005427281bd0252315428f80db0ab900560058069002a126c24e80510a2e1424263867522c204a462a927d0626022495980630d16016c03640259bc623a200ac03900163f040348015004a22e447e88d7118e228c48182f1117a1c5447583910e32054c0de9160804b23fc24d849d001601444528039004a22cc713889c804b002c0348015004a126c24e8051114a22f40cc8e851d7a037c454405180a234542ad83dd08da0d4c31f864b045e01b2012c8991156389c02940158072002c7e08069021623fc75487cb0ef2009446888d7113222ac2ef8e270029009675487cb0ef200e4085800b1f82009447e88a3229a1e5404a4025871a3aa43e18d1d0f961de401c810b0016096445a914d004a02562b282bb114901a627083a280a702dc45240398016200401c88a5093a126c025800b0be24a4c7e380670c02014c46388a9112e389c4624053893a126c025800b23f617c403386010c4e159401c88a51f8e014c45b890311ea22841808a1880a701a402992f7116101a697b893280a70bc44e68e2711ed00e624e800b0072019c04a40398be215e40f58f0c8017014c24e849b00963f1c47c88b51202149c2f2865b00d2230c05784d90016498426387b51562234c76782e702a60e3414388f3113e17145c9400b815e00e42b28fc71202196c03488c3093a126c02588ff01620e2c1c68d2f11a6145c41d800b05ce273447940b19f8e240432d8069118623fc2e480af0072159429388b5093a126c5948deb139a1f2c47992730b9e15ec05888a4815f3f1c480865b00d2230c29388b5093a126c02588e9015e05ec47f40afa4c202bc46940699f8e240424e849b0096493c38a8e8901b223a441388d280a7096447c88b500a61c54474844d00d2138c47f82590b7a149c45a89010cb62afa034c67311f2149c0b384cb12023b3c32d88f31196227c1438fc280a722d412c88f9118601a414388f902ce240432d85dd0a4e03a447487ab098e234c767838d081a23cc465805281d319cc226838f0f4202b6938889e80d3230c47f8527116a2ca46f587cb0ea6138c480865b02f623a426c88ff04b2177427189010dfe036403481bd18aa367c05688d281bf1c5445740ad815a0cf406f4045828601ca00ac015114900e60228038802b011400a40e1808a03a2069c045030902de02280b6817301140b840b1808a0692055c04502ed0296022816e800701140014049808a012204dc04501a501ae022806a812f01140af4081808a041a03bc0450fbd002e022800a80e70114423406f808a1c42036c045027d))) (q (q (ReplayFast.packedGroup 6 0xa943c2878d0f12359438687210cb20b5497a82a901b20c040a98109015623bc2a0401785d200140b38901000623a401c8227058e3b3c2638181002a0e8476784c7030219542ea85cd0cea006432c872d0e121de400b81cd0482006c7ff853f038e15940918fad0bea096200dc26f21162a9c40d88a504e239ec12c40179b6e46642b2908b07063eb440d8333002e096200cc4f3074219542ea80d902ea025c93f80ff0f824662001c4ab003a3b3c267801f0072089c1438ecf1ae20b9c163838f0b9a00a40b3890100861134875880302a623e47b181bd04b2000c00c800b24ca238406c801a8053089c32a85d50f62038c06e872d0bb609bc1da84090c12180412c401f800a227a00ec01d003e227c14380570eb6022455d891a803f007c461805b11e5007e113844d105a018c4e3401d803a0bac479401d85d606844614015803e09644698167002a178448088c3003a00b44748391088600a431580ac805b059c48087f70fe63a9c32a889f11e60a9469288ee803b007c12c8015118622d4831801c803f007c01b88b4803f007c4698167120217ac3fb87f3050e00b44618a6d1d4e1324173863d0caa351c44f88f302a6089c29281d30b8e0b5438d8b930e5a04241c98e690e12016429b8d2b193a4bd4367836f04161b0a016c89f003e234c1c6840b07560b1c0b389010ba214040188a7701b223cc0528e0f24b615ec47c87430aca01ec03791d711c1007e00e8287001e174428088d302ce23a44808dd50ee21dd40e580d9014a2a8447c401d801e22d2006c005005a007c0068011000e01f40dc801d113e08e4038818700ba423403a906f18fa30545cc8c2b01d6093c062803f0dd901c6003801d160601768378e9a805b007c0068011000e01f40dc8a8d031a1a145818005113e08f45b98b55059222d200fc05d09e206f4184807d003e0044003846509a2331c03c8c20805733841278bbc803f00ac03b805d031a13e427881bd000a46bc184807d002206d40dc81a305fa001c480801f114a08b4924902d04b2021413883011129007e480807f04b20604469801f11d100ae02e818d000a119401581b9036a004403f88a500e20c2403e8007003a2a7c107902d010a0aac1278083171e00b45d5402b802200140de800700ba13e40388c65010e07e40c6818108ca01f481682590056104c469402b977230746018cff092e1254062802b10b1021e03880df00bb0c2403e81bd036a05f481a805c80ff09940468a8080fb021c0c4801104ca062c03f807d001102360c7876a810f1d1c0438309031641bc2a74087855e00d2042ccbb17ee0a8463e906f04ca0574452407f8316338a016c131005901f656b8b9b04962e8a03cc209042501a62e983d6807700ec59b40658006148a02ec66b1b5d016697a80a10489004e17f801280af055404a405580d23f72027c0532131010e28a80b0806f029c0074035861e0044188402d841a0f6a010c44d0b29004600280350616004418681e313d20acc02180371ae2391c70c802d03ae44ac20d8a2f048e1f9401088cb191e2f0404f8b8280873f7c696808e806f0c2c0cc8010806b1d1c0c5830b00220c34606829f199100be387800e805b0c2c70c80b2804335c402a4013833200360068011009e313a008c00d161601745d780c7018203146698b71194e00442898cd90152185c0424011801a01745d780c719a602fc008802119b21464009400d808632e4016801119ae123c01b8cdb1d2600bc5d7800d183600845fa80ed061a001c0c3803518663334370807d049e4732021c021002246f40168cd7091e00dc6698371001a306c5fa80ed00560afc049809c806f00b428084090022335c0108bf5237a117466c83c501762a4a017ccdb005a004401780db07e61404008802119b246f41e28086805f0634749402d8302336c0298cd88023003460d802117ea04b401685010022313c01b81ab005a0044010867900a6336a008c011005b00bc0068c1b00422fd4016837b071233448268cdd19a6003460d802117ea04b401586e10db61bd466d804301ea05a41058cb9194e0c34627800515f9010e06880c700b2313a016d0a3000a00bc6698c4f01a200b2017c385005e428c627402f808630cc017800d1836013c0ab402f986600845fa802f0199010e02b8043199e02d466c404380ae010c26b8cd88087127c2328065070a03940a68047001a306c0108bf501da04b40158cd900860b0c73f4065893e11940068c1b00422fd4076812d02321b6c37a8c4f00ca095c5b84065a1ae336202bc49f1ae20e14010800d09523c0c0a78e7f03ae072402b402d801a306c010802d17e901760c68cda80b306345d74021a05a003460d8c4f00b20b9461980210a0200dc832402185ca30cc02c8f4f19ae336c627800d183633640c08e93165a2dc402e846508ce33441f6837906ae0084088405d91761b74725812f00f2151437583ab05a101668158f4f00ca33645968cd900063a4c0c0403781a200dc669404f819202645b840378192030c01b8b71175e10847a240379616033c06480c3194e2dc45d78f4501aa0efc1e58124805f2cb45e34013a37a01641bf83c50c1e10fc84584068023145c66c400d99b6062c627808d0196035c280800d19ae3a4c66c804f062206446198ccd032a050409e8baf00fa067c653801100ba) (ReplayFast.packedGroup 5 0x3e64001804d05b9004e00883cc801f002c000827d05020034014801708a2058c09480348017000400d8fe50022000c0358d290019000600880030cf60c6401f800b000249b401884e9002a066c16d812a801700fc01b801100060c6414081431bfa012c74f83810712079c5698069002a003c6e64001802209f414191bf00a600140058003007e00dc7a785010c0e37f474f80bd162200041d585af0122017c889906f170e229c0d686fb0e82107c1b28cbd19020a845fd400180220a0c13e80031bfa02f40cb803706320a0401180130c2a1864012808f07520002011c28304fa0014008800b000637f405e91bf00a600ec01f8e9f16220a3401b8f4f0a020a040f380a3026e400404782b3172e008c83791470ada2cf40ec88a6807f00dc13e8281002210a4287804524f900de00880030cf609f41408065028a186c30b806701160b1408e81512056065a01ac66b23ce08b424583531589003e0a18191001d00b60088049062100961408283002600d200dc01b005a009413e800505ce22942f6806d0d3a1f5435b8683003d0096012802d800a00b4480402584b200dc002802d05ce177c012814b0d3a1f5435b86a7003d009627c84f1003e16f401288d2805b3f9401640398c3e0dfc97d402d806e13d48d78bb5002219940c08d75001a00b201bc011006e00e40cd4037806e00e6686800d02ca000a01bc0370526000a01bc30721ca1d1c2a74017802e00a2018c2830bea004427480b9020a017c01a400b80160142017c00511c100b65418ab9094e2eec3b740138712053c02340038006004a014c0030b65008600188bc803f000c47f401d8006228200dc00305fd006600184d6802f000c027401580061352007c51d00e6147a006c4d100070014001800d1c8e18f46e28181001e02dc0b388b511d2005448080170cb64b9c02a88f8802f0a1c0109211003100360078003016e0b9c0028167113e22d447489011ed211341438227002e054c00681811d62132c0de86390c7e195447985250b8e4aec8b090df029613a43d080d311a50036002800f11d2000c05b88b505ce059c480801702a6005400d800d25cd006e143867d0042006670888a5244a0962006c00d015d005e44f88b5044e0a1c3b188e8801f000c05b85d924823a9c264839b05ce18f432a8d4702a6001445a889f11e6089c14382d50e5a39a43848d2b1f4a0182001c003002e001445a802f02da136400740178006005c255800f000a22d200bc003002e001400188b505fa06040408014802f003c4cf4003800a227c00281671202000c47487f70fe600e42e68227058e0a1c174801711e61c0419681d3156e)) (q (ReplayFast.packedGroup 3 0x1c91587d50d6e00846d040078006001c4804009804e000a003c607000d00060008258800f19946ba80090cca3ebc95e800b04b200140c0800d000e09c444d801d0b222262006c01b21f1002e33292bd0d521aac33185ad1a6e3cbc00d800d032600ac003400180223f94000801b0016006403584771fca0044000801b00160064035827d0732003c0028fe50022000400d800b003201ac895818108ca1dbc6808c6108e62cc46108f4f025e0104605400f9fca0044000801b00160064035861d0c36185c01683111a1a13e401c803c8017000400d801100160c44162809a8017002c094800f0ba6000400d801307b2) (ReplayFast.packedGroup 1 0x2801f001200bc00180070002002c0068dc91c463a742ed85ed114a36ec01981f5119d00363ea86b70241002e00382071201001e004802f003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24168 : (runProg 6 (evenMask 217) (s24168,get4 s24168 0) p24168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h60 h64 h78 h79 h86 h91 h96 h106 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have good : Claims4 f s24168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4133 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R (R Z5799 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2026,(R Z7160 u47 47),Z2026,Z2026⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z202 65),(R (R Z4710 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R (R Z6100 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2236,(R Z7548 u46 46),Z2236,Z2236⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1568,(R (R Z6530 u64 64) u128 128),Z1568,Z1568⟩,⟨Z2454,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2454,Z2454⟩,Z3503⟩,⟨⟨(R Z678 u46 46),Z5523,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u68 Z1859 68),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2715,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R (R Z5829 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2058,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2058,Z2058⟩,(R Z2907 u128 128)⟩,⟨⟨Z250,(R (R Z4766 u78 78) u86 86),Z250,Z250⟩,⟨(R u26 Z1302 26),Z6182,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2290 u106 106),Z7637,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u91 Z529 91),(R Z5157 u86 86),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u65 Z1694 65),(R (R Z6669 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2505 u128 128),Z3570⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5564,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u117 Z1911 117),Z6976,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2739 117),Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4604,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R (R Z5860 u60 60) u124 124),Z1098,Z1098⟩,⟨Z2079,(R Z7408 u47 47),Z2079,Z2079⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z335 4),(R Z4845 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z6294,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2346,(R (R Z7722 u64 64) u128 128),Z2346,Z2346⟩,Z3352⟩,⟨⟨(R u68 Z580 68),(R Z5192 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1782,(R (R Z6730 u64 64) u128 128),Z1782,Z1782⟩,Z2608,Z3647⟩,⟨⟨Z811,Z5679,Z811,Z811⟩,⟨Z1955,(R (R Z7036 u64 64) u128 128),Z1955,Z1955⟩,(R u53 Z2757 53),Z3868⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4662 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1162,Z5978,Z1162,Z1162⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1497 u95 95),(R Z6386 u46 46),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2432,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z2432,Z2432⟩,Z3427⟩,⟨⟨(R u79 Z639 79),Z5267,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1818,Z6796,Z1818,Z1818⟩,Z2663,Z3712⟩,⟨⟨(R Z938 u27 27),Z5728,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1984,(R Z7091 u46 46),Z1984,Z1984⟩,(R u53 Z2809 53),(R (R Z3977 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4166 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z5809,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2030,(R (R Z7167 u46 46) u47 47),Z2030,Z2030⟩,Z2869⟩,⟨⟨(R u65 Z212 65),(R (R Z4721 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6129,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2240,(R Z7562 u46 46),Z2240,Z2240⟩,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R Z5103 u86 86),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u96 Z1644 96),(R (R Z6566 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2481,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2481,Z2481⟩,Z3531⟩,⟨⟨(R u79 Z736 79),Z5531,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1864 68),(R (R Z6900 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2721 53),Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4409 u60 60) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5835 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2064,(R (R Z7306 u64 64) u128 128),Z2064,Z2064⟩,(R Z2911 u128 128)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4814 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z6222 u47 47),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R (R Z7659 u64 64) u95 95) u128 128),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z5163 u86 86),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1712,(R Z6678 u47 47),Z1712,Z1712⟩,(R u121 (R u117 Z2538 117) 121),Z3589⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5578 u60 60) u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1919,Z6990,Z1919,Z1919⟩,(R u117 Z2743 117),Z3829⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4611 u60 60) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1132,Z5865,Z1132,Z1132⟩,⟨Z2083,(R Z7440 u46 46),Z2083,Z2083⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z345 4),(R Z4851 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1450,Z6322,Z1450,Z1450⟩,⟨Z2382,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2382,Z2382⟩,Z3359⟩,⟨⟨(R u68 Z587 68),(R (R Z5232 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1796,(R Z6745 u47 47),Z1796,Z1796⟩,Z2613,Z3675⟩,⟨⟨(R u65 Z845 65),(R (R Z5699 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,(R (R Z7052 u64 64) u128 128),Z1965,Z1965⟩,(R u53 Z2761 53),Z3876⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4674,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1179 u95 95),Z6010,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2210 u47 47),Z7501,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z384,(R (R (R Z4880 u60 60) u78 78) u124 124),Z384,Z384⟩,⟨(R u26 Z1505 26),Z6426,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u79 Z2436 79),Z7801,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3443⟩,⟨⟨Z653,Z5284,Z653,Z653⟩,⟨(R u4 Z1828 4),(R (R Z6828 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2670,Z3725⟩,⟨⟨(R u91 Z948 91),(R (R Z5735 u60 60) u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z2003 u47 47),(R (R Z7117 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u53 Z2819 53),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4186 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z5813,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2036,Z7191,Z2036,Z2036⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z219 65),(R (R Z4727 u60 60) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6149,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u42 Z2244 42),Z7567,(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5108 u86 86),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6634,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2487,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2487,Z2487⟩,Z3540⟩,⟨⟨(R u79 Z744 79),Z5541,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u53 Z1885 53),Z6934,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2728 53),Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4418,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5844 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2068,(R Z7358 u46 46),Z2068,Z2068⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z303 u15 15),(R Z4820 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1381 91),Z6238,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7681 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3319⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5175 u60 60) u86 86) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1744,(R (R Z6690 u46 46) u47 47),Z1744,Z1744⟩,Z2560,Z3596⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5585 u60 60) u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1937,(R Z7007 u95 95),Z1937,Z1937⟩,(R u117 Z2748 117),Z3833⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4630,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1140,(R (R Z5870 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u121 Z2121 121),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z352 4),(R Z4855 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1470,Z6342,Z1470,Z1470⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z7753 u64 64) u128 128),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3382⟩,⟨⟨Z595,Z5249,Z595,Z595⟩,⟨Z1803,(R Z6775 u46 46),Z1803,Z1803⟩,Z2639,Z3683⟩,⟨⟨(R u26 Z875 26),(R (R Z5706 u60 60) u124 124),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1970,Z7071,Z1970,Z1970⟩,(R u117 Z2781 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4681 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1186,(R (R Z6026 u64 64) u128 128),Z1186,Z1186⟩,⟨Z2221,(R Z7518 u46 46),Z2221,Z2221⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z398 1),(R Z4888 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1509,Z6450,Z1509,Z1509⟩,⟨(R u79 Z2440 79),Z7821,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3456⟩,⟨⟨Z658,(R (R Z5300 u60 60) u124 124),Z658,Z658⟩,⟨(R u4 Z1836 4),(R (R Z6847 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2693,Z3737⟩,⟨⟨Z956,(R (R Z5747 u60 60) u124 124),Z956,Z956⟩,⟨Z2011,(R Z7133 u46 46),Z2011,Z2011⟩,(R u117 Z2833 117),(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4228,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R (R Z5820 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2047,(R (R Z7247 u64 64) u128 128),Z2047,Z2047⟩,Z2898⟩,⟨⟨Z238,(R (R Z4757 u78 78) u86 86),Z238,Z238⟩,⟨(R u26 Z1294 26),Z6162,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2267 u60 60),Z7586,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3211⟩,⟨⟨(R Z515 u15 15),(R Z5114 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1659,Z6654,Z1659,Z1659⟩,Z2495,Z3550⟩,⟨⟨(R u79 Z753 79),Z5557,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u117 Z1903 117),(R (R Z6958 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2735 53),Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4541 u60 60) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R (R Z5854 u60 60) u124 124),Z1087,Z1087⟩,⟨Z2073,(R (R Z7391 u64 64) u128 128),Z2073,Z2073⟩,(R u121 Z2930 121)⟩,⟨⟨(R u79 Z322 79),(R Z4825 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u91 Z1391 91),Z6274,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2330,(R (R Z7696 u64 64) u128 128),Z2330,Z2330⟩,Z3333⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5187 u60 60) u86 86) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1763 u106 106),Z6714,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2585 u58 58),Z3613⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5660 u60 60) u124 124),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1949 u46 46),(R (R Z7026 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2753,Z3841⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4642,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,Z5962,Z1155,Z1155⟩,⟨(R u121 Z2128 121),(R Z7475 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2999⟩,⟨⟨(R u68 Z366 68),(R Z4868 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1479,Z6358,Z1479,Z1479⟩,⟨Z2428,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2428,Z2428⟩,Z3390⟩,⟨⟨(R Z620 u15 15),Z5260,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1814,Z6787,Z1814,Z1814⟩,Z2658,Z3696⟩,⟨⟨(R Z914 u90 90),Z5721,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1974,(R Z7079 u47 47),Z1974,Z1974⟩,(R u117 Z2787 117),Z3884⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4696,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1215,Z6074,Z1215,Z1215⟩,⟨Z2225,(R Z7528 u47 47),Z2225,Z2225⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u26 Z1519 26),(R (R Z6490 u64 64) u128 128),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u79 Z2445 79),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3471⟩,⟨⟨Z666,(R (R Z5307 u60 60) u124 124),Z666,Z666⟩,⟨(R u68 Z1851 68),(R Z6870 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2699,Z3756⟩,⟨⟨Z970,Z5792,Z970,Z970⟩,⟨Z2016,(R (R Z7151 u64 64) u128 128),Z2016,Z2016⟩,(R u117 Z2843 117),(R (R (R Z4040 u60 60) u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4142 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R (R Z5804 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2027,(R (R Z7162 u64 64) u128 128),Z2027,Z2027⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z206 65),(R (R Z4712 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),Z6106,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2237,(R Z7553 u46 46),Z2237,Z2237⟩,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z436,(R Z4903 u78 78),Z436,Z436⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z6553 u46 46),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2472,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2472,Z2472⟩,Z3505⟩,⟨⟨(R u79 Z732 79),Z5528,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u68 Z1860 68),(R (R Z6883 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2716 u124 124),Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4250,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5832 u60 60) u124 124),Z1023,Z1023⟩,⟨Z2059,(R (R Z7292 u64 64) u128 128),Z2059,Z2059⟩,Z2908⟩,⟨⟨Z254,(R (R Z4767 u78 78) u86 86),Z254,Z254⟩,⟨(R u26 Z1305 26),Z6206,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7641,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z5160 u86 86),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u65 Z1698 65),(R (R Z6670 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2506 u128 128),Z3583⟩,⟨⟨Z758,Z5565,Z758,Z758⟩,⟨(R u117 Z1913 117),(R Z6979 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2740 117),Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4608,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R Z5861 u60 60) u124 124),Z1100,Z1100⟩,⟨Z2080,(R (R Z7410 u64 64) u128 128),Z2080,Z2080⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6298,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2347,(R (R Z7726 u64 64) u128 128),Z2347,Z2347⟩,Z3353⟩,⟨⟨(R u68 Z581 68),Z5224,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1787,Z6734,Z1787,Z1787⟩,Z2609,Z3651⟩,⟨⟨(R u1 Z814 1),(R (R Z5684 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1959,Z7038,Z1959,Z1959⟩,(R u53 Z2758 53),Z3873⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4663 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,Z5986,Z1165,Z1165⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z377 68),(R Z4874 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1498,Z6394,Z1498,Z1498⟩,⟨Z2433,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z2433,Z2433⟩,Z3428⟩,⟨⟨(R u79 Z640 79),Z5281,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1822 4),(R Z6803 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2665,Z3713⟩,⟨⟨Z940,(R (R Z5729 u60 60) u124 124),Z940,Z940⟩,⟨(R Z1998 u47 47),(R Z7092 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2810 53),(R (R Z3978 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4177 u60 60) u86 86) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z5810,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2032,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2032,Z2032⟩,Z2871⟩,⟨⟨(R u65 Z213 65),(R (R Z4722 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6130,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2241,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2241,Z2241⟩,Z3203⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R Z5104 u86 86),(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨(R u96 Z1646 96),(R (R Z6568 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2482,(R (R Z7848 u64 64) u128 128),Z2482,Z2482⟩,Z3533⟩,⟨⟨(R u79 Z738 79),Z5533,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1871,Z6903,Z1871,Z1871⟩,(R u53 Z2724 53),Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4410 u60 60) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5836 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2065,(R (R Z7319 u64 64) u128 128),Z2065,Z2065⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4815 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R u26 Z1314 26) u58 58),Z6226,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2295,(R (R Z7666 u64 64) u128 128),Z2295,Z2295⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z546,(R Z5164 u86 86),Z546,Z546⟩,⟨(R u42 Z1723 42),Z6682,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u121 (R u117 Z2544 117) 121),Z3591⟩,⟨⟨(R Z780 u15 15),(R (R Z5581 u60 60) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1924,(R (R Z6991 u64 64) u128 128),Z1924,Z1924⟩,(R u117 Z2744 117),Z3830⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4612 u60 60) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1134,(R (R Z5866 u60 60) u124 124),Z1134,Z1134⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7449 u46 46),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z346 4),(R Z4852 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1453,Z6326,Z1453,Z1453⟩,⟨Z2388,(R (R Z7732 u64 64) u128 128),Z2388,Z2388⟩,Z3372⟩,⟨⟨(R u68 Z589 68),Z5233,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1797,(R (R Z6747 u64 64) u128 128),Z1797,Z1797⟩,Z2623,Z3677⟩,⟨⟨Z859,Z5701,Z859,Z859⟩,⟨Z1966,(R Z7064 u46 46),Z1966,Z1966⟩,(R u53 Z2762 53),Z3877⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4676,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1180 u95 95),(R Z6017 u47 47),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2216,Z7506,Z2216,Z2216⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z387,(R Z4882 u78 78),Z387,Z387⟩,⟨(R u26 Z1506 26),(R Z6434 u46 46),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u79 Z2437 79),Z7806,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3445⟩,⟨⟨Z654,(R (R Z5289 u60 60) u124 124),Z654,Z654⟩,⟨(R u4 Z1831 4),(R (R Z6838 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2672,Z3729⟩,⟨⟨Z950,(R (R Z5740 u60 60) u124 124),Z950,Z950⟩,⟨Z2007,(R Z7124 u46 46),Z2007,Z2007⟩,(R u53 Z2820 53),(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4212,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R Z5814 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2038,Z7197,Z2038,Z2038⟩,(R Z2883 u64 64)⟩,⟨⟨Z225,Z4730,Z225,Z225⟩,⟨(R u121 Z1279 121),Z6150,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2246 42),(R Z7575 u47 47),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5111 u86 86),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z6642 u47 47),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,Z2489,Z3545⟩,⟨⟨(R u79 Z746 79),Z5551,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u53 Z1887 53),Z6940,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u53 Z2729 53),Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4501 u60 60) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5847 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2070,(R (R Z7361 u64 64) u128 128),Z2070,Z2070⟩,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z315 79),(R Z4822 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R u91 Z1388 91) u95 95),Z6254,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R Z2320 u46 46),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3321⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5180 u60 60) u86 86) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2576,Z3606⟩,⟨⟨(R Z784 u32 32),Z5586,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1945 u46 46),(R (R (R Z7008 u64 64) u95 95) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2749 117),Z3837⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4637 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1146,(R (R Z5872 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u121 Z2123 121),(R (R Z7467 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1471,(R (R Z6346 u64 64) u128 128),Z1471,Z1471⟩,⟨(R Z2398 u78 78),(R (R Z7758 u64 64) u128 128),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3384⟩,⟨⟨Z599,Z5250,Z599,Z599⟩,⟨Z1805,(R Z6776 u47 47),Z1805,Z1805⟩,Z2645,Z3684⟩,⟨⟨(R u26 Z882 26),Z5717,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1971,Z7072,Z1971,Z1971⟩,(R u117 Z2782 117),Z3881⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4682 u60 60) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),Z6030,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,Z7520,Z2222,Z2222⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1510,Z6461,Z1510,Z1510⟩,⟨(R u79 Z2442 79),(R (R Z7822 u64 64) u128 128),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3458⟩,⟨⟨Z660,Z5303,Z660,Z660⟩,⟨(R u4 Z1837 4),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2695,Z3738⟩,⟨⟨(R u91 Z958 91),Z5748,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2012,(R Z7134 u47 47),Z2012,Z2012⟩,(R u117 Z2834 117),(R (R (R Z4037 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4230,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z5823,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2052,(R (R Z7256 u64 64) u128 128),Z2052,Z2052⟩,Z2901⟩,⟨⟨Z242,(R (R Z4759 u78 78) u86 86),Z242,Z242⟩,⟨(R u26 Z1296 26),(R (R Z6166 u64 64) u128 128),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2273,(R (R Z7596 u64 64) u128 128),Z2273,Z2273⟩,Z3229⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z5135 u60 60) u86 86) u124 124),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u1 Z1663 1),(R Z6658 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2502,Z3563⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z5558,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u117 Z1905 117),(R Z6968 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2736 53),Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4542 u60 60) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5856,Z1088,Z1088⟩,⟨Z2076,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2076,Z2076⟩,(R u121 Z2932 121)⟩,⟨⟨(R u79 Z327 79),(R Z4838 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z6282 u47 47),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2342,(R (R (R Z7704 u64 64) u95 95) u128 128),Z2342,Z2342⟩,Z3337⟩,⟨⟨(R u4 Z563 4),(R Z5188 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1764 u106 106),Z6716,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2602,Z3620⟩,⟨⟨(R u79 Z793 79),Z5672,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1950 u46 46),(R (R Z7030 u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2754 53),Z3854⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4646,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1156,Z5966,Z1156,Z1156⟩,⟨(R Z2131 u106 106),(R (R Z7478 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z367 68),(R Z4870 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1481,Z6374,Z1481,Z1481⟩,⟨Z2429,(R (R (R Z7767 u47 47) u64 64) u128 128),Z2429,Z2429⟩,Z3422⟩,⟨⟨(R Z621 u15 15),Z5263,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1815,(R Z6789 u46 46),Z1815,Z1815⟩,Z2659,Z3707⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5722 u60 60) u124 124),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1975,(R (R Z7081 u64 64) u128 128),Z1975,Z1975⟩,Z2806,Z3885⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4697 u60 60) u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1216 96),Z6078,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2226,(R (R Z7530 u64 64) u128 128),Z2226,Z2226⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4898 u60 60) u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1520,Z6510,Z1520,Z1520⟩,⟨(R u79 Z2446 79),(R (R Z7832 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3472⟩,⟨⟨Z669,(R (R Z5310 u60 60) u124 124),Z669,Z669⟩,⟨(R u68 Z1853 68),(R (R Z6873 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2705,Z3758⟩,⟨⟨(R u4 Z973 4),(R (R Z5793 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2021,(R Z7154 u46 46),Z2021,Z2021⟩,(R u117 Z2844 117),(R Z4042 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4154 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z5807,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2028,(R Z7164 u47 47),Z2028,Z2028⟩,Z2857⟩,⟨⟨(R u65 Z207 65),Z4714,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1231 u86 86),Z6110,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2238,(R (R Z7556 u64 64) u128 128),Z2238,Z2238⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u26 Z446 26),(R Z5064 u86 86),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z6557 u47 47),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7842 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3527⟩,⟨⟨(R u79 Z733 79),(R (R Z5529 u60 60) u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u68 Z1862 68),Z6891,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2717 u124 124),Z3775⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4374,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z5833,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2060,(R Z7303 u46 46),Z2060,Z2060⟩,(R Z2909 u128 128)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4781 u60 60) u78 78) u124 124),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R u26 Z1310 26) u58 58),Z6210,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7642 u64 64) u128 128),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u79 Z532 79),(R Z5161 u86 86),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u65 Z1700 65),(R Z6673 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 (R u53 Z2512 53) 57),Z3585⟩,⟨⟨Z771,(R (R Z5569 u60 60) u124 124),Z771,Z771⟩,⟨(R u117 Z1914 117),Z6980,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2741 117),Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4609 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R (R Z5863 u60 60) u124 124),Z1101,Z1101⟩,⟨Z2081,Z7428,Z2081,Z2081⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z340 4),(R Z4847 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6306,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2376,(R Z7728 u46 46),Z2376,Z2376⟩,Z3355⟩,⟨⟨(R u68 Z583 68),Z5226,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1788,Z6736,Z1788,Z1788⟩,Z2610,Z3671⟩,⟨⟨(R u65 Z840 65),(R (R Z5690 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1961,Z7042,Z1961,Z1961⟩,(R u53 Z2759 53),Z3874⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4664 u60 60) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1176 u95 95),Z6002,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2189,(R (R Z7488 u64 64) u128 128),Z2189,Z2189⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u68 Z378 68),(R Z4877 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1499 u95 95),(R (R Z6398 u64 64) u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u79 Z2434 79),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3430⟩,⟨⟨(R u79 Z641 79),(R (R Z5282 u60 60) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u4 Z1825 4),(R (R Z6805 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2666,Z3715⟩,⟨⟨(R Z942 u27 27),Z5730,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2000,(R (R Z7094 u64 64) u128 128),Z2000,Z2000⟩,(R u53 Z2817 53),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4178 u60 60) u86 86) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R (R Z5811 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2033,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2033,Z2033⟩,Z2878⟩,⟨⟨(R u65 Z214 65),(R (R Z4725 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6142,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2242,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2242,Z2242⟩,Z3204⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5106 u86 86),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1649 96),(R (R Z6626 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2484,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2484,Z2484⟩,Z3534⟩,⟨⟨(R u79 Z740 79),(R (R Z5539 u60 60) u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u53 Z1874 53),(R Z6913 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2725 53),Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4414,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),Z5837,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2066,(R (R Z7342 u64 64) u128 128),Z2066,Z2066⟩,(R u57 Z2921 57)⟩,⟨⟨Z281,(R Z4817 u78 78),Z281,Z281⟩,⟨(R u91 Z1369 91),(R (R Z6230 u64 64) u128 128),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7672 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5169 u60 60) u86 86) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u42 Z1729 42),(R (R Z6685 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u121 (R u117 Z2550 117) 121),Z3594⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z5582,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1928,Z6999,Z1928,Z1928⟩,(R u117 Z2745 117),Z3831⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4620,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1135,(R (R Z5867 u60 60) u124 124),Z1135,Z1135⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7450 u47 47),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z347 4),(R Z4853 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1458,Z6330,Z1458,Z1458⟩,⟨(R Z2395 u106 106),(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3373⟩,⟨⟨(R u68 Z590 68),Z5234,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1799,Z6748,Z1799,Z1799⟩,Z2634,Z3680⟩,⟨⟨Z864,(R (R Z5702 u60 60) u124 124),Z864,Z864⟩,⟨Z1967,(R Z7065 u47 47),Z1967,Z1967⟩,(R u53 Z2763 53),Z3878⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4678,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1181 u95 95),(R Z6018 u47 47),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2217,Z7510,Z2217,Z2217⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u1 Z389 1),(R Z4885 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u26 Z1507 26),Z6442,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2438,(R (R Z7811 u64 64) u128 128),Z2438,Z2438⟩,Z3446⟩,⟨⟨Z655,Z5290,Z655,Z655⟩,⟨(R u4 Z1833 4),(R Z6844 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2678,Z3733⟩,⟨⟨(R u91 Z952 91),(R (R Z5744 u60 60) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2008,(R (R Z7127 u64 64) u128 128),Z2008,Z2008⟩,(R u53 Z2821 53),(R Z4018 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4220,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z5815 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2040,(R (R Z7214 u64 64) u128 128),Z2040,Z2040⟩,Z2892⟩,⟨⟨Z228,(R (R Z4754 u78 78) u86 86),Z228,Z228⟩,⟨(R u121 Z1280 121),(R Z6157 u47 47),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2253 42),Z7576,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R Z3208 u128 128)⟩,⟨⟨Z493,(R (R (R Z5112 u60 60) u86 86) u124 124),Z493,Z493⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6646,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,Z2491,Z3546⟩,⟨⟨(R u79 Z749 79),Z5555,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u53 Z1888 53),(R (R Z6945 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2731 53),Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4502 u60 60) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z5850 u60 60) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2071,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2071,Z2071⟩,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z316 79),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6266,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2325,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2325,Z2325⟩,Z3323⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5184 u60 60) u86 86) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1761,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1761,Z1761⟩,(R Z2581 u58 58),Z3610⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5654,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1946 u46 46),(R (R Z7015 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u117 Z2751 117),Z3839⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4638 u60 60) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,Z5954,Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z7468,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z361 68),(R Z4857 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1472,Z6350,Z1472,Z1472⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7759 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3385⟩,⟨⟨Z609,Z5253,Z609,Z609⟩,⟨Z1808,(R (R Z6778 u64 64) u128 128),Z1808,Z1808⟩,Z2646,Z3691⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5719,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1972,Z7077,Z1972,Z1972⟩,(R u117 Z2784 117),Z3882⟩⟩,⟨⟨⟨Z175,Z4690,Z175,Z175⟩,⟨(R Z1207 u32 32),Z6042,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2223,(R (R Z7521 u64 64) u128 128),Z2223,Z2223⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z418 65),(R Z4892 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u26 Z1517 26),Z6486,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u79 Z2443 79),(R (R Z7827 u46 46) u47 47),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3469⟩,⟨⟨Z663,(R (R Z5304 u60 60) u124 124),Z663,Z663⟩,⟨(R u4 Z1838 4),(R (R Z6862 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2696,Z3739⟩,⟨⟨(R u91 Z961 91),(R (R Z5750 u60 60) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2013,(R (R Z7136 u64 64) u128 128),Z2013,Z2013⟩,(R u117 Z2835 117),(R (R (R Z4038 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4241 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z5825 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2053,(R (R Z7282 u64 64) u128 128),Z2053,Z2053⟩,Z2904⟩,⟨⟨Z248,(R (R Z4764 u78 78) u86 86),Z248,Z248⟩,⟨(R u26 Z1299 26),Z6170,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2275,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2275,Z2275⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z5140 u86 86),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u65 Z1689 65),(R Z6662 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2503 u128 128),Z3566⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z5562,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u117 Z1907 117),Z6969,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2737 117),Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4592,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R Z5857 u60 60) u124 124),Z1090,Z1090⟩,⟨Z2077,(R (R Z7397 u64 64) u128 128),Z2077,Z2077⟩,(R u121 Z2933 121)⟩,⟨⟨Z330,(R Z4842 u78 78),Z330,Z330⟩,⟨(R (R u91 Z1393 91) u95 95),Z6286,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2344,(R Z7714 u46 46),Z2344,Z2344⟩,Z3341⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5190 u60 60) u86 86) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1765,Z6719,Z1765,Z1765⟩,Z2606,Z3633⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5677 u60 60) u124 124),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1951,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1951,Z1951⟩,(R u53 Z2755 53),Z3861⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4648,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,Z5970,Z1158,Z1158⟩,⟨(R u42 Z2151 42),(R (R Z7482 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z371 68),(R Z4871 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1495 u95 95),Z6378,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2430,(R (R Z7768 u64 64) u128 128),Z2430,Z2430⟩,Z3424⟩,⟨⟨(R u79 Z637 79),(R (R Z5265 u60 60) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1816,(R Z6790 u47 47),Z1816,Z1816⟩,Z2660,Z3708⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z5723,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1976,Z7085,Z1976,Z1976⟩,(R u53 Z2807 53),Z3886⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4698 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1217 96),Z6094,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2232,(R (R (R Z7538 u64 64) u95 95) u128 128),Z2232,Z2232⟩,Z3158⟩,⟨⟨(R u65 Z428 65),(R Z4900 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1530 96),Z6514,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u79 Z2447 79),(R Z7834 u47 47),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3498⟩,⟨⟨(R Z675 u46 46),(R (R Z5311 u60 60) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u68 Z1854 68),(R (R Z6878 u46 46) u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2713 u124 124),Z3759⟩,⟨⟨(R u4 Z976 4),Z5794,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2024,(R (R Z7157 u64 64) u128 128),Z2024,Z2024⟩,(R u117 Z2845 117),(R Z4046 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4158 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z5808 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2029,(R (R Z7166 u64 64) u128 128),Z2029,Z2029⟩,Z2859⟩,⟨⟨(R u65 Z208 65),Z4718,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6114,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2239,(R (R Z7560 u64 64) u128 128),Z2239,Z2239⟩,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u26 Z452 26),(R (R (R Z5070 u60 60) u86 86) u124 124),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u96 Z1643 96),Z6562,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3530⟩,⟨⟨(R u79 Z735 79),Z5530,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u68 Z1863 68),Z6899,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2718 u124 124),Z3778⟩⟩,⟨⟨⟨Z35,Z4398,Z35,Z35⟩,⟨(R u53 Z1032 53),Z5834,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2061,(R Z7304 u47 47),Z2061,Z2061⟩,(R Z2910 u128 128)⟩,⟨⟨(R Z276 u78 78),(R Z4782 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R u26 Z1311 26) u58 58),Z6214,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R Z2293 u124 124),(R (R Z7651 u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z5162 u60 60) u86 86) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1706,(R Z6677 u47 47),Z1706,Z1706⟩,(R u57 (R u53 Z2518 53) 57),Z3586⟩,⟨⟨Z773,Z5575,Z773,Z773⟩,⟨(R u117 Z1917 117),(R (R Z6981 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2742 117),Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4610 u60 60) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5864,Z1129,Z1129⟩,⟨Z2082,(R (R Z7433 u64 64) u128 128),Z2082,Z2082⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z341 4),(R Z4848 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1447,Z6310,Z1447,Z1447⟩,⟨Z2377,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2377,Z2377⟩,Z3357⟩,⟨⟨(R u68 Z586 68),Z5231,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1789,(R Z6744 u46 46),Z1789,Z1789⟩,Z2611,Z3674⟩,⟨⟨(R u65 Z843 65),(R (R Z5695 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z7048,Z1963,Z1963⟩,(R u53 Z2760 53),Z3875⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4670,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1177 u95 95),Z6006,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2198,(R (R Z7500 u64 64) u128 128),Z2198,Z2198⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z379 68),(R Z4879 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1500,Z6422,Z1500,Z1500⟩,⟨Z2435,Z7797,Z2435,Z2435⟩,Z3441⟩,⟨⟨(R Z650 u78 78),Z5283,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1827 4),Z6823,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2667,Z3718⟩,⟨⟨(R u91 Z945 91),Z5731,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z2001 u47 47),Z7112,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u53 Z2818 53),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4182 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z5812,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2035,(R (R Z7172 u64 64) u128 128),Z2035,Z2035⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z218 65),(R (R Z4726 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6146,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u42 Z2243 42),(R (R Z7566 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5107 u86 86),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6630,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2485,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2485,Z2485⟩,Z3536⟩,⟨⟨(R u79 Z742 79),Z5540,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u53 Z1879 53),(R (R Z6916 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2726 53),Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4416,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5840 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2067,(R (R Z7352 u64 64) u128 128),Z2067,Z2067⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z302 u15 15),(R Z4818 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u91 Z1375 91),Z6234,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7677 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z551 4),(R Z5171 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1735,(R (R Z6686 u64 64) u128 128),Z1735,Z1735⟩,(R u121 (R u117 Z2551 117) 121),Z3595⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5584 u60 60) u124 124),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1931,(R (R Z7000 u64 64) u128 128),Z1931,Z1931⟩,(R u117 Z2747 117),Z3832⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4626,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1137,(R (R Z5869 u60 60) u124 124),Z1137,Z1137⟩,⟨(R u57 Z2095 57),(R (R Z7452 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z351 4),(R Z4854 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1469,(R Z6334 u46 46),Z1469,Z1469⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z7747 u64 64) u128 128),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3375⟩,⟨⟨(R u68 Z592 68),Z5247,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1802,(R (R Z6763 u64 64) u128 128),Z1802,Z1802⟩,Z2635,Z3682⟩,⟨⟨(R u26 Z869 26),(R (R Z5705 u60 60) u124 124),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1968,(R (R Z7067 u64 64) u128 128),Z1968,Z1968⟩,(R u117 Z2780 117),Z3879⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4680,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,Z6022,Z1182,Z1182⟩,⟨Z2220,(R (R Z7511 u64 64) u128 128),Z2220,Z2220⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1508,(R (R Z6446 u64 64) u128 128),Z1508,Z1508⟩,⟨Z2439,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2439,Z2439⟩,Z3451⟩,⟨⟨Z657,(R (R Z5295 u60 60) u124 124),Z657,Z657⟩,⟨(R u4 Z1834 4),(R Z6845 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2690 u60 60),Z3735⟩,⟨⟨(R u91 Z954 91),Z5746,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2010,Z7132,Z2010,Z2010⟩,(R u53 Z2822 53),(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4224,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z5816,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2044,(R (R Z7237 u64 64) u128 128),Z2044,Z2044⟩,Z2895⟩,⟨⟨Z236,(R (R Z4756 u78 78) u86 86),Z236,Z236⟩,⟨(R u26 Z1293 26),(R Z6158 u47 47),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u42 Z2255 42),(R (R Z7577 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3209⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5113 u86 86),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6650 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2493,Z3547⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R Z5556 u60 60) u124 124),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u117 Z1900 117),Z6957,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2732 53),Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4510,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,(R (R Z5851 u60 60) u124 124),Z1079,Z1079⟩,⟨Z2072,(R (R Z7387 u64 64) u128 128),Z2072,Z2072⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u79 Z321 79),(R Z4824 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R u91 Z1390 91) u95 95),Z6270,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2328,(R (R Z7687 u64 64) u128 128),Z2328,Z2328⟩,Z3331⟩,⟨⟨(R u4 Z560 4),(R Z5186 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1762 u106 106),(R (R Z6710 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2582 u58 58),Z3611⟩,⟨⟨(R u79 Z791 79),Z5655,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1948 u46 46),(R (R Z7021 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2752 117),Z3840⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4640 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1152,Z5958,Z1152,Z1152⟩,⟨(R u121 Z2126 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨⟨(R u68 Z365 68),(R Z4858 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1473,Z6354,Z1473,Z1473⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z7762 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3386⟩,⟨⟨Z619,Z5259,Z619,Z619⟩,⟨Z1813,Z6781,Z1813,Z1813⟩,Z2649,Z3692⟩,⟨⟨(R Z913 u86 86),Z5720,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1973,(R Z7078 u46 46),Z1973,Z1973⟩,(R u117 Z2785 117),Z3883⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4692,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),Z6046,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2224,Z7526,Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z421 65),(R Z4893 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u26 Z1518 26),(R (R Z6489 u64 64) u128 128),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2444,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2444,Z2444⟩,Z3470⟩,⟨⟨Z664,Z5305,Z664,Z664⟩,⟨(R u68 Z1848 68),(R (R Z6868 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2698,Z3741⟩,⟨⟨Z966,(R (R Z5751 u60 60) u124 124),Z966,Z966⟩,⟨Z2014,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2014,Z2014⟩,(R u117 Z2836 117),(R (R (R Z4039 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4242 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z5827,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2056,(R (R Z7286 u64 64) u128 128),Z2056,Z2056⟩,(R Z2906 u128 128)⟩,⟨⟨Z249,(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),Z249,Z249⟩,⟨(R u26 Z1300 26),Z6178,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7632 u64 64) u128 128),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z526 79),(R (R (R Z5145 u60 60) u86 86) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u65 Z1692 65),Z6666,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2504 u128 128),Z3568⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R Z5563 u60 60) u124 124),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u117 Z1909 117),(R (R Z6970 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2738 117),Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4598,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z5858,Z1093,Z1093⟩,⟨Z2078,(R Z7407 u46 46),Z2078,Z2078⟩,(R u121 Z2934 121)⟩,⟨⟨Z334,(R Z4843 u78 78),Z334,Z334⟩,⟨Z1394,(R (R Z6290 u64 64) u128 128),Z1394,Z1394⟩,⟨Z2345,(R Z7719 u46 46),Z2345,Z2345⟩,Z3351⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5191 u60 60) u86 86) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1777,Z6725,Z1777,Z1777⟩,Z2607,Z3642⟩,⟨⟨(R u96 Z803 96),Z5678,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1954,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1954,Z1954⟩,(R u53 Z2756 53),Z3866⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4661 u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,Z5974,Z1161,Z1161⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z7483 u46 46) u47 47),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z372 68),(R Z4872 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1496 u95 95),Z6382,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2431 79),(R (R Z7779 u47 47) u95 95),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3425⟩,⟨⟨(R u79 Z638 79),Z5266,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1817,(R (R Z6792 u64 64) u128 128),Z1817,Z1817⟩,Z2661,Z3710⟩,⟨⟨Z917,Z5724,Z917,Z917⟩,⟨Z1977,Z7090,Z1977,Z1977⟩,(R u53 Z2808 53),(R (R Z3962 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z4700 u60 60) u124 124),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1218,(R (R Z6098 u64 64) u128 128),Z1218,Z1218⟩,⟨Z2233,(R (R Z7545 u64 64) u128 128),Z2233,Z2233⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z6526,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2448,(R (R Z7836 u64 64) u128 128),Z2448,Z2448⟩,Z3500⟩,⟨⟨(R Z677 u46 46),Z5521,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1857 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2714 u124 124),Z3761⟩,⟨⟨(R u4 Z978 4),Z5795,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2025,(R Z7159 u46 46),Z2025,Z2025⟩,(R u117 Z2846 117),(R Z4122 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24168 ok24168)
