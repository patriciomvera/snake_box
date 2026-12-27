import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s37033 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 6789122476433113088020) (lf 90117)) (node (lf 125355399856260) (lf 981902375437156438) (lf 972885277557686334) (lf 125355399856260)) (node (lf 1663051) (lf 981884780365381686) (lf 1663051) (lf 1663051)) (node (lf 13134568224772871192612) (lf 1022431474957811738) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 13624254603) (lf 3514795) (lf 6789122477532624715798) (lf 13624254603)) (node (lf 34637904994347) (lf 837769590141796380) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781587041621250719886) (lf 9371972912422530613306) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 120958896332860) (lf 7315497005) (lf 7315497005))) (node (node (lf 5704425491) (lf 112159112134684) (lf 7969822190140798730272) (lf 5704425491)) (node (lf 65425170161703) (lf 1144052852273938460) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631447) (lf 1008926169741606996) (lf 122609976631447) (lf 122609976631447)) (node (lf 974903) (lf 990874390789013516) (lf 974903) (lf 974903))) (node (node (lf 18143888236565) (lf 1144014369836744758) (lf 8560118003799113007142) (lf 18143888236565)) (node (lf 97322144410151951708749891) (lf 8043600166933097791534) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364451407) (lf 1022425976460066828) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 1044956069225103372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3227973) (lf 6936723450620822208532) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1135026961791287386) (lf 999920076843630662) (lf 8486285992611741450374)) (node (lf 8043708269824413548682) (lf 9298167919530025418806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805324288167) (lf 999887084851019808) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918813498284261508) (lf 3539307) (lf 6789122479731647971354) (lf 918813498284261508)) (node (lf 1071953480082866342) (lf 1008908577555300380) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085573265) (lf 8043744298613848326220) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958095) (lf 1022439174357893188) (lf 1958095) (lf 1958095))) (node (node (lf 12282175639) (lf 139646432673797) (lf 990900780410650656) (lf 12282175639)) (node (lf 12416639145) (lf 102260219002924) (lf 12416639145) (lf 12416639145)) (node (lf 6510288981) (lf 8486484176279750525014) (lf 6510288981) (lf 6510288981)) (node (lf 7986815033) (lf 6936696424625011425292) (lf 7986815033) (lf 7986815033))) (node (node (lf 10805764239) (lf 1035930177937129530) (lf 990895283926171696) (lf 10805764239)) (node (lf 125907840344261) (lf 927837186387722286) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612367) (lf 1022420479036063758) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326223) (lf 6936696425724523053070) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3457359) (lf 990893083023835156) (lf 581639)) (node (lf 11879653543) (lf 1144039658738401380) (lf 11879653543) (lf 11879653543)) (node (lf 130306960662733) (lf 927843783457488954) (lf 130306960662733) (lf 130306960662733)) (node (lf 1049465172316979368) (lf 1022420480646676518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473615) (lf 3539321) (lf 990888685379911706) (lf 3288473615)) (node (lf 450611) (lf 981897974504865820) (lf 450611) (lf 450611)) (node (lf 14430134419) (lf 9372081008709192351820) (lf 14430134419) (lf 14430134419)) (node (lf 130857723297968) (lf 1022439175700070488) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 5972959257) (lf 125353386082348) (lf 6936804524210208047140) (lf 5972959257)) (node (lf 1126002723126591642) (lf 963883575726948396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765696388194831515674) (lf 9371954915616207143002) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 792710504392294412) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10625756950164750401552) (lf 1144026464464650316) (lf 8191201146618365050936) (lf 10625756950164750401552)) (node (lf 127008023060679) (lf 8412697177994545545262) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287299617) (lf 1022420479438716948) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 990888684574605326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384581) (lf 3473751) (lf 8560172037099036901396) (lf 1384581)) (node (lf 11745452195) (lf 123151745122332) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784527) (lf 8265105217603160948794) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941707) (lf 1022420481854636088) (lf 1941707) (lf 1941707))) (node (node (lf 14027071633) (lf 3539327) (lf 1044956070164627482) (lf 14027071633)) (node (lf 3422855189) (lf 1135024762163740700) (lf 3422855189) (lf 3422855189)) (node (lf 52232775720983) (lf 8486484171881704013902) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651))) (node (node (lf 32437539397643) (lf 1135002771930857479) (lf 1044925280483262500) (lf 32437539397643)) (node (lf 69823216705583) (lf 1144031961552699436) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103322218701) (lf 666609717308719116) (lf 139103322218701) (lf 139103322218701)) (node (lf 140204511772894) (lf 972854491232059404) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 11476967587) (lf 1144027564110495822) (lf 1044956072177893432) (lf 11476967587)) (node (lf 5973286981) (lf 7896044233139708969014) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976714764448) (lf 1022418280549646358) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408175) (lf 7969669061156398088212) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 7969714097152671875092) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1008923970718318599) (lf 972891874627551294) (lf 88858040197222780681601030)) (node (lf 6107553867) (lf 1144014369366638646) (lf 6107553867) (lf 6107553867)) (node (lf 9003074085041039229092) (lf 1022413883174158368) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476885643) (lf 3457381) (lf 738672806421889046) (lf 11476885643)) (node (lf 61027123601455) (lf 963870381587218460) (lf 61027123601455) (lf 61027123601455)) (node (lf 1712209) (lf 7896134317226884448332) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 124807723647038) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980732527781374738436) (lf 9060384796) (lf 7305757417884556427296) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 963865983540641836) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 1144034160575987796) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 6493947545257412608012) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537051025429) (lf 927843783054671877) (lf 891803990382592038) (lf 33537051025429)) (node (lf 14161600707) (lf 9371765740242601426990) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 120955675107340) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 7969660050658608447502) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3211591) (lf 6789194534027151147028) (lf 1089541)) (node (lf 1384489) (lf 1026943869269082208) (lf 1044956074325377112) (lf 1384489)) (node (lf 44535388872717) (lf 9371972910223507357750) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 1022413883442593828) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961448974183116652550) (lf 3391859) (lf 7969714100451206758426) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 1144016568389681180) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432081) (lf 9298122895628379537484) (lf 14027432081) (lf 14027432081)) (node (lf 16040911023) (lf 1022435875957178438) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 95666437472300) (lf 8191291205416773091360) (lf 118209782145171)) (node (lf 34638710399003) (lf 1026922976333217836) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 8486511197877514797142) (lf 123709622509769) (lf 123709622509769)) (node (lf 729145) (lf 990879888347234316) (lf 729145) (lf 729145))) (node (node (lf 14966546583) (lf 927853682350473292) (lf 936845484885524528) (lf 14966546583)) (node (lf 1026932878649892996) (lf 9371873826633658515502) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967038159) (lf 1022435872199081998) (lf 14967038159) (lf 14967038159)) (node (lf 3227927) (lf 990879888481452046) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3244369) (lf 7969840197942238478356) (lf 1630343)) (node (lf 12416524453) (lf 1144040758250029158) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 8412643141396086767674) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 1022431475763118118) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3391869) (lf 990893083426488346) (lf 5435957261)) (node (lf 3959873587) (lf 1144027563506122780) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 1026933971449708622) (lf 48933972369477) (lf 48933972369477)) (node (lf 129757943038128) (lf 124809469722718) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12416393367) (lf 139646903238700) (lf 7969822192339821985828) (lf 12416393367)) (node (lf 8389107771) (lf 1135020364117164076) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 9371981937213971415130) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104127525053) (lf 8191147079233580695564) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625756950164750401552) (lf 963883578881130574) (lf 972878680487870520) (lf 10625756950164750401552)) (node (lf 127008023109831) (lf 8412724199592309817390) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025212121) (lf 1022424877485293588) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359011) (lf 8191183109130111352846) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1646737) (lf 3277145) (lf 7969930269934786052116) (lf 1646737)) (node (lf 12550758539) (lf 819750793317302300) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 9371909862027747311674) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 1022425979412856888) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 8926167047) (lf 990882088712699936) (lf 1543675923)) (node (lf 4093943829) (lf 1035947767908483100) (lf 4093943829) (lf 4093943829)) (node (lf 103367511432038939215151126) (lf 9298167932724164952142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 6493920523659648335884) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707979) (lf 927841587722567734) (lf 990900780679086116) (lf 50031738707979)) (node (lf 12685090993) (lf 1144034160575987756) (lf 12685090993) (lf 12685090993)) (node (lf 1135030266232520908) (lf 1022401787203895308) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523849825) (lf 7305793435686459179020) (lf 8523849825) (lf 8523849825))) (node (node (lf 8338730055520019054755) (lf 119855827861588) (lf 999902477678002236) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 9297996782744185028662) (lf 7047159881) (lf 7047159881)) (node (lf 827491) (lf 1022425977131155478) (lf 827491) (lf 827491)) (node (lf 3244337) (lf 6125012668180596998164) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 6493992585651732906004) (lf 1335429)) (node (lf 100617059377319) (lf 1135024762163740677) (lf 127558113624126) (lf 100617059377319)) (node (lf 13758980291) (lf 9298122883533751631926) (lf 13758980291) (lf 13758980291)) (node (lf 65427989127207) (lf 124805307678752) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 24740957921293) (lf 3408231) (lf 990893083158052886) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 1035927976698888220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632502259728) (lf 9371873843126332932172) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735143) (lf 14764761150) (lf 8523735143) (lf 8523735143))) (node (node (lf 10201768068) (lf 123154228576284) (lf 8191201133424225517600) (lf 10201768068)) (node (lf 1107986675685277846) (lf 1135002771930857516) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798002144061571222) (lf 1144037459110920276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 7674539165976971395084) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537319477261) (lf 963872583764852794) (lf 999890383050096678) (lf 33537319477261)) (node (lf 55531042021443) (lf 8412553062806469427246) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025162959) (lf 1044959917515800588) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 990874390923231246) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3342663) (lf 990888684977258516) (lf 565253)) (node (lf 7046766631) (lf 1144037459110920197) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 7600977394952135344186) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7047274597) (lf 1022424878559035428) (lf 7047274597) (lf 7047274597))) (node (node (lf 13892722831) (lf 3539315) (lf 6936714446720102334490) (lf 13892722831)) (node (lf 1369121227708629008) (lf 981896874993221660) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728595) (lf 9371927886321861476428) (lf 1728595) (lf 1728595)) (node (lf 16040927441) (lf 1044959921408114758) (lf 16040927441) (lf 16040927441))) (node (node (lf 1677910037) (lf 113258623778860) (lf 1044956070567280672) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 927853678659469356) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123159866687640) (lf 9298185951520720978006) (lf 123159866687640) (lf 123159866687640)) (node (lf 1040507) (lf 6936714439023520940044) (lf 1040507) (lf 1040507))) (node (node (lf 999887088542466190) (lf 1008918473160097797) (lf 1044931877553029168) (lf 999887088542466190)) (node (lf 56630687948871) (lf 1026916379263664174) (lf 56630687948871) (lf 56630687948871)) (node (lf 1843297) (lf 1022401787740766228) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 8191093037137563779086) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598033) (lf 3391829) (lf 936830091722735636) (lf 598033)) (node (lf 15637881001) (lf 95660598984732) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 963872580610719802) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 1022418282294476848) (lf 909387) (lf 909387))) (node (node (lf 9731956877) (lf 3506557) (lf 990895282449776666) (lf 9731956877)) (node (lf 12282388643) (lf 125351037141020) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 8043744299713359953998) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811059) (lf 6051171644292049518604) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 95666437783598) (lf 7969840206738331500580) (lf 14563877013)) (node (lf 4094009373) (lf 123151745450028) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 9371972933313251541088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548160517701820) (lf 8191183108030599725068) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15100813457) (lf 1008919575154917454) (lf 990899682509619256) (lf 15100813457)) (node (lf 8486466157489772093574) (lf 8486529190285791756334) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025179297) (lf 124809334915092) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 972855590743687182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7379454317793767374980) (lf 3473755) (lf 8191327227616722354196) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 95663149137948) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945547) (lf 9298140900131284402234) (lf 122609573945547) (lf 122609573945547)) (node (lf 1663147) (lf 124809335210040) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 95666571690012) (lf 792721499508572192) (lf 10403094675)) (node (lf 1387141674337337364) (lf 1035951066443415580) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 119311441748167) (lf 9298194954321929224270) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 1008906381015384118) (lf 7969786164642314584102) (lf 12550627475)) (node (lf 103366442483872) (lf 1144037459110920236) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690034775) (lf 1022408384273760268) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 990900779068473356) (lf 3162371) (lf 3162371))) (node (node (lf 55528357437477) (lf 123154362794068) (lf 8191246184813662093372) (lf 55528357437477)) (node (lf 15638012103) (lf 9298077847537477845046) (lf 15638012103) (lf 15638012103)) (node (lf 1876195) (lf 1022439171270885398) (lf 1876195) (lf 1876195)) (node (lf 3375413) (lf 693635710636474388) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 7674584206371291693076) (lf 1597575)) (node (lf 127005338427555) (lf 1144031962022789206) (lf 8560262135479863541828) (lf 127005338427555)) (node (lf 14698537163) (lf 9298140897932261146678) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563297027211302) (lf 1022431475360464928) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 80999653353768227677749252) (lf 3391851) (lf 999881586957074454) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 927843783054671900) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 1026932871938080844) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735087) (lf 1022425980218163268) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546404981246148614) (lf 125353386082332) (lf 999887084515213344) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1026920777309929516) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1144040757645852756) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 8559982881516640485388) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478020867438799912972) (lf 1008908580172857402) (lf 828759092620623920) (lf 10478020867438799912972)) (node (lf 97926681079912863791333380) (lf 918829987132964910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 1022407284896333838) (lf 17114603743) (lf 17114603743)) (node (lf 3211535) (lf 990876589946519566) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3490125) (lf 828743699457835028) (lf 1613957)) (node (lf 3825606697) (lf 1035953267547095140) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 8265060181606887161914) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257865) (lf 124809335046180) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 990883187821690906) (lf 7600842263877932630150)) (node (lf 1450159) (lf 1135019264605519900) (lf 1450159) (lf 1450159)) (node (lf 5704933395) (lf 9298185946023162839116) (lf 5704933395) (lf 5704933395)) (node (lf 15906709681) (lf 1044959922079203408) (lf 15906709681) (lf 15906709681))) (node (node (lf 2214797333) (lf 117656670355500) (lf 6936768495413189017636) (lf 2214797333)) (node (lf 1126003273486450858) (lf 1026932871938015276) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1794139) (lf 9372081014206750490710) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 747674508118507532) (lf 2089211) (lf 2089211))) (node (node (lf 122056126677134) (lf 1035940073407561804) (lf 7231970454783723536440) (lf 122056126677134)) (node (lf 118210990497987) (lf 8265105211006091182126) (lf 118210990497987) (lf 118210990497987)) (node (lf 6510338129) (lf 1022413882368851988) (lf 6510338129) (lf 6510338129)) (node (lf 3375389) (lf 8191102044336818536462) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384583) (lf 3539285) (lf 1044916484390240276) (lf 1384583)) (node (lf 3020251171) (lf 113254932512796) (lf 3020251171) (lf 3020251171)) (node (lf 1695823) (lf 1035930175722389562) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 1022435874480783408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715085) (lf 3408255) (lf 999883785980330010) (lf 10805715085)) (node (lf 837769598262853778) (lf 981902372551442460) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 9298122896727891165262) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 639588117061419020) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576596) (lf 1026916381478387758) (lf 936838887815757860) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 981902372551442476) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 9371981942711529554020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523604031) (lf 7969840193544191967244) (lf 8523604031) (lf 8523604031))) (node (node (lf 1335331) (lf 1135020364117164037) (lf 990906279579484216) (lf 1335331)) (node (lf 5436416071) (lf 9371981913024715604014) (lf 5436416071) (lf 5436416071)) (node (lf 123709890896033) (lf 1022405086409916438) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440941) (lf 999920073085534222) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1812062219) (lf 3277151) (lf 5903651740395191353366) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 1026916379263352860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967695) (lf 9298167921729048674362) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693645) (lf 1022425979681292348) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 102258473926661) (lf 8560081971703559094304) (lf 12013756563)) (node (lf 34638441930775) (lf 1135032458745249820) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415303) (lf 1008923970718318676) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 8191020978444014092300) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 1035927978779656246) (lf 6936804525309719674918) (lf 14698373275)) (node (lf 12349472928) (lf 1135033558256893996) (lf 12349472928) (lf 12349472928)) (node (lf 69825498701911) (lf 1022420478901846028) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293443) (lf 8191291194421656813580) (lf 3293443) (lf 3293443))) (node (node (lf 125905424130211) (lf 138547391594580) (lf 999920076172542012) (lf 125905424130211)) (node (lf 14564335817) (lf 8265069186607118663734) (lf 14564335817) (lf 14564335817)) (node (lf 1876069) (lf 1022413882771505178) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 8191048004439824875540) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155659) (lf 3473719) (lf 6936696429023057936404) (lf 155659)) (node (lf 125355601207428) (lf 981902375571374166) (lf 120959432949822) (lf 125355601207428)) (node (lf 5302231115) (lf 1008906378532257846) (lf 5302231115) (lf 5302231115)) (node (lf 134705812644037) (lf 124809334964250) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403045515) (lf 3375461) (lf 720658407912374294) (lf 10403045515)) (node (lf 34637904994343) (lf 918834384642424860) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 9298194943326812946490) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941733) (lf 1022439173821022268) (lf 1941733) (lf 1941733))) (node (node (lf 46731190542357) (lf 112159246352412) (lf 990893083829141536) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 819750793317302316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1026940568519524436) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 8191029985643268849676) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 1144014369970962486) (lf 846767993571999782) (lf 18143888236557)) (node (lf 13356277955) (lf 8264961095818015064110) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 1022431474018287628) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 6124985643284297842702) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3260741) (lf 747678906165018644) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1135026961925505114) (lf 990910679236673616) (lf 8486322021408760414342)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 1022439171941974048) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112159649513604) (lf 3285391) (lf 6936696432321592819738) (lf 112159649513604)) (node (lf 8781442908838841073806) (lf 1026922976333217820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 8265105227498765598796) (lf 14027448465) (lf 14027448465)) (node (lf 1958063) (lf 1044959921273897028) (lf 1958063) (lf 1958063))) (node (node (lf 14429659287) (lf 139646903238684) (lf 8191246169420499304480) (lf 14429659287)) (node (lf 12416639129) (lf 963872580610506796) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 9298140915524447191126) (lf 5973385289) (lf 5973385289)) (node (lf 7986683961) (lf 720652910354235404) (lf 7986683961) (lf 7986683961))) (node (node (lf 14966595735) (lf 1135009369605242938) (lf 8191201142220318539824) (lf 14966595735)) (node (lf 918844288368394372) (lf 8043708253324154880046) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14967070927) (lf 1022424877082640398) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 7231844330904412749838) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3490127) (lf 8191183112428646236180) (lf 1171591)) (node (lf 12416524455) (lf 1135033558861054054) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 7896134307331279798330) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 124805710331942) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 3187075) (lf 8191147086930162090010) (lf 5435957263)) (node (lf 483379) (lf 1008919572671741980) (lf 483379) (lf 483379)) (node (lf 14698569923) (lf 963883575726997582) (lf 14698569923) (lf 14698569923)) (node (lf 1071986469257216176) (lf 999917872787210328) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 5973155865) (lf 138547391594540) (lf 828752495550857252) (lf 5973155865)) (node (lf 1548349) (lf 981897974504865836) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 9298185953719744233562) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664527069) (lf 7674638245168773726220) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1297089471455658008) (lf 1144026463994478599) (lf 882806686598283320) (lf 1297089471455658008)) (node (lf 118211393151171) (lf 8486484154289517969454) (lf 118211393151171) (lf 118211393151171)) (node (lf 6510288929) (lf 846758102060990484) (lf 6510288929) (lf 6510288929)) (node (lf 3277089) (lf 8191147080333092323342) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646725) (lf 3490135) (lf 7969885233938512265236) (lf 1646725)) (node (lf 12550791339) (lf 125351036813340) (lf 12550791339) (lf 12550791339)) (node (lf 52232104534031) (lf 8412679170193105797178) (lf 52232104534031) (lf 52232104534031)) (node (lf 1941675) (lf 101161714040888) (lf 1941675) (lf 1941675))) (node (node (lf 14027202705) (lf 3178881) (lf 6125057710773940551712) (lf 14027202705)) (node (lf 4094107685) (lf 1144031961552699420) (lf 4094107685) (lf 4094107685)) (node (lf 48934106488855) (lf 9298140911126400680014) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 5903624713299868942348) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442059) (lf 1144009971790233646) (lf 7674728330355460833316) (lf 50029725442059)) (node (lf 69823216672815) (lf 1008926169741606956) (lf 69823216672815) (lf 69823216672815)) (node (lf 1135030266232520908) (lf 1022398488668962828) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 140204511707358) (lf 120955674804236) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 12013838499) (lf 117656670355540) (lf 8560289150480558047288) (lf 12013838499)) (node (lf 7047028805) (lf 8043618185729653817398) (lf 7047028805) (lf 7047028805)) (node (lf 1013431976714698912) (lf 1022420479572934678) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440943) (lf 990874391325884436) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 990879888884105236) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1026938371710943318) (lf 120960238354494) (lf 88859811120682653817520134)) (node (lf 6107521091) (lf 8043744286519220420662) (lf 6107521091) (lf 6107521091)) (node (lf 8707908163813707907236) (lf 1022418281220735008) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624369291) (lf 3506533) (lf 6936723451720333836310) (lf 13624369291)) (node (lf 34637770743823) (lf 981884780365135900) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412365) (lf 8043708269816829296716) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 124808529051710) (lf 15906676941) (lf 15906676941))) (node (node (lf 83572884127876) (lf 117656804573212) (lf 7674692299359418548256) (lf 83572884127876)) (node (lf 100617327796375) (lf 981880382318559276) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1026943867054456916) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 6789095450437302304780) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025421) (lf 927843786745823290) (lf 936839987327385638) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 837765193840148526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195727) (lf 124809334849548) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 990873291411587086) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3227975) (lf 6936768486617095995412) (lf 106501)) (node (lf 2751782949) (lf 1026943869403299936) (lf 8560289168072744091736) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 9298194941127789690934) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9076843046387410583718) (lf 1022418281489170468) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9961593089371192508422) (lf 3424627) (lf 990879889286758426) (lf 9961593089371192508422)) (node (lf 1450033) (lf 927853678659469340) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 9371909871923351961676) (lf 15101206729) (lf 15101206729)) (node (lf 17114718415) (lf 124809335324742) (lf 17114718415) (lf 17114718415))) (node (node (lf 14429905047) (lf 100064484048940) (lf 990910676015448096) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 1035930175722176556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509721) (lf 9298167937122211463254) (lf 123709622509721) (lf 123709622509721)) (node (lf 7047159865) (lf 8191075021639542636556) (lf 7047159865) (lf 7047159865))) (node (node (lf 14966546575) (lf 112159112200268) (lf 972874282441359408) (lf 14966546575)) (node (lf 1630279) (lf 963865983540953134) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 124809334865934) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 8560009904213916385294) (lf 3277079) (lf 3277079)))) (node (node (node (lf 139271) (lf 3260753) (lf 990895282047123476) (lf 139271)) (node (lf 15637749925) (lf 1144052852273938437) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 8486430117691059191866) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 1022435873809694758) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3416479) (lf 846761396502233114) (lf 3288604689)) (node (lf 3691405347) (lf 117653516222492) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 1035941170838667342) (lf 48933972369429) (lf 48933972369429)) (node (lf 974947) (lf 127558584336488) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 139646432804871) (lf 990893084097576996) (lf 14563877015)) (node (lf 33539064438813) (lf 1144027563506122796) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733373595) (lf 9372081016405773746266) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054703836) (lf 8560081960708442816524) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319065) (lf 981897977390645326) (lf 120958627594296) (lf 1319065)) (node (lf 7896134315035445444742) (lf 8486511175887282241582) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025212113) (lf 972858890016981012) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227941) (lf 846754799432466446) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384601) (lf 3359067) (lf 990906277163565076) (lf 1384601)) (node (lf 837765199679471754) (lf 837765192095219740) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644900102929432590) (lf 8265123232001670463546) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958059) (lf 1022431476971077688) (lf 1958059) (lf 1958059))) (node (node (lf 1812111379) (lf 8925839388) (lf 6494001599448057430048) (lf 1812111379)) (node (lf 1387141674337452068) (lf 1135026961187029020) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 103367511405016791359471638) (lf 9371954909019137376334) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 6789068428839538032652) (lf 2056371) (lf 2056371))) (node (node (lf 10404224881745549475850) (lf 100064484294710) (lf 990906278237306916) (lf 10404224881745549475850)) (node (lf 12685090977) (lf 1026943867054456876) (lf 12685090977) (lf 12685090977)) (node (lf 138553297944780) (lf 1022405085738827788) (lf 138553297944780) (lf 138553297944780)) (node (lf 1040481) (lf 7969876222341210996748) (lf 1040481) (lf 1040481))) (node (node (lf 1351717) (lf 123151745449989) (lf 1044938474622795836) (lf 1351717)) (node (lf 13490512069) (lf 9371783759039157452854) (lf 13490512069) (lf 13490512069)) (node (lf 843875) (lf 1022431474689376278) (lf 843875) (lf 843875)) (node (lf 3260721) (lf 6493947549655459119124) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 6789140490831622602772) (lf 1597573)) (node (lf 127005338443943) (lf 1135024762768031830) (lf 7674737355146901635140) (lf 127005338443943)) (node (lf 14698520779) (lf 9371909859828724056118) (lf 14698520779) (lf 14698520779)) (node (lf 57731273252903) (lf 1022424878290599968) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42333143965709) (lf 3424615) (lf 846759197478977558) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 1135007169977434140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632368042000) (lf 963882476215369804) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7449927759) (lf 15235514430) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 123151744991239) (lf 936836688792502304) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1144009971319816236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1135032458745249876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 7969687071156861091852) (lf 17114783927) (lf 17114783927))) (node (node (lf 33537050976269) (lf 1008908577555300357) (lf 7969885243834116915238) (lf 33537050976269)) (node (lf 46734412161093) (lf 8486340039101441851438) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862871) (lf 1022398488803180558) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 6125012664882062114830) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3375437) (lf 8191147083631627206676) (lf 1155205)) (node (lf 3288670245) (lf 1144037459580928096) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531337228) (lf 918836584202731578) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7047258185) (lf 1022425978070679588) (lf 7047258185) (lf 7047258185))) (node (node (lf 11745222795) (lf 3252619) (lf 990882088310046746) (lf 11745222795)) (node (lf 11879702697) (lf 1008918473160097820) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 8412724216084984234060) (lf 5839167571) (lf 5839167571)) (node (lf 16040927409) (lf 1022435876628267088) (lf 16040927409) (lf 16040927409))) (node (node (lf 2214797335) (lf 5637505029) (lf 6789149506826970382372) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 112155823800364) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311374549144) (lf 9371972927815693402198) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007707) (lf 7231862344203410636812) (lf 1007707) (lf 1007707))) (node (node (lf 122056529363094) (lf 1008918475643289676) (lf 7969930285327948841008) (lf 122056529363094)) (node (lf 98530627489893313900199942) (lf 1135002771931168814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018385) (lf 1022405086275698708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 6936723447322287325198) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 972858889278570516) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 100059182366748) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898132620) (lf 981886979388637242) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 1022424879364341808) (lf 811083) (lf 811083))) (node (node (lf 10805715087) (lf 3539325) (lf 8191201130125690634266) (lf 10805715087)) (node (lf 12282388627) (lf 126450682986524) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 8265105228598277226574) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 679987) (lf 6124958620587021942796) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 963865986695086126) (lf 990895283120865316) (lf 12416458905)) (node (lf 8389107757) (lf 125351037141036) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 9298194964217533874272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 846753699920838668) (lf 2089087) (lf 2089087))) (node (node (lf 1843361) (lf 1008919572671741959) (lf 990900782021263416) (lf 1843361)) (node (lf 8486466157489704943750) (lf 9298185929530488422446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025113761) (lf 999880487781253140) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260711) (lf 120955809021966) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138699) (lf 3490139) (lf 8560262109091584475156) (lf 1138699)) (node (lf 33538393350157) (lf 963865983540641820) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300559) (lf 9371927876426256826426) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023323630321834) (lf 120958628094008) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 100059182235653) (lf 7674638256163890004000) (lf 12013707411)) (node (lf 1499191) (lf 1135030259721961500) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 9371981930616901648462) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 7674512144379207122956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 1008906378532012039) (lf 990888686185218086) (lf 14698111123)) (node (lf 12617973936) (lf 1035953265466703916) (lf 12617973936) (lf 12617973936)) (node (lf 53332690034767) (lf 1022413881831981068) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 8191246158425383026700) (lf 3195139) (lf 3195139))) (node (node (lf 6778331173) (lf 125353251864660) (lf 7969930291925018607676) (lf 6778331173)) (node (lf 14027399365) (lf 9371864823832450269238) (lf 14027399365) (lf 14027399365)) (node (lf 1892579) (lf 1044959918186889238) (lf 1892579) (lf 1892579)) (node (lf 3391797) (lf 7674539170375017906196) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3490115) (lf 7969732111551181389844) (lf 1204363)) (node (lf 127005875298467) (lf 1144031962157006934) (lf 999920076709412932) (lf 127005875298467)) (node (lf 13893197963) (lf 9371927874227233570870) (lf 13893197963) (lf 13893197963)) (node (lf 135805726957799) (lf 1022435873407041568) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000833945388945089052676) (lf 3441003) (lf 999920073622405142) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 102260219002908) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 1035940071327039564) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 1022431477776384068) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256777044238889312262) (lf 126452897726492) (lf 1044923081460006944) (lf 10256777044238889312262)) (node (lf 466999) (lf 1135007169977434156) (lf 466999) (lf 466999)) (node (lf 53332287348821) (lf 1144052852273938516) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050110474928310) (lf 6125039685380314759180) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10805797015) (lf 1026922978548154426) (lf 990893084902883376) (lf 10805797015)) (node (lf 97926681115941660810297348) (lf 8043699246124900122670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610245099727) (lf 1022408384407977998) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244303) (lf 6051252710184853962766) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3539277) (lf 7231952420594004721684) (lf 122887)) (node (lf 7046832169) (lf 1035953267681312868) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 8486421110491804434490) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257833) (lf 1022439172210409508) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 3449251) (lf 6789194537325686030362) (lf 1187857)) (node (lf 1450153) (lf 1144026463994478620) (lf 1450153) (lf 1450153)) (node (lf 6107619411) (lf 9371972922318135263308) (lf 6107619411) (lf 6107619411)) (node (lf 15906513073) (lf 120960775381080) (lf 15906513073) (lf 15906513073))) (node (node (lf 3825410069) (lf 119855693643820) (lf 792723698531827748) (lf 3825410069)) (node (lf 1126003273486450842) (lf 1135019264605519916) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12765696389844703002698) (lf 8412724223781565628506) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056411) (lf 990883186882166796) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 1135019265209892940) (lf 7674692312553558081592) (lf 1318945)) (node (lf 127007083520195) (lf 9298122879135705120814) (lf 127007083520195) (lf 127007083520195)) (node (lf 53332689952801) (lf 828743701940862996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 6936768483318561112078) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646727) (lf 3359063) (lf 7969876226739257507860) (lf 1646727)) (node (lf 3959791659) (lf 5637505052) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 1135009369000935482) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958125) (lf 124809335144496) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 3441023) (lf 8191246166121964421146) (lf 11879456909)) (node (lf 3825623077) (lf 1008923970718318620) (lf 3825623077) (lf 3825623077)) (node (lf 52232775721043) (lf 9371909873022863589454) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007267) (lf 7674485122781442850828) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 1035923580733145134) (lf 972867685371592740) (lf 1269787)) (node (lf 16912982202) (lf 1008923970718318636) (lf 16912982202) (lf 16912982202)) (node (lf 123709890977997) (lf 9372081021903331885156) (lf 123709890977997) (lf 123709890977997)) (node (lf 115457101795695841518534718) (lf 990895281510252556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 1135020364721520718) (lf 990910677626060856) (lf 2617548835)) (node (lf 5973286983) (lf 9372080992216517935150) (lf 5973286983) (lf 5973286983)) (node (lf 123709622460577) (lf 1022407285433204758) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457325) (lf 5903633724897170210836) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 990876590483390486) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 1035923578652311580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 9371954898024021098554) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315693613) (lf 1022431477239513148) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 102263507337244) (lf 6936804522011184791584) (lf 14161240211)) (node (lf 31339772698647) (lf 1144039658134208540) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1026938369496236116) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040503) (lf 8559955859918876213260) (lf 1040503) (lf 1040503))) (node (node (lf 120409073868947) (lf 1035927978913873974) (lf 828753595062485030) (lf 120409073868947)) (node (lf 103366442483872) (lf 1144040757645852716) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825498701903) (lf 76972458229772) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326211) (lf 990910674673270796) (lf 3326211) (lf 3326211))) (node (node (lf 92370051022980) (lf 138547525812308) (lf 1044956072446328892) (lf 92370051022980)) (node (lf 15638077641) (lf 9298086854736732602422) (lf 15638077641) (lf 15638077641)) (node (lf 57731139018789) (lf 1022418280818081818) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 8559982885914686996500) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286731) (lf 3522871) (lf 720657308400746516) (lf 286731)) (node (lf 1368103) (lf 1008923970718318597) (lf 972886377069330494) (lf 1368103)) (node (lf 5167996995) (lf 1026920777310175286) (lf 5167996995) (lf 5167996995)) (node (lf 128108474179749) (lf 1022407286104293408) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3391845) (lf 7969714098252183502870) (lf 11476787339)) (node (lf 26941189316623) (lf 927841584031383580) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 9371981919621785370682) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072813) (lf 1044959920737026108) (lf 2072813) (lf 2072813))) (node (node (lf 5704458261) (lf 113258623778844) (lf 846764695037116448) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 837765192095219756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 1035947767908483156) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 5903651734897633214476) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537319477275) (lf 918836587491065914) (lf 990895283255083046) (lf 33537319477275)) (node (lf 13624713411) (lf 8412535048407959912494) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756520526) (lf 972854491970469900) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178761) (lf 6493920524759159963662) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3342661) (lf 7969741118750436147220) (lf 1597603)) (node (lf 8486322024707362447494) (lf 1144034161046044762) (lf 8191327260602071187536) (lf 8486322024707362447494)) (node (lf 44535388921925) (lf 8486529194683838267446) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394310) (lf 1044959918857977888) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112159850864772) (lf 3482023) (lf 720660606935629850) (lf 112159850864772)) (node (lf 1071953480082866318) (lf 1035930175722176540) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14027432137) (lf 8412679180088710447180) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 1044942873944719428) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159251) (lf 139646432673799) (lf 7969930276531855818784) (lf 12282159251)) (node (lf 101717040758936) (lf 981886979388424236) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973385241) (lf 9371927891819419615318) (lf 5973385241) (lf 5973385241)) (node (lf 860249) (lf 7674566187574735667212) (lf 860249) (lf 860249))) (node (node (lf 14966595727) (lf 1135009369739460666) (lf 882802288551772208) (lf 14966595727)) (node (lf 1026930679425286276) (lf 8265069182209072152622) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114587355) (lf 1022425976594284558) (lf 17114587355) (lf 17114587355)) (node (lf 3162391) (lf 7674566188674247294990) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3178833) (lf 846758097967349780) (lf 1237127)) (node (lf 15637749927) (lf 1135033558995271782) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 8043708259921224646714) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 1022424878693253158) (lf 893027) (lf 893027))) (node (node (lf 2214731789) (lf 3219847) (lf 6936804518712649908250) (lf 2214731789)) (node (lf 417827) (lf 1026933971449659420) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 981897974504915022) (lf 14698569875) (lf 14698569875)) (node (lf 130857723101360) (lf 1044959922616074328) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10268893333) (lf 138547525812268) (lf 7231952429390097743908) (lf 10268893333)) (node (lf 4094124077) (lf 1008919572671741996) (lf 4094124077) (lf 4094124077)) (node (lf 122610379350227) (lf 9371972930014716657754) (lf 122610379350227) (lf 122610379350227)) (node (lf 139104664527037) (lf 7969786150348663422988) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1297089471455658000) (lf 113258623828046) (lf 891813885987242040) (lf 1297089471455658000)) (node (lf 127007486173379) (lf 9298140893534214635566) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510223393) (lf 81370504740884) (lf 6510223393) (lf 6510223393)) (node (lf 3293473) (lf 8560081961807954444302) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1253521) (lf 3178841) (lf 990900779605344276) (lf 1253521)) (node (lf 11745452171) (lf 138546786959388) (lf 11745452171) (lf 11745452171)) (node (lf 52232104501263) (lf 8486466146488078221370) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958115) (lf 124806918291512) (lf 1958115) (lf 1958115))) (node (node (lf 7674638256168252850316) (lf 3277185) (lf 6493992592248802672672) (lf 7674638256168252850316)) (node (lf 4094107669) (lf 1008926169741606940) (lf 4094107669) (lf 4094107669)) (node (lf 52232641372183) (lf 9371927887421373104206) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 1144009971924451374) (lf 990899681167441956) (lf 50031738724379)) (node (lf 1432179320012849198) (lf 1026940568519524396) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123160135155916) (lf 675616916563476492) (lf 123160135155916) (lf 123160135155916)) (node (lf 1148555360443678942) (lf 999876089398935564) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11476983971) (lf 117656804573268) (lf 882808885621538876) (lf 11476983971)) (node (lf 5973352521) (lf 8264979114614571089974) (lf 5973352521) (lf 5973352521)) (node (lf 1013431976446263456) (lf 124804636590102) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457327) (lf 8191029990041315360788) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 8191075026037589147668) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 1026938371845161046) (lf 120960775290942) (lf 88859811120685952419553286)) (node (lf 6107521035) (lf 8265105215404137693238) (lf 6107521035) (lf 6107521035)) (node (lf 9003074083391570215076) (lf 846764697520144416) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7453250302387237781643) (lf 3539301) (lf 990883187553255446) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 1008906378532012060) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632502292552) (lf 8412643151291691417676) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980484301) (lf 118753900298302) (lf 16980484301) (lf 16980484301))) (node (node (lf 83572884127876) (lf 119855693643804) (lf 7969840204539308245024) (lf 83572884127876)) (node (lf 828762948696850582) (lf 1008901980485435436) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002144061571270) (lf 1035951066443415636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 6936669403027247153164) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 927843783054671879) (lf 972868784883220518) (lf 18143888187405)) (node (lf 1613893) (lf 7896044228741662457902) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 999876089734742028) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 8191020979543525720078) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3260743) (lf 792714902438805524) (lf 172037)) (node (lf 3288670247) (lf 1135030260326170720) (lf 3288670247) (lf 3288670247)) (node (lf 12248998395249496195084) (lf 9371981917422762115126) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9076870067985174806694) (lf 1022420480512458788) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593105863934074886) (lf 3473779) (lf 8191075029336124031002) (lf 9961593105863934074886)) (node (lf 11215841098488869093392) (lf 112155823800348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206673) (lf 8265123241897275113548) (lf 15101206673) (lf 15101206673)) (node (lf 17114718383) (lf 999907975571947590) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026202252887867526) (lf 102263507337260) (lf 8191327234213792120864) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 1135009369000722476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123159866687688) (lf 9371954913417183887446) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693418338057388088) (lf 8560009903114404757516) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14966513807) (lf 963882479369502796) (lf 120958090723376) (lf 14966513807)) (node (lf 47834057990211) (lf 981880382318870574) (lf 47834057990211) (lf 47834057990211)) (node (lf 17114587343) (lf 1022439170734014478) (lf 17114587343) (lf 17114587343)) (node (lf 3293463) (lf 6936714440123032567822) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204817) (lf 3342673) (lf 8191201126827155750932) (lf 204817)) (node (lf 12416589993) (lf 1144052852743716988) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 9298086856935755857978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 124809335062566) (lf 909411) (lf 909411))) (node (node (lf 5436088337) (lf 3441021) (lf 7674692296060883664922) (lf 5436088337)) (node (lf 3959840803) (lf 119852807913500) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 1135020364117213262) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 1044957166320771166) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 918829990421299246) (lf 846766894060372004) (lf 10805780629)) (node (lf 68723570860077) (lf 117653516222508) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245066907) (lf 8486529217773582450784) (lf 122610245066907) (lf 122610245066907)) (node (lf 1139548161054703804) (lf 6936804511016068513804) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15100813465) (lf 981897977524863054) (lf 999900278654746680) (lf 15100813465)) (node (lf 8486430125394151096454) (lf 9298167915131978907694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025212065) (lf 1022435872601735188) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309861) (lf 990895281644470286) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646745) (lf 3391835) (lf 8191291198819703324692) (lf 1646745)) (node (lf 26941055131661) (lf 918829986595848220) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 8412697184591615311930) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 1022435875017654328) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 9060057116) (lf 747685503234785312) (lf 1812127763)) (node (lf 1387141674337452052) (lf 1144034160575987740) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 103367511432038389123694614) (lf 8486529207877977800782) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 6936642381429482881036) (lf 1859795) (lf 1859795))) (node (node (lf 10404368996933625331722) (lf 963870384741597238) (lf 1044956070835716132) (lf 10404368996933625331722)) (node (lf 12685025441) (lf 1035951066443415596) (lf 12685025441) (lf 12685025441)) (node (lf 138553499295948) (lf 1022407284762116108) (lf 138553499295948) (lf 138553499295948)) (node (lf 1024097) (lf 990899679556829196) (lf 1024097) (lf 1024097))) (node (node (lf 55528357404707) (lf 123154228576340) (lf 8560172059089269456956) (lf 55528357404707)) (node (lf 14027399367) (lf 8265060179407863906358) (lf 14027399367) (lf 14027399367)) (node (lf 811075) (lf 1022435872735952918) (lf 811075) (lf 811075)) (node (lf 3309873) (lf 6789095454835348815892) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3309887) (lf 6936714443421567451156) (lf 1138823)) (node (lf 127005875314855) (lf 1135024762163740679) (lf 8560181070686570725444) (lf 127005875314855)) (node (lf 13758980235) (lf 8265123229802647207990) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798918) (lf 891800693793931296) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42334217707533) (lf 3457383) (lf 972859988790198294) (lf 42334217707533)) (node (lf 91277957943849737030778894) (lf 1144014369366392860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573325) (lf 981896874993287244) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927727) (lf 124809468690494) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256632912558071889926) (lf 123154362794012) (lf 972865486348337184) (lf 10256632912558071889926)) (node (lf 1107986675685179542) (lf 837769590141796396) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061472918) (lf 1144039658134208596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 990876589812301836) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962124) (lf 1008908580038639674) (lf 999920074696146982) (lf 10478020867438799962124)) (node (lf 55531042086981) (lf 9297996778346138517550) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321431) (lf 1022399588314824718) (lf 15101321431) (lf 15101321431)) (node (lf 3260685) (lf 6493947546356924235790) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3440973) (lf 8560081965106489327636) (lf 1220741)) (node (lf 3825541157) (lf 1144037459110920199) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 7896125300132025040954) (lf 121510062301387) (lf 121510062301387)) (node (lf 7047258153) (lf 1022431475628900388) (lf 7047258153) (lf 7047258153))) (node (node (lf 13892706443) (lf 3375481) (lf 6494001596149522546714) (lf 13892706443)) (node (lf 11879702697) (lf 1026932871938015260) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 9298167931624653324364) (lf 6107603027) (lf 6107603027)) (node (lf 16040730801) (lf 124809335406672) (lf 16040730801) (lf 16040730801))) (node (node (lf 3825410071) (lf 8926167084) (lf 747687702258040868) (lf 3825410071)) (node (lf 103916399648923) (lf 963882476215304236) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008925627905540248) (lf 9298194958719975735382) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 990882087370522636) (lf 1007675) (lf 1007675))) (node (node (lf 122056529363086) (lf 1008918473160097799) (lf 999920075367235632) (lf 122056529363086)) (node (lf 98531217785703672605851654) (lf 1144009971320127534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338137) (lf 1022407285298987028) (lf 6510338137) (lf 6510338137)) (node (lf 3244315) (lf 7969741115451901263886) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187975) (lf 3473749) (lf 120956211675156) (lf 1187975)) (node (lf 1400875) (lf 102258474057756) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1008908577555513402) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 1022425978875985968) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3359103) (lf 972862187813453850) (lf 11879456911)) (node (lf 12550824099) (lf 138546787287068) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 8412679181188222074958) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 13651140118577370775602) (lf 6493893502061884063756) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14563942553) (lf 981880385204600878) (lf 8191201135623248773156) (lf 14563942553)) (node (lf 8389107741) (lf 138546787287084) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 9371981940512506298464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523735135) (lf 7231970430594467725324) (lf 8523735135) (lf 8523735135))) (node (node (lf 15100813465) (lf 1026933973664432206) (lf 8191246182614638837816) (lf 15100813465)) (node (lf 1646665) (lf 9371972905825460846638) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 1022439171136667668) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309863) (lf 999877188910563342) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006739467) (lf 3539291) (lf 999920073488187412) (lf 1006739467)) (node (lf 33538124849165) (lf 981880382318559260) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945543) (lf 8412724206189379584058) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941613) (lf 1044959920468590648) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 100064484048924) (lf 7969786161343779700768) (lf 10403111059)) (node (lf 34638441930803) (lf 1144037459110920220) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804653084887) (lf 9372081009808703979598) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549861) (lf 7969660049559096819724) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 1008906381149601846) (lf 8191147093527231856678) (lf 12550627467)) (node (lf 12617973920) (lf 1135032458745249836) (lf 12617973920) (lf 12617973920)) (node (lf 69825498701915) (lf 1022418279878557708) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 7969930265536739541004) (lf 3227907) (lf 3227907))) (node (node (lf 6778363941) (lf 125353386082388) (lf 990910677894496316) (lf 6778363941)) (node (lf 14564270277) (lf 927841584434233398) (lf 14564270277) (lf 14564270277)) (node (lf 1859779) (lf 1022405086678351898) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 7969687075554907602964) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 990882087907393556) (lf 1335435)) (node (lf 127005875364007) (lf 1008926172224684122) (lf 8560226107782356140102) (lf 127005875364007)) (node (lf 14698504387) (lf 8412724203990356328502) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777095) (lf 120957017284640) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 3457387) (lf 6125039693076896153626) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 963872580610506780) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448521) (lf 1135019264605585484) (lf 14027448521) (lf 14027448521)) (node (lf 1958119) (lf 1022435875822960708) (lf 1958119) (lf 1958119))) (node (node (lf 10256777044238822162438) (lf 138547391594524) (lf 7674737335355692335136) (lf 10256777044238822162438)) (node (lf 466985) (lf 1144014369366392876) (lf 466985) (lf 466985)) (node (lf 5973401685) (lf 8265123247394833252438) (lf 5973401685) (lf 5973401685)) (node (lf 974937) (lf 6493974566855176880140) (lf 974937) (lf 974937))) (node (node (lf 10805797007) (lf 1026922976333217799) (lf 8191183127821809025072) (lf 10805797007)) (node (lf 112713432342723) (lf 9298077843139431333934) (lf 112713432342723) (lf 112713432342723)) (node (lf 140202699612375) (lf 1022413881966198798) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260687) (lf 6125039686479826386958) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3408207) (lf 7674674278363839266836) (lf 188423)) (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 9298077849736501100602) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 1044959919126413348) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3473785) (lf 6936768489915630878746) (lf 1140973581)) (node (lf 1450129) (lf 113255335444508) (lf 1450129) (lf 1450129)) (node (lf 14698602707) (lf 9298194953222417596492) (lf 14698602707) (lf 14698602707)) (node (lf 15638077617) (lf 124809335472216) (lf 15638077617) (lf 15638077617))) (node (node (lf 5972893717) (lf 123154228576300) (lf 7231916400593078714404) (lf 5972893717)) (node (lf 1126003273486385306) (lf 1144026463994478636) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12765696389844703002650) (lf 8486511200076538052698) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056379) (lf 6789194529629104635916) (lf 2056379) (lf 2056379))) (node (node (lf 53328528777233) (lf 1135019265344110668) (lf 7969840217733447778360) (lf 53328528777233)) (node (lf 118211393167559) (lf 9371909855430677545006) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510338081) (lf 1022418280415428628) (lf 6510338081) (lf 6510338081)) (node (lf 3522845) (lf 792711603903922190) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187973) (lf 3408215) (lf 990899680093700116) (lf 1187973)) (node (lf 3020251147) (lf 117653515894812) (lf 3020251147) (lf 3020251147)) (node (lf 44535523106831) (lf 1144016568389894202) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941731) (lf 1022439173015715888) (lf 1941731) (lf 1941731))) (node (node (lf 14026940557) (lf 3473791) (lf 7969930273233320935450) (lf 14026940557)) (node (lf 3825623061) (lf 1026938369496236060) (lf 3825623061) (lf 3825623061)) (node (lf 52232775721031) (lf 8265123242996786741326) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 7969633027961332547596) (lf 2007251) (lf 2007251))) (node (node (lf 32437539397651) (lf 1135002771930857477) (lf 120957285416996) (lf 32437539397651)) (node (lf 34638576148527) (lf 1026938369496236076) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103322218715) (lf 9372081023002843512934) (lf 139103322218715) (lf 139103322218715)) (node (lf 1148555360443678942) (lf 8191201122429109239820) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 87650737709102135901454371) (lf 1135020364117164039) (lf 8191327247407931654200) (lf 87650737709102135901454371)) (node (lf 7047028807) (lf 7600896327959819272246) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714764496) (lf 1022408384944848918) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506477) (lf 6789077440436839301140) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10403029131) (lf 3375457) (lf 6125039690877872898070) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 1135002771930857500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 8486529196882861523002) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 972880880249536572) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 102258473926663) (lf 828750296527601696) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 1135033558256893980) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415255) (lf 1135024762163740756) (lf 135804250415255) (lf 135804250415255)) (node (lf 974951) (lf 5903633720499123699724) (lf 974951) (lf 974951))) (node (node (lf 120409073868939) (lf 1135007170581987382) (lf 7231952430489609371686) (lf 120409073868939)) (node (lf 1597507) (lf 1144052852273938476) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 124803965501452) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 8191327223218675843084) (lf 3416479) (lf 3416479))) (node (node (lf 1026913085091496068) (lf 139646903238740) (lf 8560289152679581302844) (lf 1026913085091496068)) (node (lf 15638143177) (lf 9371873831031705026614) (lf 15638143177) (lf 15638143177)) (node (lf 13134568226422340206660) (lf 1022420479841370138) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3359031) (lf 6125039689778361270292) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548875) (lf 3359035) (lf 7674566191972782178324) (lf 548875)) (node (lf 56628540203047) (lf 1008923973201428566) (lf 999907975236206654) (lf 56628540203047)) (node (lf 6107537483) (lf 1035927976699134006) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229124) (lf 1022408385615937568) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 3424613) (lf 990879889018322966) (lf 13624270987)) (node (lf 34637904994319) (lf 100061195714588) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 9372080998813587701818) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941709) (lf 107758783856702) (lf 1941709) (lf 1941709))) (node (node (lf 5704491029) (lf 8926167068) (lf 7231970441589584003104) (lf 5704491029)) (node (lf 101717107957927) (lf 95663149137964) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 1135026961187029076) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 6125012663782550487052) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 918836583665713159) (lf 882796790993633318) (lf 15944730714125)) (node (lf 13624729795) (lf 9297978763947629002798) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357932669026390) (lf 1022435872064864268) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3211529) (lf 666610814337318926) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 990883187419037716) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1144034161180262490) (lf 999920078051590232) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 9298185933928534933558) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 1022408385884373028) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 3359091) (lf 7674566195271317061658) (lf 1171471)) (node (lf 1071953480082833550) (lf 1135009369000722460) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101206733) (lf 8486466156383682871372) (lf 15101206733) (lf 15101206733)) (node (lf 16040911055) (lf 1022431477910601798) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 139647037456412) (lf 990906277968871456) (lf 14429642899)) (node (lf 1531963) (lf 1008908577555300396) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 8412724221582542372950) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 860217) (lf 7969714092754625363980) (lf 860217) (lf 860217))) (node (node (lf 10403111055) (lf 1144016568860000314) (lf 891809487940730928) (lf 10403111055)) (node (lf 1026932878448541828) (lf 9298086850338686091310) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140202699579599) (lf 1022431474152505358) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 7969714093854136991758) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3211601) (lf 7674692292762348781588) (lf 1368199)) (node (lf 11879653541) (lf 1144040758115811430) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 8265069188806141919290) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007725) (lf 1022425978204897318) (lf 1007725) (lf 1007725))) (node (node (lf 3288473613) (lf 3375485) (lf 828746997992718362) (lf 3288473613)) (node (lf 417811) (lf 1135020364117164060) (lf 417811) (lf 417811)) (node (lf 981902380672499858) (lf 1008919572671791182) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 130857454665904) (lf 122060555444318) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10805780631) (lf 139646432804869) (lf 7674674287159932289060) (lf 10805780631)) (node (lf 4094124061) (lf 1026933971449659436) (lf 4094124061) (lf 4094124061)) (node (lf 122610379350171) (lf 9298194960918998990938) (lf 122610379350171) (lf 122610379350171)) (node (lf 139104664395965) (lf 990888684440387596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1297089471455625232) (lf 113258758045774) (lf 936849882932035640) (lf 1297089471455625232)) (node (lf 127008023044291) (lf 9371927869829187059758) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944728738332016672) (lf 124804502372372) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326241) (lf 828740400922951694) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384593) (lf 3227993) (lf 8191246162823429537812) (lf 1384593)) (node (lf 12550758563) (lf 139646432804892) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 9298122885732774887482) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056431) (lf 1022424879901212728) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 3342721) (lf 738678303980027936) (lf 1204243)) (node (lf 3825508373) (lf 1026940568519524380) (lf 3825508373) (lf 3825508373)) (node (lf 103367511432038939215151174) (lf 8412724217184495861838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 6124985642184786214924) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707987) (lf 918834388467810358) (lf 8560172045895129923620) (lf 50031738707987)) (node (lf 1432213954964701238) (lf 1135026961187029036) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 138553499295962) (lf 1022399588180606988) (lf 138553499295962) (lf 138553499295962)) (node (lf 1040509) (lf 1044912086343729164) (lf 1040509) (lf 1040509))) (node (node (lf 12013887651) (lf 119855693643860) (lf 120958896029756) (lf 12013887651)) (node (lf 7047094345) (lf 8486340043499488362550) (lf 7047094345) (lf 7047094345)) (node (lf 1013430876934635680) (lf 1022424877619511318) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178801) (lf 5903651739295679725588) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8560009907512451268628) (lf 1204357)) (node (lf 100616656707747) (lf 1035945570965700694) (lf 999917870841004094) (lf 100616656707747)) (node (lf 13893214411) (lf 8486466144289054965814) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 1022420480244023328) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3359079) (lf 6936804516513626652694) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1026920777309929500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502292496) (lf 9298086866831360507980) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1957999) (lf 124809065988158) (lf 1957999) (lf 1957999))) (node (node (lf 10000416900) (lf 123151744991237) (lf 990895282852429856) (lf 10000416900)) (node (lf 1107986675685277862) (lf 1026916379263352876) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8191327264458147414166) (lf 1135030259721961556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 693631312589963276) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537319477269) (lf 102263507550266) (lf 120957419634726) (lf 33537319477269)) (node (lf 55530505150531) (lf 8264979110216524578862) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321435) (lf 1022439170599796748) (lf 15101321435) (lf 15101321435)) (node (lf 3326217) (lf 6124994650483552600078) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3293511) (lf 7969786154746709934100) (lf 303109)) (node (lf 3825541159) (lf 1135030260460388448) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386380) (lf 9372080996614564446262) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1908841) (lf 124805576114212) (lf 1908841) (lf 1908841))) (node (node (lf 11745239183) (lf 3506547) (lf 8560009910810986151962) (lf 11745239183)) (node (lf 1369121227842846736) (lf 963882476215304220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8265082710607389065360) (lf 9298140910026889052236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040714415) (lf 1022439174492110918) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 112159112134700) (lf 999920074293493792) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1144016568389681196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 8486529212276024311894) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024123) (lf 6789140486433576091660) (lf 1024123) (lf 1024123))) (node (node (lf 87971266216078) (lf 981896877879017548) (lf 999895880608235568) (lf 87971266216078)) (node (lf 56630151012419) (lf 1008901980485746734) (lf 56630151012419) (lf 56630151012419)) (node (lf 9371954918371161194702) (lf 1044959917650018318) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326231) (lf 738668408375377934) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3375445) (lf 882786895388983316) (lf 335889)) (node (lf 15637815465) (lf 1144052852273938439) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 9371873833230728282170) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007727) (lf 1044959919260631078) (lf 1007727) (lf 1007727))) (node (node (lf 5436219409) (lf 3473789) (lf 7969840201240773361690) (lf 5436219409)) (node (lf 12550856883) (lf 123151745450012) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 1144027563506171982) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 5903597691702104670220) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 927837189676056622) (lf 7674692301558441803812) (lf 12416393365)) (node (lf 68723570860061) (lf 119852807913516) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245001371) (lf 9298185957018279116896) (lf 122610245001371) (lf 122610245001371)) (node (lf 1139548161054572732) (lf 990893082486964236) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319057) (lf 1008919572671741957) (lf 1044936275599540280) (lf 1319057)) (node (lf 8486466154191170060422) (lf 9371954891426951331886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179345) (lf 120956211978260) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326245) (lf 936826793187852302) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1646761) (lf 3440987) (lf 990910675210141716) (lf 1646761)) (node (lf 33538393350181) (lf 927837185984806940) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300615) (lf 8486484160886587736122) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 120958627897400) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 95666437472284) (lf 990883188224344096) (lf 10134659219)) (node (lf 1387141673934684180) (lf 1026943867054456860) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 122610110882003) (lf 9371972923417646891086) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 666609714825691148) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426299748362) (lf 1008906378532012037) (lf 6936768496512700645414) (lf 10404369013426299748362)) (node (lf 12416589985) (lf 1135030259721961516) (lf 12416589985) (lf 12416589985)) (node (lf 1826911) (lf 747674510601535500) (lf 1826911) (lf 1826911)) (node (lf 211114689265760) (lf 8191237151226128269324) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 3020234789) (lf 123151745449991) (lf 7969885255928744820796) (lf 3020234789)) (node (lf 14564270279) (lf 8486421108292781178934) (lf 14564270279) (lf 14564270279)) (node (lf 811043) (lf 124809334931478) (lf 811043) (lf 811043)) (node (lf 3326257) (lf 6936669407425293664276) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 738671706910261268) (lf 1204359)) (node (lf 100617059360931) (lf 1135024762902249558) (lf 8560226106682844512324) (lf 100617059360931)) (node (lf 13893198019) (lf 8486484158687564480566) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563847118798886) (lf 1022425977802244128) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217805837) (lf 3359083) (lf 120956345892886) (lf 42334217805837)) (node (lf 97318524510375) (lf 918836583665713180) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448525) (lf 1008918473160163404) (lf 14027448525) (lf 14027448525)) (node (lf 8523735119) (lf 127558583386174) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777027746147745798) (lf 125353251864604) (lf 120957016981536) (lf 10256777027746147745798)) (node (lf 1107986125593821334) (lf 1008906378532012076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 1135033558256894036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 8191048000041778364428) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478020865789331144716) (lf 1008908577555300359) (lf 6936804530807277813808) (lf 10478020865789331144716)) (node (lf 97926090784102505085681668) (lf 9371783754641110941742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321423) (lf 1022405085873045518) (lf 15101321423) (lf 15101321423)) (node (lf 3162383) (lf 693632412101591054) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3457357) (lf 6936804515414115024916) (lf 1351813)) (node (lf 7046766629) (lf 1144037459715145824) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 8043699252721969889338) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 1022435873675477028) (lf 15638257893) (lf 15638257893))) (node (node (lf 13892968591) (lf 3408249) (lf 747682204699901978) (lf 13892968591)) (node (lf 11879702673) (lf 1035940071326973980) (lf 11879702673) (lf 11879702673)) (node (lf 5704933443) (lf 9371954907919625748556) (lf 5704933443) (lf 5704933443)) (node (lf 15906709713) (lf 1022439175163199568) (lf 15906709713) (lf 15906709713))) (node (node (lf 5972893719) (lf 5637505031) (lf 6789194542823244169252) (lf 5972893719)) (node (lf 103916399583387) (lf 1008918473160097836) (lf 103916399583387) (lf 103916399583387)) (node (lf 123159866572952) (lf 9371981935014948159574) (lf 123159866572952) (lf 123159866572952)) (node (lf 2072827) (lf 8191093036038052151308) (lf 2072827) (lf 2072827))) (node (node (lf 122056529330318) (lf 1026932874152804428) (lf 846777889176649784) (lf 122056529330318)) (node (lf 98531217821732469624815622) (lf 8043744282121173909550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018337) (lf 1022408384810631188) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 990883187016384526) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253511) (lf 3490133) (lf 999880487445446676) (lf 1253511)) (node (lf 3154485291) (lf 112155286667292) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 1026922976333430842) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 1022431476434206768) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 3383707) (lf 120956614328346) (lf 14026940559)) (node (lf 12550824083) (lf 139646433132572) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 8486466157483194499150) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023669) (lf 6936615359831718608908) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 1008901982968873006) (lf 882795691482005540) (lf 14564139161)) (node (lf 68723570745373) (lf 139646433132588) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224362949183415074970) (lf 9372081019704308629600) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523735103) (lf 7674692288364302270476) (lf 8523735103) (lf 8523735103))) (node (node (lf 15100813457) (lf 1035941172919189582) (lf 7969930289725995352120) (lf 15100813457)) (node (lf 4899528773) (lf 9298194936729743179822) (lf 4899528773) (lf 4899528773)) (node (lf 123709890961569) (lf 1044959918052671508) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375405) (lf 990910674807488526) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1812045835) (lf 3162463) (lf 1044956069761974292) (lf 1812045835)) (node (lf 59926403915789) (lf 1008901980485435420) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 8486511182484352008250) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 1022424880169648188) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 100064618266652) (lf 990888685782564896) (lf 14161207443)) (node (lf 34638441930791) (lf 1035953265466703900) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 981902372551442516) (lf 122610110881943) (lf 122610110881943)) (node (lf 16913440996) (lf 990873291277369356) (lf 16913440996) (lf 16913440996))) (node (node (lf 14698111115) (lf 1026920779524898870) (lf 8560081975002093977638) (lf 14698111115)) (node (lf 12617908384) (lf 1144039658134208556) (lf 12617908384) (lf 12617908384)) (node (lf 53332690001999) (lf 846753702403866636) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260675) (lf 990906276626694156) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 126452763508820) (lf 8191327249606954909756) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 8043708257722201391158) (lf 15638012101) (lf 15638012101)) (node (lf 1859747) (lf 1022407285701640218) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 990876590349172756) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 6789149498030877360148) (lf 1597579)) (node (lf 6715398561535624495238) (lf 1026940570734198874) (lf 8191327255104513048646) (lf 6715398561535624495238)) (node (lf 14698504331) (lf 8486511180285328752694) (lf 14698504331) (lf 14698504331)) (node (lf 131407277777063) (lf 124809335013408) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 79174300680324) (lf 3506539) (lf 6493974574551758274586) (lf 79174300680324)) (node (lf 792729753094504590) (lf 981886979388424220) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15101206735) (lf 1144026463994544204) (lf 15101206735) (lf 15101206735)) (node (lf 2089199) (lf 124809335308356) (lf 2089199) (lf 2089199))) (node (node (lf 118207768879251) (lf 138547525812252) (lf 7969885240535582031904) (lf 118207768879251)) (node (lf 466969) (lf 927843783054671916) (lf 466969) (lf 466969)) (node (lf 6510288983) (lf 8412697199984778100822) (lf 6510288983) (lf 6510288983)) (node (lf 974905) (lf 6789122472035066576908) (lf 974905) (lf 974905))) (node (node (lf 14966595739) (lf 1035930177802911802) (lf 846773491130138672) (lf 14966595739)) (node (lf 125907840311491) (lf 9371864819434403758126) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070935) (lf 1022418280012775438) (lf 14967070935) (lf 14967070935)) (node (lf 3293455) (lf 6493974567954688507918) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3440975) (lf 7969822183543728963604) (lf 319495)) (node (lf 11342766245) (lf 1144039658604183652) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 9371864826031473524794) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241449) (lf 1022418281623388198) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214731791) (lf 3506553) (lf 792718200973688858) (lf 2214731791)) (node (lf 1466419) (lf 963883575726948380) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 9371981929517390020684) (lf 14430134467) (lf 14430134467)) (node (lf 130857723298000) (lf 999917871176597592) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3825475609) (lf 125353251864620) (lf 8191147092427720228900) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 113255335444524) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844702937114) (lf 9298167939321234718810) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072701) (lf 6936768482219049484300) (lf 2072701) (lf 2072701))) (node (node (lf 1297054836503805968) (lf 1144026463994478597) (lf 990895284463042616) (lf 1297054836503805968)) (node (lf 127007486189767) (lf 8265123225404600696878) (lf 127007486189767) (lf 127007486189767)) (node (lf 6510288977) (lf 846758100450377748) (lf 6510288977) (lf 6510288977)) (node (lf 3178785) (lf 7969786151448175050766) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253509) (lf 3424599) (lf 8191237155624174780436) (lf 1253509)) (node (lf 3959808043) (lf 119852807585820) (lf 3959808043) (lf 3959808043)) (node (lf 61029271347279) (lf 8043744288718243676218) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056429) (lf 846777891659677752) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 3506559) (lf 999920073890840602) (lf 11879587985)) (node (lf 4094058517) (lf 1035945568885194780) (lf 4094058517) (lf 4094058517)) (node (lf 65427317923927) (lf 8412697195586731589710) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007219) (lf 990869992742436876) (lf 2007219) (lf 2007219))) (node (node (lf 50029725442067) (lf 1135002772535476270) (lf 999889283538468900) (lf 50029725442067)) (node (lf 69823216705591) (lf 1135024762163740716) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103053766861) (lf 1022395190134030348) (lf 139103053766861) (lf 139103053766861)) (node (lf 140204511772910) (lf 936825693676224524) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 11208532131) (lf 1144027563976278094) (lf 999920075904106552) (lf 11208532131)) (node (lf 5436416069) (lf 837769591886659638) (lf 5436416069) (lf 5436416069)) (node (lf 8302034753247350751392) (lf 1022413882503069718) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522861) (lf 675621312126959636) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11476770955) (lf 3440993) (lf 6493974572352735019030) (lf 11476770955)) (node (lf 1433647) (lf 1144009971319816220) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 9298185936127558189114) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 1022435875286089788) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 102263641554972) (lf 7674674284960909033504) (lf 1220629)) (node (lf 34638307581975) (lf 1144040757645852700) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1144031961552699476) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 6493929530858903093260) (lf 974935) (lf 974935))) (node (node (lf 981886983751221386) (lf 1135007170716205110) (lf 990893084231794726) (lf 981886983751221386)) (node (lf 4765294659) (lf 819750795330633774) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 1022424876948422668) (lf 69825364451415) (lf 69825364451415)) (node (lf 3449251) (lf 999920072951316492) (lf 3449251) (lf 3449251))) (node (node (lf 1026913085091496068) (lf 139646433132551) (lf 891820483057057854) (lf 1026913085091496068)) (node (lf 8560262142083443769540) (lf 963870381587464246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13134568226422340206628) (lf 1022424877887946778) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3408183) (lf 6493974571253223391252) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p37033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ece34e86268ebb16ac3ae53b18d3e1d7a9d7c6a305721b02449c893117620fa9d6c8a511114eae2cb85e4a7531a4430a478991661e2402947c7909a070440b87c6a6db12449b68052a74f221c45d88cca74b13cc27d81b68f4b230c3d253a3912a21c29d0c15326f522a646588a90da94e7e0e09383a7061ea295ec6d50e824af4453539d8f82071a9cdc349164d4e661a48b2ea72f014c04c87910f0d4e563e081c88f3f1fb443d879ea72725d43b48982a72303a408b538fa71e15c42b9857519b54e3e9c78ceb0afa34b29c7c57f0b02334a9c6ccdd0b0634729c5cd250aee33929c4c5790af633429c3c4ad00e1200645d8800915722ec45586d48fe7232c3f948679166219a3cbc8c30f2d4e160e08867270722cc3e05361a7064d8469153838afe160c6715381912a20329bfc35d185d218638484e710c218523c8c8c50f214df60aa937b81be01c29bcc35f06c22e1a9bbc0e100e14dd635e837aa6e715d468f5371909e134a515ca29145601c23c5c0530f1621a29b6d36d0f114dbe249886726db22cc424536b86d21b023e5c8b30f954da651f8a4100e14d9e06b8070a6cb055c038536385720de29b0c58119b14d7e15e82bb00e14d7635182a4a6b70cbc9ab8542a6b30b5c16a92e8a51b1ce494653579022206443a53558e721c3c352875ea64f4c9c3af485f9176217a9a9c0e300e14a2e39a816525154d4640c8810a69f200c44ac8a511294d362cc923ea6970ae415253498572074c9a3c35b06ed4b3639a835f25994d1693888c6a68712ec2b8853aa5a717ac96953418cda1bb42ab533f87621852988c26326214cf60d582a8a6771a0404b9266a673025c1ca8430a5cf1cf49735337892e120299ac3f700e11ec646187b0a6671f0c998c78b00a548de39e867104ce09a491b532f897613a2996c6230c811e0e3c187d6a6571a1c35f53298e7a1d8a993c6e506714c960a98324a6471a8c362532186b221ca44ec89d0cb11d7634f875c90e71cf43a8874f0cc621ca98fc6a305414bae2ae874f0dba1542464c73d0de20b5416b92eb0ab10d0639e85530de20d023bec77d11914c7616792da867b1cf4131833ca637098c3395319816e120a435c8d710d54c5e1e49232a62b1a1435086be8ec71a7c3b153138d0a19ca988c3590e7a0ce436f930f8d0a1d32986c73d059e0ce2298c73d059e0cea296c52d00da14c2985c3590acd4c2639e8340a60f1cf40bc92e2a60b1c6409583168a2b127c242450f8a2a1b8c28753038d4219ca980c41b082e009a30cc5eb0c314bfe388875ca5fb091411f8608a5f717cc2fb8220a5f307541918374912f1e0c44b8658a5ef16542f252f58e82196446388d7112d4bce39e833ca5e30ae41bb52ef8e7a1d34439c6df06711e063c08872a5db232c43652eb883a009a974c4150822009a935d26b10d94b9e1678340a5cb17d42fb8026a5c712f42cf8558906f229441b52538ac2494a970c5f10dea1a2430452df816e4b7613182a4a5b71c640958310a5b30c4496bc6f10a2d199e1678666a5ab185c3f1c7e31176224a333c66b0cce0d6419c489991321962969c3b10c31218644a88a510c14b4632c8871114a2272967c66b0cce0ce2931d2630eb54b36164832aa597097c1648332a59312cc27352c7897a1c642cf812b0a2d4b1629d842f258721ac46b8832a583175c0db52bf90d64af646b88c68fcb22943f252bb843e1aa4111478b91461e2a95cc2d30de603dc18852b787060f320fec037047e07f295ac4bd0aa5044601a8110a4671c5c91952b389de13d4379511da23a447c1ec9124a23b0f6c1f2911ca56300d40a78070a55f077c0fd41fd83be07f2956c049070e103c1e552ab83ca09aa954c3eb07da1132953c15707fa4a8a952c6a7081e19ca000c0070002133c1cb50e3845a08cc871529f808e4a7a951c047048601c2085c0f1029e042a950c4130ce54a7e1118025079d4a7602483f100e14a6e078810a813f00cc04f5297808e4a5a94cc23f008e077c1115297844600440385295808e090411248279186209a949c7832523231c3a0528f8e5e201c40787830f02231c439853f0c921d02946c6ad0ebd4a2e19886d30a814a260fa83510efd4a1e39b86890dea1d32942c3fb00e14a0e9408741118e1e0c40388a70656195436a52818c8a192c93fc6d5065649f645588bb101549ee077810e8eff0e5404b85e90c02221c3bf87d9106a492432b8430a4f320e432c8781113d49de259851b09cd49d63578486a4e705cc0bb8026a48712f439d92430ab210741e6527191ae201a937c2d10642083c187526d839604840db526b8efa2362934c12b0371499e2458403085d48d691a8558a4cb0f0c01352498d024922931d24b065d49162f4867b2489498608384d2a4bf1cf41ac874d0cc60ce292ec12b0a21181e2f88606a4b71ea4459879aa4b31c64379525783d60aac13c52558e76104c2ab52538d1a1d42928c35103ea041c80a524f8e7612f42cd84190aa1493639d84bd0b3610642ac524b91b220264658808a493025c13e524785860caa922c1f50c01490e20c84bd0ab1490632c88d91133232c44c523f8e721d8a91ec2c9066148ee39984b50a75235646b88d4a4731e0446f52378aae48d626184c5004d48ce2f986a9043a18b2918c38707a548be3898764a45b15dc20183b108cd) (ReplayFast.packedGroup 6 0x406a9c8c4bb26b7101c29d53438ab6154297ac72f04be0d3c97a42dd85ba134a99fc24704054c9e204853aa5d71344965c85310dd0ac63c387ed05614b162c492af897a1542945c3950bf94a0e12f8332a50320fc42f84e6a4bb095c44e447f8cd211fa921c383079d48f6203923aa4731cd49ad52358e664b12916c72f250521862f58860a3d7101c945509d8e7648d2786c037255d191e3239280852717ac14948e78e124cfa46bc73b25d5232e39c9326918b0124921477f8d021dfa461c693245922ee21a9402917317ac91c48b38e624fd2458c71924b922be0c78f0c915b1cd484e48a7807a4e42452c5eb27511d7639c875c914709349d048a18e6247aa44fc7332685223e1ae92ca80030f84000432f8e6a0cba2fec5e90bf918562f5861483ef00bc0fb439980620e621cbc031072d0e6e018839a813b00ac04e40998056026204dc02b0135046601e8118822f00f408b411d807a047208dc03d0235045601e8114815300ec05440ab807602aa056c03b0159082e01f820a841300fc104420d807e0832084c02d0211221639a923c876b01041da43b780820eda1d9c0410765185e2f5861690a3232c4284881919622123e4c8d70f91077646b81dc90b7235c447484b91ae216a3fec8d70ff91dde45187769047228c41147d391461f4a3cac8a30f291fae45187ea8f3b228c3ce482d9146212a415c8a310591dd64598774904322cc41047d191661f423d4c8b30f512066459882a900b206440247fb90321fea3efc8190fbd1ef640c87bc870322041c048639102218a42bc88110ad20e644088388f7722043dd489d914a2272443c8bb11711fd645d87f490a722ec42948259176221a40bc8171049213640b884c90f7205c4734831902e20c240ac87b10291fb643d87ec8fab21ec3ea47cd90f61f323b9c8c50ee5207e462881e8f6723143d9477191861dc243bc8c310ed1b5645886d4913722bc36a481b915a1b523e4c8a70da9196645086588f1f227c32c478d913619621c0c81b070107763e481dc80a71e3c02947878f1a014a3c2c78700a51dee3c2805280171dec00547778eee002a3bcc77900151dd63ba800a8ee71dcc005526386c21a64398816504be498a408c811103223843ad486d91b2232c436854286571cd419543338e6a0cca196c73506590cc639a83308eb71cc43ad453f8e6614fa2a1c7330a8514ee399853a8a7b1ccc29e45418e6615022ffc5e90bfd18062f48600a5131a04944438780920e1aa00c04928014fae2fa93eaa7631ce49d853b38be64eca9f3c49727cd4f8634393e0a79f1a1c9e747638e721d8a987c737261d4bfe39c92fea577011c95d541181b6027a97ec5f125f94ade02492b6a5bf1abc96f52538e6e494a971c73b25c54ad639d92b4821700d4085529b806a4a6aa07c07d013d087e023821e8443011c1104223808e088a113c047044d0f3e02483ce87a701241e943cd80920f321e5c04907950f4602483d0a463012491847618e721d823afc7390ebd1d9639c8764a45f1ce49174225808e08922aac73b0aa9154e39d85528ab31cec2ac45518e7615422abc73b0aad1d3e39b874e814700cc05141e98bee07a21c5c5f50715043e01a810e8173010c05c462d8be618b293dc03524f504b6022812c814300cc05040a580660292086c035021918262f886088c5717cc31546298be618a2313c5f30c4d18962f9862483f700dc0fd4203806e080a0ffc03703fd080601b8200874700e41d143a780720e9a1d2c03907490ea601c83a886731cf419c433b8e7a0cea19fc73d067d182e2f8860a8c1b17c430647518e6e1d423a6c7370e991d2e39b874aa7fb1cbc9fe53f78e5e4fda9a0c73b26814bee02392faa81b14cc2f247718ee2002a83cc0870ce50e261e785f507121bca77ecefd1fb6061c83c540b8de603f4a0254098cde09a413386f3280f12fc2608026a3e747cc88585bf221947ce2e285c323e55016337866d011a4b92a01c4710b9612ba91cc6910c2d210e398869708d21d6c91c8842a80311bc1c3c38707994ffe021804705454ff6399873518e14fee33d81f504f14fe61679304a7ef1ccc3988d4aa7eb1a54381875aa7e71c0c3828d34a4bb165492e53f1a7e215ec2bc8cd8a7e333a42c18d2aa7df15ec2ba8ce2a7db3d8c82a818d222d4fae1f783f507154fa60c0818d1e294f9e350840f09054f9683a818d1efd4f8e0228047062d4f8635084970d894f6e35084a30d89201e3978806a52717ac34a870b27b5201e9498806a7bf0d6c1b953dd83a60de29edc2070c2d4f6615586c88f071e0c40353d7a26a0a147d752918cee1cbc94853d58cee1d063978740a7a70aac36053d18fee1f6e45287daa79f00cc01c84a708ad4f36204923aa48f061c6fa509fa13e3ffc0c38f1c8a2b1a8428a509d84be491a78dd09d1e36061c7fe53cb8d42127c36253c98d3a1b028f5c4bb0afe14f28f2d1e523d521064528840a3cb17ec8f24f67a0b23d9c0c6911aa78f3c34790818721453c360c0818d1e194f166e38d7d031a38429e1c2d90de54f0639a825f06ba0caa9dfc2eb1113222445287f6a77b09e49ddc88711761f629dcc66b0d894b563f2880ca4fb49f436a42938d2a1c2c10392d505254ede0fa8e2ca76b08ac72751818d42127c35f517d820e2472899c037007244cc8c085fb22f9)) (q (ReplayFast.packedGroup 6 0x17f2ab8c74527b31a143a8474591de1bd453c85e914e21b741a187470e8a55dc1ac957314a229ac33d825b03ea4f6444187d70bfe09e4317863105564f2453d53d98e6a49c43e48331096a12cc0ad8a7514e616242a944c781f6131a477d42b14da55dc342874b0e9a29c42ae834314ea1ccc25a840711de18bc1ac957314a229acac5825b2ae229e4303838d2af61a0441b87db085609e424493d8ab1718bc2f48679072a18c440d8a7b106e1a74ac4c42b09121afaab8c1eb03ea182453c48efa85629b4342874b0aba29d42038a71096a1ccc3a695772ae229e4477856f0b9614ec437958714f617acab988aaab0f18dc766c69d0d7d23bea158a6d0d0a29c43a5874d0aba29d4ab88a79080e12d4399957711de14ec3c0835914d60b0c44d85eb1d9a18dc53d48ef91de561653f88f18d3e4d32477c8ef11e216042bf8a6f14e6127c9e591810c7a4d7cac1c1cd0a561792ab8c407096a19e41ca95710bf9560634f92feaaff07d440d93ad0bfd55de37e957714f555f639284d0aaf71fdc42a82eb0e561342abcc8970fad55de37f86fb14e629fc2c99474aaeb227440d557386b20b0c535544783a2511aab8c883111621ac41c88570a7610ac268856f091214640e985e4aadf4eb4438556d8bfa10acab5c839111555a62c68764aacf092c101556587ee0ea2ab1c2c10f9155860898304aabf096c195555d84b62942aadc7170de555660ef821eaaaf1b9419f4881910222daaaac3ab0715554e0a8852e823f008400d811f2a151e8641887a0aaa30074012847707da02e41e682610432553e35482a0aa9b196c334845088af115c330844e8877112c21d8672aa97053408655498292090c1848324aa8f00ac064877aaa8b198c33884528003000404d46b78d6e1ac433955438d0619023d7c5d50d89121641887ae88ff11fc242554183c219caa9fc11500120822a9ec65b0cd2114aa9dc5210a3e2d32a9cc1550a694b5e3898760888b1c6409592d7260910de38b86a9043a189a18ac437088a19ca186c3150dca0c32a9bc9c50b02279aa9ac477017103e607c86f28c0b18141d248798f3a21e2a99c07d014154c617d81db041554be03a80ab01361e663c88798aa5b07ec304552b8c060e92a94c15b0365549e20c85a30ab15496a03950b0a1a49960939264aa47091c0ff5521849207fa99ac0392669547e1f285c1019a4db2a8ec67f28d9546e43188beaa3312ec2598d06aa2f1bfc28f857109cd545693e88acaa270b24916551180f202aa247c22d041912362468051091d543e7548e4b0c263b12a86c4bb09663422a85d4070a21542637e922caa0f1bc4288550584be0a42921c3eb2485540e6eb82e91c794dce69993731a4d514e30394532485540601c803308a153fe1d584eca4b31cf41679258a9fb054408854fb84c64b9aa7cc51b020e12cc26954f781b20292a7ac38b004d53ce30681eb249153c606880a4a9df1a643ad54ed8fea0bb2a75c10705d953a611b9330a9cf0d6429854e584c64a343729308a9c70d5ca1854e186764bcc372866b0ebd537e33c94baa9bb101c21854db820e13523dcc86b0f71536610e8316a9af19ac98454d5868607ac17854d3859e1bcaa68c5bf0855533e1c6860ca99b1a9c38a83c90c49532e0fa85fea90b0b0445548cb86b25214465874ca9930c6418854c78e264a32a62c6fd1155530e1688220a983192c3a054bf83ea0baaa5ec4b50a7952ee1ca8600a973102434d846ca96f49ac29f5491869e0594a4854b5a8120cfa967c761247e1b9496754b38e2a1bcaa3bc6a728ed528633f94a0a963134ca57c85110b952b603d8026a957147427454a98a3a1342a53c67d257d52963228740a9471c54313534fa69e0c0aa50c3530e81527e2f5870b1155497634d925ca93b09a4979549b8f92231a999d333037d5266037806b0a6d525e2f5870b2899525632a944ca9270b241965491a51e0cb2a47c0d908a15236175948b8ff61b52a44c2430449521e31786089197196c33188caa90b1b5c36f92cf0ebd520e3568263119551662599458a9031a2c1d2547f85860cc2a3ec6af0ce551ee25984d0a8f301fc04f534388264d0aa3bc3c908f951d638786a58d4a1d92a39d3ad0bf951c600e82d8a8df078c0fd546d820e0d5426a874110ae2342a35c383079551a633c851b0966519e1ca84d1085620dc42a546590c6226aa31c4bb0a3a512aa15c561285551861fe8624a8bf08cca1c545d848a087aa2dc3550e81516628e84e6a8af1a2437a874aa8ab216c45a54538d160e84303545191522362a27c3430e8151363c0889aa85b1a24a16544b872a50daa24c40325e9511e25085e4a88b221c4375443854a0a9c1308222a88312ec28e923b287f139c42f886ea87b053c086543b84c60ce2a1cc7870fda0aba945c631245719e494551e38e521c948f151dda4564772a1bd2eb247950d624a85610bc550ce46c92ed24794afe95f8740a86319fc3a0542f82321e943bd542d8dea181aa15c68d0e9550a6330874aa84f1254207847c856f0adc1598070913f101c44f54258c5e0eac45254238d5a48faa10c5fd283f1344a0ec8571115506e346855f0e95230e24588c2a8331c44946541786b24a1aa0ac4190aba1542a09c84110e1500e346874ca7eb1aac97f522b8e4e48aa9d4c68d0ea14e86290810703ea) (q (ReplayFast.packedGroup 6 0x292b5bc3f90a655ad61f6847507a118ae38a862aad6701bc036821f004204b2b58c2310bf6076c0fb507981aa02e414c9078ad5f16a428756ad8c460f32b55c6a10d865aa63308482ad4f598c08656a581b6503ab51c66b0ce2121ab50c0dd088654cab4fcd410ece34fa3f5c7eb0f855a7606b80b8a50b093c942569b81160224339569981ae12bab4bc6a1081e1a1c3395695abfa0bb29bbc67d080e10aa411c14726ed0e5e4118396ad27100c215549ba8b60b04a4d56918bea17cc37686e10a1a0a9e1f683cc853f0a9c335829ead1f16642d58cd2ad1b16b46235481a902114a227c44f08a61a2cadb568b859e50eab44c2b926b95a1e36f8310ad0b0d1c196568381b2503ab40c6f10a8a5682b3fc69d0c4959f62ab819f0aa159ee1d8863110c14abe2cf92aeacf316943b0567787460e0c1c2847caceb1a0c30440f981f603e2b39c68b0c1159c60ed8208acdf0fbc038563d80f258f2b36c0772ca559ae2eb966982aa14da08cc1192ccf12141db56658a8e159aaadc021043e0884169955a8c3f187c3518220acc7006c04f48239046149ab30c1570649597e3118222acbb4e0c0e3565b87ee0e92b2cc3f1079d595e0ab83fd0a65595606c809e87070e0c1f583a2887f10fc2575653819210a404d539f82664e7c08b565184a201c2b27c075015702f4055564d87f2176c29a564b801e005c0385649801a0054038564780ca01a429b56459152224430c564384a21902b20c07f010219cab1fc3f9029613dc297446188c202aa302c3f70c093c3611f8f0cac7b11740554109805a04221dac37f0c260ed29fac0d1013d11e623984790ce5169e2d393f4ac77168c2a8563989c6045ab1bc025078a0882b1ac7d5041553a60178137007a0fa4a745633826603b49cf8114ac63007c05c562f82a204329cec0cb273958b634384548533021414c80b8a50b038c942562b8536088400e80b8915f22bc77081851dd937f66fe8191030a35a2b14c4e31be5589e04192e4ac4b585c7158e6105d236f2b11c0bf1b4d58866d9813d1c35587e09880e90229585637086ef062e4f8c0929404a76b1b8437781a1062d3736b0a93b51c791e8e0a081391b99042699887a3021137f66fe81831af158762f885f72a45586e0a88536ac33033c0608da6ac2f585c6e082e31b69585e17282e71c59585611b82311c4d584e018802f1c615846b08818f030a36c2b08cdc1030237f2b07c0c5019a360ab06cab70c622ad2aebd5d71af206346e055d7831e575ab05c07b0171575e0c88d629d830fbcaeb45c18b82386c71185b31c3117062e08eb30b6e3ada2e0c5c10b763b02b04c1572c0f0fbc29b5605913a20341985603829a0442b00c0f1021d57fe94d80572b8d1e5e3cb80a8aa4317c42fb9520abfb49c43f84dfb9cd6399c2148d749bef37ec6fb82e71b6157ee2fd8e12abf304cc08b55f7808200f46f455f595a618c456855f3829257c637086ed0be617d4289851108ea0f32af7d5ef0e4a1c9c73655ef9cea1ca476255ed87fa1902af5c0b10905576670f8eb50b823af2aead5d52bb157a632b8540abcf092c0ff55e5a596134aa10c679072a5082aeed5dd1c25578e6d985c31b9957862b895df897614f2aeec5c51d35576e2f885f50749576670c85bf1c35575e2f985f509e60f3aaeac5c30b8a3acaae3c0352b8d574e37086ef0621375e71e8dd705ce39d2ae8c14f0221573e6c5818d1ba1573671585fb1ccd572e70f8d8b031a060c6e8948f1c054e763c4939cab9305dc0b992e4a71b17ec1754eaf8ea64e3c9c64df19c1638141738db2880b3abc76084e31be10e3e33c838f080a10c2ae3c0f100fa4b92ae2c6db0e95570e204853eab831aac2d6922eab7f15fc2ba8c60ab7b317c2bc8c6aa65b0fc4996478b8f16149aaddc65b0cc60a92adcc3ef0a654cb6122932cab6f0e0c1d24823904621a2285c4190905140e281850b0de556d61218222a2df0a348b755178976545aad9c2cf0e2e0c42ad8c2d504ce0ce2ad7c62d28ba1892ad6c60d0496181a858d0b11e62061c80a548f82a24a6a8d1cf5d22aa09c48d14bb181c2523a1cec687094a0e742284b07960e07d45d855ab8d761ad433955a9808a010c0dc55a782f2569646495a0ab47104c2ad8554ab4305e4acf930891931bc4464559f8ce2099c134909cab3b12ec2a15593ab264ca4ac7d58f14fd566e1ca956cab33103c24b9476ab2f104c2a85593ab2e29fcac98a730ed6165453b5597ab2629ccacac7112761564e2b7958f14fe16642d285ad14ee29d453784bb264e21bc42f84bb26aa29ec1d89516ab1f563cac8c7450ece29f2a53d4a72721563e3b58a768d934d7c363c6c90cb61b1a473c687094e1afa2a6c5eb11cd151637885450a9a48dc98448c98ab2107c464558d87921c54286431384360c4a9cac7892729562e98381790ce24c22abdc07d25e555de0bc833aaae70d6498652a58be64a92a69c73d29a555c620992e294f3162495a4a6d883211f2440c8810bfd29462c4934291df16a4095850e8e8b1d149ec957114d623bc37a8a7914e21d149298a6d072a19e4abb85e90aba29d439984b5080e2944300888310d61f242a082c102b614c45344a5183ea2942ab8d57111de0b0c39a86f514f229c43a2925314da0e5433c95770bd21d0c2ae8a75096a101c3e488832b16) (ReplayFast.packedGroup 6 0x34749e6968eafaf130c2629781af0219cab9dc687092e5ceab47c5ad2d1d5f561d583b12466354abe9c4972fa3103c22857cf83d61bd4a435751ad365d42782c1931e095f36b8595aeaf9722d4ab1c7012ac55f261fa83a8a4f349e4b4957c7aef6045abe2c6f50d121832ba4c4b52e915f0e01c80370c195f062b993cca89712d4a25574389665d0abdfc4b329555ef67b09115031a414abddc4a70d0e156c2098452af7317ac3498409113904a609484c101f95ede38b830eaf6b18dc21b54c58bd6531292bd2570c115ece37486ed2d2d5ec637082cf25ce05d49f1817125c95ebe9fa8480af5b5904051519ba33609c48a557ab8706181abd4c66d0de55e36164978caf4f05942a0571d8b2e5c72bd2c6a70c495e8e39797a189665d1abcfc6550da20caabc6c4b32f195e762fd8398af371b742ab5799830e3ca2bcbc17925cd5e562598ae2ae3b1254b8e57938afa4f32bc8c4031139512633e869b28915e3e34d889caf1b1c34916578b82ca5cf2bb0d27110d612d40b29760af13060426947d38c5e10da3e6c047009218b20fbc7cd03ed082610487d30f55544e3809512af0f101c2175785805a00c426a57478bd65d1a3bcc7d50ef14f0e011802527855e0e42b87f8af0309941308026aeff106498c541da83a1802bbec0af01c95dee3bb87aaaef355aca6e577789a25dd642b889aaee717ac349889caee30594ba9976fa6ae0cbabb6c693112d5dae2ca812b03655da6012839f2df15d9e1698026aecb056c19857639e1a0b4498257618a82195c19754a9896652a2bafc65706615d7643587f0aeb71abc20c8672aeb301f40bf5757a4e2213abaac21d061d5d4e0b29724aea303e40bf574f8b1e5b8a3dcd7250f72065a40ac8150f595d368df95d120955b1eb639724ae97150432988aa9b7736ec3e45749ae825c92ba3c70911555d162f586fd2c895d0e28e84d2ae831cd4437887511564d4432a8332ae7f0fd41d1573d896a10242a05735880e5cd2b94c40f2e5148be356922ea9571bfca55573b881e114a950c68725415ce673196bca90b1c04a425737812e1a0413d5735a5a25c92b99d02d217e061c7a05731a0963d6c0c6910eae5f1a0444e572d8326443ab95c4090a855ca624a8482ae4f4c2433586710eca1b8c2ac4449a06243040c38f46887310e42248672ae3f0e54b8f9725896a5c8a864d0c92206060c7a75723880e1502050d64101415c863e48882ae3f55bc300571d881e4c62b8dc0db01495c6632d97178cd21132b8ac385074d5c4eb7c952d07455c46b209410ae1f43dc818818121815c3682090c9030e3d3ab85c049078e009ab84c2cf25b64fe4b83c2430441518629995b928c15c163348558ae070374a07554f843a553aa6cc71729b139ce10c80269cdf39cc73787c8a3a3476c82084cf23a15c0625a8540adff011402181b686830d0433885548c433c343108608adfb14cc0a58157061954b6b7c806f07ee54b297ed2fd0441591639984b5115156960bc858f2b4913b638685eb0762591444d82ff10c613b2b7dc597016e06d2b7cc60d2b5a07eab7bc8950c315bd634386a1081e4f9c23e93f52b6e114298cc6af26315bce1319308a3d7103c34393e727ea114a32cc4070cb222749a8887123d55bc603e80a2addf097c164820710070c0c14787e510055bb6058847eadd70aac36356e988261552b73c5530aaa1314b72c41f004d5b8e261841d0aa15b86350858b09055b7e34293b12dbb1b5c3a656058e6a58129a7c207269e18c494956dba46610dc1f883ca94a312f452856d98cf219ec59948d78ea2198446b56d78e621a6412f8361113a203443883330da61502b64c3452d9155ee04b83511e6101fe051807f2af54e1e2559386adab074c1bb555f85860d14aaf56d3901a202c9d687f50bfe1c9c17556c98586096c195880d10161f6c3fa81f527f60bac155831906e559162f59644aa4b16a4a9254b58e7a52d21cbc3e1072d547e0a0951ea8831bfca2054098e7a50221c4c049071148d62039234ab7b1a2cb64539f81da4e7aaadd2fb2ab5514eadf95bc823f017c08f54378d16514a8f1c4b5286d47768f191dcad9f0b24b674823808a208ab1ec0c32c7911860618460876b0f8c1da461f848a187ab1cc1372c7158ae06a962aaa5f02f4a97555181a65542b56c3fd2a85560e2ca9582a88f165ca2341dd8bde07721c0c5ed07011a9638786a4acbf0fc4b56564d82aa5932b1fc5cf2c7d58ee1289660ab0f0914b2f5559883258ea1cec41107391536349854caa571a0cac3541587ee54aa45cc58b2829229e38188b8914b04c4453488f8e0622923f3c735111d1e5e06082af0f2e1f9a535d59314d54fd603d93f4847f08fcaac560b829a4a6a14cc0d5053156de1f595b681a30344b05546b87d651aaa00c3ed28014ade1f592b6ada31abc05b82a8ad9f096c1af832aad9b0e0c31256cb8b0214fab64c6372b0e10f430354258c9219d432596c91a162d4433f86811a1e325c37a930f28360d0c1ac8d0118aa2b3c16181650662203440788950f0214fc2a0856f0d9a12ec67c95811a22160466386a1092e103cacc86bf08fa509468656c98cf62d42b63d35706615b16935875aad871c5c31646a58b561a92b60c3fd0a6d4d961269364ad7f091c0fd56bd91521ffc18156bb874659cc1d256b981ba)))) (q (q (ReplayFast.packedGroup 6 0x328c5048a0516b6041c161825b012e533c5dc82b90d465ed436298251a5212242f584c91dea5744b0183788993025c08386810a4614949ce883b0daa1324219539d812e1ef43ef819924925cdc0f7939cb0f70b6c34297158be21cdcc3d463585b61a14be186fb0e6e2acc530868104b60b0cc3e852d15b612cc28e89150be21cc493f836114ee1a8cbda8af12e8e18d4405840108060cc43398ac302b6099413085a321393db616d86850df61cc4a2b874b15de2dac36e825b020e0b0cc4384010cd210642099715304a339c6598697012e1a0477b8f6d1b121e34a7e88ab09923deac43c2c315de041c12d86fb0e62155c0ad960106624d44957852d1a4e12cc28e8dcb0da96216c4082db30de0d641a1873718d62b9469d86850be21bd408394570aca533c5df954185721a8c362843d086a1834aa096f8b1030b6cc37835930ee0b6c39b97e30d0a2bd46a88c7b28ae1bd439a81070586157cc3e852d1a5a1474c4098838dfe61c2c40cb7115ea32dc04b85eb1b0a3554c3fc69d304961f62f8987b8e3212f437982d12df261e61c192c6b0ef5f8c6a054cf85860d84456880b10a61fd417682ef0e5207aca6784d6b0eb05cc013586f85b661bcc34968118ea61ce0bc94e6b0df0b6cc3786fb0e6a61a4b408aef261e1b7c08383470586605c2968d270a3a39f4c38c4b30a3a4dc63e49370b0df4a1cbf18d50b0db60f496d586ba5b604acc1e5869a50e34eac33c3450c65619633d97d4b0c722ac437853aa597134c965853ab0c302dc3579837a63219c415257d585860d14aaf81f52da555f61ca957d245518d63988634ad034a1c16d46358bd61a44aba46338586096c37d87310bd219ec0fa881b0daa4eb43ed87fb26a2532c9fd827d05d60cac31a8633018e0c7c1b09438ac57529444155a1a4e2220aa7dc2650551534e92793e10ad94fc69f3856c85b753ec16d97e31aae1bec5178a2d27e231e41678af3020e5a04bcb8179302e5684335866f2a4e34ac2b78ce909661474269884f1096139c1d583b11aa61c5c31294d30c6e1bda9f8d4fb05b65f8c6ab86fb0e620c9c579962b0a5a34ac259851d05860d1c9f88bcd06c2097c93f53f195e6041c69584b3306e33a49f897d52962139ac2fc6970eb5616e1a2927ea9f70b6cc2d8c79059e2dbc5798567020e0d44c23985d0a5a34ac28e906f2c0249ec088810f2ba253eac2ec2f309b24b6c09595d106d60da47f1900b206204cc08d80cb2cb9616e16d8d3f2fc6355c37d873124fa2bcac2cd2d12e7959e631b86c0a94b1a6c201889685b70b6c3b394a52cf231ec5b88af529c62334083885330b25d0c6965859859e562aa52c76705b61cbc193967915ea0d3cb158d2d0966147437f82c3020e134c42788530f922334a52527f9d1a49fabc7c87114631024bc742db8ece1cbc2b398592fc628d45188d4118f62bd425a82cf16e2538c1ab8107119a231cc2388530fea134c394851d0a4a148c38e82f11a5a07bc38c82db2ba20dac1b49031273a402ac2cc7672fc61cbc6a08af5069e615e25a82c324fa041c38e871f30ab134cbc182ecb06f168c05b926d02220d6c824527d896a041c1618165068e60dc2a086570ca649f41985853816e06daa7dd4fb2b660c340358021044161462b3920cb09f1a0c303584d8de25d9c20e8558adcb5b8cb728550ac574b1c2cf982d0256605c024960907de0c3416882d30a6e01ac02f926d039606cc0bb97672e160f0cb15835b06e15db62f5976cb09718c4a6558499586533457846198d22186216dc311061e49ec7868dcf2082407416d87c8b08f0cecb00904ab08b5a2cad88220b087497446758419a5260fe0839742b07b1444b048516b0770b0cc1cc25f066160de161886f10ea1e0442987f526a2134c17683310e46195444d58358966147437f8e7d115551061d89440b06753144375831815e0a7ac17c2412c5554b6a9697c300e160b638c84bd0256167c288576785a25d9ac15c6f50c1160a642b87dcb04f16746115825ad725c6c362582395660e5457758218d0a1d2ac0fc59f2569607665b8d5125122bd2c0dcb2718722a8404b8f59014a028cb7894f700ca006c867910d021a060482457ad9cfe5eb47ac581982b64932c0bc4bd0b3e1c6409592db258e5824288581587921c5435395aead9b1a74b6658138c5e18dc9158c74af8f17b42f797c6b02318dca66580f8afe518ab66c6372d9a181ac06c0b7053d602e317872cab1319e41ca84070d3e1a143b0856f247a21c49d688372b1248aaab2d56507520fcc35f55898c5e56229d4c55f275160260bc96f2b00f16049e6580589124c62c01d1c92ba2414abeec73510125f72bebc0b727cd4d069a097d70aad600638b93b2af5f125cbd7973aafff17c437a94d2affb1294b2157fb8dea5da2bfcc2ab27c15fde4ca856f0b02311c20786af0dd149ae9359326afeb06dc0d9808301714c6e351931aafe70fd429b57f18dba145abf7c5110a1e12fc1e657ed892e16a498c57818bd61024bb646e98a22143c37486ed098212fc0249780afd7041c550417d82fa05ec972459d8e2216743b056798e2659e2bf4d48517c95f9e28e8b5aafc31e04bf0523982ca48e2bf2c6db0e995f8e38993b0ae4f16940bc9726afc315bca5e57df866e19ca8f5c49723d55f76bcf88a8afb718dc36157d98ade) (ReplayFast.packedGroup 6 0x265e259851d1d1a22aa4c9c6970eb62364976980692230914112490f85fa22aa464c1790b3e2324ac5475daac6231a264d2ed0efa48eca5e864902b6513ca7042db8b4a569a0afc6ab0b5a48fa08ec2db02be55cc1ac86632dba057c16d957304ce09a43318359059e539c08e875d0ea6244448784c90a724f8c0b88107132615fc50397af16b6009c9b997fb2991264e16d815f29ce056c1ac811d0992243c25a853d10de214c269851d2f5e4a1c693415f823a1d7437d84c91222243c25a873305b60bcc4c9899718c256fc28e810709a6213c42b886b109622fcbc988a10a7648f49978c4702c6057c329840b187261c434684970d420b1435f87730c5e1e9c396831f863e045208ec91105b61c6408e95730cce539c16783592876198c13482672c024f8c09593f902e24b6cb848f0d0646076401c893d03fa041cbb28a2883b3501cb8585132d82189208ec75d121e0b6c26485390e3204742b78581188e04ac0ec87370d0a1d2c3a6856527c24f9cb7a836d06d202d42f881b3257205fa0ecc12b0e321b7436f986c823b2444487875d0df6132408e890f1222132416d8107096a21bc42984d5071a1a140ec8343164e07f463a867b03ea53d20fec6f50c1a5d8cb7c41d98d0a4a1c3a68c750dbe4b6c98295d103fa5d94593411d820e265c4c9899513321c6426c84b50e660bccc03853d0a76311c0ad816302be194c205812b0b5206cc0dc9603016a3f9408e87a70ee60764162952511361464a5dc85709a51d76487875d2fc652ea3aec91105b61c64083875d2ae6232c167835904d2099c5198a3716e2501cbff94091aa11d7648787190eba31eaa7ac87110de4eb442987f50bfe134c39582f0a8130cecad89601302d244648784c9096a0b6c5508911122a55cc46594e7059e19c4134826715ea056c37d940915b614742bf88a110de214c42f84d109ce0e341d5925f02e21b74a7a5409859e0d64a1d8a7714c2539c0ad957304ce09a412a891512221c64a0494070dea2bbcb4088710a7a15bcc3556818cf617a439993ad1462532cc25862f3091243e264890f2d021cccc2098770e6634b437f927cb083132448781652d0212d439987130ec24d542b7853d10de214cc2086fd24f9243e16d84c9096a5a0456d851d2fc62bd437f82c30a5a243cc3785390aca12d439986f5250e56f41a18af114c25d1c12d886f24fe5e4c1b08ac314ee244e15c93e0921f244c48793d928ae0d0cc398aeead031324c2b9680b0ef1bec93e58578e660d1cc2b56818e321d7457a968130df61bc57758738c662982c37c4c9096a244c487986714c161764558781303b194c2a057edad3605fab40c7190eba2bd4b40834314c2096c16d86f50586132425a87330a72515c2b295bd15e25314405886f0656601c1b08ac314ee103cbf6581b8ade5bd624b96f4af5f17e456d8c612ae6539c1ac810704ce5804c0b8b5aa97752ec57a57a5a7764feab8ac7172f495326083852d05b60d44a64851d30364124b0094e6a993318465194e7012e01fcb008eeca97714b416d8c7b16e234b4083835129ce0d6428e960120914e76155831906f126d675d9870936307d4a65888905dd13a6a038512899313249ce971509d20b6c4d889b530e62c9c9448c38936b61cc55049b189d20b6c2af84130bf24f64a0d83590dae1b7436f8aa1164e041c0fa85570aa2580495781a918c214b418b851d03fa406a31ac6a1092e5ebcadb844c89d31bec39885e905b61a1431a93d90e960d0c36e86df297613a408382c3136261c4c2e8b5a9363041c94495fd136a26c40ad86330aa612cc2cf8ca289d30b6c342874b0dbe1b7436b93d906861bec39885e90826155c2a8815b0ade041c16195fd255e2d6c259851d11521f2442e87f109d20bb408994c8abfb0b0c12d81f5066257f417754bb8e6217a4487891314c2619c12d867b03ea12cc56d924f15861a5c95784010826225c5598883297518d6c0e86fb0e6217e42f48107058661c4c37863516b561be37d87310bd2041c161987105b6157c2fc92890c6a328ab75c097072a19ecb75581d8bf2243c4898a6130ce12cc31a8adaadd74eb441b87db245610ccb9b862f09125baab8ac4c90bf20b6c57281072e2a31acab994e706b2099cb008b63302f0804bb2c1f506a24052b8acae505b61a1408384c9068e5c4e5b182c304b619ec0fa82ef0fee4eb43ed85ff30964fec3178d3d05564f229cec4c90bf20b6cc3b97132fc631ec1ac939d10e55c4e16d85f92fc62bd4083834705862dc412d81f5303a0bbc209855f28361fc436e92712eca155a9cec55f264760745b844c9b0de6204264988499671bd4a0d44c98df60b6c1ac83430d0a132463a8aa1164e1bd4083941b18721a0404b8cb318c212cc28e84d310aa20dc504865704ae10bc5c784891edb0ae49914cb385b61bd4a0d971489930b6c34286fb0e620d0c7b6855f0e8e13245778b6b1966025c08382c30c6a14b4693851d30e217ac6c2987f1a9918d6c1692c70b3e04acc0b83ef2c120b44b358537061a0de40d981b700d6019499682b902ee02e4a66822089930b6c34286fb0e6218d4c3d852d0992147408382c330e2372c087802300425c4a504c09709a6215442c88570fb61ef445f92492e6e06640f582ab037618241bc862f10770c6439644c98a5a0b6c34286fb0e62)) (q (ReplayFast.packedGroup 6 0xd8c5c78b270fe71a1415c86a30d821b14a4b95e907f602dc25744cd823a2f9463d83a906c62e3c39882f5099a31ac25a8999188e11ac3f98c6093331334635840918f6160425a811d17ca0ea41b18b8f0d521cc438082b92b7e31d416085e930c5133608e8be518f60ea41b18b8f0e620bd42668c6109661fce28e86a90e021a1415c86c12b7e18bc63a831b0bd25f2c39644cd823a2f9463d83a906c62e3c35482f508d6234c59383c108c71a14231446b8b5202dc9a543a998f61cc408e8be50e020bd418d82c1133231ac25a846b075231dc2f586910fe65af4a208b8f040a311c15c980c88d731ec4cc8c6b023a2f9416087310e0214b46309453132e147443788db241e48f43ad85af18721a649f082b9171d0ea64cc8c6b096a1cc408e871508d62e3c34c9441188e16a4a6695990c7218dc61c83a918ea13341ca8e86a8832f94380858124d61d6a235c7150d3a266463584b5023a2f9417a868505820c6c398870105724ebcadf86c50c5e31d424485e92c8a5af426687ff107a22dc1028c39060a1cb414f862d27c2044c28c80a70756311cbfb869708d5266617a8685023a26544cc8737288231dc3f98b8f05721a8c9d786c507f657a406b80b7095e104c2af941b26821b740d58550a92f019c05794428fe704745f282c106361c04103934f060631d43ff92870fe60d0cbf582eca88304745f282f50d0a0b0418d87310e021a74a20852d18c212cc28e8e8d239222a4b5e88b7040a1cb431786c10c4e0da436b930ea8831a7408e8be505ea0c6c38a8b2711a630e41c1859d18ea0e548e195d11542041c827459d8d0a1bd4b6644cd823a2f94160831b0e02558cb5e8883040a604c9d944638d3a0ae49d786c50c4660c425742f588c60bd42ce84cd292e047460a876326aa56542b78c1f181a16b45fc8409288107163bb81c4a92f118c17a82c90e0213342ce87350ec6218c9aa95950ade12d429694970a3a16b425a87350ace3aec455886f279a14f40b28ac2a92f34a4a4b97d8899b0474266859d0e020d7c6ab94d31a8107163e181c3838601340e254d3a9a65494a188b70aa4b0d3c57a54d3896a0b2439a88cd118e22ac43586532e02059457a54c98d064eba2cec5a10b3922d634984ec8b3b0474266859d06be355c69684b306be0d745e782c90e021cd4a648d552e8e233445a54c98e6a22d446688ab0bd2354495ac6830c6e4eba45ad4c115e9167608e859d18420d7c1ae8d5728322f322cec59d023a4ff438082c906be0d745198a37179e167c15c88b51aaa17ac95a96dd15ea534cae4817302ee0d3c6758693299232dc33e84032c0a096c5b854c98d4612f439d841325424abc12a955527022212739d549054122d615c8e7285eb118c08e8c7917ca1cbc38093730b4231ac25a869f0ec65324aca856f05fa0bd463094ab0a3a217442592ed116a5e4c91e872d188e30e4317944f892e4caa9b9d52518f14d2e35783c92d464d2a95ac4bd0ab25a3495a4e738d46167c25e85f311a60f1c9b9856d0aa24ad4338841f02e639cc15053738d461cec20992a125c60224130987491a71c542cf84bd0a2e143431281232d81118e9b984630b4316943b144638b42047423188d3289e3082469c52d0e6a1c0416488d315e6355c695899710165d84b678b6e91a71d9cb3c4463823a118c266d3fd1841118e2d093730e020b244698d572dba118c6a985eb0d225a04196880d10164d4444a880111c21d6c2b7972f179a0ae4a698ce92ec6133465a57638d461a445168a2f097a1cec20992af0ab205cc0bb95c92aaa4a82b97c7012e5d555634382b904c24ebc36280270c5e10f4aaa8614ad035d845794463a6e6168446996dd1aae2bcc16487012ec20cb44068463196a15b4748924f19d21a5c266cfe516dd118e6ab968119d21a5c5b78d5708264abc39d85f30d3a4a8412a8687065a4d44470880f0f7620343f293ad10161c545168a2f097a1cd43ad856f2b321564674969b02e65d8c5e6826b03ca4ecc31786371a9e17a433d85fd0bfe22ac44e84cd08c6065c1389504aec71a1c34e82b904c21b14b858027087a0e2abb0c34b16dd234e164876715ea0d3cb6e88d306595cbe10392930e4e0c0a469d35111a65306a718b708efb20243be94c106555b760ad92e3303e5a36209856cad03166cacc567995ea34b4a1bc34f2f1916869b9967918ee5a0463d859d0a5a3184259851d241a15b49d887630dae15bc2d08c470d260ec4b3d8861240a31d43179436ad031d9c63c567998f24d54a9255e9853e0914a2155bf8d0659e2a84c3fb095d53d61b48e62a89f04749fec76718454dce9fe9373289e31e4adf8c6aa89f159c748811d29ea308469f8af30e0212d40b288ab2e82202ca2754f5823a1d9ca7a8af5184635041a784b52a2553d69aa950910c612d4a89834f2b2a14b4a7a8adaaa13047460a8a8d183e12d41a79508ab7f5324a92c76718f5532625a935518ee531443795950ec63184bc9968c90c74d543808d3d2b2a1d8c2f58d1d0ade12cc28e889b10c616b427383b119b94dce08e937329920b2463c876718f656542968c6129eb1474c2854c998422a345f2834f2ec2231ca718b16a89f57a4199537398d60b2460a532fac02043c16b833aa57318bc98a523b8fe20bb27f2c73504b628a2593c4130abe4aba514c4032e5d) (q (ReplayFast.packedGroup 6 0x2f341b18af302f6043c822835116dd05ee16b817b067505f613185f10e7a1a0c15c86a302fa4ebcbad95bf0d8a18f4a4b84ae95e35a7c5788d571aa22bd433b8c7586360b041aa8bcb820e218ca2d4af18e020bd408e87671a9e2bcc18d82c1020e2bc45e68363269e354c2f9869d179615b45f6d0552ba2472a5e5cd4f0e7a4a845b7826703ea08048a195d1202d2bc65798d4f02fa32d453bd28916dd05f615c817c93a70fecb21496f808a010c0d746298d0618dc3144863a9da2332319c5370a2505f634384130e7a098c35193ff05424c6c2fb85f30dde088c984806102f9188639e943b0dde4c6a266c4bd296511ae36e855087530d2cb6742f587521cd408e846b12de0bd460f8c150dfa18ca17ac96f05ea11ac34283a90e6a1cdc38082c90c421bd49439457068615944e7831b099a274c431927d14ed18861d482c90e0225bc2358735099a56544318a2b24fa2bc45778a610bd618c433d957e899b25bc26683a90e6a18824b7c4cd08d60ea439a811d12de307cc138a8d058617ac37e8c0d132f041cc38496f85ea0ea4266896f023a11ac39a870105920c6c4cb92870fe60d0c4e98bcf179629dcaca85eb020e61c45dc49d385920d744568bed1015265e1d482f5099a25bc2d0932292df506c4b788d38dae4ec2266c11d07521cd437d899711a6265c37d82f508d61a141d4873705920d7c26686f5250e515c1a18565063631d44e7c5f12a8113361d4835f0df6047417a846b13a60ea41af89970df60bd423586850636133415c86a3275e4f843629567139e129425a96431a762d8c0fa9142932f047417a846b0d0a0ea44cb8c1f162e0b0c1a28a8d020e2db460e86f528361fcca678b8296db18c4504c67b1361265e37d811d05ea11ac1d482c906be265c65183a9023a282417a499796da14b41d4835f05921bec23582f50e6a104c2af941b27b21b741a185570aa2056c2b7832d10164d444cb88e11a521a443ad4b6d87520d7c16486fb023a0bd42358b2716da328e943834306361fcc63acbed1016557c4568b0c97db1fd440082ed0606041c578820714ed2db617a83a90df62c9c1af811d141311ac4e9c7f3099b0c6c16484cd1a9a2dac5e4955f1333081c40588010605133618d82c930ca2db49a78b0c88d70ea439a811d26aa11ac6118701099a18866a0927d15e9133608e82f526aa11ac61187010d3a1a141d484cd0a5a34b4259851d12de188465b82c90e6a3544ab285e9072a1f24900888306ba48ac5e789738c5e4eba4b7c4130abe506c9ec94570dba0d0c6a8855715ea2dc40ad859d820e57f2266d3550e2a2c9c2ce932288d70ea439a811d0df611ac26688d3982a18ce93e8a8c899b0ea408e82f50d0a11ac16186fb0e6a13342968c0d09661474319855f17da2a341a3810730e217a432a8e7d183a1d1c5048b168c6725bc4b993d928ae0d0c60e8633162d133638a846317060d84593859d162e619460e446b85ea133423586f528ae2016ade856488d711ac2668a2b26aa20141d4835f05921bec34e873513a62664455880b2abe234c24b8b6b16b6603c59b48d394560bd434286bf0c5e234a515c4b509663472469c3a906be274c18d82c90df6234c4cc49d38a5a17a4746851d1a4d234e39a9645115622dc405872d2abe5f9a402c52d07520d7c37d85af1d5e483c28e8d1d1872334a266c46b0d3a17cc17a86850e6e133420c867304aa201446986218dea18dc2ce86210c535eac31448d38a5a0ea41af82c90df60bd434287352aca234c406880b275a265c6518d27072a48ac392920091a70ea41af82c905ea4b34199834302b64c3c36e9526900b157c9f0973b0c5b0af4a3c44cd88d61a7417a86850752047431684cd057a234c37a86370b3a54ac310880491a7047426682b9057a0d7c37d88d30966328c6938b5b0cf25f52469c31b0a5a0b2439a88d31a4e2f245b5851d04be616a469c2c90d3a1cd42f48c752d7a18bc10286bf100b18a41f684ae8c5b11ac29683a906be0b2437d869d0be60bd439a87370826157ca0d92a127b21b7412a83430aa24b342b7880b26a2265c470985f19a511ae1d4835f05921bec34e87350e2a11aca6683c90b5218bc316820506360c0c40288c10e5a146428696af09625524b9c446b88d61c5417a88d30b3a273c25a8d3b16c632b49448ae491a70bd446986f52b7a515a469c2f507521a144e9846b88d61a7438a87cd07520d7c17a8685023a234c593859f07920f041c1859d099a0aec15e8e8726be0c9451589b306360e548e14e878246072cbfa4c758e6a17a43e486d511064d44915955f166d133634e86c10d8a18e431d84cd095d11ae34e82f50d0a0ea415c95bf08c611ac4e9c9cf096a34ec5728347020e5c4a4e7c6fb0752266461c89cf13a6339cc338b4498730d7c4c9c581132526661d482c90df61cd469d8ae5063617a41a384ed820e1f2491d44638d0a1a749d7863908d6234c5938462899b0194070832506f10ea617a83a9023a2f94b6f95950686318455084b30a3a0c6c160810730a90ea608e82f518f60ea42668c39133231842598c770d222f941b18b8f0e620ae43f993e1188e0b042c184ec987331ec266811d17ca0ea41b18b8f05ea31ac25a8c770d2217ac398868505721a8c3f986c10d8a125caf484892fd2311c053883f0b021024234499997ca) (ReplayFast.packedGroup 6 0x38360fa867b2da515562aa876b0239354e350944e9a7f1a149d745558aaa265a656c6970b021d6a61cc1652e9515562aa834306be1c043428c39093e4f2c8c08f6d06da18bc65687450d32097c966880b26a2221c470875b0ade179428c8d3e995b32b4585c35f29265b3c966816504be2c2a61cc6850aaa0d0c1af870105921cd46a98e6f1c1a5b3c405880f0fea2004443878106360bb4175830503d607d40898c390dea50ac3068609070618bc31b872d0a32132c28794c50ade2adc91e8ae898732b1461c8ae69cdf0d0c2aa8d5306be32b4a4996cf259a056c0b2825504be2c2c2ca81d30d460ae49ee8e730365370e24496929aa70d7c38082c90e6a354c6e184b32fba236470696cf101622ac326875b0afe160c5604e0d94be30e452c4dc395b230e455f4af7910e12cc28e974711561cb42f4862f27662bda6a9ccad06be1c04164873529265b3cbcf816516b218a4259948a995b202c53cc7f50c51155653c89968aa7154c2aa86dd285129e6164835f068615746568a7902b60cb4405888710021624342874b0dba22e438081d30bc2178c28c84ad1a7e18bc9d797f50e4e558269fc70106361cb2656c55d0d0a1d2c36e86df28ae0d7c38082c90b1e074c235855319d219c40ad817300d6017c02b832d2dca080c40581e91002081418d830294ef1a5c2c1875a8c530b243144997864e0d6a1d4c25b1a7e0ea2487c69919590dee3b3890f023a0dec0e996d5057a0aec15c82f30b1e339cb8d8997064a055c0a485e5093e5fd24cbc31b0e0229dc4cb83472c023d3487d8183218929de164873115c229942598a77068a202c72f88aa99cf156c58648c599d2055c2f0437b921e04741bd82f306be0aec2c484bd1aa60c6419288c519cd354e1af8589097a354c673c2b905560d7c3808ce714fa0c6c29581230d325bbc288871515f9354e18d8997118a04421bdc90f05e604741bb81d506f60c9412886c70bb24b146a7c6610cd21b02462c589097a0b24036852b0246143c2888715118a056c6a7880b2d09353e16487f5099135360338065064934fe3c197369a771a1c7b64ce98bc25adc2f14ce783a6247448f8bec996f1e0c13d4cb58d063db2656c697174d0dee0e9837a921f243c3b38c70921f04743b3890e9947129c363490f86360d7c1648af1178a243c5754c1f8b2a2d8c5f684a70a5615ac2f04bed85764e1c5b1c5952b061794294935e968b18e438a869d166f0f043124b0d894e178a578c2b92da92a362f483952eed29de1af955e8bdf0eac23342cb8bde0b2c3e4439f8d164ba41cf8026945f05e4983867125e528ae0328e86873f0e7c22649978636041c1a3903692eb0ea412d80970d02203441b87db2e6e492415581eb0d8a1834244838d086525c635186be8c6b103c31a490f820e0d1cb4a88ac91ab097c16d44cd8be61332403d271115911ae235874a8ebb1a7438a86458c6e1892314c31b0993041c1a382ec85fb1cd41a286812aea17b42f781c51c190bd6091832485b7201c195417d8d3a56fa0bdc7f505d5047608e82f502f60b6c6108a8d06b24c3c9438b170dbe05f460e42db82f60bd408e82fd26aa307c99495950dfa15bc60684b30a3a0b6c60a84c910ba139c1d885ad17f10b6e4ba897105b50bf608e93fd02f70bd4380817b11960bf41a1862915e60c6c160810705da1fc432285671a7e1ccc25a875c8c8b0bd40bd88cb0c5228b451782da8c530bd40bd93290e5e0bd417e834302f6232c380856f0c8a159c2d5852d145618a446688c710be21acbec851d2956614475d890e8c8b16940bd46298e5e1c043a094a10c8a29845ad82c1132d0bf617a95b102f6232c380811d26aa4b3ca4194e1044e15bc0ad88d50ace18a45e68d3f1aa61ccc25a94bd0bd6081c43788ab231e0bf40d4908c8c530bd40bd88cb11aa159ca70815b259e15bc39795950a5a28ac31494bd10de1e0446894a114c22d6c1608355306928de2f5869525a1235617a817b0b4a4b3a314c72f0c522d8a3fec24d256105ee3fe82c1063628dc51982f502f60d645b88af5265e041c1a88dc305da36fc3f89563096a12cc6a088c91a591ff617a817b06b256c4380932f10e64a1c1008685261e4bbc36f866b04c623541b187fd2aca29dc5308b6b166e041c1ca904e94ef29dcc118aef03ea455a3fec69906c60d6499795b104024c3c36f833b02b6157c3fe82c115e223643ad856f0b025bd45618b4524a2339a578d2ed096a1504329964494ef041c1a8904491ab2c345e4817d2b251ff61ac986915ca2d8c0bec107281105ee380817b0a721ccc25a817d1aae159c57a831b0582041c1aa82ed0fe21d76ab18e6f2ba2373a314c35329423a043ae417d82f614e43b3817d179a0d8c2b38af30636041c5f64479af1e601a0bec2f50e7a098c15c86a3054a0c6c1608af3020e05f465a86290be21a0c9d786c50c7a035c23c84ae8c5329dc6a7417d857228b40be93e1068633a4176975d300d188618d82c106aa53aa0bec2630d460ae49ff868728764d64310417bad3e05ec6ab8af506aa041c18d82c105da1fd446694c082f7047417a8af102fa1c043b38a2f145a2bcc5e6831b0582041c1b1869902f60d0c17687f70fe2225446a87fd0eb65cbc181856f1aa6081434e86372766328c36b862899471a742f8873d02f2567c950417b8ece))))) (q (q (q (ReplayFast.packedGroup 6 0xa4e0fb876706be0bf4181832d094e1a1c7b68a7d06f61a849f09181055618bc2cb9729014e0a4cb7a863715f90dee12f86990ece07dc575835f0e020b2439a89f5158e237446d88d908122254400972f15fa54ac57c8a650bd219ec44c432d83ee0c0c196849f03a6165c2b585e2865b1d9c0fb82fd06062bac55c835f0e0227d456388d90b024bb491e8ad486070bf40fb87670ed61554193853906f62b5217ec2fd069607dc3b3835f0e020b24181893302ca0cb424f8943128a2d5425a97492e822cec45081d327c22d8c5af432d860624cc0b281f70ece0d7c38082c90752129c3438f6d065a1f9c5d98ba7096a5d04bc5432d9266059419643a9926607dc3b3835f0e020b2419683330cae0ea46568581296d0ea6647974919990cb6499880f0eaa1e0449b430385fa0d2c0fb87670ed61554193853906f62d5217ec2fd03ee1d9c3b5855506be1c04164832715aa0dec25a85392fba1ffc44888d903a62bc44fa8a7d093e165cb9785e315fa15aca9596f485fb0cb425386871eda15543b381f707520bf49a888e1101e1e04405835f0e0224cc18181650cb212d4c0e49378d9e607217ec35f29264b340b2825f05f90cb61d481f70ece15541af82c90ad63a044998165065a202c40787550cb21e044ba493383ee1d9c3b58555064e0dec683475583ee1d9c1af870110164d4447086591a0e32b4666465983ee1dac2aa870105921cd4193837b084b12d445543a98ed607dc2aa83270a720dec3b3835f0e020ea42ad8a51094e1a1c67e8f6d17661a6412f92cd26a2238453b875b199a15bc8f543a98ece07dc3b58555064e14e41bd870116aa327439a825b2d9e24cc34083a9012e203466682ab0fb610642c586a1093e4924b70847d03d64fd41c191a31aee3d5c7aa8755084a2272181cd07176632b49318ccd0ade24da17ecaf1178907de0fb876b05fa04741a38ace85fb07dc17e8345068e296a17ec55524a607dc943873505fa0d1c53185e9060612d4ab18883109e55f452b4303a7b2157452f42fd868a07de3b582fd03ee04745a841f785fa34ec2aa928706be1c041649253063607dc3428659292622b4181816515e22eb232cc80b26a21fd447082eb14b62d4c5998b4f0bd25b642038165195a5b5c59f8b0705db127c7b641f78aaa0bf469d835f03ee22b4176830395e21d12176c55515e22c2a0fbc31b1a760b2440587f505da0bac314835f05921c04400830303b6081411583050aaa4a1c39a930f0dae2bdc52f84b5115622942f481f70f590bf62aa92870ed60b24b678cfb2d9e203c3c08d3b0aaa4a1c16492531c1a0bf464c8ad10cb2340a17ec2c90e020d7cb67880b10020c6c182803d0fea0bb4074802d1c1a203c3c0825b0ed615543148ab515ce101cba484b5247a05a43aa81d305f934ee2aa876b1a2604745a882c92d9e15543b592871a2633ee7068cfa9a27163c46b4cfb823a342a46bc55d11ad0a8e35782a29997074cb7d4cc985724f7260fd35111c2203c3c084bb0afe1d6c328854293f7129c69d49f5958e32b457549758b2e24de56a8d0702ca127c68389f913f6074c2f1856b11424f8460f8cfc92675b3c9a888e1101a0d7c34b8a7719fa294464e8fe5075217a42f582ab1a2605f468b45558aaa265a151c0b70545201634293ca8cb3059420386590d9e150232cc16504b61cd420386810cb1155634283430aaa1dac4fa880506361cdc1af87011a022d44a1296cf2faa4d4468588e10dea515c65685652b7a331c4e793e11a1a2ebc15586912ddd196632c87550a7d20162aa834306be1c041648685063620145a78a5b126624dc0b2832d10164d443fa8801110e23841758303195a08ac59f849f279646041b4836d0c5e471c87e951f0e5920163808555100a0c6c34286cf09621cdc1a1835f0ea60b2419382f32d9e202c9a88e0d0fea200444388e105d60c140f5811312ea12ec6568cc90be21bd4304860d285618bc31b863d07061cb41d185190046009416c86f30e36143c2b785910eb61a446654cc985920d0cb678e0d0d0a15546648ad119f64f2c2c882ab06da50d41d48c9892eb5b3c4068685159a340c37a942b192a25d434786a11fca3312402d0fb0e020d0c164835f0c8e1dac2aa873516a25b3cbea880b1a16531437a9457100a3432900c1652e4543ee2aa834306be1c0416487350d0a43ec24f93cb1eda0c6ca7a88ab10165b3c5858a5aa1f70d0c164835f0e025f7446c85550e6a43ec6568b3f157a5b3c0b2880b2e825d2a87dc31b0e020d0c164835f0c8e155439a8b4f2d9e5f544058d0311565314a7a817d1a0927d64fa84b10d9e1dac2aa834305921cd434290fb16a22b3c12d96cf1c1a203468586f52836325c4ba868f0d4228a466350fb8aaa0d7c2ae88b928ae332487d8a5b03a6163c2f085e3268653f4b5c93eca1f71a5c2aa834306be1c0416496cf1c1a20349a88fe511c2326453b8a5119f53a360e98e878b1e339a4fac76b0aaa0d0c1af870105921cd434289f516a20c6cb678e0d1016342c45594c529ea05f468649f586860b241af87012fba23643ff85550e6a1574a2b974f0e961b7436f88b906360c0c1028cc90d2e1d6c2b7855308d6056c338832d10161fd445582eb0bd207ac4f989f503d249ca664c55506860b2459f8cc91c1a5b3a739c81b0e4a51ca737c3c90a2d) (ReplayFast.packedGroup 6 0x7160e281690c8e07dc6588aed0cfa0c161a782cb8e8229e446641c582d21db408e88f10e0205a416481c5069e4e3499441c585921c040fb864702d212d43b6811d0e7e15ac39a8abb0cfa074ca398741119a231c455886b059617b470e81c52e4905a60b483050656158c478816886571df40b4430582d21c041648735096a0c1419581650ec615bca2994bc865705a4195869f0ffe1df6323869f269a4ec42b286d730410cae0b4864705922ae4195868506361a7c3809595269a2abc2b2852d0a3a1df2182c4b502d2191c164873506861a7c182816526aa56543b196df0ade52f443794c50fde32f2182c1690d3e0d0c323832b060a1ffeaca87efa69a29ba195cab9060b1a143a8874d0aca1b5c0f7c5990ec105a632381f702d232c45768d4b060a2da412d8097020e18a494487f70fe21fe46a287db24e21eeca2b92492e6e2d540cc856503de032c2d882af0ede21ec3f7430586962da20b4c64703ee1c041648735096a0cac994938d0fc22494493892312422c0457d8a670d0a515c12d85652d8e056c0b4816703a60c141ae87451a7e0ae47b6863f06f2172c9c3814903650cae25a864703ee1c041648735068649fc3f083471d0d0c1618d825b0e020b2439a97dd136a0cac3ff85250a3a202c18297c711554e3625a873502ca5d4ca4a96c6a65312d432381f70e020b2439a8b3d1576096c0b2944ea4ff2cf41a58aba9d0f2c049438afa9d03006c05c4e738d2a55d22b1c7010c8e047429095950a5a0b2439a8caf1a46158c2598ebb115620fc9aa87631a8e16b44618ce294f7330433c8f55106a2094915928b0c5e29cc6ae4a758d0618dc5394a6f823a148429c86470ac612d438082c90e6a14b4537943294e71c5434e94cd0d821afc31282bd078212ba537cebb289a227a4e7c3f9095d26d6bee955f116e202c39688530c5e13441c6942c8fc317a454683950cf239ca323c6472906191c38082c90e6a565453789cf023a14b429087630b4a1f8457585671a46041c4da47e18c8e4ec436b87630b4a1a7c4e7811d0a4256542968a6f26aa1ce418d870105e65b7cc1083430fc229cc083862930061fe41ae88572e862eda539c2c90e6a29d456c8dbb06ba12cc93f4a6f8c8e4d54aca873906361c04164873505e612d493e89cf023a14b429093290d1a1a7c9d887632dbe1b5c2b785ad06861df43f08dbb24fe0d745398a7b116a29ba6ddc25f2ab91f8669f82b90fc20694af449cf91e2191a3f0c68705724ebc7b689cf2ffa0de23bed1db1d760da4b2286c1116e602a323c6470eda04740fb81d30fc21df41ae89fb1d0e2f1a3bec7e10c8e1db408e81d3069207dc743877d25a2544a3f0c6470eda04741a481f70e021cd425a927d2a2627ec1ae8a7e8eab129c22984572a7a1044b2d88e68c8f0c6c0fb87010c8e1d5408e85210fc22c041a386290d0e1fc43fd927111822d54396897317b51f86290831b03ee1c043f0855f15da0d1c31487f10ff649c44608b551d021cb23f0c68d0a420c6c0fb870105921cd43a883430fc2041c31487f10ff21fec938885711822d54ba1872d0c5e34fc5e38b2717791f865768b272f2a1f823aac647063607dc38082c90e6a074c3aa8b011a96041c314855b14a2163c3f88ce9118a34e42f08151096636ea3aac1f70ac22c2ca2b8d4516d21d541ae89fb178d2c2e2c794928c8f0c6c0fb870105921cd425a927d293e047429086470e6e1a343f08b0b271a2bec37a95bd139e2bfc53f85eb040e0d74b5e538d896a17a4b22889b0f9222dc42b87f10e5a4e342684b0b868a299a3f0d45716164f62323c2c90e0207dc18d84b50e6a49f4211942929560aac15c8bdb16fa0d7412f83452fba191c19587e1101a202c40787db11561e0413d864d2f8254bca8254ab8d0e14849f086c119ea18bcbe094450e59527e39a870124fa12d418d81f705922c04929856128ae2c2e1a18afb14ce17a4585549388261a342af846aa91b129c36254838eda23c408e477d8d0e27ec25381d305922944ac18a2715da28945e38bed069e0d7436286c70efa1a74317889125263522a3bd3f524865f4aa39c34d14cd1956437887511564d4432a8330a653565416487350a7212d42b38ebb115621bcbe0869f0ec650cc2d69329158d514e437887511564d4432a8884a89f2214405985d101d510624b847ca8670b2439a84b526aa48fc69a85ad293e336443797c0a85312d4350869d19ea3574c1997c0a813052cbfa53c183ca089a9d9c6ad26994d2e1559736a6870cc40b087708d8717cc34e97110d854ca62b8816529794c8e020803d09d507160b2816902ce249449081c4a5a312d42598d24a59b1a24be14f55872a3d5293cc6370c1549ae3c1924888c7118c3f9523b8b1212f420c924f2b1a1754a3b459d9976167459e520f816e49d287dc40324f13d5624596929d032f1c737c62f1a7d35de1ae87549a770e34317942c99f72d8c3634b5585924f02585c1f52919164e2c99580960f097c1954af78e2a39ba4fac6a1090125d634b8a28926f1a74bed49338cfa5e42400c5e90cf21f9e39a869904be22723aac2c9063607d4aaf834502f6202a32cc49f0b2e178a2aac53307531a1c25383fd07ea5c5c473437ba8661d6a196ccad0b0249aa181c04502464e1a149c2512d5907de0fb87670ed60a4c17ec11d1a1d)) (q (ReplayFast.packedGroup 6 0xc444d0899f0b520ef406981b701620c8c03840d38e3204ac18885a902a601c40e880d30372228e0bf85373059037e09587190b521abc05b9269036e037c5f68217042249d4a8588ef0a2202241de86f1054a228c188527582aa01c41f783f908fd2fb62d48445260a5b441e182652ecd037e05b86af01c2037cc1b483b8b26321441d8c3b0ac2221a41dc593190a3164294852b0a32267c4d0842317da31bc93a935f107620141c68c4b0b02478a93ac593110e32125f6c55d110f1d9c641483b8a3230ec62c899f13421bec93a8c4b0b02601c3b3944b10de320c63e876b110e50b463b862f0a56175c5f6883b27b949d64cf89a10ece1dac6418c7703a614ac5f688048c8713040bf42a38d1e0a8c5c98699190a0ad62d592fe85471a3c4cf89a12832321434b8c4b016e4ad4151864318de1cec20c86292b9249d415a82612b56510a321d2b50a72190c374c01d004205fa321c2a3256a50646428697189602dc2d493e718761ba411192bd0912127c63b86432da14af615186e9044650646428697189602dc2d4868f090619c4b6846e9854650646428697189602dc2d4868f133e268438c812b036e4af41de82b5090619c420d82a526fa542a15ad419190a1a5c62589a1133e02dc151812b0b5206dc95e83bd0e324ad49f38c3b0d1e122424f84a3280231dc038864302aa0a9435d86e885474ad4a0c8c850d2e312c05b85a927ce30ec34782b50546122424f8c770c860a9293ac0b70b52106493983c324e9190e0ad9419190a1a5c62580b70b521944321899f13420984b518b2b078649cc6378aa50aea025c29f92c32f0d0a8e15a80b709065aac338824505454af62d496af08fe0fe40aa84a300e14ad6a0c8c850d2e312c347899f134249962d480b705720a9414f81b903ca099493296a28c4f1a9c36b86d90c4e4a9414bc24103ca0a5c10f52a18f521f44a9f45498de603e42a4817ea517101c3408097085e0f7ca6e527fa4560e54bbc47f9a9761fe21d1c63d0745495e20784970899492605196f104d20cfa91dc63728593d56399889f09765132743c3510609387634396f30dde4d6449b417ba9420d4c0fa817b1199370e131947c9a7712ec2be932694f726644634a79901a203c41b87810f76059420397870a7e16ec0ca4a7782ca15ccae14a758afa529a537c68302fa18dc92b4a4f8d0e5232525c407113926d633d984a93331cccbc049378e7a4c6a471c3e32f3923060c6972c90f71a2cbb448778e764a823ffc49f2dc1047e02b811e8fdf1a0c49b47038e0a29da266c73b0999186638186188efb1a1cbe946478cde5ec2314c5a32efd161e33d94ca89af4a74038804308fd0c1633d94cb03ea4efa165c6870d8105a6314877d03ee05a416584d70cfa0c141648ae328e65e343a0835d119a29fcbd182b902fa2bfa26bc16903ee191c55d858719550b2e0b4877d03ee191c3b6811d0e7e1c041648735064e0b2c33e84d7069e1d0446688c710a649c45aa9349177a2f5428e839528f5135e57184d715f50b2e39a8abb197632ac1a785e90cee12cc95e41698efa05a41a787ef0cfa0b2a3f7c7ef0efa05a41a781f70c8e0b245cf835d04be0b6c33f8b3c8fdf1df43b6811d0e7e0c9c9a441698efa07dc323876d023a2aec33e816915f61a0ca398741119e231c9388b5514fe0ae40be93cb15fe2b242f586931fca299a0b4c77d03ee191c55d867d0eda04740b482c90fde29fc1ae825f28e60b6a3f7c3950cfa0ae457883430e82233c9d68837251648ac57f862f24761b1c6e18ac88eff2eec5eb83b1174d1df60e286298b4205a22ced7f501aa06da26bc4b30fc107b633c8f54838b05a432381f705920c9c0e2811d0a4207b4660856d096e135c6ad8b7d04b61a042ce852d06b647d22ceca75249e4abcc0f8d5d19ea10040ad85eb0d26581226bc2c90e0207dc0b481c5023a07b43238cc10ada1cd43f084b31a72493c67a8a7b0cc24aba25bcb0108c70d2c5be41ed83da0474290870108c60c6c08386290ff21fec42b88c109ae34ec396446383ee05a40f68347023a148416484b704b6118c2ce86290b0e1fdc3f88d33106e49c499d8331303233ba2cec463023a14840f69289096d118e08e852105e6191c0b481ed096e07dc1a382c9197638342c38b551956118c5cf44b78c8e07dc59e8b77072a041c314978309ad07b60fb86850c8e299c1a2831b023a148438082c903da2bec25c880b16aa12dc95a8a7e89731fd444382eb2f9e1cb225bc34505e62d543f98a7e83db07dc0b482f30c8e299c1a28abb0e020b2439a87e11c1a12cc5aa8ae308c629fa0e2c5b103ee1dbc47181c51602191c6608a4b149e05a438082c90b1e2df412d834b03da356c31485870fe234e4938868303a629341648b5506622f6c0ad93af1eda06cc31f830283db0d2c12d87350fc21dfcb7584b9096e07b440693428b0f041c31497832e8507162d881f70ede238c43b81690aba4f641a181c528ae16c429c864703ee1c0416487350b1e074c2a9815b2c025bc42f6858709b212cc462859d0fc22ddc18d80971e9d17b69f2912e838b05a42ae945703ee0b2457d8a671c1a096c2c781c506611636164899916a9158e2c6855d0ac61d2c23586d70cd255a22b1c58d0cb61984ab486e30aa107160ad855282d305a43b6811d11e20712195c70f2519) (q (ReplayFast.packedGroup 6 0x1dac5168c6f8b2a074cb5e981118dd5abeb5b931d00224fe412182210d4a0174095871906b25abc94396ad07925af4b6596cf8ed65b12b65c05f00ba00d401b806312464da492889fcad8b04744f656bd8b2a074cbfa56b7a63a00449fc824304421a9402e812b0e3225243b58767127a250c2ca81d32d5e5fd41e496acad5f0b3c92f56ad8dba017c0318513190a14daa80c5670ad6129ca8056ab87ee59da431c8630e815a7e46188930a995a560e7977cab2f12f4acb53378d420124021840f266d5a4e1f783f908f9483e98c9583241d5a36b7192732dcd4b0e33f92c2ad0b22449768d3a91af0d6446b5681808a012428b55c3872a570ab3dc71905a21bcaa65c1792e4e1b9437894caacf316a40d9566f809259ba838c10720e12bde25e841915ed594695b850eac8b103c24a8480851f1a541474c1f8e0a307a276c733096a13b29a5c25b269559061319572ab87041c82e55c18dc61bc441d446d881234eca09846cab7f06347a955af89765caaacfcf610b6a3d92accc10720dd563631b982aab070fb41e742db84b60b6aabfc35b25e14b4e38492d2aaeb1cecbd485588b1b1c2c2c65569aabe492c381547f883602d4243522d82ca51fa219c6cf0d961b44916442d8866192421655618be617c4320555d8cfa5e1aaacc8cf275a161aaaac34d0cfe23443a052ff8cfe4bfaaa0c5e90cf2100c3c7428f86ba2d5410392d5051d4c961219324aa7f1b7c19d552f84a20c92a92c2d504ce4c22a89c6df261d4b4e34992d2a9eb10741c554f385724b7aa76c4092d950766167812b0e325c2441d81d8a9bb041c177545b8cfa516a941c07d004d204636986cd06c2204494154d38366020c0db4499893257aa9c5d38f27154d169a28330a9a31a4cb3d5441881e5102a67cc1102d2319a995c69f2655532eb828764a98318c42a654bb8d3a56baa5bc3f1079952ce34a8614a68717a49a154ab83c209aaa4fc687094e104c2ad844ca92b12d4a10548d8e82610c59754838d7e1b0407184aea8fb19c4226547b88126162a39d641013d51a62ca86dd0dae14ac0918510a8b31bfca2c54538aee2b220e2cc87038a30baa27c6610cd21afaa25c11309d52bde35383c915ee069c243488f8c62223a5fbcbf703ee3112a19c1f7183150a662a81f71805500613e80c704f14f9662681f717f54efe52797110ea922c628c88b127192ffe0fb8bfea71b148408e536da47a512c4388725275a48aa9a1c67b24b94ca65288a9c8fff10643ff51a1880620028c2d4a510653f368d08fcd050a461298dc5590b9a155a97fc34d0e8117762b585dca587095c44c52bd8ce211ec15450fb872a43ea932c25f146148d695f93cca43719043635203896a0e5426a51e5a3ca4532642c6dd0dae165428b4c83893e18a263ec56d2ab131de1ca977929bd31d691593a70e8131be32c96f50ad5319636f86d72ea931661ef936c98970f0c28b4c3b8d3e55a25c9c57f2d8a2282595cc2902d23202552c48b080651a24d0d23d10e220dc20383950cf25344a25489ba47a55bca6f488787de0f3a3f9c3fb2ca1195e20c920e81a7195c63b888701a631943f98c6f0afe195c63b889b18b2074c55281072e86213c435923d1a7630ec625859728691fce32b8c7711362c2c2c7855d0ac630ecb719457190a31f462c83a7072a486c3ac92028caf2a943f9865718751fce4d08c6f1136524c2d287f28caf034c6328b931136316428d84b30cae31d45954657820e134c42c87bd0e9a0d0c59580970cae17140cc4657812e1a04944810718fa134c42a88370fb610cc217838d0cae53ca63ac6f5251231f24d0cb9301a631944d0851b18b12f9e340809724692e4e342889a9343034c63284bb0e66226c3b586ff190a5f8cb6f876317ce0d0c2d682c10636312c69d886f290a12e42f48c7c9137320c44d876d18ed226e3b3888791e2321241dc12106460c42069d595190a268463e888718b220ec6378aa501a65654642980710de214c25a810709a613541c687f5134231f4341860d03d61d9c64187290e9a0d0c178483b913631dc5288aa518762e4c2ae883b18b2320cc16867d18ea2f9a5f6c7f50c412e4e44d8c77097a2fb42ca85510cc21d2c5c94bed934231f4aca8c85110f1bd444349a1ab2a32144d088869727320caca87671909268662c889b18ee16540e98aa51726178c25389a09727226c63b8aa50ac2268661d92891655226eaca87f28ed318bc2c345a7af82041c25a95e481a7034c6378c4b097a1da445c8c770b4e1fce3b58c848ed3312c64187f318ee169c3b48c848fe7312c0698c6f249e16a441d81d30547127c2f240d398b2312c2d480d303a6127c5f6865881a7034c5f38c4b0b4e321438384b50b520a8c63b85750ed2320c44d853b0f02237c3ad836317265f5c3f9489b9896169c64280d317ce1c1c2ba84b50e660a8c4cf89a10ca60b0495a889b11b21e043ad94bd06c6056c350926517254ad616088a881a7034c6254bed90761792069d5c1190a04ac2d4899f1342034c222930507860b4c1688bec81a75704642812b0e3216a44cf89a101a6090c10792db0de20b4c28b83c317db009c05a81b703a64af2069c9a1133e037cae08c85025616a4110801d00420b445f692c70a1e4ad40698529257b1dac63b52b58256008400e85a902fe06ca5f6c7190256) (ReplayFast.packedGroup 6 0xd5e1ab8a66838b071468d48039aaa199432e86c1049a200c0ab86470649200e36d8d550632191c332866f0dde17c432e85f30bee17d49b586bf0d824ebc98782ab0576038c19c81ff25be200c47384ab074e4ac4a8186470be217cc520898316563704af996e4a5bf17dc2f88d550cba199436082bb03fe1bbc9b5866f06720dbc36d930f25be5a54b0956d98b863a72b09d6d91cfd4ac632395b525620124b094eb99d723a9ab96d72d1c2d3ae675c86131c915cb670386131c4956d62f985f72b695c9e2f985f5079e166c1e64e339d3217ec71956fb9c6e133c6da49838be217ccb698d1492cb260c524820712c9540ea818e84abf757ec71256af82e205d49724dc19cfe39dc2678dc0a9db53b472c56138c8e17cc022898314922594af882071436392c6ee84e31c8d57fe33782a0ab430ae4150551f9c12170c72c5247a48e2f5296fce370b863812923c1f5162535562f985f104a2191c320806d06490d5e6aa8c8706ae2aa26aac34d06962c02401cb711aaa31ec5e78c230dfa0b2412d8695040e0d7440146478db6191c987924725be094430f96aea5bf191c36d930f248e1b8437796e106f20c3c96f94b6a48f199432e86c126d65b82741c5872b42557a73dc3fd1c5939e69238db1831a060c6d84e4184a2187a716c24f2ac129062f885f314822dda6d0c65d0cca1afa323d6fb0c8e094437086650cde1bbc2f8865d0be6190430f97272a420fc41fe96132d5e4c34aff93991c5a39ec73f8e7900823db436294b706de390418b8e0f0456547c22e845b1b4206b474156af8cca19741b486c4abff5beca90866f0be24c34b574647adf6191caff936b2e5a3a12affd6fb2bfe4dae332865d26d557feb7d86470cde1bbc2f88e852a4238f4b9795ff067e5a56b4a939986a64e62b97c6472df6548471e8e850cde364413a8b7d261a4e62b96d5212a055c9e2f885f304a25c9ab95cd791cee10a473d572787ee1902b8bc67718e95c4e6b58e0904e23812b85c2450441491e9238db2ae130ff4ab0570580d2019cab056fbadc25beab57d6af190d5bee37086ef061e19942f8865d0be61b1436083fb048a190271cce5b1c7209c46c556ef9ca238ac1388d749c5308d411c8e28add717cc2fb82bb057208826e3ce2f1cca0b9c6e356e78cca197436256e5868a321a734ce3f0c2639a2b6ec5f30bea13ec1e74e459c4e17ec72246478c8e5b74b70c6e10dde0aec15c92fb061d5b7631796b78cca197436046478c5e199432e86470d814ede1a993b6948318c45bd464786325adc31786e10cca1bbc2f8865d0be60aac126832306d20ae41b782bd0d7e191c97d93e32be628fc6ac8a4126d22ddc9c383f906a63544a8796d98b86383aaf9c63101a62dec1a993a2948317c45208a3f01c6093437086ef0dce17cc36d83ed26d24d94af98388ada718c468c56b78be217cc6ad86311ab957eeafd8e049eab1c247aa56afad2a2df41a28e2cad531974bf256959ab607d45be5627816a120aacccea71d3210a46c0558b85860d24175551d85861f22a76cdb9099e394aa5bc24525f5521e2f985f5296d4b7e332866f25be574a9fcd74710154e8e161825b03ea4fec9e882eaa63b03d4b1352df83420a9292cc6a707925b0a8a9c2e505ce454a911c10712452cde31c8b3699f75b2c4a448a7949a1db45194647864219743378665261a0da436086c50c3f0fecab046178c2e17142e192228c2f44ac2df91268c072bec3188afe89d32c040838d1a86cf198c33586c085271c64167873d02564fe498e958b27c6090c3528647102a565441d81d90b2a074cbb581b702b605c4274984506860cdc1ac83690525046e1b3811a85274fd40e985951e1a090c18c820502561c649c38cfb0bca178c31792a705261464294856b0f5e5a5405896430d1e187caa692df071a180c28b84b10c2e1d9c92c84d11a2e341c66688a7274653b292cc857117e1bec39646178c2e4964a4385410c921024667946d1591521e6848aed2a3a2da292cc86f0f02214c46884d10e8219fc5ab4617a7ee2df46a58d1b17b6357412b86fd0c2d076640a86a50e320b3c9f1931d2ba24964b799525261204a433581d8a4b34c74ae88719059e20ecaca881527f2090cac5817109d261141ac836924b251ee29b96c127d70fe436352599a1e159c642876d1a362c049c695989a1f1dac08e87671a1d321608e8d108c2f5a5c3438cf52e7a51ec438867b112a356ca438616902b09a40ba92e689d31a9432393f904361c6416793e3280e4964095970b190a009c274881529b2076429b866927d520563528719059e4f8c98e93f90256055cb54817502e213a21b3c81506cd51ee2f5869328f55ab61fc93870a6d4d9e1fc9366ad534c740a781570d4a4fe41218719059e4f8c09593092d5204a413484e98e32086cb8584e8ad535bcca928220a5bf009410d83cc98df196cb5446a5ad5a1a94b45812b059e5364a0c805f00ba004c03193f9263a090c38c836925be0f346378767148e25249b494a1274e26d2b56d6ad0d4a5a2ca0c803500664c74167958b06b20da41b58a4d123a4b7c3b589db145a16044fd85950ad617b2b56c6a52d165064167958b144a1d9c1ac8a2098df1a0cb5697c28d4b00449fc931d04860884352805d059e562c09596af2d6e29343b68c6f14655ade02e812b0ece)))) (q (q (ReplayFast.packedGroup 6 0x1b12297c6650cba38b436244e186c20dc226ed3891d5d1016202852f09ba13846f4452f9d5213946f643db808a03d46f2407980f20f6c1f995da87b701e4aed83f71b41039e3cc809880f33a7c03c80e71aaa384a073c07901ce17242978e6707b657446e4452f8e523a72073cea101ce06ec74e80790be217cc2f287290e4a399c4e98ea281cf14bc03c85b107b637242ea962f1d36039c066965c8a5f0f6c6f98dc888c31b8437680450092144a0b7c043295902ae1fc852e81230a1c3cb407980f2384c055809102de3a642cf852d1d3a4e3474f83db1b9249ec6f384e31596118467c416f81560244332865d2e4e0fc41f686be80f331d40558539012217cc2fa85a3034a067c0d1859f07a6368c6ff8e891bce3a6403c80ed1afe39dc194816f0f6a1edc3d4879d2c7258f474e964d1d3535fe0488e89034a368c1b886650cde0db472982a50ed60a1c08e8bae98eb02ac2d280908157378c0554bb187f2586a055c3710156260e3b58867823a2b3a055c37101560f6c6e488670ed62ec46ff948f1d3a0f6c6e4872913052ec608e86ef0db6059492f8c5481df03bc9724a058ed61d9c57948798be217ccb0648678ace3a7a055c0ab1d3e16142308e1307b6580c6e44461837611846bf95dd0f7f110cb5c446187b637240c184608b77027c00d954a8b0b047468043898cba5712055ca5f0be22b9c2fb820103ea38c2048ce9f01223a841ed8dc92c0616f470940919d4216ec3df8e9d07120f6c6e486e10dda1bbc36d80910a7255d4b508d7f07aa02ac6d143d580863a121c4c4d909ba07c474c40ab9d4217cc2fa80ab2d22334c1e984651d3102ae7508459015621e42c241f18be617d4ac140918f7e3a742dd8ea107b6372437086ed0be217dc93d8bb11bce0e242888d7f007a31d409b8e27140a2b6c6938b5b10d20244998822903e20f523dfc5bb07b6372437086ed0dde1b6ca4795750f7e580c70947bf87b637245d88d7f02a20fe429784d9291e37fc3df80c5273e219a5d8c4430ac91efe0c18565088635fa2ddc7bf1d363a841ed8dc90dc21bb437786db0b7616cc7098e9d291e2ec23dfc3db1b921efc7098e3d2c1637fa71ec3db1b921b8437686ef0db6056c5d8d5750cda1974aa58565003611445d8809e8f7f0f6c6e487bf1be704cc433d27b1bcd1efe7508e9b019a0f6c6e481c70f7e1f043d288671be63a74b1780e787b6372407380ef1bce31d4afc4df39d363a841ed8dc907ca389c63a8df301de379a713d38d0a4d37ce75083db1b9200d4332866d0be617d426c8c7509ba379c74c804507a6589c9724de58bee17d401992828537090414d92fa87b70f6c73382e71c6217c42fb820087b7379472083db2d6d37961ed96e69aab17346aa43db87b638c417483691ced0f6e12685f10bee07fa1eac1ff1c610e261ea86e10dde1b9c2f986db1d3a0f6caf883889bc71b84332875e9b6f033c1574d559d423a24370866512e531d626c85f30bea13842728e9d110e3a62595c36d0e99290603d941088c337fca4796d8815701d42f985f508c202ac74d845908ca0a9c74c438987123a624cbc2a925620a924c1c10b1ccd25ce3b2875906e1259605f80cb1b39200e332865d2dd6200ca5b86c0900719749d78f6d0c8f091430f43718c8e25941b889831d1e37ca1b8c37112ca290459588030cca19bc377820505fe0bdc1548d551bc2069c984437192ca290459588030c8e0dc41028e4312e637921b8cc75064e200c5958a41096e191c4c192b10cca259433782a5132e0dc473081a105f2378a4cbcc75132d260e4b286471c8625cc72749659b6e17dc2f8820114822cac40182f71c56491c2f9864712ca2904595866f0dde260c1039309148e5aba6dbc5f30bee191c11385f10402290459588031c7e389c17c8ddd24f60b9c6db4df38c8e2cac71e8a41100625cc6f94e3d8cca19bc2f992992c3a0a8263acb2b148238f463a835d1006191c2f885f30bee08047328227248e38ac17b8e269ccb17dc2f8820114822cac401864712e6390c6f9ce751bae0be493d8df29c8719943378e429c7b1b6c32e83590e9931d65208b2b1006191c2f885f30bee32045978d5505ee08040fa8c751c4e25cc1134d55965e17c464088030bee08046aa4de59cea0bdc7274c759c5638f417b8e8f1c4d29063238de5171231d458e825714820d0c15585f3185a17c461493fb0fb220944da4de5857231d640183790cca197436086c507f6187c035824b18ea399471587291c6d31d62ed853696572cac32385f11bca30a4332865d0db631d43a68c2f0d821b1430f824b276e2c7263ac3430c8e17c46f28c290be630b43188b2b0cca197463a86c49ccb191c2f88e65185131d696f8c2f0cee1db461184a717e631d460452df8c8e17c46f28c2906b22c74c328bea9ccb07d458e4b2b90062caa520c6470db619743a68c2f0be630b42f88c29100618c4520835316392cae732872716554ac62f985f70482088a74bc0790f2d3a1601a85f70bea020c078802692e719744b94de5900637947324e439d1e56826f2c5f70be2080440186470be6371c93d8de505f6390c1138e851d1f17cc2fb824504453a1632e93ae896f4e6425b8c869b831994aff4d5583ea38aa595ce651d2e1ca471683fd1d1d29067308e850e5238b41fe8e7e93070d740698207172d) (q (ReplayFast.packedGroup 6 0xe6e0aa83f91b45091eae980790be217cc6ca8daf1b36367c17d897b184a25e42fd937d048e3662105c0790be217cc14d8e311b5e00dc51c81bd8bf636620a7c3f90096031c05e800b017601e41c685f10be6365c70480431d0a1af414d972d029e4d9401b95fb1471053e71287271c1502ae025800b0156053c2ed85d51c3d053e064800b0dc2199470c85d11d6e1d941b887591d1502ae37086650dda197405585130a22164415394870d7d02ae025800b0156053c253820b037a37642ec8dee8417386c2ec8ebc837b16c406380bd0016013402880790be217cc0de8d971c12385c35e829b06fe138cb9683b7194e34bc413839510ca149a0dec6e10cca174c2ec876506e205b676487591d25053e055804b018e02f4064800b1c3237ac7538da71cae3acc14d84e31c9219b4376866f0dde06749da8e8b2612380498d82ff17c22a240b28c0a8157012c064800b03e2074c70c404b809636040058d6b01563b040d28d5f0186360c0f880ef87da57c2055cd8f0dc219944b98d7c8097359c37086ed0756012c6b180e9015615bc28b80ef09ca15bc03c837f0756002c6b586e10cca1bb437786db183a1ed46af819d028b1d94aba89d306e103be2728d6301d201e41bf800b1ad6307422d8d830bb2362a055c00b1ad6363c05581a51abd02ae025800b1ad603046b98d6306da35e4174961d1ad9012e6b3800b1ad6053402584d909ca138c6c78d870ba203bc6af80c30156360a025c07906fe359c0258d830186357c1ea8d6901da05146c7845b183905160618d5f01df002c0d28d6a8097002c6b5807906fe359c02680510096357c0608d730d7a36440778d8f033e35a407681170f5620ac1db86131ae24ac41b795d281df1af46c88d5f07561b84332866d0dda17c42f9856f08ca145c2438cd50c62335a025c00b1ad601e41bf83ab1ace1b8433286ed0dde1b6c1ea8d6901da30740d28d8f0a2e55d46c585d913a61d941b8400b80a201e406280bf12ca0514b078d5f0d7a0a6c6c88d711d0a36041bf86130016359c0a78d6901da012c07783b7090a57e2077ce851b02136427284e31b1e361c2e783f92aa5012e0a280c50016359c028960f017e357c4b2829b1ae21af46c88e851b02184c025807906fe010c05d8d6301de138c6c383f926ca58746ba82e71ad9053e03c8e851b020dfc1ea81ab1ac6363c27280efacce2292005c0c5028a2594b0786bd1b2202fc6af829b1ae23a146c086130096010c98e800a809701e42f885f3006e28e42fd8d6c8017002c01a80ef028a03144b280bf1abe0a6c6b8960f0d7a36447428d810c2601e4b0e8d6d0bf61b84332866f0dde17c42f98d7d2612034c0d680b30eca13845e8400b818a05146b48965017e357c14d8d712c1e1af46c88e851b02184c02180790dc2199433786ef0be217ccb0e8d6d0bf6002c51c92e51afa4c2406981ad024a1d946aa8c24801705140628965017e357c14d8d711ada076c03c960f0d7a36446b180eb03023a146c0861306fe012c028803100e6002c3bb88310f6e06b41da83b702da15f46c74145828a25945208df2828b02fc73381451b52259435e87251b5d051605f8e670b6e369403c89650d7a36bc2fb85f12a4636642fd8033017617cc1fc81451b2a38c46cd861314764d94ae98d9f05f630920a2c3f9028a01e405f8e670b6e36941bf89650d7a36bc2fb85f12a4636642fd803300a202ec37085f3008a052c9b280711b3e09046cd861319da053cb1f8761105e36b41b88583076d053e0ed804f0faa0c6c1054145817e399c2db89650bee17c4a918d99006619943368487029e58fc0198e670bee25942f89523017e36642db814f008a11646d286bd1b5e014405d8da9093a06f46cd82410f5201c46cf814505ce364a0dec07906fe17ec1da8829103e3a3c1cd414f88b202fc6d2807912ca1af46d785fb0dc21bb42f88d95029e0fe424d8da90a26138c69381bd15b9053e05f8d9500f20dfc4b286bd1b5e17ec02880bb0be217cc7448da92be2138c1d98d2f141a20a4309881f1b360e6c9588241099e574c038814f1b253a2605f8d9500f217ec4b2804f017617c42f98e311b360ed4309882f14761f549b295311b3d38c602392b126ca574a60ec04d00a238c22dbc07912ca1af405f8e671b5e17dc2f895231b3217ec05d804903e20fb415384751b5a16dc2de8c1c8b6f02fc4b28e6700f21af46d785f70be2548c6cc85fb07da0a9c23a8dad2dba36a42db8da900f23a24747c4cf24f6364a744c5f1093e342a60ec03303761b8433286ed0be2365428893652ba6367c9588d9b05f630740d897292a653a1623b82a69c6701e41c68e330c263912153c5f30bea0a9a718ce31022d39de1bf83b29ccf29044b2420984120452718c7ab10560eca4b2ce3127ea2592732c3d92661042607581089cc3094499a4e5395962b4c1d88abc9c8f380c0c08dd081df01140774e3d83921fac1564e31819603146b94e13808200fc723479d8f3a3aaa6ffc13f1cd9373611492fb1b9937ce06696229bdb34343188d0a9bd33b14b148eb09bcf2a240fb8a9c9bcb17dc2fa804300f6009c37686ef0342067407e4dc98ed62b6a6d1c04326bd35fe0fb88f69aab0d7c1b84c7580ea1e5a4e9c4590af63aba3dacd8108ca363a3d4c3092b691e7675e84e31bdd1e66332865d06da) (ReplayFast.packedGroup 6 0x60241ad91ee876706f42c1876713b509b62b7922f04da0e6c5128a010b06272a1cdc39b0afe15f44ef439b876a2862136c56f245e0e6c50c8a010aea09b4503439b8ade48bc1cd8a250ae209b4519439b8ade15e42bf8a1d04db5ed405b8013079e1452123c09d00e2004c2b7922f048e0f3c13683b3073602dc1db85790afe145450e43b78ade28042ba8515140d0e6e1d9856f245e0274038824704da0e6c50083b58b0227221d9c56f245e0274038824704da1cc400983cf0cae0e6c4e48a0b141e100c1ca867912720eccbb6888324890ece12a825b2f2e26421cdc56f245e0274038824704da160c4ea8395126200dc01c81f50eb2455a136c013079e00cc01c856f1432291c51f839504da289432b89df07623da44a48097124509b62b7857d0ae2277c51980b70a29091e009856f086e1aa4919821d2db64af405b931904171af414f41f1872a49120dfd289129106f637a92cc82df011c02286f10dc60c5a04ec047008601142b7829f061a0dbc0db4007818e09c4b5887cf0f96205c3c988e3000e02720a7c17105ae5bca0a3c0d707da11dcb1883cc828b4e0c0df40eba49e166c095982d016e4b02028c1f71525012e02886d7009607bc554404b80961d9c553409383a61a0c24f8b6327950136b888a4e80971bd455185e91536013408e809315521cc452a867b00961a84351869d15321d1406982570c6226d4441885b294a26642a68a9726522a7a025c6f51546295433d81f50e621a142f48a9b00961b1436093cb149e12b4317956715322a5cab280a524561a5c201839511063ccc89e826d112d012e37a8aa30096295433d81f50d0a1d441a18a9b0db61b64155971105721d543a28a9704ae4ef4a6f40939536013408e804b0d0a1bd455186db0db21b5c3b08c3b0d3e15bc54f936d277e2a5a025c04b00a32a84026c6d70ed64ec4554404b95361bd4551855d0ac22a7c54b804b0ade4db2025ca9b0dea2a8c2b08a97072a157454f84b50e661d1c3a186dd0dae012c02680eb0126014428685112b6e49ec8f690610e3a0b7c3f040eb95362a8c54b863101a651d48c08aa9153216049b6404d80961d0c54d86f51546146402685d500a218c476680d2809b2a8429695810ed62aa2025ca9b0dea2a8c31780932b022aa4026851900a2012a026c6f50c5e024cac08aa915362a8c36e86d70a1a0134244876b023a15742b08a9f152e101c05dc6792b35024e54d86f515461b5c54e84b30a3a508454b856115421dac3b08aa8809b18bc3a386f5154617a454d83ab009a2a74259851d0dfe508454b85610abe2a842968a9f2a2e1ccc2b8885d23ee214445482df09a5013637a83f10e862a6c47f88fb0dba1b5c02685112b022aa404986410c3a1b143b5811d0bca051c9bd4093ab022aa4317822900961bd455188f911fa15742b08a9f152e12d42038679072a48aca10956d24fe220c44585250a46032443588570f0a150426a87b300ee03ac0b5404d8c5e1bd45518519009a01acb6080518aba158454f9495152d013637a83f10e861904a3a861d15521b1415e88fb253a14ac025c76b154100260258009009a37ac06193f51b290136005804b1bb20024026844329ed01366f7804b8012012c0268093017617642ed95ef0d7a129ca7880508177002402696b908864fd40288009009a5ae422180bb013e006c00a8093009600cc2f885f72a461af4ae992b1028a03bcaa581f1037a082c738414587f205549af409380120134b5c844327ea012c1b780519cb603046d5404d80960024049804d00a200cc6f2404d812617dc2f8804d2a46012c08cc36d2c4902ae32e86db16550136049804b001200cc6f2804c8127012c00480bb0b7501461b7804dac3236740618e568097002405d940f0012013402581ae809f11d4153404d801202ecb31404b806617dc2fa816e8013012c06380ab0126053c07781f1001239546ef80c71cb2138c03c837f017a36740058e090dc2199437686ef0db601341ea8df901da069460e81451cb9013606380bd1b3a002c7048079071a36e4a768acb030e06746fc40098016091c00482f325620dbc6ec8e0705fe3842004c247009602f4005800905360dbc6cb4009848e053c35e809301de07c4005804d00a2013c03c839b06de386c703972d1c2e0dfc27183b7023220bc00496348737091c005836f1bb1091e0a780930d7a57ba105c20b05f61cac72740ef8dc21bb40778512841739b417d8e4a837b01e42f885f304165bec9c6950f037a3b12105c5f10be630146038e331bad053e049804b018e03240058e191cae0dbc73587291d65024e04983ef009603240a780c71cae199432e8e2d0d7d024e02580c9029e002c70c80c71cae0dbc73d804b018e032472b80bd1b4e0a6c75c804b0192031c72b80bd1b4e0a6c7248deb00f20e34336865d08a217cc73595d305f62fbc0498a90837b17ec612414f8156012c06380bd07f2053c0de8d9d1d0a1b843769539034a145a0dec14f02aa0fe402580bd01761af410580491d0a36546d7836f2ba6367c9588d9b05f64d7c03c85f1006e06f44bb420b86de082c35e95d32562091c1cd8daf1b4a184c6cd4247a56200dc01a82471cd20db4b0b4247806a00dc6eb420b8d7a0fe42f885f304160dbcae98247073600dc01a8a3912f2375c03c838d0bf63914ae682fb1bb5))) (q (ReplayFast.packedGroup 6 0x49f450f87b38826157c22a47ab805209ec0de89b724a61eca356c05f006a00dc0318537271a406c8a882e5229109ee13d820b0d0a0ae49ec8f6d06ee1764b67427b841607d413d84d5120109ee1ac820b04f6261426ac9fb2d9d09ee1a1867b041607dc161827b1356259c08389b116da18bc21b89b884f70d641a1820b0d1a135413d86ad0ac25b3a356c033001e003401b803908aa3cd4209818702fe42ca13dc035006e091c13d89e689ab0b0c33d81071cde26c213dc55f203900a635687ab04f60e54014805f006a00dc01c806109aa24ac0b4892d06b20c9418d903b228a0ba48dc44d584f600a426a928911e9135613d83950052017c0308325006e00e418d84d48f571ab413d8029037a017c0308977064a24fc18d8917006a00cc04b81071dd513560fa914484f700a44b5820b03ee4c444c7409daa2650ea014c1bd0416018403184d513e6241c0149641131e5b3c2ae86851a7e24d43a5862f0c820b0c63283191d0d00a60de89f30cf2018402f805d00c602740149641131d00a64f38907080e23a413f8035006600a4007800d064e05940bf853f10e221d441b87db0f7a24d404b928b0696096c217819504f63b8413e80cd0272517a26ac06100be0174031809d037a082c39887ab0df613543d581bd0f6a287c944893a8f6b082c37d806100be0174031809d037a1cc491e886f10a61ed493e810713365d0c3528a0a8f6b018402f805d00c6027491e886f10a6041c90144d5922e24342f48395096a48f444d886f10a622ac17084d48f571eac2ae87b3ad9e082a3d5c1bd0e8700d401b80390e860e548b2905d03ea041c4754743806a00cc49f89170e57025c0838ef68db31ca439392288d5b1b6435689428db3082c687806100be017403186d9013a27e401a803300721cac28e8a130b2a3be42678f6e8e57018402f805d00c61b6404e89f9006600e43958f6b1ede478c299858914411cae030805f00ba018c36c809d13f20e5451e872b00be00cc0318f7f1ef61654299472b80661cac7be85cb19691cae2ea8cb48db31b64687820a8db327e416d806100be0c9436c803522fa410236cc9f905b6018402f83250e561b6415c85d906f11cae01a803922fa40ea36cc395196a28f2356c097123918762bf94a68ba300f4a1745bb8ece1dac51645b78d0618322c8c5e91155149e0fa957a8a4b09cc89f4515a0123c9c0c390a887ab402cbcc90aa865725244fe9223124606f451f8035006e01840fa96cb2512270480e855f144a091c1ac89a6848f0d440b295fc84170cac4fe824704160f544d382c306b60d0c0de8a3f2446252433d8b6d13621f4c52343d58656091c4d383d500c225244fe80350066248c9118cfb1dda06f404b88a713f62702272c0350066248c91184859dda400c0c18fee87ab0d144a4432b848e017c0098063298e0cac4c7896b0e6a0b249d9853713da5064a1185a513c64d542b785ad13ce147c4fb83cf138a12ec1d888b524090cae19593b302390caea6384e5090a14540b4896907aa0cac4bc43d58aee12cc29083d48a2b12cc29094c7131615dc9aa899f07ab53443b683d4890b1214a0c8990890b531c0b4848489cb16b4a1144e187624b22242d41912d90f561ea816908eb266c0de89a287ab25dc0de897c848f091ca728247298e098c356805f00ba01840319355247e4a5c99e42db863625f2123c9fd048e5a2c1a182632ae629344a49223286209b646688532e861a9450c424793fa017c01a806100c62604192831b048e2864299851d244640fa123c98113fa0c6c160806100be0c941318035048e248c911904304da00d40198eeb25e640dc0cf83d4848f26044fe831b0582018402f832504c615bc16d8247006a00cc49192231dd611d4136c34306b209b45264475a5e640dc0cd83d58322400216dc9fd006a488c8204247930227f418d82c100c2017c1928063048e0d0c1ac8a4d244609b64a4867f10c5091ea1d86e50de21444b358374841726044fe8169134d03ae33f82da813b15bc917809d00e2091c4fe826d048e027403880eb0416279c2bf89e2879702dc35782a5053e19c410e920e876f56ec7b643b58bd2225c3eb93fa841702dc009856f0c52195c1e78437043a082a075c26d016e0274038856f2c92592c352926907aa03ac451426d848e027403883b52a6e15bc04e807100260f2c13683b5048e4b1c1e683b7255e14dc2ae876713f10f2e1da8247013a01c44e2858313c50ed6123809d00e215bc91789fc848f0274038856f2c92592c12383b504da14dc2b7812b0d4a074c0d983cb02fd0f56352817e87971a9400992c7079a0edc957855d26910ede33882b92a9d0ed604e8071048e1a942b796492c9602dc93483b501d605fa1dac2470ade02dc934809d00e21a94b24964b11450e6e3ac8eee84db1c6409585112fde1bc4a6c4247813a01c401980390ade48bc123826d076a1df41cd83b713be28942bb949f14650ede01980390efa15e42c189cb293e27421dac9c10af215fc2c189b3135e320c4d4426d8ade48bc13689ac8767161c1a297a484db286401980390efa0e6c4e48a010af6527c5034247813a01c4009856f048e09b41d984192f6a483a1d9c1bd0ade48bc1d98a190ece284a1d9c01307965b6c2b7922f0766277c52383b1037a29344a486832f8614cc36f851d06a6) (q (ReplayFast.packedGroup 6 0x81c9b48829148d004e00985bf0b86401a009d0690b8a4022006c1bd001a004c02f8033006e00e40318537037e11d41749149228a3cbc2678193120d06fe0df805f00c20a3a23ac01300be018c29b81bd001a00d40198037207e404c7758275271a24d20dec00d0026017c01a803700c60b8c17285370e52406a006c1bd08ea0b9c006801300be00dc03185370e52454223ac1bd001a004c02f803500c614dc3949048837b00340df805f006a01840de828f206d06f60df805f00c206f4147d7e3064906f601b800d22820b8401c91b9002606f402f80630a6e46f4267872513e60c1449a427b831a0604784400f84be0a3a006c1bf1196003448388fb02d25f8c47a400d8026017c0318537037e232c39f8035006e003423a8995131e4e84496400d84f6004c02f80630a6e06fc465800f001a132c23c85a102fd132e161873500265b140df8563020e132a2b1c5a113cd132e0df8035006600dc290901b1b963bd40c1900906da0dac817903f2b2a09c438f9871127111e616184cb0026017c0318537068606f401a833108f2041c9c68ff488f327cc706893484f7132c1a18479002614e40b2856505860cc440787812d8a29dc13d4247820e091a13dc1bf119606f4014803300725f8c3be827b12d2253c6bb8930899700a412f825b125111e60df88d330410cae083852120dd06fe165832a802706f439f82cb00be0174030806300264da448b88310b2626dc4f98a0b0a6614740df80970f9506fe0de89f3006a00cc0838ef48027004c01482cb12c6158c4aa88310b2625344a889532b1212d428e870f284218c44ad401380260b2c41889fd120e26ac46597e3131e24d44b5825f06ba2192009c2cb0026248c41881bf1381004e2b185e9037a1cdc02f800d0026018403185bb084619e41ca80790d0a1a7c2c9853308f21ccc20395890e1e19048c086c10d7e132c21084892b5618c42158255230a275a23cc56308f22432265c395006a00dc01c921920c2459c75284cb0e3a0b843f045bb8ac620c42c98901135e26b446587330dfe49f44c2447988f2017c01a803900c6158c2c985331402041c28e905a88f30b2c4fe856313cd109e34286c4876b19ec1da42cb8ece0b2c21389bb00520034008801300c627e423c84010806101c4ed8a210d421cec3528a3d0b7617c43418829093e162c339847d04d64c1c1e746a585961d9c4fc82cb0ece109c4dd89432512247223cc7670596250c3b382cb084e26ec35283950cf211e4014895f0d321cc412b878d104a4912352c7670596109c4dd802912be250c12b868100721d9c1658a3d0d0600dc305862f1052290c37d85bb08f200a44af86990e621e3c44c87811122185494983ab12fa1a9451092c7142615344ed87438d42127c2c58a6c8d4b1d9c16585bb08f2109c4dd802912be1a643989735247a056c2bf81d32ed6284a23cc5e90bd628f44148a42884f1d9c165802912be1cc401980390d0e1df44ed85bb094e527c37d954d08a227e451088e7080212d4c0389430c5e0cb4438836306c222549a1897d147a1a94414854d14850b2e1658427125e20c4b674427859606f43b3803500721f2c475876b127a24d41ca81070e86157449d936d0eb2413a165c85104ae06f43b38731006a00cc01c842708f20b2c4db89f30f561df450f89d506a2041c25a84090b02601c438881708ea1f4c1ac8dbf24b9205e1b092388fa706f44f9810706a200d401b847510b60d6413b901485972144213847904ae1a643988033007217a433d87d313561eac3be89e7138a0d442048581146222643c683b511ba20f441282ab0b0e18bc16586c70d3a12244fb8469050e22ca3e9c851084e11e439b8029006a00cc0068011006e00e4342885d0d421df440b87d303ea0d646da898504d6091c3398419135d217601a803710ba26a408387ab2eca272c1ac824713152176b67867b0bd2095c34c873100be00d401b806310ba4eb444e8a310802228c9e788170b0e26bc0fa8725258a14cc80d48a38ac215744d7485d8fee21c442e85610aba601c4d7485da79e4f6440b834306b207d417782c3130911e612b81bd0e6200cc01c89171202241c2f4867b0f561df448684791209109e42882570d3206f43988033006e00e4340885d122e241c2f48395248a07d44418f33112e5294213890522c6127cb67485d8d02214412b8699037a1cdc3988029006a00cc0068011012e2174193836104d621944f986852abe041c4068d631ac225d444e89d508024c0a432c34b03ea49acaaf485d812e1d9c42d8033006e07d4944957b06b2263a42dc1bd006a00cc4f98475020e0d641a88eec90a300a4428876b12ad21460148929037a25643a2895125122534418c561279d20be8168f41031a43c2415c54b02fd20a63418037007249e2413c2c10b21207e33e92bf2479205e083890089ab0e5426a47d3806a00dc497925112011f3e095830c8f97250c0de893e8f6b00dc01c868b0c191a9650986a513451ece131954e89ab52849d3924484171a0499c402984161d9c014427b93e625dc0b4899a8053135413d8029125e24d4346820b0df61cc43d9826306b24bba3d9c7ab127624b493e88ea89ab250c13dc029041609ec26a89ba8f571a3401980390f6509ee0de802904161cc4019803904f627cc4db86fb0d1a1eac1ac89171336) (ReplayFast.packedGroup 6 0xd249a293d492570594564421b8aea15c42b7821a879720ec93680b51275086e239821b078a0efc38b86a70f9a0f2c4148071024220ec0e58863a9a624ea414c4a32bd512c692d964e88e7085431d980088df20ec47a43cb8e2e1a9c3e6821b08f611bc33083bf24da0f1e47a86c48437086c38b86a70f9a5c54b61947f048a0f1c31b86391a66510465584070796105c49d84732dda20ec26b447388e6128c93680708797510465586790c5e51fc243847d01621224038956d071a0e2c41443c78d4e5c542d8821b096233fc1e383cb090d0f1e2d8821b0d4e33fc37884b12e2a0f1c23e83cb881e32ac3178637271a508469943c781625c5435396c3048a1c5c3e683fb107601c210dc7170d4e1f3410d40df8ae615d42b8856f01be1c5c1e386a70f9a0f2c5de821ba4b20f24095821b28fe243428b43cb8e2e1a9c3e684372466087498b83c5079602dcb688863090609944958829927620ea1e3c5730aea16c49c789e1175204ac919821d0d5253641e3893b016653ea06fcbd91a6e292406f8cf28ef300fc3bc8828910322043964979ac0653dc77a4977839e072c03849758d02025c0b28a79066125ce34186c492db1ccc52548e7a9f212ccbba46498c9214ea0e8c62f11cd07360e681d100e125ae34883b10b0621824b4c56f0bc5259e39784b5289a4f32355c6ab269925962c485e092c755ac922495f85de4f4413e495b844a089c03780250799256638483b10d2615f420484bb2502119a049c137027a3f8a006c00d0125255e006936692ab0034b574953801a5ab24a8c00d2cdd253e006968c81bf003406f46c9801a1b224a6c00d1c392526006927489af003426b4303801a0c0a4a1c00d2f9924fe0068b62873f00341cf493d801a569a49dc00d2ecd24e60069272919300344644935801a6132499c00d268124c600695a4925f00349c34823801a208a496c00d26c924ae006928492530034ae44923801a58522a2c00d0a89247600694b4922f0034a85490d801a501a15bc00d056d241e006940a920b0034a024901801a4df247ec00d26b123ee006923691eb00349af48eb801a4c02474c00d25d1238e006909c91ab003495148d3801a4a9a45ac00d2539009e006802680e30034038489d8d322272139c27304de3b42459cb1f16920d3c52c442181161082261c4c3097a0f4a455c00d07f24d4a3dac0410f691096399842480530b0c014446d8afa11b2454c72f2585229e2d8938a91470474a14489d8e0a2e4a44cc73324c9224e39e8dc28767096c1d9488d868a4e8a43bc3692dc121962fb967a8b37166c57b48118d32204224cc40f0931218e35792bc90bb19e493f485b8cf231da2c6c35d0b1921461a295fc907b19e4b8f483187ae39da414c22b2ce1195e2d1865685a71a7459b412985a604a2159c2b304220a7a0fec68903f9205e397949a8eab1a1c3aa46358d0e18d2385c70b269d1fce39789328fc31cc44ba44c9858613223efc73324f91f4e3998a308f971a0cb6647b5819a3992319c0570092011402d86d70dba18ca3d5cd7f11fd1e3e91e956f24551c7644f941311851ab6921877c8d4b4e1471344458b2a1112310c00d2ece4c122ddc63b2791158e00687f289cb1c64095851289970ec4a8b44798c2a224c2334475861a530c18842db87be0f9c90a42cb805a00ac771428f850e0a148c7426d9f823edc1418fd2821334540fa867b0586096c1a281090b0e26c4441888d24e21f7c198827d030e2b5a084c26d1a2a27fc68d94a1068a096c16181f50cf6233c46688c7275a1f6c3fa9271248a09e4a00827d2b160bbc19883e30472061c09d810884db18bc1a28d152da61a1434e86c105561c9c9d141bf85820c6ca5f4023803e008c0bf41bd81ae54d2031d2bf2e010186343869d094a18e435f405fa6aa034a02ed29327022d5201cced5031a3e1201bc28d21d500d612b834b2e6e1e0c5aa40339f8a46c4146917680530d2446a40119f8e0a148bd400d80660d0c00682cb006e004452689811292248c4fe867f05820c6c5e5401180660d0c01b806100be0c940148011043e0034031869f276256549aa86d70dc223c4b6281bd007200d42b685670d0e21dc3da82550c821b04155805d12be25f416d8a3d1486081c899405da942233c46687db0fea4fec48b862112ed00e6006876d13f100d6031805f0a660184192800d006a00e402e91d0837b00343b68942806f0b2cbf189fd006e0b2cbf1894912460034526922304da538a01bc033001a0d6a019c0332fc61a7c9a696c5006e1db402f80630a6e0184192800d006a0b6c4fc86ad271a0ba481f403780c2017c192800d00c65b1429b803700bb1db416d4037801a00d401c91b9206e46f43b684cf13f100ce0198037059600e4030894900ba06f498686630c1a5b2a0dec2cb129200345268353134e0b0c165802912c6095c0068a4d00be00d403189fd2862231c938833102b613940e98537271a488c82440338596234c4a4805d00660b2c4d389490596248c161800d149a0d4c33f86df0dee27f4414922329c6291c43188cd2f460c6496d8a18806700cc46982cb129201740068a4d06a61b7c01a8039261a198c33889fd1246488c7769847012e5404453949f1381017600682cb149a0d4c014896300be0174008803700c2018c10f8981064a0c6c8a0917903ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fa0f6c1ed072a258a292c19303224032250c19d06ed09d6250849b00e109be8d1852504de09d47a445258a4a3cda4ddd05723d20ba48af49b98afe160455f499993722bb206fc0df1e4644140c9900481bf26640c780de93732b6452f8ac12ad22a7a4dbc5c50b8648924dac36314d51e0e3c1888493673d74826818d22212226a5f8889248917ee13a85fb0b5926c61398fad04e23b5a084cb57021231724c5cb0506c62c524a9c953131526be4d78c7b18460d745e749af935e2e3c1b18be4935f0d841af8b82935b17544e744dda71e13724d5d0fd21ce0b9c80249a99352170c2e29208935344542df9112934f46342e190ec93475924b25817e914f0b9c8af44dd89ba229c6a0499fa0b20b9c8e7499b85822f7a4cac2c117d526461608b1493172c741ae8b1292a70d841af8b02928345348db82e7208916b62d68b77132a16b45bb86fb13222ca4531898b12821dac5b5868516a61f7c5b2855d0e961b5c36f81d30b1e253c41d85e10bc649bc4a94999ab7e41124c8c5ad16ee26443b58b6a932316b45bb899106b226563b38b749323262c1678a63261a0cec331815b13222dd410d875116a62ce42ae810716ca5c94437829310a65d0c5ae49918b5a1d9c5bb498f8b2a17824c5c5ad16ee2c6438381f70ece1dac5948b7516d60d64342821b16a64c3c9ec932f25de298c59c82c1020e1b7c2ae826306762d94587815b096a0d8cb918dc512fb1094437488183ce19ca2d6c97d161e50645ae88810b5a16945b245ad92fa2c3c2d693b316d516b6440898b0b5a2d1a4c5c97d161e147c946870f16e612ec440856f0d261c741d88b3912b2218424489858c5e4caa4bed7e3163222042d585a50b5a2d745b28b4711264d545b94893840e5a14969488191024b5c58c488191022ca40b48b52865f097c1b0832e91031d4c04e8b750eda23c45b5481b8aba1d3a328c351165d09e61ac856527b1076616b8171067502761ac92870139037e80281911ddd027632688cb06b2194404e8d4503ea19ec57683510d0a4c3c36f943b1a122f1c083825701be306c160831b037e0c145b687f70c5e35243ed869d27a609e206fc3592ae6099c9979816813b194406f82c1013a0c6c38088cb06b22bec1a88afb1a2a041c2768dbf2ba2397a04ec6510cf607d42f480df0e664c8432688cb013a12d40ec8c85271a0c6c38094852ac6220443787f10c5e5f040df835112fa159216ec4b5080e0e54a6f889b0f72222c2d9883908550766465821b03ea17a4ab188830fe2537c0df8351157502761ac809d01be232c38086510cf617a41608733176a095c0ec94852ac6206c43788830fa6224c2c38ccf19fe18bc98a8497093e327c44f8d1083b319444658bb504ae037c2f484bb19fe224c3fb81bf06a22b5a06fc6511196037c25d84b51a2a07d416e8c0903b233fa449c67b275a1f4c2c38ccf0c5e5334b6940df9196037c68a80df0ca2232c0fa82dd1812194433d81f50bd2232c1ac957329ce5a2c12a815b11262ed456b8351130a21c43ed87d304f25fe466749858a8214f4204856f2dea333a449d3210c9a159216ec8cb06b2086c64f8c0915ae55cc1a8809704ce01fc1008f3081bf1944465835901be30a416e821b17e64a2454a42dd985207d439983710e6e308c9c682dd185a1ee45f9868d152a0d442d38bfd081e4a944498267302a08044bdc52d22a11ee61ca941f29bd037e32893210c9a55cca73826702b608043dc85650ca20d6446594e72ae6099c100815b0f7225ec33d85e9190a0954b458733271a0b7406f853d10e221bc9d688530b0e134c31781072b261f4c4becd5315910b7633d81f50bd21bf431889b51102220c44587c910ae0b724bdd38d265e2bec1a881072092076429647b991960d6410d932f12f632ec57d8351020e025c3dc497b83ea20f49288aba8ca319344658b7716d217a4399865116e2086c59e8b5714ce12d40839203109e21acab19725163a056ca734651919619345b4897b163a539c0ad897d0b622d5c3288a67271a14f44c0c1072bc925f625a8b5692f7232c5bb88ef02b61c0416085b10c9a2da439985e916ae12d49c68425151a21bc59e97c1297a606c5a548ef86b254fc98746518ae207645b0464d86b24c3c36f95768b370d649d4402986ba00a210bd20f0ce223ac10b96d0863f0b0c2c842a98c6e613a132c21d04c9082617c81c727060c7a054c59b24990016328864d30c5000e11692a10f3602a400180050411099635396c3078a02dc154826504c224ec013812529b112fe1b094ee87470fb423b9698866713cc2d742d385920594199421b86b2494a0cad76f2e79037e2b792d70ae615d42b8856f01be086c69b8a4919e604ac169819506420c8c03883bd11de0ff41fc876d262a35720efc6850d7d065613f829301a6097c0ef8d59058604ac38c8a4925b61bc428b83c3127602d4a6981b90376056c03e8aff068e0cc4406880f275a1eec0ca8b7b248a025c1c6877d197d0b4e05881cf036d077e095871906e216c43b68d5d0e6e1bd434482d3260a1bcc97e84bf03be0794970860d2f660e8a169c7190de20b44c1e92fd0619086e06f821b0aea15cc2b785b105a64e3a495c7370d3a4c4a169c293189e097c09589e10e2e09fc51582c312561a74169847311ea01c40e781b701ae1fbc677842719ea) (ReplayFast.packedGroup 6 0x20a63508828853b08aca984085810a0a72240c48109f9265e3328996962b04e458a4d9f8d0a5632495c5f31255367635094409b3709240fd4d998b4a532a25cc689097111e6349847892871c544a149338e7624ca6cacd4d281d364e0db96ff01ea009a6c8ca5503ee294a451c3f52ced13de0d784f703691e7e36b97f0855b228c64240ad818202b43cf82ac89633ea480590871e5212c445244fd8cda199424144f589ea13f40db4af58e7a0cd44aa86f295cb3c8c13890e68af72b942bd857517452b965e3857317512b0e5618ae5159215d45604ae58ae615ec5764ac395ea2b0c2c08ae492430be417b908c91f30a1479c48f3924223cc0fb88f8853b0a749554c7b98f641923d5c7ab124d360e6c189b91582160c56c4d8395c62bb42be8ac88cb7196c33182a0946724ecbdb49f793ee2bd453c8ae293ef27dc53c8a32981f360c607900b030a3fda607cd83031e303a6c1d04b221e06048684d81a8f24c226bfd6a5118135f609c90409af3449c835818d1eed2f461ad952517a135de0ec810c9aeb3e2c76f81871f3135b600e809e9ad351e49794b47968e44c259ccd69226107be0f7923f0dca535a457c8af1671018e203806299db33b40c181811dd5307660e8ff31ada429a60ecc1d1ada060c7794c1d983a401a6b9d2d52a0935661fc845697c30dd4126966085cb0b945f04a21944219ca5b2c079272a2d941eb8ea6979322245e44b53ad4a0de2418cd73222507060e0939510622d4a13dc27b213d2e3e2b3953c85cb0b9481482e320212c7e36d86ef0dda241a457c0cb163d0f568b58b8f20d50a3e45783d484db0a3c1368d59235935ce7af818d20a1355609a8d549ae3115c00f8415290135a683b818d1f0133ee6b490f6996b32d46b88ffa84f733ec13d81831dd135c60c68f189adb06040c68f10980f301c7c54d699e8e06348184d678cba19b42264d638cba19b422a4a43ab6207645214d5f84d2009a4cbc66f132d356614691728a8f151c2b44c0f831242aa174c6ff0e021bf460742e597c20ba417291369aab0bec0014831838220c49ca4d2780de349a697c06900ca14ca693c06b0a6528f60a58b0e915f4fa47fb81831ded12164578485147a3c147f34cfb84f63faa676cf0b031a3fb265ac18103063bea653ce791ad636c46b181811ad1320e780818d1fc50a3e147826c89033b042404c7b831a3dc263bd04703024332460cc771182402a63bd7310322063c77b48c191823ca25a3d0e1030241da098cb47026130ee8078f2d030e42ba612c3ef07a130760c38f24980f063476f4c0584b658125f7c5e90bd635625f0d139232e0b9c815499f933e45825e8c2d7004d2f2e84791b705fe45e25c9c5fd100e220a5bbc139266520c61f183dd2425206640c883096eb2ddc5ba904705ce453a5c7c2e723b12dde5ba82e505c640625bad147207a0ba48dd42378d125be2016c02d006200ac7784007800e3b3a067c237019d2d4e90e83d7242d04c60988fdb026a400211bc0cb16a5033e5a980cf018e3c92017c02d005e00ac7724235846e08d411e916c96e70be417f917e8f6b1ed41e64b638cc651f23dac5f527850b6e01e8b62838303340e087c10f861e243da82da96cb00c40668b6496d7032c71e4b4782722d1a5b2c3df27292d8e01f803b1f1d08de8a5823723c10906023824100e12d7601d8f90936f16f44db4a499492144a098c13b027204c484049e1808627825a9cb53018a03347a14b539e3a03248794b3996723e7c05e8f1c96932d245a980c901863b3a5a9cf25017a3e925a4c0c5019a02fc76d4b47827e04cc7ee4b39818a02fc76a453587fa14d259bc4032c092cae35487cc963304e458c43eb80920fac0384b2984e216b258fc0c1018e3b3a073c0e72c9d2c6609e813121092c5609981411fc12c3e07a812c960b0a0c1438f8296071a1c92b4af7a75e0ae4add4a798af215c45764a6d850e3a5a137c26f12a5298e32e866d08a11e8622e963d0f4220c2526c2e505d2450a078c0f12fd9292e0288aa6949306a42864a478482087a521d49d004d22be2428191115d290638a8512947f0b0c1a283b3273a0c1251ec18903163b8a242d3c70909000e1428002800f3e7c7cd8fab1f3a001c7d14a3b9daa3e140c38f9494733cf48148187217528ce2ba8ad8946304b40d74a2d82fe53d40134a25897650fc69d40e182a603842b149578086255a510c1e103f512063368665090110fe06e83f3087d287e06b804302ae158a3fcc2c3020e1fe4a6e426b8042006c13541e783ce19ca50ec1e9004d286669992891955284e0fa93fb2776537a507d15d23960b9c82a4a0d8aba515a505d77b0229281e2ae8552938b1abc4e24a019fe242940c68f0e93ff15fc91e498ba22e41540c090d685b3007416c495392a6262a4feca8315760d7c54b49f986ba2a524fbcadb0afe2b924f9d0dd0b8a42a24c8c2c31321272e16189ca93db3dd42e28f2693cf0d741b08bf29317262c59749e3830e060c8024159839605624f0c0d500e1277ea69817e93b7276c88085bf21fd276e2e285c323ad275e4eb8ef3019a3b8a4ebc0c9018a401a4eacf7f21be061c83a49d38a2616a4a4349d1808a011c18641e783ce09ac16cc01b05b125962ae896493970b045f249c9808e091403849c5816e510a4e0c1e30401258e07c86f328e2)) (q (ReplayFast.packedGroup 6 0x204a4f8cbbf16aa305249eccdd02ca577a251c4a310cd205e38688168a87061c21744a38946343c342854306b2505cad8811d27b24bbc1008d1116a2342c2b2825506a207d449985af22a924ce33d81f51aa64f8431782ab277a161a36ac2630d460ae49ff894c8a87128c0bc88ef1a1d136e08994fe862f5c1c18b44a982f256a449e44a38946047462a44a38946343c642811d1a5a33e46808d1102ca12ec34283470586383432a8baf26b6150c7b68c970812125c66344a39a1e14b41568c85023a34b44f88cf90d0a136c5d786a31a7e3db431783fb0946331c2c186d50abe104ca0d9493095224cc36b86df03522f5418846d59eda122464b8f350806343423cc3b108f1136e08e82c3068e1cd41b08e0d115a15bc2c193512926331c64b86a116a2120c04b8d7b1ec2136c36a4f37897619544504f3585723db4919821d07460a7a78fc2c30cab1cd432a4da782ca56ba695c4bb2401128e2d184a29a531c9439391c899db1a1c9f394771b39081615c92d30a9a0814317865b275d128e15c80b730c20acc93684a297730094210443b99da3c7a062c0a5013e031421d84390d0e02042264b5b98f64482469c5f32d8659fcb4d88d31b4d29eeb478d1d1a562ee45ad8d2929c6095c33f8a7a9e5317aca24443388665122696c6fb1a5921de1b482b910ee5fb407a955b06193a5e74b86c49e4752446a04e479c8e387a777d6111c1d38361b08e0d1159388e79487029bab1594b8d828e9403388c6ea818d1b1d278e50089e31e4606047774f33947a5fd2798c55f2dd124a637686e112513c7e8008f1f030e4282797c5652a6617b24d9cf7920da063489445258a4a26ca794d24b065d188e209962c8a4b1494795818f1df10b563119637110d099e13382d503d13c4615d88ab1e21218eb7f886291f32c140c688f88a6314c419249298dde24a4aba4f259faa47348d79099232235560608d549e3b0a1c14691749e3308e45364f17a1863d240c390329e231a8423f944f2d261b22787d1fd0e4e47023cbc7971fb12ca6594919e9e17432c82281871ea53c267a69037030e4312782c44b28e519a6984835a8cc31cec3308669082602826d3c9d11b4d298e58a8b192011155e03c838d14c50236134808c8a8b15142ab4f01a206402c17390e89df7147c6614ef788ea08924dbc9b71ded3bae7be85b91ee926de4db8eea9def26dc89685b922493bc63b5876d16f92ca68f2914d16523d4a31ec63f0c7a01c2776d46b255a58b2775c5bf0b6a44a2073c07501cd3b9693d81b29a2333e4688857f1a01343e08e8d0e95e73b947758af29dcb0d547724bcd979e1d9c5e64d2d8dfe34b2775c35314c13b965b7835115e5086610c96d098f331e41a9939a98f32dbc1a28c789dbf148406ec51f1595031606e80c489ab0a1c1418fb4862b135458040c5ad7251e418a40bf818a02fc76f44a3893a128a771caa7068a299249dcb0106a6299a189c93b06253b8667f816918253b6e06e95329db3098cb4444d589aa2b5a76bc3f307da0e2a5eac323064201c25c8c1f717e101460288aa6970b2f545c281f717213b5653e834717293b4e70f85c31d793b462f4873505865c849224ecfa10e4484271912a863f1cd418f4ecda71a147c67f4ec9895212940384ec19d8216d42de912a9d83489c2e1912e90db21b46564d579aae31e2453d057114e47324aac66f0dde25549844eb997b64dfc6434eb7a1b2415c0c38f649d631b049ed89c889074fd405196b90102120a757cb25012e30da072c4a901c9320e6419086980f301c7d44e658ed63992753cf3b204e06348774ea5a0aa435c0c38f6280a301445804e59a6e61d9c6abce591aad39963b68e649d471c54a5d4e8786363a1a74cce99201a3cac0c390ac9bbf16f46ef4ea18d42109a74fce9f11f323e414182871da523e647c8ed89d3f2c140c38e9d9d3a0a0c1438f929d3b3e5c14290b6960b2c1481182851f0d3a6e5cf89e7187d3a6674c8ff903063be274cc18d03023c5a74bc69d1d1d3a2e7458ad698430c6c6104b638d165be222ac6870ce209a45b184550952027a6afc76d0ed62c0207ec0fd2a4a357c9844e8f9cd6486a745caa902d22a52744c76b0eda346a73cc6650cba14bc35f4e778d4657a43604e6f8d3a18ec3124d0f9a1e3442243c6a1090d39b67fe8283200939ae1fe93ea9ab30fd46ac4e6980f20f8c1eb8eb09ccf18eca664e65990e2f6c6178d5d1cbf0c6c2c64e5983ee308272bc32106f139566ae817d1ab5385e3438e169c9719b449492e288ff010c024847e9c8b12d49654e3daa9a1afa719c1650329218e431831095cb2b948784e318cc219a436244a3894601c270ec8290cc24f6a70bd54d0d8922669ea86771132233a708c4b525d65f0263ac28718e9383692584be89ab299c55d84d515f52ff660d85a717f9380616094ea9bf35a946f9d3f5035d37ae35497509bcb105405c46eb8b521baa6efc5b9224d0f761f183dd23fd375e1fc966a9b971d24bf64ba58af62e926d4cda90ad9370e10a830c9b7f047464b4db995922a640fb8a849b6b4b8c9268db1883e02e26d7c24b28dd045e452811701da3f9a49ac41f126936b69fa940f037136a6ab885668dd74e9423f4575970215d45c441e78dd6079a6d3c93b062107be2cc81ee9b471cccbdc499585862652415c08b1055) (q (ReplayFast.packedGroup 6 0xe2a132c71704c9085e2cb81d32dfe02dc3578217056649b413a850a842f165c0e996ff1996614c01180f5042d085605880b50e2e0f141df83cb1466085403842659656099201ac2e911e20ba49a4803488c748cc26d94d8806b0ba401a93f70946118c6438c7126c2319c5ca8c4d09862fa41b1870311b24bb4369446d89761c14236832c8987319c25d8b95189a150c26180d307621c344388841112a14f2386cc4d0da7601c62d446d876212ec236935a8987269434e84c3187a018452788f506b64be2261c40926b6130c63f952b09122f9c59644c3898621c22a1c4bb0e0a0cb2231c4a305d200d42a18d3919ea352c23185ef8dfe205a2a1d3610a8605942f78cd9177610241b088110df621b22f7d3610e0a17bc442878111be12fc76a88168c2b1dfc5eb84e70e4a18522f7cba71166498a2a1cd230e0a2262251c2e9006a128c3b38c7318d2313c69d878111a2303229ed2d3051a52e2251c34f0ece150c0b2853d177a336c34d8409094634cc36894490bde32aa368c6cf0d961b4432a85408bdf129ca958d370bd64bd433f8b608a7b0d3c29e8d3b0afa21c43c088952aaa17bc37f8a75167a129ca958b7b076215343928a248bdf0d3c69d878111a24f54aaa85ac8a7b14f497f8b4a8a7b05941a788c724e214f22a1c767006a4fdc2a192ff16d1150e6728bc70d36097c692834f119e2334463870d1082225460d87f31a8a150c2b786d3196219f4201976d1a921a7438b86372a56189424485ee8da7217c37f84a712d654ac3698d49076222ea2a1c34f1a4a33945e3825f0d36233c3f98d45118e23344d68cb10cfa100cbb685431a9126b642f81d31a4a1bfc67284a712d654ac2f286d31a92146469783b128965fd24b5c4a72a563524a8694c48fe722543ed85e929821fcc6a48cb10d3a293c15593fb16d100d69a4803488670e54aa088572951064639a82c32a2900d62198e8d03222f6c67a8c87198225ac75c8c2f059200d44068463160d00d6201873504be2df4340803526865dcc1558e5492d710cc0c88c870e6a34e42c78d1b13e224f46ae419188662d546338c4d172a06445f4836318b61c0c53d88da89874d0c596419196aa313463385831d1a074c2c78c5b13e212cc28e80d309860ec44b5921f244218bc3938d2f135a47543638369032247c25aac90f1d1a2ecc9f28b9116aa533c5ff4b5597da2d541a581f716352d562c18705097e236440488dd06c25e7c7f28b5497db07dc5c34bb3921e3a342c789f1176633645dd8ca91a6a0d842f58bed115a20347f28b5e9767074c2c789f109862fd42c18bb3068e304a5d9c73106c22ecc3bf8ead0c91304e2c187032232481c46d83b10efe214c68b8be50a3a12ccbc44bf58b1e27c43988ccd127a33c25f6c34b16bd2d565aa8b1a88674d245fa84330ece2fac62e8bed119a3036a718b2e8323034c1d8819097eb10cc2c781d319ce27c4069835517e92fe6191892e97eb17ac3978767172e313c61f84030cfa5232219d34908652ea664f816917e52c5e0fb8bf488672c5c2198767177910ce2c781d319ce1d9c66d8cab086651241ae85eb182627c469b4b1797520d3c2c781d319ce1d9c5da8b17173d2f961b08e229753163c0e98ce717521d9c2a184c317ca0d3c33e840317f212cca2487410da2233c46688c7106e214c938851d2e8660e40c39789085e385422d8e2097f33ca468c4be58e5e327c65f893d8bd6192616186488a870d3c4f8893d0cfa100c5f2843328921d041ae85e90da2233c46688c7185220dc42992712a565d0cc1c84890a852f96604835d086524f649e8c9e93e3074c4f8806502425fd24f8c69d0e2e1f3423989f09753163c0e98ce7069e1d9c6488ccf162f19f43a088cd14f7214cc1f49f1a8c224bc2f249e780e223d42dd493d93ce50dc5f94433869e10ca1e8d2a907a1003e007939d0b1922ee2a6872509cd11b6438846d112a0a3496948b3869622ca0c8c58f0986448c0c28191031e488486d8f7320ce05ccb50962f0bc9130e61283d324620f442618ed70bc922162be8da68e1b0b24386834f118e22149388b55178d22669b0864b17892216463886b119a1cbc25d8c38902f12ec0b2857d1e3e369a325c3471c19192608398828a7b60ec5d444a38bd22262174c867040b128c10288cb0946057c25182e918c2311cbf18be50b424d5463580d30e6612ec2f5948510de34ea174c4a3040a4d542d097e305d2047434293b10ec61b5c1a3856f3042161429e8cf88b0b4ec437086d70ec65f8c34f8739275e3db415c83fb292e39dc45d84af034a19cc21e837904c22d8cb21453d927a12ec0b282fd9e3e14f2102c2fd15e6128c0af82048a771df49218d9c840b128c1028d9917f21d8c32584a3040a1d8c2b786491b321c4c08e85850a761e0446894250e81192e53d8ed903565392102c4a302be128c5fc86490e26168437c87630ade08146308c6b188e034c69d83b1102d08161028d1d181a334c0b282c908124a3c198853f0c964afa102c2050b0a05943a092ff251e192c4428b16927b34f460a8cdd13e22efc1d88693040e5bdc4064205919e231c44a886b24e224f469d8d3d040a27c2324d3b1094514ee25d86490a752fe69aa84a296a312ec37f857d07624c9c40bca2510e22254392854c8a7712ec29d8d3b0ca6205c5fc48138ee6) (ReplayFast.packedGroup 6 0x11b412b934301a629bc62b404d809a314462f855d0b1e5b8ca49855328ae0e9c61a81730566318a026c2c90e6e160c1df84b30d0a0d3c2b08b0b28ae0e243aa8c6d0a3a5344069869d00990d3e2c1834f186e100c083974310aa213c41b884b28b20ec40698c37164a3abc1058681085e31b4244952a869f15742c785532c020d3a1dfcc530aba163c2a9949302e6043c1a7c1d32de217b2164cc41188a15742c796e30aa6524ca2b83a702e630c462482b3821e570a13ac409080e30c2058c2e911e202c20cac1690e6a305c49e8c0a801f2eb4600800f1a0902c601a82e901620acc13a819519b633fc69292d10fbe5e2c083886f10a61fd42698723099106561328195068e0b240b284090da20b3639a86488593289c3428d3f199205a47b683fb0626306a13ac0b105660b3408182c904ea074c50181f70d0a34fc15c8cc9069e302a164c1d313ca0b245ff434f9eda0fec72b8323095a01c2166c0b105660b0c16681070e6a0d3c1d6c51d3106373ca7e8eba869f0d1c16182cd075a0d3c2c184b3020e1c1439a868519923db418c95d10b9653ac6e9948a875b1c140b28f36869f27343428d3f19922fdc7b683fb062712b45ea42cd868e1c14166881705a727a43428d3f199207dc7b6825117f23002166c1d3138e2c5c164c6850572332472b8bf91ed90ace058858f0aba074c4628cc884cb3424667815d868e17ba081ccc3052a3342058c2650162040c5de8bc702c22ed2081c10302ba086413ad807096a05941a382c30df6195210cc1d3176e07dc37d8b8104321584a1584a70dae1b7c2f3883b0aa9086616183470966147439a8b9b0c921fe454685eb03d62f046cf8bc282bb0a545d14103975a0d1c10c40b184ca040c0ae80b10ac2494ca2b8343032a097c13a81652f1621d49a8983a84eb35145b487550586041c0fa867b011e257a058c15d04be09d434d83470566059405882c32d8d0ace96887351a4a32c428e84331a8a0d1c32487f90bd607ac6cf8d4884eb05740caccdb19ca058637f87de82bb333c67f8d092a1a059444288750f024d440ae8c9f24a60d0c37f8f1e82bb34240b28ccf0d36097c39a95411a2a4a1c1a1983a820709940ae856124a6515c1a1836104be06540b08e3302062d64c328d1e832b09d40ca82958df61f7a0cac36119be61945a1416186c21bec14a816519ee55a45a7415d84ca074c1a383610df60acc164810302ba056c706856f036a0344189415d86c2097c1978195101e32843dd8107032e025c5ac41038df607dc1b084b317ca160c28e870302c2057446d88d910a6217cbee97432f0a5164bdf9323059a040c1d68a0a85930d8412f82c9020e22b4bab974285933344bb88c88856709d414a816519ee160c325429586c20cbc5f2935119ee2384656427586c233141a78cc284cb163c2ae81d30bc233a4697940884332e8437d8817175502c60588caa842f059420386d12dad044e2f490fa81631bfc6488817196100d617480350d560b24058803505d2321c132971d187a02dc63387050b2e074c6658b2d30a6056c04b811301ea09d432b86290432316c1d584890936085c25984db00d605244e2929f06ea0aacb68834304aa5cdc3ec87dd10be1eec41c82b284eb269463886e9097615fc475980517cd099616480b105d200d42cb8265092a0b52132c1d3190e2e5434c859704ca034c24f82750bc62fa4596856b06c6081c12b87ff0e86029c1d582950fc61862132cc5b187a127ca958c7f25122cb2130c7050afe0dea058c2e901621aac01a40b1806a0ba413280b08433195c1e28049199624e4130821884cb127c05b8597263218a420b841b03a6332c3748d92838b099410b40b185d200d424f82c901620b4c21681c485a70ba40e980b105d200d4164859705a6178c676856a862706cc93d89e285a7165c23f86a70b2e0b4cb94942709320852058c2e9006a0b2418981d3038a2fb427584190b2e11fc05887ff0e860f3c05a94f10bca53f444395b9004a055c29988e2816307145f684eb0832165c23f86a70a1611f405a80b1078a0efc2518021089e53c42f295b92c5e055c2cb850b0a660d6c2424533814e1a640ad80df27ba0d0c1558d73065d113e2ad95a3281e113a189c2e903a60ba401a93ab0b2e0c4c69384190b2e1a843a19693110e58dcb7e4313883211fc353871728c2142c23e812102ae02d41e28313094513ae9bc8eb889b706dc58781b4894724e44714215877e2f5410a42d385a62f6c13a8bec85a7097c13a84db085a34e46178eb909460b4a216c1f70859136ea198d4a8987059469c8cc10dfe12ec69584b71e3d128e407878102ca307c6958cc0885b30446178b8718320d841a7c16511390b2617480350d560ba401a8767059231a462e84b3093e165c0e985e5165e1464a7188cd10a64982164c767006a0ba424f859703a609d42f2865905aa15ac3a1862907de14cc5d481571dc219f41a78741119e1f6c164895326964f72164c34f085a0b24a1b80eb16ad10b61a78b1d132a03aa1e7c5970ab647aa16acd9d2dea4f9ca9593f50d5909d624f859703a617949a48d2704ea36746a983ef05aa5bf213ac49f0b2e074c2f28d270cb211fc350856b11461d0c1f795b92dfa09d4b1b83ce8797096c3c19736856713ac0cb84cf085909d638b8323079657049368215082e)))) (q (q (ReplayFast.packedGroup 6 0x148c392872929660bc41d782770732065c40e81630ee1045608a86810cf632a469884a72a5633f49f98992822b095c2048733022a1b343679241195904562048733264e0cb443886cb24b9028e174803504120a8438284bb121e14e49b08327022a102469d832d10e221bc3c08837112a1fd442f80a316220d4430a860f04322e7425381492a562e1c0df8bd284330d444b0895d0fea1ccc04b8be7091254ac5e981bf2a8216441c7836504b209741638812814734ec4378871112a21049d687810e0a12ec19684090e660d8c10c828b054a028c1a1807f05020d4458d428186a20a02145cd3b10e2102439984a702922c6c61593432a56309a0a4c2cf0292011c02493e3148a600430d96c282930a540a48d1681471c1425d832d1a7621c4420889504320d8c3ed84090e660a940518b1b1856095c9a18be72e6e1a746138489055625ca051c733081234ec438870509760cb41b18841112a086415293ad0f0221bc40a80a305160a064a28280851734ec43888410fb61c1425d832d04ae025c3f097371b1236341558283050e17249ee8d6f2972361418484e31ac90a0616784090e662de410b87170b5a20ec33c95410b2209541458281261252e4234929b075659fc31786390bfe17f423782e108523ba2152cbf1167626f465e82cf2686085c65c4115822a33340a4c107029104564ec89dd03a61ccc3298407081a102c64784a7199a041cba19883109e0b1c16082c510961dc43b997bf108a1e9c2468115025e04cc0889006854300d4152820905d21d9c15082c916c2528446793ad106e27ec15c8cab012e55742448f6d0d8e1a0c31785871a650b2669d878111a227eca50945b16790a860e9826319b62d2c25d94a1118e21ac35189fb0572332464882a127225c8caa4856f2a510a96104803505d21d9c1b887330e7a074c1528cdb177a2d84204867f2942095c46788c70fa6368c9a1886b0d9e34dc69993270a821a74341817d0ade056c83c81b4854b0a9469d886f0f02214c46894a1307e2d5a152cb4b29422334429983f199d08661d8853c841300d41748209038a08644fd81d316ce053c6578d070ad6043c39596f100c908660e28d4b1a461c1467193f7178a086460c83630e0623646839519020e4ad46e295d10636398a10cc1c51a4608646a58ce326c2288c1678d072a32041c28e82951a8e0ec4a589458852b1c5c030869d08de293a10ccbc503a6352c3828ce327ee54642b5821918320d8c16087031d22514210cc56b1a0e32bc167881501462d9c395927b2c0257440d7930905320de210bc71708e654ac41d892e841300d41748767038a3494684810716d2538c46688532e8507162c784a883230d445be416189d2346c0a4c51d1c89019605180a527ea006c40a8065146102de1a88b5e81631aa41524035809a057c0b0804d006a0ba40c880b1029231a2058c2e9006a01340b0819101622c8c61a86850d42609440282ab18a2127c04b86810e62165c0e980b70cb217945c6855d29fa1a6412b810706a2317cb9b8d61080e55e20c8c59703a650d20a4cc3f18ba2cbc05b8b9704ae2014083835105565d0cc149736816f1abc05b85970e6e074c66581c530a6136c4cb8a3d01ea05242f083750aba372a058c2e9006a01340b0859708b2074ca1a849f0d0a1a8440291810cb21794c1280b105765aac1fe96570aba1464a7e84d7025e052c0c88217012e086425d857f17ce3c0c7a88f2b1df2033407482091ec90866629810707363be210bcb25164215fc203834e832300b461b8c33130e15fc08390431366417c4eb831d18b10586026815f009a00d417481910b2e074ca1a849f0d0a1a8440286591eda1794c12851929fa085c1a38219096a05844c097528433059464f8cff058634ac25d86ff0ca9085e14a81f70432324c5a68bab06961a0410b421985761a140b285390e6e15fc4508e990a4a21d416483430e8e4d4443b832f16fd05860b08caa83230b4c1d387350b2e074ca1a849f0d0a1a844028f6d0bca120c15594fd032234946588b69012e041c6b086488323086412f83610df60efc1a581912e6e201c3eb4191994212cc0c843bf96b212cc1a38191820e37140c842d3874e34242cb81d3286a0b4c5a78c95100a2eb41a5825b0d02025c1558361196e22b21d3c5970aba1064342846a8593008c26342b3a51235120ccc169183502c66979446809b0ba447880b1006a0ba40268c4f18d231740cc8c730afa0efc9e6419998ba15742c796e32926154ca2b83a7187e05cc1598c80809b02c401a82e9009a0b2425a8199188610242c0980710e221bc9d688530fea041ca6d8e45071a1c9439483c518c6161c59143c58dea4a1ca6a85b683330ba401a80b1009a0b240cc9807077f29ec43743ad8552034a0ccc57f0e6226344c4851d077e1584929945706861d54083808f1c8a5d0c1d6840d0816213c42c82c5058e0b043b9884b0f7a1e9cbdf8199026604521dfc51d0afe09d41a7c1071c890b2602686fb18a231042bf84bb05921584a2b8c570ac2515c3aa84a703a6179c28c8d2f29a2027ca3c80d3082a24aa164c697097615fc3988c3326b621c44378781112a217c16486df0dea315caa094c10b22034c4cd84631716095c59042c9897615fc9ad88710fb6102434b86850e621d341a18b210d022f9c2448f6d1716) (ReplayFast.packedGroup 6 0x7ae032807f01460a2c2d8852d03d6157c20982c728361b7492a967d0c2e5c0c1a5d06f225606347bd42c7ac02043c262925483d7019403f81eb0ed632420f5c065014601fc14582c729f221643fd876b0dfe12cc627873505860d1c3248a8d29ba17ac67781eb1b3e33ca163c76b199d0a2e28d8efa816b028c1ac932f00fe16c4296809d0af2019405a85af198a146c83840b58c9a028a03fc07f006a232c051407f806a0ba4051828124a64a1c05a807f0e6610240e9809d06ee1a5c1558d3b10e221bc3c087db10a61a149778255307e065c599828b1931065eaa085ad06a25cda03fc0b501460a0494382e924a600d410c81970e621c1434b858303a60dd41bb932100fe4cbc18c82ab090a14942e585c903561a1497782550cd61afc31782c70a3a041c1a58f8908ba41a2163cc9508060b1a1a5c51d28b2546c39642c7969e340c145c351076902d60518281250e0ba492980350432019414a81d306ee01fc99782ab090a056c05a88a1051621c41a887db0d0a4bbc12a973727f6323205acb43198a322c9448cde814702d4032834b07360b1c9aa80a30b42348c2b98d350bd61bf4bf18c11058233f41d3c97d27990e6e051876d19b10d2e05a806501460d2c1639355073634ec437885310be53e42658d1687374d54051839b0a3e1684bf18d4718e230641a3831b074e16343178631178a53246a1439ba6aa15dc6cc8d470dfe0e6a1d3c6ff0a9a5154396439b87620acc683434b816a019405182c726aa33c42f587090736313439a82c306950e6e9aa8cf10e1217ac0518d9919c61cccbf18bfb05820d2a163c0650eda028a05ac065014602d403280a30ed60b1a1a7c2b927bd0b1e1a78065058d0e66201848b0e6a1a6c12f94a52c0a20cc43e92670306171a163c0a319ea15dc37f8191058e18bc3938e8929f20acc42c83ab07621fec6ae8e012cfe1c5c61742c781463bc467a85770a3e1bfc74494f90566215442b83b1275a22fc6ae85870e5a356c18d8637185e028c67a85770d3a1c5c31283ab058d0d3e03280a31d1253e442988cd29423bc21a5c8e719990bf662e8c730a36169a163c2b31a350b16461933b16f50acea7c94af24ed01960af8064854b0d1c159416186960e6a08ac63d0d810196032811502c20a943b5827706a202746348d25074e0b0c12d816506620b1467f97e1101d0a9608a876b022a16c4032852d0b46524c254827706a21cdc50d8cab19fe3b3404b8a190d120b2213bc76b16c1058608a876b054a0d4413b80650e6e04542d88371013a1bfc0b09337092e4f846a9969705760af4296825528f224cc3be973b07ee4cd44bb91f30e8e0da44ed831b058e1cd41598d091a8a1924ade85eb1a910b1e24b840f19022facade812124860c3404289f482c3019408a8277054a0d4404e86ff0d0a1a8428f85b1304a058429685651ef50a9613b8065022a1dac04e838f16d20bf4597427780ca04542d885a3095214b4163876b06a2168ca4984a908321cdc1b8851f0d421a14152846b0ce609541648097193e30fc25994f90ff20d9442a81f504ee17ac73e87db197632fc3a38a6e8593058c35097ad1efa3bac2de849d1e4e0db44bc89770d82041c31f8108858f0454a9d876b0b46524c1c78b57167a2cbc37f84b30ff21cd4161864903d62a342f585ad1b3e2dea032c11500ca02d63b5876d1a71019608a8ef10b620d4405a806505121dac3b682c71a950a269f082bd266e1cf44aa82c92d2d019605a811500ca1dac3b6834e80cb02d408a8ef106a253cc032876b0b6215a43b68cc11a962f6c04b889f0d02095c7b18d8910e21f6c4b682892e6d02d608a85a309520d6c3b58115016a168c0b18ef106a2147c3b68399198216f42dc80971e423d5cb268f58874f0d446558c691a4a0e6e161825b12e9085665085271a3d02d62d18163083220a415286a109521cec34384971b3a4f9cbeb85570a765bd433980b5042a52ac31b87ef0c4e18221ccc5a3022a16c429691f682c305841598b2f012e30fa159c4bb05860594159438f868e194217ec4bb0ae2059437f82fc86cb1cd43248c9e869f321c2618d4a85e3467489f82e720650b8616188e680cb5bc4a7b806485ab0d441a3835516590b4e12d8b08859351e42b3973a858f321c5be82c304b6059419893572bc105860b08b6883230d540c842c5892e0b52159c6552bc10a960218049090d0a865e38d49040e306a14accef19222d2c9448cce85172cc459f8b41080e1474083857f1c890a0605b83590069097609c81c68433163c46b421788124d0a104d041220606347a7411585d202dc08a8034832f2da465882b31a1104562cb81d3013a0d6410d932f00fe04520b1c6a127ea4f9c2414161812e32c20a4c5eb0d2a25b208ac5250eb2037a05bc0a3006a0ba40e2859703a6127c32c82d50ad5028e17488f1006a0ba410482a10146045467a8d390afa02da08ac2a1041214e49b0803501460ba405bc53913f615ac0a781d31db233249fa943d0bda06ac14740a3854208240518d3919ea15f4204816081470a841048539006a0ba49b0890f014633645dd80b716be04541b18c11059e052425a8cfc829304541b18c110df6095c2048a1714222854399932710e221bc43a88952686214c3fa87bd1a62085c69a85eb1b46531451482c7058a33f40838e4529b6)) (q (ReplayFast.packedGroup 6 0x12d4399937088eb355c4e58e591e464dca102c50509fe081220bd557082d028606d80a0815304ac38c8293077e11d42ce80a90045138e9b78e2682072f2c17c82f72115028608180a089c33f648da909b1aaa465226bcb7312424242269d07503263dfa263cba50af62efc2c08bce898b2ebc1b18c02827704ec09f8d7c8277440c09d900a89873cb463a911a882f14441e886f1123909a619d86e525e609a419e95a90372105c05c42399d4a11246ba823914da024403a8f1481273a942248d751e32024a251d54508a623f4984449ba8f24d7224ccfdd203e0bfc81c44978dfa30b224ac59f249a4b8c6d881b8891b1c545a287cd0c7625da13bc28304ed121ebf9965089074b8c725866088ff4fd414f446d8e3211d2231c12b035d113e38a83cc871f1cf4bef4137962a04da1a3d0e321d608ac87242cb859644743bd87a5068e0e3ca1c435595e606441aa93ee886746cc91284d50af510bea4c9609258e5982216d02f031a3d12162c2c51e35106e8cd8f4e882f56c40ec8416878756a452192f307865a8a20bc027121a312a207d04b22a646fa205c50f0092245a1e8c6d70dba1442049d07b1f3243046aa90b880070d2c0498c83180e000c75341f990f6009c0fc96728307435c88b81831ec5081e08e89eb13de081a1e7c12b036d0f16a4c9660877f04ac38c886285a75bfc095871905a504de58c8a63026e3f6a1d7d40f1ad10d1e1a38ffe871f0e3c7368283114a420a1c7d07d114a3ff20c0c1811dea060c7fa4181831a060478942c5858a3b9c0c18fe8858b06340c08f06830b06141624387a56e0e3c2288069070d0e6e1138225003a019c05c4399877a2782169d4d305f90b369c6810882bb1c6416640b5816a057478582d30af608fc14389b0871f5f446f2845086cb0d444a941eb8e324b6c16686f103d50b8676e82e11f4d0d1e4528eff031a41fa0c7c18f22190bf63748917024e05fa171c5f31bd50b860c68f8885a7057405a8e9f0af50b36095950725b50b1e8678f59030e4122162cc7722150ace6fe8e0e854b016402b832485171dac1c740fd86b62f4407e408d811a009a140ca4d202e0b8c81c4277850e3eca0f1c9c103c62d8a132c5a90b2a1c6409492db05a2274437888e908a25fcc28992b71b860faa10ad0a31f42441c3d0910883f7092c0fd420baab618820c7d049031a3d620c2c20b030a063c7f9420ba14e062480340f98be65a6c07c8549128620ac440420787ca1e2a08fc111021e53f408f420587e21ed20f5c517032f52644a84195a2de3eea0aed0d3209a061c7ae410381b63c12078c5672e9a3d6c0c390d0816b40ac79f81872179028eab3824b0d16288203fc1f50cf609f2032c4b327f1013638484e0801f028c05a82050502494c032804d0d0a1d3436f9249250e01fc007809d03a623bcad8873106ee4bbc997815b04020aac12a80df0eae1d640788103080e14fc4388781106e1f6c0cb8cc31682082c66a410399262cd49288ca481e308545ac40b5814603c4bf185b10d0a003c03293550b424ec4b6f86d7068660842c288cb016a16c40818c5118be4e342d341038586040c0b28a7710ea4d44916983905a5040e5db8c0b1cbe3482078c0a300ca003c07881eb02ba336c0818c4282bb16c43b58cff1d9a169c69240f1814616c4296864d01e2104c2af82c728361b7492a967d0c2e5c0c3b58ecd069503c6007806501e21dac66d40f181460194007876b19fe31a413b87351956100c2d88a190d024cec12d82a510665db469b40b5998633446218cd70dfa1f7a03fc0a300ca081410c804c80c3096c39a976c801f028c0309355119601fc2d880b500ca147c2d097e327621d8c342869f2dbe1b5c37083433042161429680f10912109c1b6836913b60c6c0078bdf0b4e2f8a007c15d032a003a078c5b10aca14b434f86852fc61bfc28f88cb0aee1cdc07896b5086a19cc9e0820701a60ec44ac82b318a5081e37f851f0e6a0b0c0ae82650bd60ec447391931802081c5d642659a0a05a460b40f18d3e1a1439b84272e221a7c34288cb0e6e109c7ba836d224a06340c1801301e227ca030c0a300fe07ac03f80b50b62019403085af0a5a15dc28f86ff1d7e3b0c3b582fd05c20992030c0a300fe02d42d880650516018415282c529f2215441b83470ed60b321a3caa5267616b2166ccbb187e17a41b242c58ed60422152c69d0d0a18dca9586f529060fcc3034061814601fc2d8852d00ca104c2af82c72926506c03086dd24aa59f40d486172e063bb476785c306950a2e051807f0b6214b405a828b059a0a94a7c8855108220dc3b582c5197d0b36209855f058e506c36e92552cfa185cb8182a50a360d2a152c76b1a310a2e051807f016a0ec4145851f0e1215dc1d882b3054a1dac62e42a58e1215dc1d882b30bd60a9434293af0ed618bcb4f8c9e854b0b0c1a382a50ed62d5c5da868107310a9664f864b17310a2e051807f0b6214b434280650826157c163949328360f4436e92552cfa06a430b970318f63b3a05ac0a3016a4d54465807f00ca0a2c25d87330dfe0a9462080d329f217ac42795632fc62f72145d35511961d8c2d28ce1188a33142f582cc816b019403f80b5014607ac37f876b199e1f7c62741eb8ed6027205ac0b500fe16c4032852d051607ac26e85af198a31147618ebf0c91) (q (ReplayFast.packedGroup 6 0x6d40d7859f24f63752046c2ad12a61dac076402d80420aec0079595036a25bc0d7837509ee1f3c091927b0a021424764802d0e6e23bc15686172baa1d1c37982d9282230742df85c50a2900b64b780210576003c0d781231d920af403881b50a0e049c27b83752b2a0d6ca92895511d200b41ce808c805b1cf434397110d660ffc22386171a1d0086007837903a6072c0e7852500421a1406281a5034202043a5802d0ac903b65f98beb02c2306a016c0210d0a003c1bc81d3039603140d281a101021d2c02181cf27c207ac01680ed094a279c4e493af073503b67b6850a805b003c1bc8217004256540e988ef039e03140d081cb034a07ac15693e12c06010c9fa83730d0a1d1c2438e17005a12946eb8ec90a1e56b4aa88147079a080413f837d01fe1dac08481070a423bd480d8fe1204a3fd481f807703b603b417c8778818b0de406294f701fa580c11c40fd818a003c1bc81d3039e14942b240f38ed62c745898b7b06361c2a062c00f06f2008434281cf0396031407e80f33042515c36f92db0126142c012801d094a59544e483a51a9e58b207ecd3f076e12944e440f386f20084b01800f01e604a4062804725b60b4447481cf0256072c0e981eb0ade0dcc1a188ef0d0a06ecaca80fd04ca122421e84a51bae07f44e4810d190a047437d8c550c962eba086c00f25b61bc415f9595001e1dac08488b10b8e21fc3fa8107021a53aa07ed479088624acb8586c681e7003c1bc80210d0a03cc69f86a3091a39da079c379039e008434280c501e623bc78683730e8e072c285843d094a375c2db89c901f90436393907281ff3adcacf85b520a6061c86a40fd801e56540e982ad2c0603f44a9876b0212041c290901b1dea09c481740fd9a52267a079c49b0886142a062c3790042580c007873703a6073c0e587cf01e660841c494570c6608e4a3c9655018a007c00e820104a6596c358971881e7003c1bc8021053e580c9f08373068623bc0e981cf0a4a072caca82ad01e656a407e80ff12a61dac4ca810d0c5e5b0431e857102123a7c0838a091709043614f86c71bae4774291857081ff0a7c75b85232e6503f60078379004203cc0dc959503a623bc15683730e8e0a7cb0193e10e6e073c29281cb09b259542218447003a0b64363842716c607ecb6086650a0603f43b58109020e14848318f891fea10cc3d0905a81fb0ab414f800f09b2154c2a640f38042003caca837903a623bcb0181cb034603cc156829f01fe03f474f8a3914761ca4393828d00665b048b840ff853e5ccc74f80fd8ed62ed45c4810706361262079c37903460084007959503a623bc15683730e8e0a7c10b960327c20d0c39b81cb2caa110c223801d0d8e2d8c100862f040a5b0407989530ed604244ca81070a42282481784d5170903ce00784d90a361532059d30f010351ec1e8402186f2073c0e581d3001e0dcc0408043034a0684079802101fe0d6c1499525021a5bcc05986e50de203f42058517077214da086c22728ba2d14c0a84af0d8d03fe1b98687029d03ce007837903a6073c0408043034206941b983430af6072caca8217069e53c41ad80f3061a2754b868ea50eb22484617876d184503cea92830d01fe0434079930906ce07ec31e843f0a7a112420d84e992424ff46104449a2ba46b41388f62887f0c3429d8ef0869f003c10b93e1069e0d6c34381a1034a010c0e581d30daa128c0a384a50a6e143a1a7c47f01a102061b9800f06f2073c0408803087e003c1bc81cb010200842bd823880430dcc086802101e6198c334414f86b60a4ca9286d5012500860868021029e0d3a11cc2392e1910fe24d835b28f21cf41499525018a1a74113432b9a1e02b6007959506563a22010c10d004203cc96d809389d2087a040c57b001e0de4aca829f010211642d493e70b1a06e424e927b04da208c11481631d4a11246ba89d50eb229b40568b9f012e3c52040c29f0af6003c1bc81d3039e1494aca8081012606e493d89d504da131a0f1c6632771024e1bc857b0102068cb0180932e190206007837906e615ec0e981cf0a4a072caca80812b5206e4093835b0e7a54946c0895529ee51e4b2a88e9018a1a1c0f1807304a61ac4226933504520a7c13684c70f2e46d2129c2530d8d085e34e848d294502061bc94f7001e56541bc81d3039e14942bd856f0346168c39e8d810dde59540408015057e072c343947303c6085c358825384a63b2210bc687001e56541bc81d3039e14942bd837306860c340e586c7089a18bc31e838d087e0a7c136853d042e2f2221fc30d001e56542a48ef083c71b7c6d781e3087e1b1a2d1c30d053e09b42a184748b1b1a8463786c48b0b47e47e684c68af7003c1bc81d31b5115c6b998f171476131c2da8555851a45c22a9c8a7098e16e4582801105ce456210bd3f718421d9ca718d41179e33ac6a88217119d15368d391a9217e3ef43d091a48a931dac3b68d5b1d0e30ba2a1c76b0eda2f6a29ecb710ece2dba29dc76b0eda30bc6ae8d5b05822db2299cf61235609c48ad451b8a3647147e391c3218e1e848e34527a05a4664173913a8a4b55c4971924d1c6254246a745239d3e131a28dc51b05ce3ebc8448d552269146e7ef8f871aaa408a23ac9af08e9142e36286c70d3a2442275c9b7055913a62dd82268543265408482a117de) (ReplayFast.packedGroup 6 0x2fc2b28173097a56541568343033a582c39b850f0a2201241c186e50dc21c5473b80fd00de56b404681290262254c3b58e9b0212025c29082c882633c942da90951fa247248c68d55235504a615684af0252254c3b58e9b052a0424083809709163bca094cf250b6a16e4904411b8d8e1b0435084ae811b1a149e0808d0a1503f602481cf039622d44bb83ed0d8d02fe34280810e96067459393e7004603e424380bf1c2e375c28740f98d0a1cdc38a869d05c603e205fc487079a129470b40ab805a006400780ab01fa012427c84f107de02fc15d82b911ea24045158375036e1a8423b847b06b639e41c78af50d061bda07ec02d001e02fc15c82bd01fa074cb5e86590e8636742b540fd817e0064b5282bd057202aca47802d001e136407e819d06ea04c42ce835b1b3a0c9c0bc85651e5e4fb41048c830eb20be408d40fd817e0064b5282bd015600b400781b7039603f42b68129097a31f495789cf2d82513a094c02d036e02ac05f836d00325a94a47800f039603f42b6879f2b2a14dcb60805b07ea3c44c27933f081e0d5426940fd8d0e03f42b3854b1bae5fcc22840fd9ab214da05fc0ab06f24f7473596688157003c01680192c02056428780ab03a602fc2b69595065502fe007802d0a1e0064b0081590156073c0248687017e0aec1f588b51d925a0c71e40bf805a0064007850f2c020564055819d27ce1a1c0e9804902ba56549ef81791db2159c05f850b12b616ec76440bf84da131c27091de815701241bc82b90b3a0ef447a402d8032003caca84d90b3e16542d481a90356067c5a9837906ea0af40558359017e00b4a4793a5139e1594c108d790dbe4b6c1568c0716b6171422e84b081e70dd41ac82ac805b00640cf800f0b3e00b405f8b530b2a15941048729069502fe007859f0032067c1ba80ab06b2008c37486850e6e0de415e82b905762d4c0d581a92c0203cc05f84f501fa087c110869d11a503f600780190356067c05f84f509de06a45a9837905760af4055960101e6167c1ba83590dd21cdc15c85952b2a1f3c1568ea3021a258c3a386f50412356432080fc821b1dac1b840bf803206a4007819f06f20aec15e80ab2c02167c1ba83590dd21a1415c85952b2a05644d1805b168a129423682ad0c2e1d1ca9680130ed6041c08440ab8032067c1bc82bd05720aec1ba8b53035606a400785a90b2a167c1ad8293021a200c11f9295043e1c545a2869d004a090409780ab0a8e12bc210838f0d7259fc2798617025202fc0e387c30db2452c84891e129d2476a094d12b0e4a44c2086c00f0032067c1ba837906b60a4c15c8b53035606a42ca802d0156151c9f68209180e3a9c490828d170e1db45c140ab8156003c2ca95951a1d03ce343804909e605641f588b51d9238f2055c02d0032067c1ba837906b62d4c00785950b3e02ac07986bd2cca082407ec727167103ce34383350e7a2e3c2ab838f0d7e4accb328411282a115a056c5c3031a27b2055c02d003206a40cf837506f20d6c19b873d001e02ac07795ab086a02b2055c19f0b2a599430b40a18ac22c32046c6850e6e1d1c41584cd0ce60894350806f00ce12ba043c5ad132203ca016d6010031008601183cc8033003c01082bb05720af400c804327ea36d4016836d03a6072c0d281a112ee09a45a2960308da04a4342928727b24c3c2b296f50f3e3b241c3402d8042006402182bb001e00b42ca893f060606ca016c02100320af415c800f005a1cdc342808710060314b3c982f0d3a41e2043c02d11de008400c800f05720af46da93f52b2a1f3c04380a1058a10ec4f182f7011900b6010837505720aec007835b005a0a4ca92821e810f003c01082b9057a021c00c40a1801e1f3cab882ad010e0b1421d89e305ee1c7c3b58c0917d61f7c60d4087a4f6043cb3c8e80805b003c01080190f9e0dd49fa8043057a0ae4aca835b0e7a23244aa802d0ad20a3c864818324f659e414c80b9010e53f4ad5861709d100b6021895511921cf49fa82b90d0e0a2483c86b5171d006601082bd05720aec007802d039600640628241168a4a5438c8ef68033008401681d306da0af415c800f0032028494393d9261e4cfc2b286df0c661254971841d024e19c420f8a1c8143008400c971b001e00b43e782170396074c1b682bd05720aecaca80a1145e54946bb92f3067615a4331866b0ce21b7c378970d1d4a02ac4bb8a432a5a0ee4ab2838a81570114490814e8143003c3e79603025100660078021005a1f3c10b81d306da0ae4aca9571003223bc94382ad2c064cfc08680a11e1242c438f87290ed60b9c15090208143003caca8021005a074c3e79571003223bc08681cb05760db498786331d924a1c99f9603055a4f6405587370d0e0af4a3c80a12d2e1acc07e81a31e1e16e45ba410d85160ab207ec00f0f9e5654156828b1282040c3b582cd17fa042200cc00f004200b43e782170396074c1b682b9057603f408681292a4a4bcc19d96bf0dbe36a4aa284550d7a129476480192d75053e9c9897e828f2bcc1a88ef08253074c007959505aa3c2c73289ae821b00840169655003a5afc1b682bd1ad20b5407e800f03a636a420740fdac0600b601082bb001e00b42ca81b101db0114181893e805b008415e82b9001e00b40d780c58256048c94a8b45048100b6010800f005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1439b801906d2003c2cf80730dd206ac0d4819f0b2a16ac15680ef00061a8c73b829f15ee5fb438a95870982144a001c00f0b561654156859f00e6067c0d480ef00fa0d6c34280190b5206ac02a8369115e1cdc3748d9b0216136404982db00061d1c2b280f9010e1b8c27f876b2ea2004c09486b125c20212001c8af00064fb2043c00f0b3e01cc374807d06b61a1400c8369012616ac2ca82ad033e06a407785a90356015445787370216021c056850512c61d1c001c00319f502b63b58073035606a4007859f0dd21a1404982db033e22bc00c8d9b021616542d584d91492290436b86f90e96004c21e85b7010b04249c6810705424092009c013015a04dc042408780e606ac0d4800f0b3e1ba403e835b0d0a00641b4809305b616ac2ca82ad0b52067c02a88af0216366c017813727da20bc4d489a70e8e129421e822d01f200842db80872c862b947b388f907ba50e2042c347059501f600780190b56167c2ca85a900e6067c02a83770216037c4608567250e1ba40d4930f25e21b5c36e86df0c66144c03e930508de0f04b83407d86ca26bc0a7818e80ab1ba4011940f2d4a01f4b78970300d201546a68377121a1884272835b079a597c39b868d0d8501ce0078595003202140398293078901ce042818500e5033e0ab947a80e70064042815700e6003c2ca94fd090a0a3c653835b2fe61d1c1b4873709ee278c959827b019e0bcc72b81fd060e255c1628c1d045a0a0c6db87e90fa2123c3078e8e819f003c2ca83c50031021600c808502a60dbc1b580cf0a624bcc1288366819f0214007801906d60dbc067832101e24c3c07e86dd09c903c60078595003202141b580730b3e0c6416a80f0819f003c2d58073010a00642ca836b026206941b78153064a090c14f856f0b3e033c94382ad022e0d94163814f8ed60b3208bc28b1e15033e16a847503023c2a042c073001e16542cf85ab003204c4242828f010a0a4c152835906d2278ca92856904f61a1c4a68093058a0a0c051c543179902160398131090a020400785950b3e00641b4896f032e06b40428e57064604dc147808109b215942118ec9183a033c2df83e509c5021609880730102065c0d681370032003c2d58073090a065c0d6836904f6278c147835b0e921d1c39b8ca70b2a167c26c814f0aca0ab421a843d094a170c77e81170f5a1f540c186b10ce6028c042860d058a590c17f82830c1e123a0a7cc1d1eda053a0cbc019001e06bc2318123064a09440c1c725005901ce0c18073030b0064007859506de054ca3d4183803201ccb2a800f06d60dbc00f94f7034616a40c194030d1a1b5c36e87510a261efc0764183803201ccb2a80d9001e16541b58d6906de53dc20a8015003e054c9fa85ab05aa36a48f38687093605841908bd51d92113436383a12cb505860c089ae80e7003c00c8161030601cc1498d4d06b235a20c1d3f509ed01ce0b0813127ea003c2ca85ab003237cc09581230a0214246a68325013e08a4128824d00e60b641bb82ad03065c3c5a3898b01221c947eb41838e6e1efc3a395d50de505869fa800f0b2a167c2d5801903060a4c6a68d69035e0da4aa4856702c2343a0c1c13127ea003c2d485950b3e16ac2b784d906b60b5460787bf0ad2111c22581851eda118c23a91f30b8a0ccc10a40039906000c17f8ea683031dac3b68eb882c30a7c1368542829f16fc4d74131aba20062062c3d10e9a198c06241298e02125a010c0f90041040e3a8874d2cd60f42077c0ef2ba903ce131935c81db1b1c36283f10d3a0f32062c0c502ea56c419c86e5081503162878049082d02fe0818bcb21260bec8c140ab80465bfca6981b70a1e0bf423b83ed089d02a61e881970f3d02360bc930a8103060428a402d996a30ea00cc00f2b2a00640168081008a04ac091819b16a60de41ba82b9057a23d4054808d06b202ac27d83ed09d502ae00c808103360dd40079595005a2d4c1bc82bb05720af4022812311ea02a404683590d0a2d140628343034e49ec093812b02b602ac25e949302ee0ab405f88ab2d820fd4375942d0d7e28b499f866b0d1e07a415f80ed12a61dac14a81091d362fbc94484030d02301464040ed906217142dc9118817f26dc35e83f3093a50b48ee876b0b6a16f414a82e108ca447a055c0190102066c1ba800f2b2a00b45a9837905760ae415e8045024623d4054808d06b21a1439b927b024e04ac0bf808b011203cc05585651e5e0e24ad58dde81573b2422883f5136d023600780c50336069c93d812b06b605e404640a9857603b2046c5670bda4fb41048ea7180e1d6417b828d0aea3212040c02d001e02ac04082bb057a02340e5836d261e0f444a8879e811b020415c82bb015600b400c800f06ea06dcb7f94d30b3a02a41ac9601011a04a405f849f127d04a635086850e6e13e427883ef037a11ec1e48e79262a079c32086f50de502fe055800f2b2a0064016808105760ae42ce837506b2580405482ad0d420d0ca6996ff05561a1439b815b0f3e36743a585650a96392c23e86730d7a0954a5592e1017e254c3b58e9b0212284c64083cb185102fe4d585bd114d025e34c8290811b143c0ac8398810302ac342802d001e0de49ee81cb01021d2c0468e6b2cd5023600c837301561a1400793dd005a0de40e580810e960d640e7940f03d6) (ReplayFast.packedGroup 6 0x3167018d8b030e374205ac11d1bd902b64d88952806f00dc1ed927b1c8d00de93d8036811b199432e808d0d8102ae02d80592ac102a67038dd9001201e401895f70f0e1f54b96829c8127024c70581351bb1024e099813f1bc10246332865d0d820de4046ce410d8902263519442810f56ec73b408585763b22040c2bd0cd6198c47a863d0d7e0fccc27407d8cc60794049407b8d065be203ad5d71ad6383c0c98db280730c5c1884037ab9e387a019c30d2b66088200cc06d00de0c92009d79b0e95003e36395430d89001e1eb83e11d51000e00c800702a6000c007836b03a6073c009803710e61d3c019812b015100de003801906de074c0078003006e04ac38c8321307a05bc4bb8e6b01fa143a01bc013000e00640e9836b001e56540a9832504a252640a391f50e4a47ea009c007039e074c00c836b02a6000c0078013006e04ac38c80a9307a500c25e8564806f004c003801903a60dac0a98003001e0c94a4c8033095203142b2819b2a7e500a019c00700320dbc0a9832500de09440e781d300661a1408d4033801e565400381d3055a00640a9832529325744121803700de0dac943836f00062c9c34681030336068414f80ff2dea254c1b280b48027001c0e98019001e00e400980328073001c00c836f039e074c1b5800f2b2a00dc0a98003054a0c941288243049252646d4856d0ace066c2508177095205cc054850f053e07e416a95b7007101ce5218175004d015613b8194807305845944037800e036400c8003001e0dac0e9803700aa00e43a8868d014901560958719052660f425e84c102de5d646b681b900f6243201cc037000e00641b580d90006003c15283af0072565ca998482807300640038153064a00dc1b781d306d6003caca80d9014a0064121800308fe4f8416a93f50b0900de00380d90006003c01b812b1b5900de00394f7000e00640a9832504a20dbc22186c6806760b42b340078032001c0ab8003001e00dc01c85e300660c844ab83ce806700cc01b945700e601544608359001e565400380030bda00649f68759007204242f1963b094e34fc74d872b12a50156001801924f6042c0d94037801e00640018007006600dc39b8157007214a42ea855d0ac201d402a812b05260c84bb594d313465bfc1bb80230dd205fc486977d0e8e082a03ad4f1079e35340524039801e00640018007006e033a019c019000e055c001800f006e00ccae8803900ea178c50f895701ae090c039828f2b962304041835b0cb2353c01680b880eb015400780030032001c01b8293268d01ce9fa80398032001c0078003006e00ccae885292b2a055c1e78d4d2c7623540398039167217b49d2829f27da18ac3ac8ea704da2d6c3098bd880730064003800f00060f3c01c40738032001c0078003079e00dc01980550bc606d42538eda80ab0064003800f000600e601b80330baa58ec363403782ae0934b30812b0e320a4c0d981b729a603544a892c70c86145a019c019019e001a016c65b126d004e2178566800f000c00385e5005a003c00981a70106143c0de82b9005a004c0d38003000e179400784a1006625941ac80aa8067004c01684a1000e000c2f285e1094e00cc2b54013800600640078013006e093417a81b6806f001c001800f0032004c6a682a50bca00b40858073036e048caa483250ac608a445785b1006e015403e872500e900de01b8725007101f647c8141038e1fac157407589863eaa02ac2e12f7a135404882af00ea1fb477a8f270f8a097201cc42d21e900de7a59035031a43e2003c02d0032042c007959500e6000c01b8003001e00b40038019021601cc01c808d001e000c0168007010601540d3850f2b2a01f404083a309d5020659382ad015626da03ec019001e000c039802d0216001c1ad803981060154aca80df010200e403e4081834e0f44987407da5e2058201cc4a90acd001e0078003003200b4085959500e6001c01bcec10bda4fb43ac8c84800f006400780030026353403e8123064a01bc128824d06ee001c08d86850ad200ce254835a800f0064001800f2b2a004c03e8123064a094412686c706ee092421e8441086a182c0038359055a00b400781270032000c0098123064a09341bb8359164e05fc04483432b2a0c64495876b132a04a45f7810909da066463940078032003c001801300fa048c1928251049201ccaca802d02160934aa4829f0d8e10f42118037179a14f400388f9105e00cc01c87250aa901f600181b6805b01cc0018019001e01f404081b30e4a04ac091952f005901f60018ee480ab04ac38c8293305a0152039d3f5001e000c00c80131b2a000c0da40558dd2102a009c29308c660b416940038026003c001829300e606ac0cf8019021616542cf85ab00aa02741ac887301be1594a0186df28761dac08e84c480ab159c46093ed180e0da467d8ed9050e028a01bcef10a86001c47c85c3105e15547df4007800e2b941438036802701cc001800f0526365400c4003801e16542cf80030032055c039819f021614dcb2396c1281e0fd41fc8e6b289e0da46bf85670aca1a142284003803201f41b4835b001e167c2ca85a900e6067c0d5805500461a140018e570646004c2b294570e961b7436f84e5260a03b41f6932d14e60f32009c0e51346016c25286c71cc2385a001c07d06b6)) (q (ReplayFast.packedGroup 6 0x16c00485370083001c01ac003006900ee3b68914806b11840558049008a17c42f9890b1232246c3188de88013001c00485610006045a004c0070092011437086650dda0024b4080350baa10143b280c3142d00d600380090dda1b84b40805700b65032004c00700b6172c73c400780d2002400380350cba1b6c01d806d00820534494874d0ad202146d0404180da00ec04680690012001c01a8da10f7e57bc6d080e32a421ff402083ed00d501b6034836900760234af7403b811a01a400380350dc2199433686ed0dde197436d86bd1c5a1d941f8850d08fa00ec3a6806b0b820dbc49489550572200c26e8e95061e0582035c6e10dda01b201dc03b00d35adc0358009012205340348007006a1b8437785f10bee579c03a96a90ec20dc44aa836b1006047c00180e5061e27dc6c88e5d04e2363a046c009000e00d437086ed0a5a586c1f7927b0a2d01aeb5b80350ace199432e86c50c3e01ac034c007001219b437680da80130024034836f2c3a0462034d6b700d217dc2f895e7011a5892034c6650cba1b0401a80930cca001c370876506e21bbcb73808d0c8e0d640018dc1061e01a43b589ae812725541ad40758f7e5b9a004c65d0db600243a68093001200d400380750cca1b843b280fe80130244b0e80d5006a001c04980cf0cca197415d86bf0572200c6e680d72bde22ac0a5800901be06dc6f8813f1d0a39a206bc6650dc21d9406b837081ab0da404840cf80f20e3437086650cda1bb42f98e7b0d7a38b42e0855707e204746868dbf0a1a11f4acc8cf90762331a049c091000e00d4332865d0f7e4fd427e86bf0dc21bb473d94870b8201b628682e880d317c43b58aef14c26194550404180f217c407881310b863b146c385fb1c6d001e003865d0db61d340834007800e0db40208069009e39a400381372c3a000c03c803106d20aec15c88031b9a57bc455812f02960024999809280d33684020c007006a39ec03481a31bc60102034c0070cba1b6c06c874d1c5a01b403486bd1cf600d433786ef2baa0354077833f2d4e033c09940d5acca035443340d9800e00ee35e8e7b006a000c1b695d510cd001eb5b803b020e00d4b5486e10cca19743628bb10f7e001c0d193b1008303e408682e8800f1b8406c811b0be2023402086650cba1b1402780070c8e384c2fb95e701da000c03c803106b249ecae98d9126665c4a083c03500061b84332875f01ff28141b840ef806a571c2ab854681b34ec41b8403bad6e00ec1fe9561006a526201dc6650cba1b0400186650cba1b143df803b033e051a01dc6650cba1b14027811b01fe199432e86c50c3e092c1148647011a01e401880071c2637c401d95e32a3e0ac4b7785c305ce38da01ac0350baa036435e80e301de12ac3fe95ee81df00d406c86bd0baa17642d885f10cba17dc07f9181054e001c09b80ef05760ae40ff8dcd020e5a8403a803b01e1041e07f80d50076386c3928e2481df036401a86bd0baa0da4af740d9806a197433280d90d8212acab0806b0221036e94d855881b300d42ea85d900f200c4332865d01fe12ac3608a4f2796023425695610c8e0a9c114824b000e384c052811b0f121f0401a85d50bb203fc2d8800302a5035e5008759278900d601a865d0cca035c73d86be81af00d4332865d0f5d030e3b38370807701e4018800b272900d632e86db018600d43cc874c806b035c061865d0db61d342f280d90ac21b84332803b0ebe0dc4b73961d06b20da40d495d3006a06ac4cb87451b8e0d841b18a80807703fc32e86db0e9a17942d886e10cca17cc2fa8ca72dce587406d835906d237c43af8dc70b2e16541e981ad001601e4018838d120a04944fe803b16ca0c746fd40db8cba1b6c3a68ca72dce587407f81030b621b8433286ed0dde1b9c00489070536037c1b481071be2574c6d08df70ebe042c6e38e4306e258cc1b1874481b31584b8d96e68187074c0a180c301af199432e86bf0a5e01b408840c381ae16c40b783db01aa03fc08185f10bee5b9ca918da12c4a14bc036824f0f52036c2f885f72a46199432e88b5026e4fd4c12842301b2002c70c80c31b2d03660b980ef03921f0c416849301b105ce03c803100a64e5442684931c3105be06b86650be219742fb96e72a46589435f852f00da093c2f986e10dde19742fb83251eda00e20a9c1c91be1035e06b81438aae053a06bc6650cba035c0a1414f8bca163c2b540eb869a03aa0a3c6e10dce06940d18b1e8153396c72682851b55024e73481470126382c0548e04828f051c11e82311c7d051e73a822f1c9d04fe03c8031027d045e03c85f1022d04fe9998139027e36f20a1c66f0dde19a209bc03b0536384a09ac22f045a3942078c0790be203c2099c079071a19b432e8451156631e4b9541318b8639fa08dc00b1c12031c6b54117923224241ca8902800f001c03c410b9bb608ac6ee410780f200c43c293950f2238646fa966d1ad503be702822b1c0d03b60768e29046638aa020c0ef1bfe386a01dc04100763692081c07907be0f8475940ff8f46588207ed4f1090103e637086ed13a503c67028e0f1ad617ec71240ef8286050470540ed9c523942072ce3b0eb238ba06fc03f007a377206cce49045638d206bd6a50d89035677796111bea06246d940cf9bfa0acc6b5818b1be900d62d885950069) (q (ReplayFast.packedGroup 6 0x26641b0874480fb2bb4545807d03ee2a7a03ec73101c62b045668ab10d0a505c1ac8a5f15ce2bc497786810bd207c43a282552c5500864788003005215842ae80d5018e165403e80290aba158400180d501ca039c06380d10b2a179425584ad096a038c34286fb00f236e42c0832d06be0d849b68745151e1a8c05a86f5004103462ca85e5091212d40718a9704ea2a6437d85810d2e601c196936d10e22a8c420807d08ce11a454083ab014e01d43ae82b9010d031e07280e7096a038c06886fb018e03a40768aab155e14745a8832d000e2adc1b083ab24661d12076c6fb01a21a1491e878111be12fc3a280cf9992033c7b640e98df612d403c806d1b7248f4196886f06be214cc078b5129522a3c548838d2475031e0258a97153a603c28e8aa323c6031c1c683ac81cf038c54d80db01be1bec55e8685159612ec1968b5106c22b4c3a292332db60eec66483131ed903960718abb15ae3a2c06f8ac915c6360c37f94630a3a2bec8f180070dea0e341d882a915fd038e24f93aa81bf165403e407980f22a5a06dca9b03ee2a1a06ac0290ac2035402dc2cf0d0a505c1ac86672ae60ddc92f81d925f2016cab2867105760af436e892f071622d435f40d58052000c2b0809d01aa0366541835911de0ddc1ba930f15e2056c15d83250e8a01d4a34889d155d0356014800301a9035e4ff851d097221ba06ac4070df6505c1ac88ef06ee0dd49878af102b60aec192874528d21a64068853f10e21e049d688df0eb601d45438a5303e22a3a068c56f054626e2002c4b5000a0dea05ac6a30366048c15b811480431a1439b80b50042049c28740cf895a12ac5ea40498dea1c5c3e540298092172c3b180288107020cb4e40c7953e2d4454c40c394e229ac0b48a6880db2a245658169153900a602485cb00da00a40018aeb018e2c044988a4b095a12ac06140c7893e0122062c70908f100a63b380030092172c25684ab093e030c253806d15da24c401440c397aa4d8c9ee97f5024223d2016c369067100a655d867d152a2aa4014957f14fd0006000802c817b000435b40b780020e3a05ac0012fd902ae000843881530004b8840a3800241e2049c0012d2d02360008672810b0004379406d8092129c29c856a809f19fc33e8b3c8093053c2ad804f00da2bac024855b0ece2bb2036c049009e053c0368085154e179458086fb15aa12d44fd8a7d06c20cb42cb8ac6810b01b402780850bca1d9c554856f0b2e2b249e6878111a24bfc533406d8e66013c0a785e50ade023456a89fb2b26165c2ca8ac715c2299420493cd10e22d449a1806c811b17942b7804f010a165c04693cd0f0223443b38091a942299a046c767159102163b38ad680fb0b4cbb5407983ee2a0a03ac35f136901ce331866b0d7d01b657e952b15f101ae3b486c680d30d4c1a48a5480b756c4039404f8b624bdc05b40498b321792022ca8b0afe2a22020c9350ab100feb9d8eec806b15141a04031852e01f2005c0bd01cd002637d8128800b193c00240078afa2892000c00100b6015c0048537000d002600080ab007e001e01a80018002002c00486650cba1afc36083f905762402000c0070002002c00481550dc21bbc2f885f32e0a39ec1fe85352c8627241c4895527624b6c6e0800702c23a4a005c001001600c403c838d000e358c6b386e10d7a191c58183891b824ec406880a90145002e0058031800e3af43928eca8017001c004800b2c063742005c0070016362c03c8ebd07c204f402084291d6a1af430f86471cb608a412580c7006101060038ebd00f2133c01bc0031559000600380011d9600dc01fc0090cca19742ed86be806f001c3928ebc8003001c03c838d006e00fc6b38000806f00242ed8044800316c4004800700f23af41f0800b1b1600fc75a84290192124c424884710421e4401b80012ca6374403b960b1c0500de00580092c06001c6c58ebd00f2374406284cf027a064c01b403f801203840204037800e1b6c2f985f1304216c42fa8c9b1932327433b8741119e225401b83ab2cb2223c2c98370806f001c75e800900f23aac1bf839703361e72005d4f70013002c02b805b001214dc01a4031800e393401f8e5b00f200c415894391c7253c4054400b800e387c0058037001201e41c6852d2c8e526426c8049009e01c41fc8d67001217cc2f8800729325c2476580b51d6a01e40018879072a122c2148ac501fa362a027c079000e5c2476583e3006217cc2fb812f02a2055c0a58dd11ce237bc074823d0ba20bcc17d82231c99012601b8009000e5264b848ecb000617c42f995f4806f001c00485f30be200dc76980b4806f00dc0038eca806f00dc7208041800e010201bc009000e576408185f30be217d470f8ebd1d6a002c0a080372cb20fc499684d91c5a590c7268135040d00de0038009023a387c75e814100161b84376804919f2144c01b86a48093002408e80071c3e3af40a08eab001617cc686879d076200dc3e384908013001c1c486650012012437085cf0eca0dc4003816c8093368400480458cca197473d86c48013001c2f085e7009e16c42cb8595016e0024ae880419d7a1ca47384009800e01e42f98eab1d7a37442678e52800f1b84376866f0dde001c02d8043002a011c00480410bae54e4b40819f2caa16ac491930900061eaa004c00700ae) (ReplayFast.packedGroup 6 0x714004400f80124c8400485d7015d0026004871500e214ac294859300ae1a740be8a4f001e03e4011863b0b7611cc7378e670236005432f86750d0a3a2c06880791b2201442788db909124fdc37b869904ae021408982bf01d62a8a011c52b0a52015c004869d149e164c08a842700462aec3b38ab8804701c4295852900ae00240be869d022a109c363862f001e03e42c98023154e2c0457c8a6506c23a0a011c03900461d9c55440398ece299a011c34d2e2e1d9c57d400f8a5614a402b80090b26003c08a80e5008a3a2a007c69d0c76084ca51400980e214ac29485190b62164c02b8039001209fc4fd86a3001e08a401188f31d16022c03c8407008a122424f85d50bb6173c01d8db90d2e1604c0391e31d8e46d47228767225e21c41c980cb00a204e45bb8b6b1fca515c4ce40458d46109c022400f822a003a011c6a304220c8432d83790bb61b12004c0390a5614a402b859300e2008c08d849f0bb604540048e570115002672b84b51d160024068832d1b71008e011852b0a52015c9ee408b953e05a454540238116008c1b5976b2c75022e295852900ae0dcc1bb8251025101163b380508047074c295852900ae0de401c86e92e16008c2949643001a0f34222963a807314ac29480570b26146400a858914a212f4317808b01ea1a0c006863f025203f408a804501f238c4347855902b60ddc1a18379063258ec38c92c702560eac1e6802500720afc09f8aa915fe04dc55d8ac904be17ac33e8b36827f1bec39688bd116e225440494b3065e034a07ac08b002a14ac29480572c8603d42eb837881eb12f42c480150a5614a402b85511c62176c1ad9374811712f42c480150a5614a402b88050aba281cc1094572dc6154436b86df2bda559c1e686710116091428b81e901ea009a09bc593160104d655c8007157501c6038859315ad01c609a8a5b00e21bec29585290a32074c0578a9b068a557c161805727ba202cc32831909722b42057c29306b22f841bb40718a5614a40578a8701b601d403896d506b204d63b38ad4815f074c2ca852b0a520a4c1e78a9b06c2030c03893dd015e048a099c14b023d041e1a28e0c802b005408340e7802a039a06cc01501b103f600a80fc819f005406740ef802a03ba010c0150041011600a8044805300540144041802a0102040c0150101038600a80e082630054251412f802a25da094c0150399049e00a89e6824b005431e4035802a00d2091c01517a9003600a800c823f0054455411d802a253a08dc0150d91046600a8948822f00541cf4115802a24ba085c015125901c600a82b680b3005447d4057802a23d2013c015004d011e038801580060052021c76b00cd00ee33c810a802f15f425d84e6802b00ec48f8017002a015c02380070086249c4b7817f0b1e0452023d6ff0087015c01d891f000e1eac4e8892711fe011c021836f06d60a7c94380c312320d84b6488ec80af00ec48f809d00ae5bfc0e9811480af045c01d891f06b2015c02c819f261e0dd436b86df27c60c9208bc03b11de247a08ac76b122900ee01d8767124d00ee34f934d007504464ef81b2821b000c061410b896a101ca33410781de14ac29486c91a9e175496240638cfa018a081c3fb139103fe6c88a6681fb1a8c49782b70d8902a634386a101524f82034c2d500d103a6001800681b300a42f04067823a019a04fc5ab05d101b6aca82e880cf000c56740058006001202fc003155d007ea158561094e293c37a87552e321b1c34e965b07ee007c3208067013d016e34287372856158452786f501521d52022c92f078d001600282cf06b255cc331874d0dae4f8c10d81d300b5001600380f1008a027410d94170e6200145438acb155a2b4410c8acd097615fc413886f26b50016a0b821b013a001454488f715062a3cc07893115150016a0b809d0e62086c1ac800701e200145578add0582344c1ca86790bd2001c0788ad9080e12d421287c9106a21bc441842b26b648ac24492b91b05001604e941704360d6416093210aba001455881d301b1001628e84b30e622a34573857f000a2bc403a4045808a001c0788e8b00da012c5408a9b28562a5c02f8aa3301e2a7c06bc55d3041017e025942b152e4a1ca2b83430aba0b0418d80d7153d0116003832700da3a2c06d84b301e207dc0228a8f00be3642022c007064e3a2c0fb82c301b61a1407886f528ae50ac2ae80791516011400280e905da034202fc2c30e6a0c9c2c88ed110160e54aaf807913f60342003c0072fc6017c9aa80fc80bf001c465805e800f1a7c003934d10cd001e2d885eb2fc6232c003804b15022a6cc1086fd05820c6c9c685a1153e1594ba28425116e21bc39697c10c5e354c54c40078bd65f8c37e8007150e168454580ff02be2a12003c169000e1684566400782d2001c0af8abc800f116437e860f0d3e5f8c15a800681ff15cc16183a681fb2a440b48ad2800f0c9c76f806d000e0ec472981691521030eac797e3018503e6ac8958481e31bec37f8ae280d301a477140ef8a5214ac47a40ed87fa513cb4940e78b9200a2072c2b91eda087432d40dfacae1b1a06ac0d114fe27e455440d180ea2a041b08a6880fb1c1c34c807c818f1a6c08940b5a46a324203ec36306f500a64788021800600a42ae80210ac22bb403e805b153e038c34280df019e)))) (q (q (ReplayFast.packedGroup 6 0x30a080c1d503ae01a409286c681fb20943fa85870e4e52fa02ecaa9152a017457f40f9a32246bc1428fd48057059401540f5832224ea010c5d5004103ae2cd8004813f166404f40418de2010205fc0bf06e5039e2d483c281b31a8475840bf86ea01a603481d301b202fc07040d981b2193400240e183a6034206cc1d300ce0db406c9287267e5b7c03481d306de1dac0848521261e1b7cb6f8003152a012c57d8a6725b607d41a2897a81b301a40e980bf01a3000c064cd5f10cd02febf1800300c62a4a034d60303a60db4034819f0006219c05f9355259e038205fc00300d2067c0cd82f306da0dbc06480eb2b6205e400282b900ea291c49d80be8193000c1b6836f01920362034c00300d2074c43380d101b24d54070d59500461db4003815f15fa2b1c15c85a10186224c57540d986da0364943836d06de038206cc1d310ce0bcc3b6805081a30db41b780c9ab625afc064406983a60db4001886701a201a4073833d00ea02743b68b0080d30dbc1b680eb01b2068c0038069017d034600182f301a1036615c80d881d70ae43b180d881cf4b3c0cf94e081b3030c03a80d881c34cfc06440d186da0a5c97982b9252a0344061935501b30d7455440c789ae031a065c8d7000903261408940818f463c26b909705f6472a050c02910cd026e21e97c9250e15b204cc0bd2ce90256000982c810716540e980d880ef2bec00f8aec80c71db4433402380c6008c56d406380b623c4571405b953a016c3b38ae080b7018c35086850ed60b0c56d805b2796460402f82ab057218bc52e8dbb01860ecc1a2868106c22b7458394570c6e20342ae8adf02922b62031cabf0ea6018c06183270d0a379c0678dc880c72b8c6e4832715c6379c078845904fe018c6c1810714b9018e0e9858f0aba281c67485e3010649b2011c76b0eda2b8c0038ae080431764010401f8006007c0318aa90196008c533825b068a0b0c4998ac90bd24f341d3887110de4eb43fa85870e4252fa00fc06315520b0c06584b50bf2008c39985390ade299cb7a8345158601dc5809253003e0db405040778bd24a4405d817b0e421f22031c0770ade000c0318b010a72032c25a80230bf217a439980912dea23346c1948505262a5203bc00300c62c0433b80cb004617a404a866b14ce01dc0e880ba812b2c0439e84b50e66024c5649235279a0d0c437930d290a2a5203bc0630a72159c00180230bf218d4561800300c62c0433b80cb004617e449d8635246a2b22031c5390009014e01085de805721ac938975f005500ee0018aa8805712d4bd34023807617e42f487330132042425a8023138626fc59e8c3f0cf607d4161834504b6091c029809527f6500413e823b00c600ac04d81050f260bbc42887d10fee1fc40b393ad24e21f24300955f07221dd40ee8301050601da04ac345058607d425a809480c7096c1a282c303ea19ec25a87890f26018c13e80958fb21fd418f872105d501de308820c80c7091c015809a80a712d41f483e3007100ae1a28077081a0382011c5f90132042401d80230b62018c9448053124a00aa029c23b047a2234554402b83e2222c42b92030202039c33c8407072a20e421584b503ea1ee41f4885b012a20f403b802b1106226c94485e92a8e014c3d8884d01d61242031c5f9013204241ca8679080e12d401d89471296031c25b8b7d0e82018ca3680c8818f0264597803b0bf2042401187330cf218bc318816916f62c74342869d086e46040ef8b131696122412f80c68047008c33c81f505ba3212011cb5716e2008c2dc89a08193233c46693ad106e214ca6f843126ee039c0f9807707ce03249cb40998bf214e40018005062900ee0658099007502eeaac94a0813312d42f48733080e0e5433c885d0f1e48aca1080bb1106222c1f285b310d6215cb92920301ce536c03b810101ea28d404c88690f6e389c26f951d02d503d6915888b10ae480c080885d110621acb928077072a12d4a6d878f2842101c05d85b309120f9428c856f0cf217a43998539124a026447285dd0e7e1dba075c86b2e4a101c39980ea81330324015882d0f2a124404c845f08b6225c1c082590eed03ae22f816b04b6225a073c4b5072a480c09e84d081c312d412d82c30662203c3c0854081bb101c12b8681146d032e0018ad6815f0d64131968b25de0dcc1bb93250cb50016001809d000a086c4c14005800a09e499080030002074c0144005800a09e2045c5cd01cd02162ca80d880e31b5cb43404580ce4e3406e403b80062aea01cd41d09a1008e4d085b50075005600189f6801f078c0708366801b166406c400980062b32000c001001e14ac294859300ae0024564800d27c20c52004c00f0002164c580852b0a52015c004801514a2129c5278aed02361a3c34e84090b262bfc2f5862f13f603e41498a95252622444548a66802b003c000859316021cbc038852b0a52015c28c8abb0cfa100c00a8aed0046046c244803b15f61a0c0be93af15fe03e42f580913086299a011c0710002164c00a8aed096a003c2b58abb08062c04295852900ae1464317802328422bec0be863f15fe04a408a85eb0bc615bc40f8e4505be259a011c6cd0dfa508457f817d15f500063b3852b0a52015c007800905264f74549966114ca58ec12182490236353c2ea84a72d72000403a8448802b) (q (ReplayFast.packedGroup 6 0x3db4061801515462b9c01d8ac4802b1a6437d867900722b0452c8a99080e005201cc6790d321cc4201803914be295401dc5811c1900e62f482570f1a0ed441282ab00d500ae06b8018803f0d64002881b0033260c005401584b60b0c2f4873101fa1e32007c00b001e010a009c0430015003e342874d0e960d0c1ac8685001e2b4452d8a9b2302074c3178a3e801f15742d8800f1546295454f81f5096a074c3dc85190141003e00587530042157434285b10df6003c5738f6d03a6030c0508e0d000215fc02d400f801619e41ca91811eda18bc06183611725002e00180e9001602747458ad7001e01dc57d801310ce4e3453383950cf22aa4161825b068a07c40fa81ed110600e4564927109660cc4c0c80228027002c1ca86790bd2027400180e915520b0c39a86850aba1d44c108a6706861b7412d81f1111222e444183191592100c03094a515fe3194061400f813a000c0748aa905861cd456b8e8b0d0a002c211945700922bfc53385eb0dfa1a0412d800f004215747b68aed0186101c25a8e72801f000c074800b08460274745804915fe1bf42f594570dea2aa4161873515ae1a1439b88670aca4e340078ae309665e843e4883f109e230c2688ac9071a1a8420c97c5046e0784046400f884612f4432987900f5002e07480150026006400f800b24a615841a194570586345457d802b0fbe1fc438f84c88017004c00c8067003e14e401d86f510f6003c0018ad705864e34943800b008207f42d4838d1c222b22020c6f5013a1cdc29685af27c2024c4898369010209ac090810f02b1002e56b938d0dea14e4346809d0e96002c4fb80f10a5a3afc1d38ac92b7a33b2005c00b0e3204ac1df8111036603ecc1e400f813a003a01dc00315f5007e0018aed19662bea009c01301d2006604e803a802703a400a8003003e1a1457682c32752157c20983430026299c0ad825b066220349d687db248a01fc1c6808f0c45005639f8003026900460e9800100a5001e008859f2b2a002c00381d300d2072c05980d0802356540e980d1001656540e992870006019c3b58076801f000c745400b83a6000c43395951abe0044097800f034a074c001959506d60d0c00380690396073c1ac8867001639ac5a280c308da1dac06a8d2900b9004600781a50b3e074c00188672b2a0dac00380690396073c0058d5f06b21a142dd876b1d1601dc3e78071041e4bf2007c1d300060dac00381cb001e0d64008959510ce1dac745401182ba581c084400f83a6000c43395951abd002e14f801515ed001e0e9806903460684005800f002204ac022959500060a7c061800701aa12a456193f104d9001e00380d509520012008c1d305d20684034800f053e002c0cd81a30022011400180c300de021c4fb8019095201043718023061e15e41b58aa906520152043c1a325ad006617489f70952549c00c406f9d3a42d41468f94808b0684034800f053e002c0d1804480230684034800f053e002c0d18011008b03bc0864011839604b407b81d30016066c0d180030eb21d8c5718003008a219a007c1a30ec6004400781a100d2072c0e7806f2b7602240438d3f0c72049a044c0f306b501be0e980030022003c00580d506b20342008c00f06d6002c0d081a303a601a40e5812b25ae0ba4001927b00de030c78680d106b2008c06c801101120a1c17840899f923e341738fb080df003c18581a1033601a40e581cf2de60d6c69f801582060eda007c00f061202fa007c1a3001e01bc00a800f0016066c0d18069039e022410f8243017d022611f8d6d2a4a09ba00ac00f03460054037d475291202fa00ac00f001606840cd81a303a601a40e581cf2a9208fc93d800301860b94143806f044e005456184a901a90056c0a812d002a03dca93406f847e35b4a9280ac801f072c0e7800f11aa02fa022c0150af215dc022400f801e02fa022d5271591003e0d0806900de02240078b4501625aca005c0030015006601180118af2514a005c1a30ec601a40d0800b0022030c0e781cb0336074c00c80450016004406181a100d2073c0e581a30336074c433801901f209b42dc85b5017e2b0c4fb8a7908b2039c09580a501363f2c7e88fcf023209243df827301fd029603491ab2932046204dce9d050a03048c6918b2a22026c27d879b230e20648c44019817e090c46a8309044a2d14b594011817e068403481cb039e0a7c46a83090031002e0d0819b0346074c03481cb039e0dac001927b01c2002c14f80110185002e001800706b2219c78688a70b6a03645618f310a4a14b405280232b3e3f442998577001503663428ea1093a0362008c0e103a6000c003806903420dac93d86850336068c0e780450252149c9eb8b0505ce0042022c525008a14b48c691ab050a3f42094c867027e05041428fd50b6a2b0c0948fd08283219c8d785b5158604a48d5413f90ce46442da8ac3231a04a63508129023103860d1876301c104f60018a8e826f11c4210412984961b02077cf1d1f720a0c7e140cb93065744342874d27b204dc126928702521d4c014808b0aba00840779657019625c498a804b0186080c6c18361137504de4c1928702521d4c34293d90052008436382511d2d04a60e98982824b087c95d92dc82371a1c228403d807a2d72089c0290bcd042638c92d8815302a4b9d4105a686) (ReplayFast.packedGroup 6 0xa400780110cb2004c2cb802b03660cdc049400f805200540018069003600140e282bb0296003c02b941107ea0ff4039944f023600ac00f92e726120b5c096401180060034034801b000a07146c18029002a53f415c82bb057a5fd4045801d2cc200bc01680232416445c5079055212e033478680c7002100b61d4802c805f01a46fc402d8d0e115c22981311ae21d541c2944f02e254ac08b86050e363bdc133401d80d20ae415e97f50116000c00d800500520054a7e85b1102a504405c8b49003a108c6ac803f02165bf478683d51e02070c3e1882d09260f648e9916905ce419200ec069057a0ae4001801b000a205405c81af002a071415d802d008e1acc35c801d00662ee405b402d857a0ae400180690036001440a80b92fea022c01e802928222d24167801529fa16c415d8073005a04ecad98033061a30940128f0d2e7e00bc11a81c11e0100a600a82b9057601a424f85cf0266167200ac00300d2006c00281c50e7a003415c82bb022600a407186bd0d761ad408a84a7002a028c0138023064604840ac9601035d009e90687252421008e0618027006e002c5768067004500de03a8a5300ba2a2c54183530c39009e565805f15c62b6403e8a888047013c01180b5006d008ea53881f19fd007e0a581a90075007615d82bd008e02fa00cc029131e000c0024007800e0012006d595001a001200bc179004d0016002802280270af435080690b2e1794076810b017d001600f8009002e007c002806b0026299c0058019119a50c200ccad70a3a074c259800b14ce214c00c8aed25fe1344463838d10d65e4c56485970cb2058c3be802a8033214c4128ad703a612cc00584d90b1e339c55d957d15f61a0c0678019004254ac57f82c32f4500662c781d30cb201bc2f18ce9003a5a749364017803e3a2c002c01f0012006400f80170912129c00287670b061a5c382801f00261cd403080510092096c01c8681080623744208a292ee6119c2f48055075600d434e87170c89005e00f80190e0a004c39a8017000a1a5c2c1876700c2012412d8681080600e446e8a292ee617a402a952b006900e600984bf0186011457840178ece27ec06183610e0a018402585830e06237446d885f002e019439d97bb293e010401c80ab0a3a013434e8054802f1cd42049343006a074ca95811300aa14641d8801680331c1400f80130ece018412d805900ca15fc350805100320aac15c80c306c21a6425f88dd11b601043f2885f04c2025ca2c8049014e0eacb224019893e1a8425d857f0d8a293c33a8683009200d42f4801910e24d6a00cc40700321f9c02a80e5018501663b384190b16007c0e986a1093e20a402980ed00a2048c02280be803f1a7c00f934d00c5007e0af804b26aa01541d8869311e2219c2bb85a100ca147c25d89590e3a218424489850091006e00080848027004c43380590ece23c455440138eda0162007c01b102a04b2006d3b1001e07bc009800f0d561c4c388801f0b3200340e98d4d1e65007e009800f0d561c4c3888599001a074c51e859d06f1004e9d9800f8b4201b43b6800f00060192007c06d000601dc3b6873300e21c3c39c800f00aa0b0400f8013009202a4025407780da1db4389800300b901c6038871111e20ba2038c76d0e22000c02d4053893e165c029404787fa055c023406f8b1e0472004c009019101ae004835680a300240284067801203d2032c00915d501860048a6480bb0024549405b80122b8202cc009154d01560048afc80970024563404980122ae2022c00906b500d60048af8804f0164a9280352612107420f82d7004d010e12196608083002456a403b8bc2047c2f140398c5a078a015c0090ad5007e2f58f54803317ac348896c802712ec37f85eb28ca132a002cac90ece0014563400b80162c02006c1d30019004609c81452c3d003e00985668013000c002800f0186002c37d80eb00124ea4a49941b068615bc706804a80130014075800f0186002c37d87530e6e0024c1093d90152012c1a18e0d002a2b0a004c00b000a15844c14005801e030c004800b0df6295c0028a9700f20d84161955f10161dacc328867156a0124a2b8037156e15742f58425156100160058005264215744c1400f8016260c004800b0d0a27ec15c80af019e01e2004c00b0df6002434280190022157499093d900960d0c0078e0d018634fc2c7802a801f002c004801900221574990804b03ee4f641a1800f0d0a1bd42b78a0708d6056c200801f018634fc015c1d3019e3324b1d85e0803f0d84456880d10022b1409e8be5012a2b72008c00f00321a1400486f500161bec3a980050096007c9ec808b00423db4061802b0022360a015c4bf020e237446c92ed14b2468456893cd15cd007e0058009000a012c0fb800f00321a1437a86fb0ea60d0c3a380151c1a030c69f862f019e036c545878f151d00562b78d8303a600042f0400f80321a1400486dd00161bec45c93cb093e001415c80690096030c00783430e8e25a4706400f8016032c05f4009801e505c0078009141a0062004c00b1306003c344800b0df64a1ca2b83430ea600842d88731020254ac7b680a10186000402d8015058638341b0857f115a00240328ae8802b1cc454d8a9f14aa034c06e89fe801f002c37d8753001e007c01580190d0a608498780210686))) (q (ReplayFast.packedGroup 4 0x2c000805b0afe007c18c86fb001e18bc0098d4d095a078c08992e70a32056c39694452b39004e31780050012009c0328011009610240e9800d0016000402d857f003e0c6400d8343001e018400a8113091212ac062802d00aa01740be82c1060a00d2008c009003e074c007800d0b2e127c0298e1d002a1b1a004c00d001100163b3800511e2018a002c009002e2bfc34e800515da003c3978a4f02fa2aec57d840714ce004403380130176233c466862f0fea1b1c0df849f152a2b243d98104802f299c00b8afb0c1e180c05d4017800a2bb400786830026231c435800927962b2469d800115c5001600280250011001600280230011001600b8004804f163c0154025811600aa000c0010105008e2c4802a8033022c00c85e70002003c1bc80df0bcd006600c85b1035600bc15580f3021a12ac25384ad0e7a16542cb858f013e000c2e7808b0ade09b400f802d048600c40928025005202f40118026805f000c0d5808b0b6215bc04f858f0b2e165400c84ab094e12b40078ed9005a008c8d6402d8246007a015c4a9000d006e00796d48033174c2e78018800f000c0029595000e001400d80088053153c09b401f801e4f7200ec00f19450056128804680270244005401183a6006c002400f80060034004800300d2006c002873d038a) (q (ReplayFast.packedGroup 2 0x7c032805b002600741b386c71a9e012401080110bc20064a9293091b361b7c04c8035301e0102008c009001e004c36384ad095600b42448367003a001401380650022012c20481d3001a002c000805b0afe1bec00f85cf02ae010c26d931f014e00dc4214013800a002401380650022012c20481d3001a) (ReplayFast.packedGroup 0 0x18007000a0034005873d001e0024013800103a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37033 : (runProg 6 (evenMask 217) (s37033,get4 s37033 0) p37033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h46 h60 h64 h78 h79 h86 h90 h95 h96 h106 h120 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u26 Z2950 26) 57) 60)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37033 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7071,(R u1 Z4 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4590,(R Z7771 u95 95),(R (R Z915 u86 86) u90 90)⟩,⟨Z1871,(R Z5465 u106 106),Z1871,Z1871⟩,⟨(R Z2585 u58 58),Z6270,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z208 65),Z3763,Z7191,(R u65 Z208 65)⟩,⟨Z1131,(R Z4799 u78 78),Z1131,Z1131⟩,⟨Z2026,Z5576,Z2026,Z2026⟩,⟨(R u53 Z2763 53),(R Z6553 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4002 u78 78),Z7439,(R u26 Z450 26)⟩,⟨Z1359,(R Z4903 u78 78),Z1359,Z1359⟩,⟨Z2228,(R Z5761 u106 106),Z2228,Z2228⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6760 u46 46),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z653,Z4366,Z7586,Z653⟩,⟨Z1680,Z5214,Z1680,Z1680⟩,⟨Z2415,Z6002,Z2415,Z2415⟩,⟨Z3337,(R Z6879 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7097,(R u65 Z31 65)⟩,⟨Z966,Z4642,(R Z7827 u46 46),Z966⟩,⟨Z1919,Z5492,Z1919,Z1919⟩,⟨Z2648,Z6337,Z2648,Z2648⟩⟩,⟨⟨(R Z277 u86 86),Z3809,Z7296,(R Z277 u86 86)⟩,⟨(R Z1177 u95 95),(R Z4819 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2065,Z5672,Z2065,Z2065⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6618,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4045 u78 78),(R Z7470 u46 46),(R u79 Z525 79)⟩,⟨(R u96 Z1425 96),(R (R Z5105 u86 86) u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u60 Z2254 60),Z5791,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3061 60),Z6783,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u79 Z736 79),Z4404,(R Z7648 u46 46),(R u79 Z736 79)⟩,⟨Z1750,(R Z5258 u106 106),Z1750,Z1750⟩,⟨Z2441,Z6062,Z2441,Z2441⟩,⟨Z3390,Z6936,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R Z7124 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z4692,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1964,(R Z5532 u106 106),Z1964,Z1964⟩,⟨(R Z2716 u124 124),Z6410,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3864,(R Z7339 u46 46),(R u4 Z340 4)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4851 u78 78),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2125 121),Z5707,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6678,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4168 u86 86),Z7512,(R u4 Z564 4)⟩,⟨(R Z1499 u95 95),(R Z5139 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2320 u46 46),Z5822,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3183 u46 46) u58 58),(R Z6820 u95 95),(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R Z780 u15 15),Z4510,Z7694,(R Z780 u15 15)⟩,⟨Z1799,Z5286,Z1799,Z1799⟩,⟨Z2472,Z6130,Z2472,Z2472⟩,⟨Z3471,(R Z6978 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,Z7150,(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R (R Z4761 u78 78) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1986,Z5552,Z1986,Z1986⟩,⟨(R u117 Z2740 117),Z6494,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3886,(R Z7393 u46 46),(R u68 Z378 68)⟩,⟨(R u26 Z1296 26),(R Z4874 u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2196,Z5727,Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z6732,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z607,Z4247,(R Z7537 u95 95),Z607⟩,⟨Z1568,(R Z5164 u86 86),Z1568,Z1568⟩,⟨Z2388,Z5957,Z2388,Z2388⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6851 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4552,(R Z7728 u46 46),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z5422,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2503 u128 128),Z6190,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3538,Z7048,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7077,(R u1 Z15 1)⟩,⟨Z938,Z4595,(R Z7782 u95 95),Z938⟩,⟨(R u53 Z1885 53),(R Z5472 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2608,Z6302,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z218 65),Z3780,(R Z7206 u95 95),(R u65 Z218 65)⟩,⟨Z1138,(R Z4804 u78 78),Z1138,Z1138⟩,⟨Z2030,Z5654,Z2030,Z2030⟩,⟨(R u117 Z2784 117),(R Z6570 u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z462,(R (R Z4012 u78 78) u106 106),Z7446,Z462⟩,⟨Z1375,(R Z5064 u86 86),Z1375,Z1375⟩,⟨Z2234,(R Z5767 u106 106),Z2234,Z2234⟩,⟨(R u57 Z3013 57),Z6767,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z658,Z4377,(R Z7598 u95 95),Z658⟩,⟨(R u65 Z1700 65),Z5221,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,(R Z6013 u46 46),Z2428,Z2428⟩,⟨Z3353,Z6896,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7107,Z35⟩,⟨Z970,Z4650,(R Z7844 u46 46),Z970⟩,⟨Z1937,Z5498,Z1937,Z1937⟩,⟨Z2662,Z6354,Z2662,Z2662⟩⟩,⟨⟨(R Z302 u15 15),Z3835,Z7302,(R Z302 u15 15)⟩,⟨(R Z1181 u95 95),(R Z4825 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u120 Z2072 120),Z5678,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2845 117),Z6634,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z535,(R Z4122 u86 86),Z7476,Z535⟩,⟨Z1450,(R Z5109 u86 86),Z1450,Z1450⟩,⟨Z2273,Z5797,Z2273,Z2273⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6789 u46 46),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4470,(R Z7654 u95 95),(R u79 Z744 79)⟩,⟨(R Z1764 u106 106),Z5267,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u79 Z2445 79),Z6082,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3425,(R Z6942 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,Z7132,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),Z4708,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,Z5536,Z1969,Z1969⟩,⟨(R u53 Z2724 53),Z6426,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3874,(R Z7349 u46 46),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R Z4858 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,(R Z5711 u106 106),Z2138,Z2138⟩,⟨(R (R u120 Z2911 120) u128 128),(R Z6690 u46 46),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4186 u86 86),Z7517,(R u68 Z580 68)⟩,⟨(R u26 Z1507 26),(R Z5146 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2328,Z5831,Z2328,Z2328⟩,⟨Z3204,Z6826,Z3204,Z3204⟩⟩,⟨⟨(R Z784 u32 32),Z4518,(R Z7700 u95 95),(R Z784 u32 32)⟩,⟨Z1808,Z5292,Z1808,Z1808⟩,⟨Z2481,Z6138,Z2481,Z2481⟩,⟨Z3477,Z6989,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3729,Z7158,(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R Z4769 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,Z5558,Z2001,Z2001⟩,⟨(R u117 Z2744 117),Z6506,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3935 u106 106),(R Z7407 u46 46),(R u1 Z389 1)⟩,⟨(R u26 Z1305 26),(R Z4878 u78 78),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2212,Z5736,Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z6736,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z619,Z4326,(R Z7548 u46 46),Z619⟩,⟨(R u96 Z1643 96),(R Z5171 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2398 u78 78),Z5966,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3267 64),Z6856,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z859,(R Z4560 u106 106),(R Z7738 u95 95),Z859⟩,⟨(R u4 Z1838 4),Z5429,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6206,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3547,Z7055,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7083,(R u65 Z22 65)⟩,⟨Z948,Z4613,(R (R Z7792 u46 46) u95 95),Z948⟩,⟨(R u117 Z1903 117),Z5479,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2622,(R Z6314 u95 95),Z2622,Z2622⟩⟩,⟨⟨Z242,Z3786,(R Z7244 u46 46),Z242⟩,⟨Z1153,(R Z4808 u78 78),Z1153,Z1153⟩,⟨(R Z2055 u56 56),Z5662,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u53 Z2817 53),(R (R Z6585 u46 46) u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4022 u78 78),Z7450,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1390 u95 95),(R Z5071 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2238,(R Z5773 u106 106),Z2238,Z2238⟩,⟨(R u121 Z3037 121),Z6773,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z666,Z4386,(R Z7602 u95 95),Z666⟩,⟨Z1720,Z5229,Z1720,Z1720⟩,⟨Z2432,Z6022,Z2432,Z2432⟩,⟨Z3373,(R Z6913 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R Z7114 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z4669,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1949 u46 46),Z5521,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u60 Z2668 60),Z6370,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u79 Z316 79),Z3841,Z7310,(R u79 Z316 79)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4841 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2083,Z5686,Z2083,Z2083⟩,⟨(R u120 Z2891 120),Z6646,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4146 u86 86),(R Z7484 u46 46),(R u4 Z548 4)⟩,⟨Z1472,(R Z5127 u86 86),Z1472,Z1472⟩,⟨(R (R Z2291 u106 106) u124 124),Z5805,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6796,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z753 79),Z4485,(R Z7658 u95 95),(R u79 Z753 79)⟩,⟨Z1782,(R Z5271 u106 106),Z1782,Z1782⟩,⟨Z2454,Z6106,Z2454,Z2454⟩,⟨Z3441,Z6956,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3708,(R Z7139 u95 95),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R (R Z4751 u78 78) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,(R Z5542 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2728 53),Z6450,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R Z7358 u46 46),(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),(R (R Z4862 u78 78) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5717,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2927 57),Z6717,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4214 u106 106),Z7526,(R u68 Z587 68)⟩,⟨(R u26 Z1517 26),(R (R Z5150 u86 86) u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2342,Z5842,Z2342,Z2342⟩,⟨(R Z3208 u128 128),Z6836,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z793 79),Z4526,(R Z7708 u46 46),(R u79 Z793 79)⟩,⟨Z1816,Z5298,Z1816,Z1816⟩,⟨Z2487,(R Z6154 u46 46),Z2487,Z2487⟩,⟨Z3501,(R Z7004 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3738,Z7164,(R u68 Z174 68)⟩,⟨Z1088,(R (R Z4774 u78 78) u106 106),Z1088,Z1088⟩,⟨Z2005,Z5564,Z2005,Z2005⟩,⟨(R u117 Z2751 117),(R Z6518 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3984 u78 78),(R Z7425 u95 95),(R u65 Z418 65)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z4884 u78 78),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,⟨(R u121 Z2944 121),Z6740,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4342,Z7573,(R u79 Z637 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5177 u86 86),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2402,Z5978,Z2402,Z2402⟩,⟨Z3317,(R Z6865 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z877,(R Z4564 u106 106),Z7751,Z877⟩,⟨(R u68 Z1854 68),Z5452,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6222,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3563,(R Z7059 u95 95),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,Z7089,(R u65 Z27 65)⟩,⟨Z956,Z4618,Z7810,Z956⟩,⟨(R u117 Z1911 117),Z5486,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2639,Z6326,Z2639,Z2639⟩⟩,⟨⟨Z249,Z3803,(R Z7262 u95 95),Z249⟩,⟨Z1158,(R Z4815 u78 78),Z1158,Z1158⟩,⟨Z2060,(R Z5666 u106 106),Z2060,Z2060⟩,⟨(R u53 Z2821 53),Z6602,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z517,(R Z4028 u78 78),(R Z7458 u95 95),Z517⟩,⟨Z1394,(R Z5096 u86 86),Z1394,Z1394⟩,⟨Z2242,(R Z5782 u106 106),Z2242,Z2242⟩,⟨(R u121 Z3041 121),Z6777,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4396,(R Z7634 u95 95),(R Z678 u46 46)⟩,⟨Z1735,(R Z5248 u106 106),Z1735,Z1735⟩,⟨(R u79 Z2437 79),Z6046,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3384,(R Z6928 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R Z7119 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4674,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,Z5525,Z1957,Z1957⟩,⟨(R u120 Z2698 120),(R Z6386 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z330,Z3860,(R Z7328 u46 46),Z330⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4847 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u57 Z2093 57),Z5696,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 Z2898 120),Z6666,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4154 u86 86),Z7502,(R u4 Z557 4)⟩,⟨(R Z1495 u95 95),(R Z5132 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2295,Z5816,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6809 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4494,Z7689,(R (R u79 Z757 79) u95 95)⟩,⟨Z1793,Z5278,Z1793,Z1793⟩,⟨(R u64 Z2462 64),Z6122,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3451,Z6968,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3715,(R Z7143 u95 95),(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),(R (R Z4757 u78 78) u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1977,(R Z5546 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2736 53),Z6474,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R Z7367 u95 95),(R u68 Z371 68)⟩,⟨(R Z1282 u90 90),(R Z4868 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R Z6722 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z595,Z4230,(R Z7533 u95 95),Z595⟩,⟨(R u96 Z1530 96),(R Z5157 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2347,Z5856,Z2347,Z2347⟩,⟨(R u64 Z3221 64),Z6843,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z811,Z4545,(R Z7719 u46 46),Z811⟩,⟨(R u4 Z1825 4),Z5306,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2495,Z6174,Z2495,Z2495⟩,⟨Z3530,(R Z7031 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3754,Z7173,(R u1 Z186 1)⟩,⟨Z1098,(R Z4778 u78 78),Z1098,Z1098⟩,⟨Z2013,Z5570,Z2013,Z2013⟩,⟨(R u53 Z2759 53),Z6542,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3993 u78 78),Z7432,(R u65 Z430 65)⟩,⟨Z1347,(R Z4892 u78 78),Z1347,Z1347⟩,⟨Z2223,(R Z5754 u106 106),Z2223,Z2223⟩,⟨Z2999,Z6745,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z641 79),Z4350,Z7578,(R u79 Z641 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5185 u86 86),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2407,Z5990,Z2407,Z2407⟩,⟨Z3325,Z6871,Z3325,Z3325⟩⟩,⟨⟨Z894,(R Z4582 u106 106),(R Z7763 u46 46),Z894⟩,⟨(R u68 Z1862 68),Z5457,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2560,Z6246,Z2560,Z2560⟩,⟨Z3569,Z7065,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3577,Z7072,(R u1 Z12 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z4592,(R (R Z7772 u46 46) u95 95),(R (R Z916 u86 86) u90 90)⟩,⟨(R u53 Z1874 53),(R Z5466 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2600,(R Z6278 u46 46),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z212 65),Z3775,(R Z7193 u95 95),(R u65 Z212 65)⟩,⟨Z1134,(R Z4801 u78 78),Z1134,Z1134⟩,⟨Z2027,Z5579,Z2027,Z2027⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6558,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z453,(R Z4004 u78 78),(R Z7440 u46 46),Z453⟩,⟨Z1363,(R Z5058 u86 86),Z1363,Z1363⟩,⟨Z2230,(R Z5762 u106 106),Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z6761,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z654,Z4368,(R Z7588 u95 95),Z654⟩,⟨(R u65 Z1689 65),Z5215,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,Z6006,Z2418,Z2418⟩,⟨Z3341,Z6888,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7098 u95 95),(R u65 Z32 65)⟩,⟨Z967,Z4644,(R Z7833 u46 46),Z967⟩,⟨Z1924,Z5493,Z1924,Z1924⟩,⟨Z2649,Z6338,Z2649,Z2649⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3823,Z7297,(R (R Z279 u78 78) u86 86)⟩,⟨Z1178,(R Z4820 u78 78),Z1178,Z1178⟩,⟨(R u120 Z2066 120),Z5673,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6622,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4046 u78 78),Z7471,(R u79 Z526 79)⟩,⟨(R u96 Z1426 96),(R Z5106 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u60 Z2256 60),Z5794,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3062 60),(R Z6784 u95 95),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u79 Z738 79),Z4414,Z7649,(R u79 Z738 79)⟩,⟨(R Z1760 u106 106),Z5260,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u79 Z2442 79),Z6070,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3686,Z7125,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z4702,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,Z5533,Z1965,Z1965⟩,⟨(R u53 Z2721 53),(R Z6414 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3866,Z7340,(R u4 Z341 4)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4852 u78 78),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2126 121),(R Z5708 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2908 120),Z6679,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4182 u86 86),(R Z7513 u95 95),(R u4 Z566 4)⟩,⟨Z1500,(R Z5140 u86 86),Z1500,Z1500⟩,⟨Z2321,Z5826,Z2321,Z2321⟩,⟨Z3201,Z6823,Z3201,Z3201⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4511,(R Z7697 u95 95),(R (R Z781 u15 15) u32 32)⟩,⟨Z1802,Z5287,Z1802,Z1802⟩,⟨(R u64 Z2473 64),Z6131,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3472,Z6979,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3722,Z7153,(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R (R Z4762 u78 78) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1992,Z5553,Z1992,Z1992⟩,⟨(R u117 Z2741 117),(R Z6497 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3887,Z7398,(R u68 Z379 68)⟩,⟨(R u26 Z1299 26),(R Z4875 u78 78),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2198,Z5730,Z2198,Z2198⟩,⟨(R u121 Z2937 121),Z6733,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z608,Z4250,Z7540,Z608⟩,⟨Z1571,(R Z5165 u86 86),Z1571,Z1571⟩,⟨(R Z2395 u106 106),Z5958,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z6852 u46 46) u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4554 u106 106),Z7730,(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),Z5423,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2504 u128 128),Z6194,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3539,(R Z7049 u46 46),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7078 u46 46),(R u1 Z18 1)⟩,⟨Z941,Z4598,(R (R Z7783 u46 46) u95 95),Z941⟩,⟨(R u53 Z1888 53),Z5473,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2609,Z6306,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z219 65),Z3782,Z7217,(R u65 Z219 65)⟩,⟨Z1143,(R Z4805 u78 78),Z1143,Z1143⟩,⟨Z2032,Z5655,Z2032,Z2032⟩,⟨(R u117 Z2785 117),(R Z6578 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4016 u78 78),Z7447,(R (R Z487 u78 78) u90 90)⟩,⟨Z1381,(R Z5065 u86 86),Z1381,Z1381⟩,⟨Z2235,(R Z5768 u106 106),Z2235,Z2235⟩,⟨(R u57 Z3014 57),Z6768,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z660,Z4378,(R Z7599 u95 95),Z660⟩,⟨Z1706,(R Z5225 u106 106),Z1706,Z1706⟩,⟨Z2429,(R Z6014 u46 46),Z2429,Z2429⟩,⟨Z3355,(R Z6897 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,Z7108,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4652,Z7846,(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),Z5501,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2663,Z6358,Z2663,Z2663⟩⟩,⟨⟨(R Z303 u15 15),Z3837,(R Z7303 u46 46),(R Z303 u15 15)⟩,⟨Z1182,(R Z4838 u78 78),Z1182,Z1182⟩,⟨(R u120 Z2073 120),Z5679,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u117 Z2846 117),(R Z6638 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4130 u86 86),(R Z7479 u46 46),(R u79 Z538 79)⟩,⟨Z1469,(R Z5110 u86 86),Z1469,Z1469⟩,⟨Z2275,Z5800,Z2275,Z2275⟩,⟨(R u60 Z3072 60),Z6790,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4474 u106 106),(R Z7655 u95 95),(R u79 Z746 79)⟩,⟨Z1765,(R Z5268 u106 106),Z1765,Z1765⟩,⟨(R u79 Z2446 79),(R Z6086 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3427,Z6944,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3692,(R Z7133 u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),Z4729,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1970,Z5537,Z1970,Z1970⟩,⟨(R u53 Z2725 53),Z6430,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R Z7353 u95 95),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R (R Z4859 u78 78) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,(R Z5712 u106 106),Z2140,Z2140⟩,⟨(R u57 Z2920 57),(R Z6694 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4187 u86 86),(R Z7518 u46 46),(R u68 Z581 68)⟩,⟨Z1508,(R Z5147 u86 86),Z1508,Z1508⟩,⟨Z2330,Z5837,Z2330,Z2330⟩,⟨(R Z3205 u128 128),Z6827,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4522,(R (R Z7701 u46 46) u95 95),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1813,Z5293,Z1813,Z1813⟩,⟨Z2482,Z6149,Z2482,Z2482⟩,⟨Z3491,(R Z6992 u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3733,(R Z7159 u46 46),(R u68 Z171 68)⟩,⟨(R Z1070 u86 86),(R Z4770 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2002,Z5559,Z2002,Z2002⟩,⟨(R u117 Z2745 117),Z6510,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3978 u78 78) u86 86),Z7411,(R u1 Z392 1)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z4881 u78 78),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2213,Z5737,Z2213,Z2213⟩,⟨(R u121 Z2941 121),Z6737,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4330 u106 106),(R Z7553 u46 46),(R Z620 u15 15)⟩,⟨(R u96 Z1644 96),(R Z5172 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5970,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6858,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z864,(R Z4561 u106 106),(R Z7739 u95 95),Z864⟩,⟨(R u68 Z1848 68),Z5430,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6210,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3548,Z7056,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,Z7084,(R u65 Z23 65)⟩,⟨Z950,Z4614,Z7797,Z950⟩,⟨(R u117 Z1905 117),Z5480,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2623,Z6318,Z2623,Z2623⟩⟩,⟨⟨Z243,Z3787,(R Z7248 u95 95),Z243⟩,⟨Z1154,(R Z4811 u78 78),Z1154,Z1154⟩,⟨(R Z2056 u56 56),(R Z5663 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2818 53),(R (R Z6586 u46 46) u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z493,(R Z4023 u78 78),(R Z7455 u95 95),Z493⟩,⟨Z1391,(R Z5072 u86 86),Z1391,Z1391⟩,⟨Z2239,(R Z5777 u106 106),Z2239,Z2239⟩,⟨(R u121 Z3038 121),Z6774,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z669,Z4393,Z7613,Z669⟩,⟨Z1723,Z5230,Z1723,Z1723⟩,⟨Z2433,Z6030,Z2433,Z2433⟩,⟨Z3375,Z6919,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,Z7115,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z4670,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1950 u46 46),(R Z5522 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u60 Z2680 60),Z6374,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u79 Z321 79),Z3854,(R Z7316 u46 46),(R u79 Z321 79)⟩,⟨(R u96 Z1213 96),(R Z4842 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2086 57),Z5687,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2892 120),Z6654,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4149 u86 86) u106 106),Z7490,(R u4 Z551 4)⟩,⟨Z1473,(R (R Z5128 u86 86) u106 106),Z1473,Z1473⟩,⟨(R (R Z2292 u106 106) u124 124),Z5806,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6798,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4486,Z7673,(R (R u79 Z754 79) u95 95)⟩,⟨Z1787,(R Z5275 u106 106),Z1787,Z1787⟩,⟨Z2459,Z6110,Z2459,Z2459⟩,⟨Z3443,Z6961,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,(R Z7140 u95 95),(R u4 Z158 4)⟩,⟨Z1018,(R (R Z4753 u78 78) u86 86),Z1018,Z1018⟩,⟨Z1974,(R Z5543 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2731 53),Z6462,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3879,Z7359,(R u68 Z365 68)⟩,⟨(R u121 Z1277 121),(R (R Z4863 u78 78) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5718,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2928 57),Z6718,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4218,(R Z7527 u46 46),(R u68 Z589 68)⟩,⟨(R u26 Z1518 26),(R (R Z5151 u86 86) u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2344,Z5845,Z2344,Z2344⟩,⟨Z3211,(R Z6839 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4527,(R Z7714 u46 46),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1817,Z5301,Z1817,Z1817⟩,⟨Z2489,Z6157,Z2489,Z2489⟩,⟨Z3503,(R (R Z7005 u46 46) u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z175,Z3739,Z7165,Z175⟩,⟨Z1090,(R Z4775 u78 78),Z1090,Z1090⟩,⟨Z2007,Z5565,Z2007,Z2007⟩,⟨(R u117 Z2752 117),(R Z6519 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3989 u78 78),Z7428,(R u65 Z421 65)⟩,⟨Z1341,(R Z4887 u78 78),Z1341,Z1341⟩,⟨Z2220,Z5746,Z2220,Z2220⟩,⟨(R u121 Z2945 121),Z6742,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4343,(R Z7574 u46 46),(R u79 Z638 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5178 u86 86),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2403,Z5982,Z2403,Z2403⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩,⟨⟨(R u26 Z879 26),(R Z4566 u106 106),Z7754,(R u26 Z879 26)⟩,⟨(R u68 Z1857 68),Z5453,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6226,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3564,Z7062,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3629,Z7090,(R u65 Z28 65)⟩,⟨Z958,Z4620,(R Z7812 u46 46),Z958⟩,⟨(R u117 Z1913 117),Z5487,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2644,Z6330,Z2644,Z2644⟩⟩,⟨⟨Z250,Z3805,(R Z7287 u46 46),Z250⟩,⟨Z1161,(R (R Z4816 u78 78) u106 106),Z1161,Z1161⟩,⟨Z2061,(R Z5667 u106 106),Z2061,Z2061⟩,⟨(R u53 Z2822 53),Z6606,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4032 u78 78),(R Z7459 u95 95),(R Z518 u15 15)⟩,⟨(R u60 (R u26 Z1398 26) 60),(R Z5100 u86 86),(R u60 (R u26 Z1398 26) 60),(R u60 (R u26 Z1398 26) 60)⟩,⟨Z2243,(R Z5788 u106 106),Z2243,Z2243⟩,⟨(R Z3050 u124 124),Z6780,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4398,(R Z7639 u46 46),(R u79 Z732 79)⟩,⟨Z1736,Z5250,Z1736,Z1736⟩,⟨Z2438,Z6050,Z2438,Z2438⟩,⟨Z3385,Z6932,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3679,Z7120,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),Z4676,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,Z5527,Z1959,Z1959⟩,⟨(R u120 Z2699 120),Z6390,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z334,Z3861,Z7332,Z334⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4848 u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u57 Z2095 57),Z5697,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2901 120),(R Z6673 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4158 u86 86),(R Z7503 u95 95),(R u4 Z560 4)⟩,⟨(R Z1496 u95 95),(R Z5136 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2316 u46 46),Z5817,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6814 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z758,Z4506,Z7691,Z758⟩,⟨Z1794,Z5283,Z1794,Z1794⟩,⟨Z2463,Z6125,Z2463,Z2463⟩,⟨Z3456,Z6972,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3716,Z7147,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,(R Z5549 u106 106),Z1982,Z1982⟩,⟨(R u117 Z2737 117),(R Z6478 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,Z7380,(R u68 Z372 68)⟩,⟨(R u26 Z1290 26),(R Z4869 u78 78),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2190,Z5724,Z2190,Z2190⟩,⟨(R u121 Z2932 121),Z6725,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,Z4234,(R Z7534 u95 95),Z599⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5158 u86 86),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2376,Z5862,Z2376,Z2376⟩,⟨Z3237,(R Z6844 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),Z4546,(R Z7723 u46 46),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z5312,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2498,Z6178,Z2498,Z2498⟩,⟨Z3531,Z7038,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3756,(R Z7184 u46 46),(R u65 Z202 65)⟩,⟨Z1100,(R Z4779 u78 78),Z1100,Z1100⟩,⟨Z2016,Z5571,Z2016,Z2016⟩,⟨(R u53 Z2760 53),Z6546,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3994 u78 78),Z7434,(R u65 Z431 65)⟩,⟨Z1349,(R Z4893 u78 78),Z1349,Z1349⟩,⟨Z2224,(R Z5755 u106 106),Z2224,Z2224⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6746,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z644,Z4352,(R Z7579 u95 95),Z644⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5186 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2409,(R Z5993 u95 95),Z2409,Z2409⟩,⟨Z3327,(R Z6874 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4584 u106 106),(R Z7764 u46 46),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1863 68),Z5462,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2576,Z6250,Z2576,Z2576⟩,⟨Z3570,Z7066,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3579,(R Z7073 u95 95),(R u1 Z13 1)⟩,⟨Z917,Z4593,(R Z7777 u95 95),Z917⟩,⟨(R u53 Z1877 53),(R Z5467 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2602,Z6294,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3776,Z7197,(R u65 Z213 65)⟩,⟨Z1135,(R Z4802 u78 78),Z1135,Z1135⟩,⟨Z2028,Z5580,Z2028,Z2028⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6562,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4006 u78 78),(R Z7444 u95 95),(R u26 Z456 26)⟩,⟨Z1364,(R Z5059 u86 86),Z1364,Z1364⟩,⟨Z2232,(R Z5763 u106 106),Z2232,Z2232⟩,⟨(R u57 Z3011 57),Z6764,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z655,Z4374,(R Z7593 u46 46),Z655⟩,⟨(R u65 Z1692 65),Z5216,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u15 15),Z6009,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7102,(R u65 Z33 65)⟩,⟨Z968,Z4646,Z7834,Z968⟩,⟨Z1925,Z5494,Z1925,Z1925⟩,⟨Z2660,Z6342,Z2660,Z2660⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3830,(R Z7298 u95 95),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1179 u95 95),(R Z4821 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u120 Z2068 120),Z5674,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2843 117),Z6623,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4047 u78 78),Z7474,(R u79 Z531 79)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5107 u86 86),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u60 Z2258 60),Z5795,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6787,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4416,(R Z7652 u95 95),(R u79 Z740 79)⟩,⟨(R Z1762 u106 106),Z5261,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u79 Z2443 79),Z6074,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3422,Z6940,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3689,(R Z7128 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z4704,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,Z5534,Z1966,Z1966⟩,⟨(R u53 Z2722 53),Z6418,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,Z7343,(R u4 Z345 4)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4853 u78 78),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2128 121),(R Z5709 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u120 Z2909 120) u128 128),Z6682,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4184 u86 86),Z7514,(R u68 Z574 68)⟩,⟨(R u26 Z1505 26),(R Z5141 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2322,Z5827,Z2322,Z2322⟩,⟨Z3202,Z6824,Z3202,Z3202⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4514 u106 106),(R Z7698 u95 95),(R (R Z782 u15 15) u32 32)⟩,⟨Z1803,Z5290,Z1803,Z1803⟩,⟨(R u64 Z2474 64),(R Z6133 u95 95),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3473,Z6980,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3725,(R Z7154 u46 46),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R (R Z4766 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1995,Z5554,Z1995,Z1995⟩,⟨(R u117 Z2742 117),(R Z6498 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z384,Z3890,Z7399,Z384⟩,⟨(R u26 Z1300 26),(R Z4876 u78 78),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2207,Z5731,Z2207,Z2207⟩,⟨(R u121 Z2938 121),Z6734,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z609,Z4252,(R Z7542 u46 46),Z609⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5166 u86 86),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5961,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3263 u95 95),(R Z6853 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4556 u106 106),(R Z7733 u95 95),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),Z5424,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2505 u128 128),(R Z6198 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3540,Z7050,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z7079,(R u65 Z20 65)⟩,⟨Z942,Z4600,(R (R Z7787 u46 46) u95 95),Z942⟩,⟨(R u53 Z1891 53),Z5474,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2611,Z6309,Z2611,Z2611⟩⟩,⟨⟨Z225,Z3783,(R Z7223 u46 46),Z225⟩,⟨Z1146,(R Z4806 u78 78),Z1146,Z1146⟩,⟨(R Z2051 u56 56),Z5657,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u117 Z2787 117),(R Z6581 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4018 u78 78),Z7448,(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1388 u95 95),(R Z5066 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2236,(R Z5769 u106 106),Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z6769,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z663,Z4379,(R Z7600 u95 95),Z663⟩,⟨Z1712,Z5226,Z1712,Z1712⟩,⟨Z2430,Z6017,Z2430,Z2430⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R Z7109 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z4666,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1946 u46 46),Z5502,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2665,Z6362,Z2665,Z2665⟩⟩,⟨⟨(R Z306 u15 15),Z3839,Z7304,(R Z306 u15 15)⟩,⟨(R Z1203 u32 32),(R (R Z4839 u78 78) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u120 Z2076 120),Z5680,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u117 Z2847 117),Z6641,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z543,(R Z4134 u86 86),Z7480,Z543⟩,⟨Z1470,(R Z5113 u86 86),Z1470,Z1470⟩,⟨(R (R Z2289 u106 106) u124 124),Z5801,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 (R Z3076 u58 58) 60),Z6791,(R u60 (R Z3076 u58 58) 60),(R u60 (R Z3076 u58 58) 60)⟩⟩,⟨⟨(R u79 Z749 79),Z4478,(R (R Z7656 u46 46) u95 95),(R u79 Z749 79)⟩,⟨Z1776,(R Z5269 u106 106),Z1776,Z1776⟩,⟨(R u79 Z2447 79),Z6090,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3428,Z6949,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,Z7134,(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),Z4730,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,Z5540,Z1971,Z1971⟩,⟨(R u53 Z2726 53),(R Z6434 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3876,Z7356,(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R (R Z4860 u78 78) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,(R Z5715 u106 106),Z2145,Z2145⟩,⟨(R u57 Z2921 57),Z6701,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4206,(R Z7522 u95 95),(R u68 Z583 68)⟩,⟨Z1509,(R (R Z5148 u86 86) u106 106),Z1509,Z1509⟩,⟨Z2334,Z5838,Z2334,Z2334⟩,⟨(R Z3206 u128 128),Z6829,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z791 79),Z4524,(R Z7702 u95 95),(R u79 Z791 79)⟩,⟨Z1814,Z5296,Z1814,Z1814⟩,⟨Z2484,Z6150,Z2484,Z2484⟩,⟨Z3495,(R Z6997 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3735,Z7160,(R u68 Z172 68)⟩,⟨Z1079,(R Z4772 u78 78),Z1079,Z1079⟩,⟨Z2003,Z5560,Z2003,Z2003⟩,⟨(R u117 Z2747 117),Z6514,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3980 u78 78) u86 86),(R Z7414 u95 95),(R u1 Z398 1)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z4882 u78 78),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2215,Z5738,Z2215,Z2215⟩,⟨(R u121 Z2942 121),Z6738,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4334,(R Z7562 u46 46),(R Z621 u15 15)⟩,⟨(R u96 Z1646 96),(R Z5173 u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5974,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z6859 u46 46),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z871,(R Z4562 u106 106),Z7746,Z871⟩,⟨(R u68 Z1851 68),Z5447,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6214,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3550,Z7057,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3611,Z7085,(R u65 Z24 65)⟩,⟨Z952,Z4615,Z7801,Z952⟩,⟨(R u117 Z1907 117),Z5481,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2634,Z6321,Z2634,Z2634⟩⟩,⟨⟨Z244,Z3789,(R Z7260 u95 95),Z244⟩,⟨Z1155,(R Z4812 u78 78),Z1155,Z1155⟩,⟨Z2058,(R Z5664 u106 106),Z2058,Z2058⟩,⟨(R u53 Z2819 53),(R Z6590 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4024 u78 78),(R Z7456 u95 95),(R Z514 u15 15)⟩,⟨(R Z1392 u95 95),(R Z5088 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2240,(R Z5778 u106 106),Z2240,Z2240⟩,⟨(R u121 Z3039 121),(R Z6775 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4394,(R Z7627 u46 46),(R Z676 u46 46)⟩,⟨Z1729,Z5233,Z1729,Z1729⟩,⟨(R u79 Z2434 79),Z6034,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3376,Z6920,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3674,Z7116,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z4671,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,Z5523,Z1952,Z1952⟩,⟨(R u60 Z2681 60),Z6378,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u79 Z322 79),Z3858,Z7320,(R u79 Z322 79)⟩,⟨(R u120 Z1215 120),(R Z4843 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u57 Z2089 57),Z5691,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2895 120),(R Z6658 u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4150 u86 86) u106 106),(R Z7492 u95 95),(R u4 Z554 4)⟩,⟨Z1479,(R Z5129 u86 86),Z1479,Z1479⟩,⟨(R Z2293 u124 124),Z5809,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6802 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4487,(R Z7682 u46 46),(R (R u79 Z755 79) u95 95)⟩,⟨Z1788,(R Z5276 u106 106),Z1788,Z1788⟩,⟨(R u64 Z2460 64),Z6114,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3445,Z6966,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3712,(R (R Z7141 u46 46) u95 95),(R u68 Z160 68)⟩,⟨Z1023,(R (R Z4754 u78 78) u86 86),Z1023,Z1023⟩,⟨Z1975,(R Z5544 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z6466,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R Z7365 u95 95),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R (R Z4866 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5719,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u57 Z2929 57) u58 58),Z6719,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u68 Z590 68),Z4222,Z7528,(R u68 Z590 68)⟩,⟨(R u26 Z1519 26),(R (R Z5155 u86 86) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2345,Z5846,Z2345,Z2345⟩,⟨(R u64 Z3219 64),Z6840,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4530,Z7715,(R u96 Z803 96)⟩,⟨Z1818,Z5302,Z1818,Z1818⟩,⟨Z2491,Z6158,Z2491,Z2491⟩,⟨Z3505,(R Z7006 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3741,(R Z7167 u46 46),(R u1 Z176 1)⟩,⟨Z1093,(R Z4776 u78 78),Z1093,Z1093⟩,⟨Z2008,Z5566,Z2008,Z2008⟩,⟨Z2753,Z6526,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),(R Z3990 u78 78),Z7429,(R u65 Z424 65)⟩,⟨Z1342,(R Z4888 u78 78),Z1342,Z1342⟩,⟨Z2221,Z5752,Z2221,Z2221⟩,⟨(R u121 Z2977 121),Z6743,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4344,Z7575,(R u79 Z639 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5181 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2404,Z5986,Z2404,Z2404⟩,⟨Z3321,Z6869,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z882 26),(R Z4568 u106 106),(R Z7759 u46 46),(R u26 Z882 26)⟩,⟨(R u68 Z1859 68),(R Z5454 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6234,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,Z7063,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7091 u46 46),(R u65 Z29 65)⟩,⟨Z961,Z4622,Z7821,Z961⟩,⟨(R u117 Z1914 117),Z5488,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2645,(R Z6333 u46 46),Z2645,Z2645⟩⟩,⟨⟨Z251,Z3806,Z7294,Z251⟩,⟨Z1167,(R Z4817 u78 78),Z1167,Z1167⟩,⟨(R u120 Z2062 120),(R Z5670 u106 106),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6610,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4042 u78 78),Z7468,(R Z519 u15 15)⟩,⟨(R u60 (R u26 Z1409 26) 60),(R Z5101 u86 86),(R u60 (R u26 Z1409 26) 60),(R u60 (R u26 Z1409 26) 60)⟩,⟨(R u60 Z2245 60),Z5789,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6781,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4399,Z7640,(R u79 Z733 79)⟩,⟨Z1739,Z5256,Z1739,Z1739⟩,⟨Z2439,Z6054,Z2439,Z2439⟩,⟨Z3386,Z6933,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3682,Z7122,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,Z5530,Z1961,Z1961⟩,⟨(R u120 Z2704 120),Z6394,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3862,Z7333,(R u4 Z335 4)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z4849 u78 78) u106 106),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u121 Z2121 121),Z5700,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 Z2904 120),(R Z6674 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4162 u86 86),Z7504,(R u4 Z561 4)⟩,⟨(R Z1497 u95 95),(R Z5137 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2318 u46 46),Z5818,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6818,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z773,Z4508,Z7692,Z773⟩,⟨Z1796,Z5284,Z1796,Z1796⟩,⟨(R u64 Z2464 64),Z6126,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3458,(R Z6973 u95 95),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,(R Z7148 u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1033 53),(R (R Z4759 u78 78) u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1984,(R Z5550 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2738 117),Z6482,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,Z7383,(R u68 Z373 68)⟩,⟨(R u26 Z1291 26),(R Z4870 u78 78),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2194,Z5725,Z2194,Z2194⟩,⟨(R u121 Z2933 121),Z6726,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z605,Z4245,(R (R Z7535 u46 46) u95 95),Z605⟩,⟨Z1564,(R Z5159 u86 86),Z1564,Z1564⟩,⟨Z2377,Z5868,Z2377,Z2377⟩,⟨(R Z3258 u128 128),Z6845,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z833,Z4547,Z7724,Z833⟩,⟨(R u4 Z1828 4),Z5420,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2501 u128 128),Z6182,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3533,Z7042,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3758,Z7189,(R u65 Z206 65)⟩,⟨Z1101,(R Z4782 u78 78),Z1101,Z1101⟩,⟨Z2024,Z5572,Z2024,Z2024⟩,⟨(R u53 Z2761 53),Z6549,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z436,(R Z3995 u78 78),(R Z7435 u95 95),Z436⟩,⟨Z1353,(R Z4896 u78 78),Z1353,Z1353⟩,⟨Z2225,(R Z5759 u106 106),Z2225,Z2225⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6749,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z645,Z4362,Z7580,Z645⟩,⟨Z1659,(R Z5192 u86 86),Z1659,Z1659⟩,⟨Z2412,(R Z5994 u95 95),Z2412,Z2412⟩,⟨Z3331,Z6875,Z3331,Z3331⟩⟩,⟨⟨(R Z913 u86 86),(R Z4586 u106 106),Z7766,(R Z913 u86 86)⟩,⟨(R u68 Z1864 68),Z5463,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2581 u58 58),Z6254,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3572,Z7069,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7076,(R u1 Z14 1)⟩,⟨Z935,Z4594,(R Z7779 u95 95),Z935⟩,⟨(R u53 Z1879 53),(R Z5468 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2607,Z6298,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),Z3778,(R Z7198 u46 46),(R u65 Z214 65)⟩,⟨Z1137,(R (R Z4803 u78 78) u106 106),Z1137,Z1137⟩,⟨Z2029,Z5586,Z2029,Z2029⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6569 u95 95),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4010 u78 78) u106 106),Z7445,(R u26 Z459 26)⟩,⟨Z1369,(R (R Z5063 u86 86) u106 106),Z1369,Z1369⟩,⟨Z2233,(R Z5766 u106 106),Z2233,Z2233⟩,⟨(R u57 Z3012 57),Z6766,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z657,Z4375,(R Z7597 u95 95),Z657⟩,⟨(R u65 Z1698 65),Z5220,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2424 u15 15),Z6010,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3352,(R Z6892 u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7103 u46 46),(R u65 Z34 65)⟩,⟨Z969,Z4648,(R Z7843 u46 46),Z969⟩,⟨Z1928,Z5497,Z1928,Z1928⟩,⟨Z2661,Z6350,Z2661,Z2661⟩⟩,⟨⟨Z281,Z3833,Z7301,Z281⟩,⟨(R Z1180 u95 95),(R Z4824 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u120 Z2070 120),Z5675,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u117 Z2844 117),Z6630,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4048 u78 78),(R Z7475 u46 46),(R u79 Z532 79)⟩,⟨Z1447,(R Z5108 u86 86),Z1447,Z1447⟩,⟨Z2264,Z5796,Z2264,Z2264⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6788,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4418,(R Z7653 u95 95),(R u79 Z742 79)⟩,⟨(R Z1763 u106 106),Z5266,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2444,Z6078,Z2444,Z2444⟩,⟨Z3424,Z6941,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3690,Z7131,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),Z4706,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,Z5535,Z1968,Z1968⟩,⟨(R u53 Z2723 53),Z6422,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R Z7344 u95 95),(R u4 Z346 4)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4857 u78 78),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2131 u106 106),(R Z5710 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u120 Z2910 120) u128 128),(R Z6689 u46 46),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4185 u86 86),Z7516,(R u68 Z577 68)⟩,⟨(R u26 Z1506 26),(R Z5142 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2325,Z5830,Z2325,Z2325⟩,⟨Z3203,(R Z6825 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4516 u106 106),(R Z7699 u95 95),(R (R Z783 u15 15) u32 32)⟩,⟨Z1805,Z5291,Z1805,Z1805⟩,⟨(R Z2476 u46 46),(R Z6134 u95 95),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3475,(R Z6983 u95 95),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3727,Z7155,(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R (R Z4767 u78 78) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1998,Z5557,Z1998,Z1998⟩,⟨(R u117 Z2743 117),Z6502,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z387,Z3892,(R Z7402 u95 95),Z387⟩,⟨(R u26 Z1302 26),(R Z4877 u78 78),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨(R u121 Z2939 121),Z6735,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,Z4322,Z7544,Z618⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5170 u86 86),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5962,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z6854 u95 95),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4558 u106 106),(R (R Z7737 u46 46) u95 95),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),Z5426,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2506 u128 128),Z6202,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3545,Z7053,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7080,(R u65 Z21 65)⟩,⟨Z945,Z4602,(R Z7788 u95 95),Z945⟩,⟨(R u117 Z1900 117),Z5476,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2613,Z6310,Z2613,Z2613⟩⟩,⟨⟨Z228,Z3784,Z7238,Z228⟩,⟨Z1151,(R Z4807 u78 78),Z1151,Z1151⟩,⟨(R Z2054 u56 56),Z5661,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2806,(R Z6582 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4021 u78 78),(R Z7449 u46 46),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1389 u95 95),(R Z5067 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2237,(R Z5772 u106 106),Z2237,Z2237⟩,⟨(R u121 Z3036 121),(R Z6770 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z664,(R Z4382 u106 106),(R (R Z7601 u46 46) u95 95),Z664⟩,⟨Z1718,Z5228,Z1718,Z1718⟩,⟨(R u79 Z2431 79),Z6018,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3359,Z6904,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,Z7113,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z4668,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1948 u46 46),Z5508,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2666,(R Z6366 u95 95),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z315 79),Z3840,Z7305,(R u79 Z315 79)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4840 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2078,Z5685,Z2078,Z2078⟩,⟨(R u117 Z2848 117),Z6642,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z546,(R Z4142 u86 86),(R Z7483 u46 46),Z546⟩,⟨Z1471,(R Z5114 u86 86),Z1471,Z1471⟩,⟨(R Z2290 u106 106),Z5802,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6795,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4482,(R Z7657 u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1777,(R Z5270 u106 106),Z1777,Z1777⟩,⟨Z2448,Z6094,Z2448,Z2448⟩,⟨Z3430,(R Z6950 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3707,(R Z7137 u95 95),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),Z4731,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,Z5541,Z1972,Z1972⟩,⟨(R u53 Z2727 53),Z6442,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3877,Z7357,(R u4 Z353 4)⟩,⟨(R u121 Z1274 121),(R (R Z4861 u78 78) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R Z5716 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2926 57),Z6716,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4210,Z7525,(R u68 Z586 68)⟩,⟨Z1510,(R (R Z5149 u86 86) u106 106),Z1510,Z1510⟩,⟨Z2336,Z5841,Z2336,Z2336⟩,⟨(R Z3207 u128 128),(R Z6835 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4525,(R Z7703 u95 95),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1815,Z5297,Z1815,Z1815⟩,⟨Z2485,(R Z6153 u46 46),Z2485,Z2485⟩,⟨Z3496,(R Z7003 u95 95),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3737,(R Z7163 u46 46),(R u68 Z173 68)⟩,⟨Z1087,(R Z4773 u78 78),Z1087,Z1087⟩,⟨Z2004,Z5561,Z2004,Z2004⟩,⟨(R u117 Z2748 117),(R Z6517 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3982 u78 78),(R Z7419 u46 46),(R u65 Z415 65)⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z4883 u78 78),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2216,Z5742,Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R Z6739 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z625 u15 15),Z4341,Z7568,(R Z625 u15 15)⟩,⟨(R u96 Z1649 96),(R Z5176 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,Z5977,Z2401,Z2401⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z6860,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4563 u106 106),Z7749,(R u26 Z875 26)⟩,⟨(R u68 Z1853 68),Z5449,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3551,Z7058,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7086 u95 95),(R u65 Z25 65)⟩,⟨Z954,Z4616,Z7806,Z954⟩,⟨(R u117 Z1909 117),Z5483,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2635,Z6322,Z2635,Z2635⟩⟩,⟨⟨Z248,Z3801,(R (R Z7261 u46 46) u95 95),Z248⟩,⟨Z1156,(R Z4814 u78 78),Z1156,Z1156⟩,⟨(R u120 Z2059 120),(R Z5665 u106 106),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2820 53),(R Z6594 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4026 u78 78),(R (R Z7457 u46 46) u95 95),(R Z515 u15 15)⟩,⟨(R Z1393 u95 95),(R Z5095 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2241,(R Z5781 u106 106),Z2241,Z2241⟩,⟨(R u121 Z3040 121),Z6776,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4395,Z7633,(R Z677 u46 46)⟩,⟨Z1734,Z5234,Z1734,Z1734⟩,⟨(R u79 Z2436 79),Z6042,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3382,(R Z6923 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,Z7118,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z4672,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z5524,Z1954,Z1954⟩,⟨(R u120 Z2693 120),Z6382,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u79 Z327 79),Z3859,(R Z7323 u95 95),(R u79 Z327 79)⟩,⟨(R u96 Z1216 96),(R Z4844 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2091 57),Z5692,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 Z2897 120),Z6662,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4151 u86 86) u106 106),Z7501,(R u4 Z555 4)⟩,⟨Z1481,(R Z5131 u86 86),Z1481,Z1481⟩,⟨(R (R Z2294 u106 106) u124 124),Z5810,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6803,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4490,(R Z7688 u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1789,Z5277,Z1789,Z1789⟩,⟨Z2461,Z6118,Z2461,Z2461⟩,⟨Z3446,(R Z6967 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,(R Z7142 u95 95),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R (R Z4756 u78 78) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,(R Z5545 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z6470,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R (R Z7366 u46 46) u95 95),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R (R Z4867 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5720,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2930 121),Z6721,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4226,(R Z7531 u95 95),(R u68 Z592 68)⟩,⟨Z1520,(R (R Z5156 u86 86) u106 106),Z1520,Z1520⟩,⟨Z2346,Z5852,Z2346,Z2346⟩,⟨(R u64 Z3220 64),Z6842,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4534,Z7718,(R u96 Z804 96)⟩,⟨(R u4 Z1822 4),Z5305,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2493,Z6162,Z2493,Z2493⟩,⟨Z3527,(R Z7027 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3750,(R Z7168 u46 46),(R u1 Z180 1)⟩,⟨Z1095,(R Z4777 u78 78),Z1095,Z1095⟩,⟨Z2010,Z5567,Z2010,Z2010⟩,⟨(R u53 Z2758 53),Z6538,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3992 u78 78),(R Z7430 u46 46),(R u65 Z428 65)⟩,⟨Z1346,(R Z4889 u78 78),Z1346,Z1346⟩,⟨Z2222,(R Z5753 u106 106),Z2222,Z2222⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z6744 u46 46),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4346,Z7576,(R u79 Z640 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5182 u86 86),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2406,Z5989,Z2406,Z2406⟩,⟨Z3323,(R Z6870 u46 46),Z3323,Z3323⟩⟩,⟨⟨Z887,(R Z4570 u106 106),Z7760,Z887⟩,⟨(R u68 Z1860 68),Z5456,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6238,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,(R Z7064 u46 46),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,Z7096,(R u65 Z30 65)⟩,⟨Z964,Z4626,Z7824,Z964⟩,⟨(R u117 Z1917 117),Z5489,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2646,(R Z6334 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3808,Z7295,(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1176 u95 95),(R Z4818 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u120 Z2064 120),(R Z5671 u106 106),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6614 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z523,(R Z4044 u78 78),Z7469,Z523⟩,⟨(R u60 (R u26 Z1410 26) 60),(R Z5104 u86 86),(R u60 (R u26 Z1410 26) 60),(R u60 (R u26 Z1410 26) 60)⟩,⟨(R u60 Z2248 60),Z5790,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6782,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4402,(R Z7643 u95 95),(R u79 Z735 79)⟩,⟨Z1744,Z5257,Z1744,Z1744⟩,⟨(R u79 Z2440 79),Z6058,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3388,Z6934,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3683,Z7123,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z4690,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨(R u120 Z2705 120),Z6406,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3863,(R Z7334 u95 95),(R u4 Z339 4)⟩,⟨Z1235,(R Z4850 u78 78),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5701,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u120 Z2906 120) u128 128),Z6677,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4166 u86 86),Z7509,(R u4 Z563 4)⟩,⟨Z1498,(R (R Z5138 u86 86) u106 106),Z1498,Z1498⟩,⟨(R Z2319 u46 46),Z5821,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3158,Z6819,Z3158,Z3158⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4509,(R Z7693 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨Z1797,Z5285,Z1797,Z1797⟩,⟨(R u64 Z2471 64),Z6129,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3469,Z6977,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,Z7149,(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R (R Z4760 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1985,Z5551,Z1985,Z1985⟩,⟨(R u117 Z2739 117),Z6493,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R Z7392 u46 46),(R u68 Z377 68)⟩,⟨(R u26 Z1294 26),(R Z4871 u78 78),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2195,Z5726,Z2195,Z2195⟩,⟨(R u121 Z2934 121),(R Z6727 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z606,Z4246,(R Z7536 u95 95),Z606⟩,⟨Z1566,(R Z5163 u86 86),Z1566,Z1566⟩,⟨Z2382,Z5954,Z2382,Z2382⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6850 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4550,(R Z7727 u46 46),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z5421 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2502,Z6186,Z2502,Z2502⟩,⟨Z3534,(R Z7044 u95 95),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3760,Z7190,(R u65 Z207 65)⟩,⟨Z1129,(R Z4783 u78 78),Z1129,Z1129⟩,⟨Z2025,Z5575,Z2025,Z2025⟩,⟨(R u53 Z2762 53),Z6550,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z440,(R Z3996 u78 78),Z7438,Z440⟩,⟨Z1358,(R Z4897 u78 78),Z1358,Z1358⟩,⟨Z2226,(R Z5760 u106 106),Z2226,Z2226⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6752,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z650 u78 78),Z4364,(R Z7584 u46 46),(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5212 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,Z5998,Z2413,Z2413⟩,⟨Z3333,(R Z6878 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R Z914 u90 90),(R Z4587 u106 106),(R Z7769 u95 95),(R Z914 u90 90)⟩,⟨Z1865,(R Z5464 u106 106),Z1865,Z1865⟩,⟨(R Z2582 u58 58),Z6262,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3574,Z7070,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37033 ok37033)
