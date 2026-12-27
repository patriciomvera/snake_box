import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s34503 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440955) (lf 1153035864151556122) (lf 90119)) (node (lf 2751782949) (lf 963872580610506780) (lf 2751782949) (lf 2751782949)) (node (lf 55531042021443) (lf 7896161328929044070458) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 6789068428839538032652) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1006739467) (lf 3506535) (lf 17181179998) (lf 1006739467)) (node (lf 130304812884109) (lf 7822230229749414133804) (lf 130304812884109) (lf 130304812884109)) (node (lf 927853687049044106) (lf 963886876006727764) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211047) (lf 720658413281001486) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422773267) (lf 954858787440328750) (lf 1153024871048380472) (lf 3422773267)) (node (lf 33538661834773) (lf 837765194913890350) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107586627) (lf 1022418280415428628) (lf 6107586627) (lf 6107586627)) (node (lf 1040503) (lf 6789077440436839301140) (lf 1040503) (lf 1040503))) (node (node (lf 12483518602) (lf 117656670470230) (lf 990910679236673616) (lf 12483518602)) (node (lf 4094124077) (lf 1144013269855060020) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764553) (lf 1044959919260631078) (lf 119311441764553) (lf 119311441764553)) (node (lf 3547567) (lf 120957017702422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3342661) (lf 936839992696242214) (lf 1335435)) (node (lf 15637749925) (lf 963883575726948380) (lf 15637749925) (lf 15637749925)) (node (lf 56630687948871) (lf 1144016568390123578) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161833) (lf 855771899526365196) (lf 7584161833) (lf 7584161833))) (node (node (lf 42333143965709) (lf 3408249) (lf 140748494979108) (lf 42333143965709)) (node (lf 91277957880799342247591950) (lf 7527109346167288709164) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301325) (lf 1144031961552732246) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913489) (lf 87970460450830) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 98964972896308) (lf 120958627856440) (lf 46732801187861)) (node (lf 99517816152213) (lf 1144009971320176686) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 1022435872735952918) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693417238545760312) (lf 87970863104020) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 6375858203) (lf 1144040757645852679) (lf 140753059414120) (lf 6375858203)) (node (lf 68723570810925) (lf 139650460008506) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938767) (lf 972878681226281016) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178773) (lf 990895282181341206) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3211601) (lf 1044936279357980728) (lf 122887)) (node (lf 11611234443) (lf 1035945568885194780) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 112156897656908) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 8560081960708442816524) (lf 614443) (lf 614443))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 7010591507102250238000) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 963864884968865836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 138546787516516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111830139851395718072385586) (lf 7010591488410552565774) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 16912449541) (lf 140752253845564) (lf 963853893275631750)) (node (lf 466997) (lf 12080513076) (lf 466997) (lf 466997)) (node (lf 9002984002601856041108) (lf 140752723329050) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224653501) (lf 8560117993903508357140) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11476967587) (lf 94565516541980) (lf 11476967587) (lf 11476967587)) (node (lf 8523341871) (lf 117661971955796) (lf 8523341871) (lf 8523341871)) (node (lf 17248755921) (lf 1022431477910601798) (lf 17248755921) (lf 17248755921)) (node (lf 3522847) (lf 828750302701617178) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014184452) (lf 3440987) (lf 1044942876427747396) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 138546787516444) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 963883577471844430) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 990900779068473356) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 8926298140) (lf 990899681972748336) (lf 9731956877)) (node (lf 97318457409704) (lf 9371756733043346669614) (lf 97318457409704) (lf 97318457409704)) (node (lf 62127843434513) (lf 1130488178395004942) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 882783598598979598) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 112159112429644) (lf 8560226106682844512324) (lf 12416393365)) (node (lf 105016045559987) (lf 918833287546896436) (lf 105016045559987) (lf 105016045559987)) (node (lf 118211661586583) (lf 127558583844968) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953151) (lf 120956211937300) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 810740302977712260) (lf 1135006070465789980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 175926021685304) (lf 17046683738) (lf 175926021685304) (lf 175926021685304)) (node (lf 1859779) (lf 127558584336488) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 1153018271965249562) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 120956614590490) (lf 286731)) (node (lf 3288670245) (lf 102262098051100) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 9371900854828492554298) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 990873291277369356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403029131) (lf 3285391) (lf 6936768495413189017636) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 9371756731943835041836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386436) (lf 1144030862041104468) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 1153003977508569102) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 1035923580733145134) (lf 990899682509619256) (lf 14161191059)) (node (lf 31339638464533) (lf 9371783754641110941742) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1022435872601735188) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 720660612706942996) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537051025429) (lf 1144031961552699399) (lf 120960238469200) (lf 33537051025429)) (node (lf 33539064504349) (lf 1035926877858742324) (lf 33539064504349) (lf 33539064504349)) (node (lf 977398781112287384) (lf 1130506872374657072) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227913) (lf 747680007824130070) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3260743) (lf 882802294725836848) (lf 1597603)) (node (lf 1400875) (lf 113257214492700) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 9298086866831360507980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108541313192) (lf 87970326233100) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 990888686185218086) (lf 81000833945388945089052676)) (node (lf 105015240155307) (lf 9297996777246626889772) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306960629901) (lf 1135024762163953750) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992432) (lf 7674584203072756809742) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980840616371656237060) (lf 12483338298) (lf 1153049060304551992) (lf 83418980840616371656237060)) (node (lf 134702591025317) (lf 9298194936729743179822) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237829) (lf 124805308432410) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007675) (lf 6936714443421567451156) (lf 1007675) (lf 1007675))) (node (node (lf 6375858191) (lf 1144052852273938437) (lf 6375858191) (lf 6375858191)) (node (lf 139100906021037) (lf 13690945612) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376087631) (lf 140749837197368) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 891795195900248086) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3375445) (lf 120958896832572) (lf 1171591)) (node (lf 12550758563) (lf 6711623708) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 1035940071327170636) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 7231952416195958210572) (lf 1941707) (lf 1941707))) (node (node (lf 783705509597364358) (lf 3539327) (lf 8560118009296671146032) (lf 783705509597364358)) (node (lf 3288719405) (lf 94565516918828) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 9372081023002843512934) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007251) (lf 828740403070435342) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 17046683655) (lf 1153035866567475262) (lf 1253401)) (node (lf 12416614568) (lf 7600896326860307644468) (lf 12416614568) (lf 12416614568)) (node (lf 48934106587207) (lf 124806919094328) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513900345131228) (lf 8560136008302017871892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 927837185984806940) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 138552693194836) (lf 8523341883) (lf 8523341883)) (node (lf 140752254075088) (lf 1044959921408114758) (lf 140752254075088) (lf 140752254075088)) (node (lf 3227941) (lf 936836693758705690) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3318163) (lf 1044943975939375174) (lf 1646727)) (node (lf 103915460059301) (lf 95669054717996) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 1035941170838716494) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 972854491634925580) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 810742499852582956) (lf 1153035865627951152) (lf 10805715085)) (node (lf 97318323159184) (lf 116559910174766) (lf 97318323159184) (lf 97318323159184)) (node (lf 12396716465226540187664) (lf 1130507969604599822) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958517) (lf 1153030365788028942) (lf 958517) (lf 958517))) (node (node (lf 14564139161) (lf 113258623877198) (lf 140752253911108) (lf 14564139161)) (node (lf 103916399648923) (lf 927840486801653812) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108004270019068054) (lf 1022418281489170468) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118619838) (lf 1153049057888632852) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 56628003266595) (lf 13825064988) (lf 56628003266595) (lf 56628003266595)) (node (lf 1597507) (lf 17046683748) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 17181728862) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 828747000140202010) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 1153049058291286042) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 963882476215304220) (lf 7046832169) (lf 7046832169)) (node (lf 117111747289283) (lf 9371909862027747311674) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 990874390789013516) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476787339) (lf 3457393) (lf 1153018272636338212) (lf 11476787339)) (node (lf 26941189349415) (lf 116559775957036) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301387) (lf 1035944470044786772) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735087) (lf 8559982882616152113166) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 1135002771930857479) (lf 990900782021263416) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 927837188266770478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 140752723279892) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 738678309751390228) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279038238836817932) (lf 139646433181703) (lf 1153049061915164752) (lf 1279038238836817932)) (node (lf 68723570860061) (lf 113262180548666) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696389844702937114) (lf 936845487771353136) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178765) (lf 7010591492808599076886) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3457357) (lf 96767761432624) (lf 172037)) (node (lf 3959808043) (lf 116554273030172) (lf 3959808043) (lf 3959808043)) (node (lf 127007486173379) (lf 8486457149184428113996) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 7674584201973245181964) (lf 893003) (lf 893003))) (node (node (lf 774698310208405636) (lf 3391869) (lf 8560118003799113007142) (lf 774698310208405636)) (node (lf 131403519221927) (lf 9298077842039919706156) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 7517012058) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 7674593210272011567118) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 14228168788) (lf 7969930291925018607676) (lf 810731505810817156)) (node (lf 134702322458773) (lf 102266661453876) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 1130507970409906202) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 7674638249566820237332) (lf 2072701) (lf 2072701))) (node (node (lf 2617548835) (lf 11543085084) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198956) (lf 139651667968076) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523604055) (lf 124807186989116) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 8560262110191096102934) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3424599) (lf 936853186835775550) (lf 204807)) (node (lf 33538124898341) (lf 139646433181724) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047094345) (lf 1144026463994773580) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 990895281510252556) (lf 1958091) (lf 1958091))) (node (node (lf 927837190347636870) (lf 95666437472284) (lf 7674692308155511570480) (lf 927837190347636870)) (node (lf 62125695688721) (lf 1144008871808630828) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071971074416656582) (lf 1022425976460066828) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023603) (lf 990895281644470286) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 102263507681338) (lf 1044956072580546622) (lf 3825410069)) (node (lf 101716906541208) (lf 9297996781644673400884) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641372183) (lf 138001461280830) (lf 52232641372183) (lf 52232641372183)) (node (lf 9335178535360133824700) (lf 990899680093700116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894341157) (lf 1144009971319816220) (lf 55528894341157) (lf 55528894341157)) (node (lf 17047216314) (lf 126458199326806) (lf 17047216314) (lf 17047216314)) (node (lf 140751985574048) (lf 124808529166416) (lf 140751985574048) (lf 140751985574048)) (node (lf 3260711) (lf 1044923084815794202) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646725) (lf 3424613) (lf 1044949473497514064) (lf 1646725)) (node (lf 97318390243469) (lf 7895990184446622285868) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214667) (lf 113257214672974) (lf 5302214667) (lf 5302214667)) (node (lf 8389501005) (lf 140752253452300) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 954857684640038919) (lf 1044956071641022512) (lf 14027071633)) (node (lf 11289668610479358230546) (lf 126455514972206) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 14027448465) (lf 124804099981326) (lf 14027448465) (lf 14027448465)) (node (lf 7852564565) (lf 972855591146553358) (lf 7852564565) (lf 7852564565))) (node (node (lf 50029725442059) (lf 1144027563976278094) (lf 1153035867104346182) (lf 50029725442059)) (node (lf 105015911211163) (lf 954862084565925940) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1044959919126413348) (lf 1777753) (lf 1777753)) (node (lf 17249059068) (lf 1153006177068728342) (lf 17249059068) (lf 17249059068))) (node (node (lf 127005338443943) (lf 819228) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161584323) (lf 16912449648) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7010402336126691033100) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309875) (lf 1153024869035114522) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 936838893184614436) (lf 1597573)) (node (lf 12416524455) (lf 112157702848540) (lf 12416524455) (lf 12416524455)) (node (lf 954873085387358340) (lf 1144016568389943354) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129454227529) (lf 1153006176397639692) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 1153022670682914852) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 126455380754476) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301381) (lf 117654455795798) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 846764700405825550) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 918833288956182580) (lf 1153035866164822072) (lf 29139004465171)) (node (lf 101716973740197) (lf 95664223240238) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486623812) (lf 1130506870629826582) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7047159865) (lf 855771900063236116) (lf 7047159865) (lf 7047159865))) (node (node (lf 4228079639) (lf 139646903238756) (lf 140751984640088) (lf 4228079639)) (node (lf 4094009373) (lf 12483067962) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1044959919931719728) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 828744801116946454) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3440975) (lf 855785095008075832) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 1135023662652096540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466154191170060422) (lf 8486466156383682871372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 6936768482219049484300) (lf 909387) (lf 909387))) (node (node (lf 918828891648401540) (lf 3506557) (lf 990896382766727206) (lf 918828891648401540)) (node (lf 105015105872015) (lf 954857685043019820) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784583) (lf 138546787516506) (lf 52232238784583) (lf 52232238784583)) (node (lf 974931) (lf 7674638246268285353998) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 737287) (lf 990910677894496316) (lf 1237015)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 124809334964250) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065690684) (lf 6936804515414115024916) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3422871587) (lf 954857684640038940) (lf 3422871587) (lf 3422871587)) (node (lf 4228341807) (lf 13825245262) (lf 4228341807) (lf 4228341807)) (node (lf 14832836769) (lf 138003474792510) (lf 14832836769) (lf 14832836769)) (node (lf 3473693) (lf 1044917583902130198) (lf 3473693) (lf 3473693)))) (node (node (node (lf 598033) (lf 3277145) (lf 140750240350270) (lf 598033)) (node (lf 33538393350157) (lf 139646433263644) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 9371900865823608832078) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 1153025967607234572) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 102263507337244) (lf 8560136023695180660784) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 98967723868206) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071971074416623758) (lf 124803965763596) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1859795) (lf 1153025967741452302) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 963882479369502796) (lf 7674737355146901635140) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 7896125296833490157620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 124809066578008) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 1153035863748902932) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499043) (lf 954862082686615580) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228358193) (lf 819290) (lf 4228358193) (lf 4228358193)) (node (lf 843875) (lf 124809066037336) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 6936768489915630878746) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384601) (lf 3359079) (lf 14765260894) (lf 1384601)) (node (lf 130304007577741) (lf 9371729710346070769708) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 1144027563506401358) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 6936642382528994508814) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 810743599364210734) (lf 7010609525898806263864) (lf 1543675923)) (node (lf 12550824099) (lf 7527109347266800336942) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 124805308383252) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 140752253468686) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107389979) (lf 116557158940756) (lf 120959567380550) (lf 6107389979)) (node (lf 9224218816401005428890) (lf 963869283015376948) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385289) (lf 1022425978204897318) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 855771900197453846) (lf 3326211) (lf 3326211))) (node (node (lf 1035920284480454790) (lf 17046683676) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8338874188302428700867) (lf 918836585276473402) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 639588119208902668) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473717) (lf 990899680496353306) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 990910675612794906) (lf 155655)) (node (lf 3288670247) (lf 102260621656092) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 954865381624414266) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 6936642381429482881036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812045835) (lf 3359083) (lf 140753058922600) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 810742496966901804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 9371909876321398472788) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 6789077437138304417806) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 963865986695086126) (lf 990896383974686776) (lf 10134659219)) (node (lf 29140480991253) (lf 8486340039101441851438) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586579) (lf 1022420479438716948) (lf 6107586579) (lf 6107586579)) (node (lf 974951) (lf 6936651393026784149524) (lf 974951) (lf 974951))) (node (node (lf 102264984453258) (lf 1035945571099918422) (lf 972891875030270032) (lf 102264984453258)) (node (lf 4094124061) (lf 1035926877187637300) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 140752723427366) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 87970997321750) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3162439) (lf 828759099197292592) (lf 1597579)) (node (lf 12416589993) (lf 113255738097692) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 9372080998813587701818) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638249672) (lf 936836692819181580) (lf 15638249672) (lf 15638249672))) (node (node (lf 42334217707533) (lf 3424633) (lf 1153049058962374692) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 7822257251347178405932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1035945568885309526) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913457) (lf 1044923084010487822) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83417800140907063963435012) (lf 1135006071070359604) (lf 1044956072177893432) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 1035923578652753966) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330785989) (lf 124809334931478) (lf 121510330785989) (lf 121510330785989)) (node (lf 1024123) (lf 1044923084413141012) (lf 1024123) (lf 1024123))) (node (node (lf 4228046863) (lf 138547391594608) (lf 140753058463838) (lf 4228046863)) (node (lf 68723570810909) (lf 113263388508236) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451415) (lf 972878682836893752) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 1153024868766679062) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3244369) (lf 140749837697080) (lf 188423)) (node (lf 11745452195) (lf 117655261069340) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 112157702963276) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1153018271025725452) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113809185431691) (lf 3441023) (lf 7231952435987167510576) (lf 113809185431691)) (node (lf 8781505959783715618958) (lf 963864885774172204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364581849158054887438) (lf 139646433362020) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023669) (lf 7305739393590442262542) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 16912523388) (lf 140750105591868) (lf 963853893275631750)) (node (lf 466985) (lf 138550545711156) (lf 466985) (lf 466985)) (node (lf 9003002017000365523092) (lf 124805576917028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224522429) (lf 1153022669609173012) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013838499) (lf 1135001672419213340) (lf 12013838499) (lf 12013838499)) (node (lf 1040447) (lf 14227816532) (lf 1040447) (lf 1040447)) (node (lf 14564335777) (lf 1022435875957178438) (lf 14564335777) (lf 14564335777)) (node (lf 3457315) (lf 846764701211131930) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1187975) (lf 3473755) (lf 140750643003460) (lf 1187975)) (node (lf 97318390292645) (lf 139646433361948) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 9298122896727891165262) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 990906276626694156) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715087) (lf 8926396444) (lf 1153029268558086192) (lf 10805715087)) (node (lf 797232803100295312) (lf 102266258800686) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843418185) (lf 124805308334094) (lf 62127843418185) (lf 62127843418185)) (node (lf 1024117) (lf 1153029266276384782) (lf 1024117) (lf 1024117))) (node (node (lf 14563877013) (lf 1135019265209892940) (lf 8560262135479863541828) (lf 14563877013)) (node (lf 105016045559979) (lf 9371864822732938641460) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804116066455) (lf 17181728928) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887615) (lf 1044956069761974292) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 810742502000967812) (lf 1144013269854748700) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926021685296) (lf 15435874404) (lf 175926021685296) (lf 175926021685296)) (node (lf 1859747) (lf 17181671523) (lf 1859747) (lf 1859747)) (node (lf 3359023) (lf 6936804518712649908250) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 1044956070164627482) (lf 548875)) (node (lf 3825541157) (lf 1135009369000722460) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 963872580879171642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1153002877862707212) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3375473) (lf 7674638258362913259556) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 102266124582956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 1035944469373681748) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 720660612304289806) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 95666438012974) (lf 1153029269094957112) (lf 10403111059)) (node (lf 33538661720085) (lf 918829989012013102) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 124809334915092) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 6789095454835348815892) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537051025421) (lf 8926298202) (lf 140752254009424) (lf 33537051025421)) (node (lf 68723570860085) (lf 1144013269855240244) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909840411) (lf 1022425978875985968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 6936768487716607623190) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 936845490254381104) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1135020364117164060) (lf 3154485291) (lf 3154485291)) (node (lf 118211393167559) (lf 9371873843126332932172) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541313192) (lf 1044923083876270092) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 8560081975002093977638) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 9371783753541599313964) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 1144031961552912470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510795824) (lf 990882087504740366) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190675) (lf 12482723847) (lf 990899682778054716) (lf 99516071190675)) (node (lf 134702591025301) (lf 1135002771931398190) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007239381) (lf 137999447965722) (lf 134705007239381) (lf 134705007239381)) (node (lf 2072827) (lf 990882087907393556) (lf 2072827) (lf 2072827))) (node (node (lf 1288063580033433614) (lf 1144052852743716988) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 139100905971885) (lf 13691027532) (lf 139100905971885) (lf 139100905971885)) (node (lf 8523604059) (lf 140752723574840) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 1153030366324899862) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3424597) (lf 103364831199292) (lf 1237127)) (node (lf 12550758539) (lf 126450683035676) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 1144026463994675276) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 7674674273965792755724) (lf 1941675) (lf 1941675))) (node (node (lf 927820697673220230) (lf 8926216199) (lf 1153022671488221232) (lf 927820697673220230)) (node (lf 62125695688749) (lf 1135001672419590188) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858267791) (lf 1144052852273938544) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007219) (lf 8560117990604973473806) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 927843783054671879) (lf 990910678028714046) (lf 1677910037)) (node (lf 12416614552) (lf 7822257255745224917044) (lf 12416614552) (lf 12416614552)) (node (lf 52232775721031) (lf 124807187529788) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445872513900345131196) (lf 1153024868632461332) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 55528894275619) (lf 95663551791132) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341871) (lf 139652204838996) (lf 8523341871) (lf 8523341871)) (node (lf 120960776274080) (lf 140752723689542) (lf 120960776274080) (lf 120960776274080)) (node (lf 3260709) (lf 972865490777735194) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3514795) (lf 140750777221190) (lf 1187973)) (node (lf 95119232770189) (lf 7527055302971760164908) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 113257214591054) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 1153040261258608652) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456909) (lf 11543085061) (lf 990910677089189936) (lf 11879456909)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 936826794463068174) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566565) (lf 990906276760911886) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 113258623959118) (lf 140750642462788) (lf 1269787)) (node (lf 103916399583387) (lf 7896161325630509187124) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076770979996205891734) (lf 1022420480512458788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118554302) (lf 720660612841160726) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10846892702916925472774) (lf 14227767324) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4765294659) (lf 15435956326) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 140753059471464) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162419) (lf 1153022670011826202) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 792723705108496420) (lf 1138821)) (node (lf 7046897705) (lf 112156226453532) (lf 7046897705) (lf 7046897705)) (node (lf 117111747322053) (lf 102261293006906) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584161895) (lf 1153003977374351372) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624270987) (lf 3482023) (lf 6936804524210208047140) (lf 13624270987)) (node (lf 26941189349391) (lf 117659287601196) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 9371981933915436531796) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 1153006176531857422) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 1144009971790233646) (lf 891813887597920312) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 9298086850338686091310) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 1130488178931875862) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986815065) (lf 792721505279934484) (lf 7986815065) (lf 7986815065))) (node (node (lf 1279055281468424212) (lf 126452763508836) (lf 120960775340120) (lf 1279055281468424212)) (node (lf 4094074925) (lf 116560715481146) (lf 4094074925) (lf 4094074925)) (node (lf 12765696388194831515674) (lf 120958091026480) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 7305739397988488773654) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3490125) (lf 1044931881311469616) (lf 303109)) (node (lf 3154468875) (lf 116554944118812) (lf 3154468875) (lf 3154468875)) (node (lf 127008023109831) (lf 954875278705459276) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 738667311011233804) (lf 892971) (lf 892971))) (node (node (lf 918813498284261508) (lf 3416479) (lf 1153022670817132582) (lf 918813498284261508)) (node (lf 105015240155279) (lf 9371864818334892130348) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 139646433263706) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 990883187016384526) (lf 958547) (lf 958547))) (node (node (lf 954846693886673028) (lf 14362386518) (lf 990906279847919676) (lf 954846693886673028)) (node (lf 6936804533563976614036) (lf 112162266251316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 1022425977399590938) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436586065756268) (lf 990888684977258516) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2885984291) (lf 837764092583575580) (lf 2885984291) (lf 2885984291)) (node (lf 1135011022429913260) (lf 116562057658446) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523604047) (lf 1044959920737026108) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 1153040261929697302) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598023) (lf 3490135) (lf 120959031050302) (lf 598023)) (node (lf 24741897609229) (lf 126450683117596) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047159881) (lf 9372081008709192351820) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 846753702068322316) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 95666571690012) (lf 7969840213335401267248) (lf 1187857)) (node (lf 7583703085) (lf 1035922479812231212) (lf 7583703085) (lf 7583703085)) (node (lf 936862535504150670) (lf 1022431474018287628) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056419) (lf 1153024868229808142) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 1035930175722176519) (lf 140752253861950) (lf 5972893717)) (node (lf 1531963) (lf 9371783757939645825076) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 124807724400708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 8560172037099036901396) (lf 2089087) (lf 2089087))) (node (node (lf 88253503491431971867082756) (lf 12080021532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 14362214486) (lf 139650796044462) (lf 139650796044462)) (node (lf 1153042465383121056) (lf 1044959922079203408) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3309863) (lf 140748227035162) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253521) (lf 3457381) (lf 140751448309840) (lf 1253521)) (node (lf 130304007577765) (lf 783720899202629676) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107521091) (lf 1035941171509903438) (lf 6107521091) (lf 6107521091)) (node (lf 8389500973) (lf 140746884366348) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027202705) (lf 94566926286892) (lf 140752253747248) (lf 14027202705)) (node (lf 12550840499) (lf 11677859886) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 1044959917650018318) (lf 14027432137) (lf 14027432137)) (node (lf 7852564533) (lf 1153040261392826382) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738724379) (lf 1144027563506122759) (lf 972886377472131142) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 9298113875234985246772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973401685) (lf 140752723410980) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 792721505414152214) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427555) (lf 15435874332) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624729795) (lf 17046683760) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 7305550241306580729868) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 990896381961420826) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 972867690203643940) (lf 1138823)) (node (lf 15637749927) (lf 1135019264605519900) (lf 15637749927) (lf 15637749927)) (node (lf 954875284410613892) (lf 1035930175722520634) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258185) (lf 792721504743063564) (lf 7047258185) (lf 7047258185))) (node (node (lf 1155085) (lf 3539315) (lf 846766896207855652) (lf 1155085)) (node (lf 34637770711055) (lf 11543642156) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 1035945568885227606) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 855771899660582926) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190509587) (lf 954862082686615559) (lf 990910677626060856) (lf 46731190509587)) (node (lf 101716973740181) (lf 1035923578652672046) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308436063486623764) (lf 1130507970141470742) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693418338862825560) (lf 936836693356052500) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 6375563287) (lf 139647037456484) (lf 1153049062452035672) (lf 6375563287)) (node (lf 8389107757) (lf 126456320278586) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 140752723509296) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 8560117995003019984918) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3457359) (lf 936849888300892216) (lf 1351813)) (node (lf 11745468587) (lf 1144030862041055260) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 963882477960216652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 7674638245168773726220) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 3539325) (lf 1153025969352065062) (lf 1171471)) (node (lf 7010555477762724118670) (lf 954857686519414828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 139646433362010) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 990888684574605326) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 1089636) (lf 1153040264479834172) (lf 10256777027746147745798)) (node (lf 9002857884217955877012) (lf 12080332852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 138003474497562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224719069) (lf 7010591491709087449108) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422904355) (lf 963864884028997660) (lf 3422904355) (lf 3422904355)) (node (lf 516155) (lf 13825343566) (lf 516155) (lf 516155)) (node (lf 17248788689) (lf 138001460740158) (lf 17248788689) (lf 17248788689)) (node (lf 3490077) (lf 140747555454998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335897) (lf 3342681) (lf 936856485370658884) (lf 335897)) (node (lf 33538124849165) (lf 126451354222620) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 963883575995449422) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 7969876222341210996748) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 112159112134684) (lf 1153024870511509552) (lf 3288473613)) (node (lf 97318524526761) (lf 7822230230848925761582) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071970524325265550) (lf 1044959917515800588) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859763) (lf 7305793436785970806798) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 112159112249420) (lf 891820484667686980) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 918833286070501428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804250415303) (lf 15235514528) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 990910675210141716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517413531813) (lf 98962086723612) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228325425) (lf 15435874394) (lf 4228325425) (lf 4228325425)) (node (lf 811075) (lf 140752723837016) (lf 811075) (lf 811075)) (node (lf 3440941) (lf 7010555466210603302938) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3408231) (lf 127558114082920) (lf 1646745)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 9372081009808703979598) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 7674512145478718750734) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 11678031918) (lf 7231970454783723536440) (lf 1812111379)) (node (lf 12550824083) (lf 7600896323561772761134) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 1022407285298987028) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 140747018584078) (lf 16443416757) (lf 16443416757))) (node (node (lf 102264984453258) (lf 1144030862511161428) (lf 140752253927494) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 963869283820683316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 936839988602601510) (lf 5973385241) (lf 5973385241)) (node (lf 3416479) (lf 891800697216483350) (lf 3416479) (lf 3416479))) (node (node (lf 1035923583082487942) (lf 918836583665713180) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1613893) (lf 918836586081779770) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 1152999579327774732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522869) (lf 990900780007997466) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 972862188216320026) (lf 548871)) (node (lf 3825541159) (lf 102261292744732) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 954865382295502906) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2885787659) (lf 3391851) (lf 8560036937906308562980) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 810742498443296812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 116554944168020) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 6936651389728249266190) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 95666437832750) (lf 855785090578890808) (lf 10403094675)) (node (lf 33538930286629) (lf 837765195719196718) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 1022425976996937748) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 990874391325884436) (lf 974935) (lf 974935))) (node (node (lf 102264984453258) (lf 117656670568534) (lf 8560262142076933308496) (lf 102264984453258)) (node (lf 8389107771) (lf 98963563511860) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 1022418282294476848) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 1044923084547358742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3211591) (lf 846773497706807344) (lf 1335443)) (node (lf 15637815465) (lf 113256409186332) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 7896134317226884448332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249640) (lf 972865489838211084) (lf 15638249640) (lf 15638249640))) (node (node (lf 42334217805837) (lf 3449251) (lf 6789194543922755797030) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 837764094731173932) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 117655261184086) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 140748226936846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980732527781374738436) (lf 1144013269854748677) (lf 140752253812792) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 1135002771931299886) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785941) (lf 124804636852246) (lf 121510330785941) (lf 121510330785941)) (node (lf 1040507) (lf 140748226986004) (lf 1040507) (lf 1040507))) (node (node (lf 6375530511) (lf 139646903238768) (lf 6375530511) (lf 6375530511)) (node (lf 103916399665325) (lf 116561923440716) (lf 103916399665325) (lf 103916399665325)) (node (lf 6376087639) (lf 124809335210040) (lf 6376087639) (lf 6376087639)) (node (lf 3227925) (lf 990896381692985366) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3260753) (lf 855787294031331388) (lf 319495)) (node (lf 12550791339) (lf 1135024762163740700) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 1135019264605634636) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 6936804511016068513804) (lf 1958125) (lf 1958125))) (node (node (lf 113811198713999) (lf 3473791) (lf 7674674293757002055728) (lf 113811198713999)) (node (lf 8781505959233624260750) (lf 9298122878036193493036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 1135033558256975974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056437) (lf 7674674275065304383502) (lf 2056437) (lf 2056437))) (node (node (lf 117657945956486) (lf 16912449543) (lf 1153049060572987452) (lf 117657945956486)) (node (lf 466969) (lf 139650057355316) (lf 466969) (lf 466969)) (node (lf 9003002018649834291348) (lf 124805711134758) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664395965) (lf 990895282047123476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013854883) (lf 1144008871808172060) (lf 12013854883) (lf 12013854883)) (node (lf 4228341807) (lf 14227898452) (lf 4228341807) (lf 4228341807)) (node (lf 17248755873) (lf 124809335324742) (lf 17248755873) (lf 17248755873)) (node (lf 3178789) (lf 855771900465889306) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3490139) (lf 936857584882286662) (lf 1253511)) (node (lf 103915728511147) (lf 1144052852273938460) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638077641) (lf 9371909873022863589454) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 1153035863212032012) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 139646432673799) (lf 990900781484392496) (lf 11879456911)) (node (lf 97318457409680) (lf 112161863598126) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843418129) (lf 1022408384407977998) (lf 62127843418129) (lf 62127843418129)) (node (lf 958565) (lf 7969885230639977381902) (lf 958565) (lf 958565))) (node (node (lf 12416458905) (lf 963883578881130574) (lf 120959433162820) (lf 12416458905)) (node (lf 105016045559963) (lf 7822347327737772490804) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108004270019068102) (lf 1022408385884373028) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118619886) (lf 140752253517844) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 810742502202318980) (lf 12482723868) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 175926021652528) (lf 917604) (lf 175926021652528) (lf 175926021652528)) (node (lf 59930430971941) (lf 17181728988) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408175) (lf 7010591495007622332442) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 140752253567002) (lf 286739)) (node (lf 7046766629) (lf 1144016568389681180) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 963872581550260282) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 720658413146783756) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 3408241) (lf 792723700679311396) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 116555749556308) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 6936669404126758780942) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 1135002771930857477) (lf 7674737348549831868472) (lf 12013723795)) (node (lf 64324987297813) (lf 7896134300734210031662) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 124804502634516) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 990876590349172756) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 8926396506) (lf 1044949469739335760) (lf 33537050976269)) (node (lf 33539064438813) (lf 9372080995515052818484) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696389844703002698) (lf 936845486160740400) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293449) (lf 990888685111476246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3375437) (lf 972874287273410608) (lf 1089541)) (node (lf 3959791659) (lf 1144027563506122780) (lf 3959791659) (lf 3959791659)) (node (lf 127008023060679) (lf 954875277229064268) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638003880) (lf 140748226920460) (lf 15638003880) (lf 15638003880))) (node (node (lf 112711552835723) (lf 3219847) (lf 1153018272770555942) (lf 112711552835723)) (node (lf 105015240155303) (lf 918828888023990316) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 9372081014206750490710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488242360368) (lf 1153011674090078222) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136283283) (lf 13691297868) (lf 1153029269363392572) (lf 117110136283283)) (node (lf 103915996881045) (lf 1144009971320356910) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237781) (lf 1022413882771505178) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089211) (lf 6789194534027151147028) (lf 2089211) (lf 2089211))) (node (node (lf 1288081174635429902) (lf 1144052852273938439) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 103916332548268) (lf 13691125836) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364418639) (lf 1022435875286089788) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 1153035863883120662) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3490133) (lf 1044938478381236284) (lf 1368199)) (node (lf 1417261) (lf 7516930076) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 9298194953222417596492) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 990893082486964236) (lf 1958115) (lf 1958115))) (node (node (lf 7600842263877932630150) (lf 94560953008133) (lf 7231970450385677025328) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 1144008871808548908) (lf 62125695688745) (lf 62125695688745)) (node (lf 113813078204559) (lf 127558583541864) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023651) (lf 1153022669206519822) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 954865384510095418) (lf 1153040264614051902) (lf 3825410071)) (node (lf 101716906541208) (lf 837768492777685044) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232775720983) (lf 138001327063100) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445872513900345000124) (lf 990896381558767636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 55528357437477) (lf 95665028186140) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200551866543) (lf 14362034262) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752254075040) (lf 1022435876628267088) (lf 140752254075040) (lf 140752254075040)) (node (lf 3309861) (lf 120957017735194) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3375461) (lf 120960239009872) (lf 1253509)) (node (lf 103915460059277) (lf 7600842279266732589100) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 1135020364117262414) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 120955675066380) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 11543814188) (lf 1153040263674527792) (lf 14026940557)) (node (lf 3959857203) (lf 11677679662) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 1022431474152505358) (lf 14027448525) (lf 14027448525)) (node (lf 8389566549) (lf 1153035863346249742) (lf 8389566549) (lf 8389566549))) (node (node (lf 3959660571) (lf 113258624057422) (lf 1153049061109858372) (lf 3959660571)) (node (lf 105015911276715) (lf 954862083089530932) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108004270018969750) (lf 124809335046180) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1148555360443678910) (lf 6936669408524805292054) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10847144904496058220550) (lf 14362001436) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13356277955) (lf 138553901154406) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 720654015100207116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227955) (lf 7010609509406131847194) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 828752502127525924) (lf 1204357)) (node (lf 11342766245) (lf 112156897542172) (lf 11342766245) (lf 11342766245)) (node (lf 7822338331541218279556) (lf 102262098313274) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243913) (lf 720660612170072076) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3359091) (lf 990893084097576996) (lf 11476885643)) (node (lf 34637904994343) (lf 11543461932) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 1144030862041284692) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 792721504877281294) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 12080685108) (lf 990906279579484216) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 963865985285799982) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972369429) (lf 124805308399638) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986815033) (lf 828750302298963988) (lf 7986815033) (lf 7986815033))) (node (node (lf 1279055281468424204) (lf 8926396516) (lf 1044956074325377112) (lf 1279055281468424204)) (node (lf 4094074909) (lf 117660227125306) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825607806998102042) (lf 124809335144496) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244301) (lf 7969822184643240591382) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3359055) (lf 140749300826160) (lf 565253)) (node (lf 3959775267) (lf 1035944469373550620) (lf 3959775267) (lf 3959775267)) (node (lf 7896134315035445444742) (lf 9371900864724097204300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 7674593209172499939340) (lf 909411) (lf 909411))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 990895283255083046) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 7896134299634698403884) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898083468) (lf 126451354222682) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 1153012773601722382) (lf 958515) (lf 958515))) (node (node (lf 954862087049461892) (lf 737285) (lf 936852082894962748) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 113261777895476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1022431474957811738) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050675347516) (lf 792714904586289172) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3422855203) (lf 918828887084204060) (lf 3422855203) (lf 3422855203)) (node (lf 138551150149804) (lf 117661569302606) (lf 138551150149804) (lf 138551150149804)) (node (lf 14832836817) (lf 140752723607612) (lf 14832836817) (lf 14832836817)) (node (lf 3391773) (lf 120956346155030) (lf 3391773) (lf 3391773)))) (node (node (node (lf 204817) (lf 3178841) (lf 104464342827070) (lf 204817)) (node (lf 33538393350181) (lf 7517011996) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 7896161339924160348238) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 1153024868095590412) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 98959536390151) (lf 990895283926171696) (lf 1140973581)) (node (lf 7583703081) (lf 1135001672419770412) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 1022435872064864268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 7231979438893234110478) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 102263507779642) (lf 140750239809598) (lf 5973155865)) (node (lf 34638710399003) (lf 7600977391653600460852) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038389123694614) (lf 124807858618438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 990900779605344276) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 837768490630152220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17047216302) (lf 138552827412566) (lf 17047216302) (lf 17047216302)) (node (lf 1859683) (lf 140752723771472) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 990882088310046746) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1384593) (lf 3506533) (lf 118757993988184) (lf 1384593)) (node (lf 103915728511117) (lf 783720900679024684) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107521035) (lf 9371981930616901648462) (lf 6107521035) (lf 6107521035)) (node (lf 7315497005) (lf 1153049057351761932) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638256168252850316) (lf 94566926385196) (lf 140749300285488) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 138550143057966) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 140752723230734) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 120955809284110) (lf 7852433461) (lf 7852433461))) (node (node (lf 6107127827) (lf 116557158842452) (lf 8560262136579375169606) (lf 6107127827)) (node (lf 9224227824150620029082) (lf 9371900851529957670964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401673) (lf 1022413883576811558) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 828750302433181718) (lf 3195139) (lf 3195139))) (node (node (lf 783718705347707014) (lf 917532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14161600707) (lf 139654889193596) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 7674485122781442850828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391797) (lf 855768597904474138) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1044925284241702948) (lf 1204359)) (node (lf 11879653541) (lf 1144026463994478620) (lf 11879653541) (lf 11879653541)) (node (lf 954875284611965060) (lf 1144016568390025274) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047258153) (lf 828750301762093068) (lf 7047258153) (lf 7047258153))) (node (node (lf 42333143932939) (lf 3252619) (lf 1153024869706203172) (lf 42333143932939)) (node (lf 91276186993368266130636814) (lf 138550008840236) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 117655261102166) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 936836692953399310) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004497941) (lf 98964972798004) (lf 972878680890736696) (lf 29139004497941)) (node (lf 103915996995749) (lf 95665028546606) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308434414017740820) (lf 1022425977131155478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693418338862825528) (lf 972865490375082004) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 4228079631) (lf 126452763590758) (lf 127558113624158) (lf 4228079631)) (node (lf 8389107741) (lf 12483166266) (lf 8389107741) (lf 8389107741)) (node (lf 139103053717709) (lf 140754334122032) (lf 139103053717709) (lf 139103053717709)) (node (lf 3162383) (lf 1153022669743390742) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3490127) (lf 120958628397112) (lf 1613957)) (node (lf 11611234467) (lf 117653784674332) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 9298122895628379537484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 990888684440387596) (lf 811083) (lf 811083))) (node (node (lf 5301739535) (lf 3359103) (lf 140752253665318) (lf 5301739535)) (node (lf 8781505959783715651750) (lf 9371900847131911159852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784527) (lf 1144052852273938522) (lf 52232238784527) (lf 52232238784527)) (node (lf 811059) (lf 1153018271159943182) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 15436128358) (lf 120958896291900) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 12080414772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 124804905287706) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224719037) (lf 990893083023835156) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87650737709102135901454371) (lf 94564040146972) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341883) (lf 138552290541646) (lf 8523341883) (lf 8523341883)) (node (lf 14832771233) (lf 124809335308356) (lf 14832771233) (lf 14832771233)) (node (lf 3522845) (lf 1153049058022850582) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598041) (lf 3359067) (lf 120959433703492) (lf 598041)) (node (lf 90673421238059478307651620) (lf 1135033558256893980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 963883576666538062) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 990899679556829196) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 113258757996572) (lf 990896383437815856) (lf 5435957261)) (node (lf 97318524526737) (lf 810743596478529582) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 140752723214348) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 7674728318260832927758) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 112159112331340) (lf 7969930296323065118788) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 918833286741590068) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441649815) (lf 15235022942) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 972858889681436692) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6641602578041397330052) (lf 98962757812252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094107697) (lf 917594) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 15235514462) (lf 811043) (lf 811043)) (node (lf 3457325) (lf 990888685379911706) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3424615) (lf 17181671584) (lf 1646761)) (node (lf 130304812884133) (lf 6862999537914772619308) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198019) (lf 963886875201421396) (lf 13893198019) (lf 13893198019)) (node (lf 138554371571884) (lf 990873291411587086) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 3422724115) (lf 918829990421299246) (lf 7969840217733447778360) (lf 3422724115)) (node (lf 1482805) (lf 7896044228741662457902) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 1022408384810631188) (lf 6107603027) (lf 6107603027)) (node (lf 138554908508340) (lf 1153049057485979662) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 10403070090) (lf 1144030862041055239) (lf 140750776680518) (lf 10403070090)) (node (lf 1548349) (lf 98962758123572) (lf 1548349) (lf 1548349)) (node (lf 12691760790363645214744) (lf 1022435873809694758) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3449251) (lf 936836693490270230) (lf 3449251) (lf 3449251))) (node (node (lf 1035923583015338118) (lf 927843783054671900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734143692867) (lf 9371864826031473524794) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805324288167) (lf 720657313635139596) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359035) (lf 990906277566218266) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 1153040262198132762) (lf 155659)) (node (lf 7046766631) (lf 1035930175722176540) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 954865383100809274) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 7674512144379207122956) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9597722763) (lf 3457387) (lf 6789194542823244169252) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9297969755648862617644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 116555749474388) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 990874390923231246) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 95666437914670) (lf 1153025970560024632) (lf 12013707411)) (node (lf 33538930286613) (lf 9297996778346138517550) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916739) (lf 1022431474555158548) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1153003977911222292) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 1144031962022789206) (lf 1153040265822011472) (lf 15944730714125)) (node (lf 33539064504365) (lf 1144013269855141940) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564368537) (lf 1022420481317765168) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 140748227002390) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3227975) (lf 855780696961564720) (lf 1597587)) (node (lf 15637881001) (lf 1035941170838618140) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 927853680941187148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541313192) (lf 120957017620492) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 6936768496512700645414) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 837764096207568940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 1035945569556414550) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 6936714440123032567822) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980840614172431630340) (lf 1144013269854748679) (lf 140749837156408) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 1144009971320258606) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 140752723296278) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 6493992585651732906004) (lf 1007707) (lf 1007707))) (node (node (lf 6375858199) (lf 139646433361927) (lf 6375858199) (lf 6375858199)) (node (lf 139100906021045) (lf 117661435084876) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451407) (lf 1044959920468590648) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 1153025968278323222) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3342673) (lf 936852087324147772) (lf 581639)) (node (lf 11745452171) (lf 1144031961552699420) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 1144026463994593356) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 7010591487311040937996) (lf 1941731) (lf 1941731))) (node (node (lf 113811198697611) (lf 3506559) (lf 990893084902883376) (lf 113811198697611)) (node (lf 1450033) (lf 9371909854331165917228) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 1144040757645934694) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007267) (lf 990893082621181966) (lf 2007267) (lf 2007267))) (node (node (lf 117657878806662) (lf 17046741118) (lf 1153030369009254462) (lf 117657878806662)) (node (lf 101716906541208) (lf 7527109350565335220276) (lf 101716906541208) (lf 101716906541208)) (node (lf 1761367) (lf 124806382223408) (lf 1761367) (lf 1761367)) (node (lf 139104127525053) (lf 846758100114833428) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8338730055520019054755) (lf 11677319196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705583) (lf 14227996756) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248690337) (lf 124807858077766) (lf 17248690337) (lf 17248690337)) (node (lf 3195173) (lf 882793498230161434) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3539291) (lf 108862389338182) (lf 1384583)) (node (lf 97318390292621) (lf 6641611587432091074604) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143177) (lf 113256409284686) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 990910674673270796) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 783720902088310828) (lf 990906279042613296) (lf 14026940559)) (node (lf 97318457376912) (lf 113261375242286) (lf 97318457376912) (lf 97318457376912)) (node (lf 12396576851988690042896) (lf 1022413881966198798) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958549) (lf 990900779202691086) (lf 958549) (lf 958549))) (node (node (lf 14563942553) (lf 963883579015348302) (lf 1044956072983199812) (lf 14563942553)) (node (lf 103916399648939) (lf 8486430114392524308532) (lf 103916399648939) (lf 103916399648939)) (node (lf 972895731106496662) (lf 1022413883442593828) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445881521099734106302) (lf 140747421237268) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368103) (lf 13690830876) (lf 1368103) (lf 1368103)) (node (lf 175925887434800) (lf 16912449636) (lf 175925887434800) (lf 175925887434800)) (node (lf 57731139018789) (lf 127558583386206) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 990893083426488346) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548899) (lf 3440961) (lf 140747823890458) (lf 548899)) (node (lf 3825606697) (lf 954875276826345500) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115943860034904068) (lf 963872582355566650) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047274597) (lf 6936651388628737638412) (lf 7047274597) (lf 7047274597))) (node (node (lf 10403045515) (lf 3441009) (lf 8560081973902582349860) (lf 10403045515)) (node (lf 1433647) (lf 113261241024556) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1144030862041186388) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 990876589946519566) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 1135002772535476270) (lf 7969885253729721565240) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 8486430111093989425198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 963886882651390098) (lf 1044959918052671508) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17114783959) (lf 1153006176934510612) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478020865789331144716) (lf 138547391594586) (lf 140751447769168) (lf 10478020865789331144716)) (node (lf 68723570860077) (lf 112162668904506) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696389844703002650) (lf 1022431476434206768) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326217) (lf 1153018271696814102) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3440973) (lf 120958091526192) (lf 106501)) (node (lf 3154468899) (lf 963886874261880860) (lf 3154468899) (lf 3154468899)) (node (lf 118211393151171) (lf 954875277900152908) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 6936714439023520940044) (lf 909421) (lf 909421))) (node (node (lf 112711552868493) (lf 3375485) (lf 990893084231794726) (lf 112711552868493)) (node (lf 97318524477583) (lf 918828889500385324) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 126450683117658) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312604388730732592) (lf 7305658328797149446158) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136316053) (lf 13825515598) (lf 1153030368875036732) (lf 117110136316053)) (node (lf 134702859460757) (lf 9372080992216517935150) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 1130506870898262042) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056379) (lf 6936768486617095995412) (lf 2056379) (lf 2056379))) (node (node (lf 10805772432) (lf 810742494416699420) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198964) (lf 138552156323916) (lf 138551150198964) (lf 138551150198964)) (node (lf 6376054863) (lf 124809335242812) (lf 6376054863) (lf 6376054863)) (node (lf 3227927) (lf 972859989193064470) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3539285) (lf 140750106132540) (lf 1630343)) (node (lf 26941055131685) (lf 138546787336220) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352521) (lf 9371981929517390020684) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 1153022669072302092) (lf 2056431) (lf 2056431))) (node (node (lf 927837190414786694) (lf 94560953008135) (lf 7305757426680649449520) (lf 927837190414786694)) (node (lf 7583703087) (lf 94565517000748) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 124805308317708) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023635) (lf 7674692289463813898254) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 963872580610506759) (lf 120959030509630) (lf 5972893719)) (node (lf 12416516248) (lf 837768493448773684) (lf 12416516248) (lf 12416516248)) (node (lf 48934106488855) (lf 124807321747518) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513899808129212) (lf 1153025968144105492) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528894308389) (lf 1135002771930857500) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819316910) (lf 14362116182) (lf 12819316910) (lf 12819316910)) (node (lf 140752254009504) (lf 124809335406672) (lf 140752254009504) (lf 140752254009504)) (node (lf 3162407) (lf 87971265757210) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3391845) (lf 114359947477072) (lf 1384581)) (node (lf 103915728511141) (lf 7822203208151649861676) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 1144027563506221134) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 1044956069225103372) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 11543085063) (lf 120958090985520) (lf 11879587985)) (node (lf 3959840787) (lf 11677761582) (lf 3959840787) (lf 3959840787)) (node (lf 14027448521) (lf 124809334865934) (lf 14027448521) (lf 14027448521)) (node (lf 8389566517) (lf 990910674807488526) (lf 8389566517) (lf 8389566517))) (node (node (lf 6107144219) (lf 1135020364721520718) (lf 990906280519008326) (lf 6107144219)) (node (lf 105015911276699) (lf 954862083760619572) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108003719927611542) (lf 124805576376356) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249067261) (lf 990876590483390486) (lf 17249067261) (lf 17249067261))) (node (node (lf 10847144907794660253702) (lf 737308) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13624713411) (lf 139653412798566) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 6493893502061884063756) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 990895282449776666) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 846766900637040676) (lf 1335429)) (node (lf 11879653543) (lf 1035940071326973980) (lf 11879653543) (lf 11879653543)) (node (lf 918844288368394372) (lf 1135009369000984634) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584161893) (lf 990876589812301836) (lf 7584161893) (lf 7584161893))) (node (node (lf 13624369291) (lf 3391859) (lf 8560118002699601379364) (lf 13624369291)) (node (lf 26941189316623) (lf 11543543852) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 9372081013107238862932) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 828750301896310798) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 837768495663366196) (lf 936849883871707192) (lf 1220629)) (node (lf 103916265447603) (lf 9298122879135705120814) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972254741) (lf 1022408384944848918) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986683961) (lf 846764700808478740) (lf 7986683961) (lf 7986683961))) (node (node (lf 1812127759) (lf 138547391594596) (lf 140752254074968) (lf 1812127759)) (node (lf 8389107765) (lf 12482986042) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 124806381682736) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 990893083158052886) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3408207) (lf 846777895753318456) (lf 1155205)) (node (lf 3959775243) (lf 116555749425180) (lf 3959775243) (lf 3959775243)) (node (lf 8486430125394151096454) (lf 963882476483821644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007727) (lf 6789194529629104635916) (lf 1007727) (lf 1007727))) (node (node (lf 918828891447050372) (lf 3473789) (lf 1153024869840420902) (lf 918828891447050372)) (node (lf 105015105904783) (lf 9371873825534146887724) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 1135033558256894042) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 6936768483318561112078) (lf 974947) (lf 974947))) (node (node (lf 954862087250813060) (lf 1089626) (lf 1153035866433257532) (lf 954862087250813060)) (node (lf 9002857885867424759956) (lf 116560312827956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1022435873004388378) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436586065756220) (lf 1153018271562596372) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2886000675) (lf 927836086473162780) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 13825163342) (lf 1564735) (lf 1564735)) (node (lf 17248788697) (lf 140754334220348) (lf 17248788697) (lf 17248788697)) (node (lf 3440925) (lf 140752253534230) (lf 3440925) (lf 3440925)))) (node (node (node (lf 335889) (lf 3227993) (lf 1044939577892864062) (lf 335889)) (node (lf 26941055082509) (lf 138546787418140) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 954876378217087054) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 990896381021896716) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 1089564) (lf 846773493277622320) (lf 3288473615)) (node (lf 7583703057) (lf 1144008871808729132) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656526) (lf 124809334849548) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056371) (lf 990896381156114446) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 927853682350473292) (lf 1153049060707205182) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 7822338320538517733428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748167) (lf 124808529707088) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 990906277163565076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414894044227608580) (lf 918833285130780700) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228358201) (lf 139652339056726) (lf 4228358201) (lf 4228358201)) (node (lf 827491) (lf 124809335472216) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 8560036932408750424090) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646737) (lf 3539301) (lf 140751985180760) (lf 1646737)) (node (lf 130304812916909) (lf 9297942734051098345516) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893214411) (lf 1135020364117442638) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 720657313769357326) (lf 16980484301) (lf 16980484301))) (node (node (lf 1204243) (lf 1135001673023848492) (lf 1153049059767681072) (lf 1204243)) (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 140754333843470) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549845) (lf 1044956069359321102) (lf 16980549845) (lf 16980549845))) (node (node (lf 6107127819) (lf 116554944118791) (lf 1153040265150922822) (lf 6107127819)) (node (lf 9224227824150619963546) (lf 963869282344288308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973401625) (lf 1022424878693253158) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 846764700942696470) (lf 3260675) (lf 3260675))) (node (node (lf 8486285992611741450374) (lf 16912449564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161633475) (lf 918836584605384762) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 990869992742436876) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 1153025968546758682) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 792724804620124198) (lf 1204363)) (node (lf 12416524453) (lf 954876376337989660) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 1135009369001164858) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 846764700271607820) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957921293) (lf 3375481) (lf 140752253648932) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 139649520484396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960662733) (lf 1135024762163773526) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040714415) (lf 120957017636878) (lf 16040714415) (lf 16040714415))) (node (node (lf 46731190542357) (lf 98962757812231) (lf 1153040264211398712) (lf 46731190542357)) (node (lf 103915996995733) (lf 1135002771931217966) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530437) (lf 1022431474689376278) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693418338862694456) (lf 120957017686036) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6375563279) (lf 1135033558861054054) (lf 17181671518) (lf 6375563279)) (node (lf 33538661785629) (lf 138550948364346) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553297895628) (lf 1022420481854636088) (lf 138553297895628) (lf 138553297895628)) (node (lf 3244303) (lf 7674692293861860409366) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3178833) (lf 101165807943736) (lf 1105927)) (node (lf 12550774955) (lf 117654455762972) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 9371909871923351961676) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 792710506539778060) (lf 811051) (lf 811051))) (node (node (lf 5301985295) (lf 3383707) (lf 6936804530807277813808) (lf 5301985295)) (node (lf 8781442908838841073806) (lf 963864884297777196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 1144040757645852772) (lf 52232104501263) (lf 52232104501263)) (node (lf 679987) (lf 6936804512115580141582) (lf 679987) (lf 679987))) (node (node (lf 83573018345606) (lf 1089648) (lf 1044956072446328892) (lf 83573018345606)) (node (lf 1515577) (lf 126455917625396) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 137999044821018) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224653533) (lf 828743701605318676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11208532131) (lf 1035922479140667420) (lf 11208532131) (lf 11208532131)) (node (lf 516143) (lf 139651802185806) (lf 516143) (lf 516143)) (node (lf 17248788641) (lf 140752723673156) (lf 17248788641) (lf 17248788641)) (node (lf 3359007) (lf 792721505682587674) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598057) (lf 3391835) (lf 107762877710404) (lf 598057)) (node (lf 90673421238059478307651596) (lf 1144040757645852700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270277) (lf 8486466157483194499150) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 8560172032700990390284) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436219409) (lf 117653515763717) (lf 1153025970023153712) (lf 5436219409)) (node (lf 797232803100295312) (lf 810743597954924590) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434573) (lf 1022399588314824718) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 990899679691046926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 1035940073407561804) (lf 936856480941473860) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 8486421107193269551156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804250415255) (lf 16845635678) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953199) (lf 1153040261795479572) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 774711505958748292) (lf 98963563118620) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441185969646010416) (lf 16912449626) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892579) (lf 16846127198) (lf 1892579) (lf 1892579)) (node (lf 3506477) (lf 8560081968405024210970) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454317793767374980) (lf 3457383) (lf 127554087092318) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 7527082324569524437036) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 8486466160781729382484) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 1153002877996924942) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 927837189676056622) (lf 990895284463042616) (lf 3422740499)) (node (lf 31339638579237) (lf 837765194242801710) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107619411) (lf 1022413882368851988) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 720658413683654676) (lf 2023543) (lf 2023543))) (node (node (lf 12483518610) (lf 117656670388310) (lf 1153049061244076102) (lf 12483518610)) (node (lf 4094124085) (lf 98963563429940) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 124809335062566) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 972865490509299734) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 954865381221548060) (lf 1384489) (lf 1384489)) (node (lf 55530505150531) (lf 927843784531230778) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 6051198665889813790732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 936833391197290522) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p34503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b568d683e08e6f1c8c39b51bd846246f290dcf251c5a061c7e947fd8e6a486c3fe483b912620ea969c5a30ea94b4670f81871f854b3e45d878107bd498e39192630e691f6e0e887da90e70c3c43988930ff11f6e37985d70cde0b2411583930bd6097443888a50fb520be41786c08fc722fc3f152cd83a235aa965c2011b014b2615582b306f54b1e329828690fb4734405483990fa229441c52c5912621ca961c72d0e5e0acc1e952c18d1217ca3c4c89d0f12018295fc4e925574aac03052ad80c24ab40e952bd8dd619ac2eb8339066e07241be85eb0e6a4aee43888a511691eb645587ac912f22cc44b86c08f4722b43d152b980c2029c3c98786a3c71cb48f152b782ba04fa95ac43909b52a1e1ca8399150d4ace3798899914a226436047f591661fd23cec8ab0f391e4e4568792a563059c077807ea55f03c403f52ad8f8e1e1a3c5c0610f162162955d2ab0f11215e42b92ab913a210a3e4c89d0f91266e4cc899b00fd4aa68d683de830305a403f417f8302007c0bf52a7845a0e3c1ad52a5a3661bb431887328a8b0d6c91b85948a7b14f43648544a5470e7482452578e5a1a7492b5237900e205443352218e5a1c3434a876691071cac9104851914a2142321c6430d4e48dc441483d90d620f2950d16b0bce428245ec815100d21fe449887e8ffb22f43fe87578e4a1d5c35d8356a53f4734457529d83ce1aa416382bca53722bc42ec8bf0ffa21741c291d38e520eec0bc929906b219048e95299877646c241ac8bf10694a5e38386890ea94a5607280caa52710842f952918c4a4a3e1118350a51b0294203848ca5170e6c944c2c907c54a1e23b84aaa50b118403f52838f16018293cc57f24f14a0639783cd0ed549fe2ff8628a48b1a0c92247838f061d5293ec6830ea9221e4438642a4f71c3c3b248b18e461c243ac477b8ef622c2911c4df0d551e0e39388bd11821e0c3bd88af10be488c3188738a4671c9c23686712465494e3978245079a1a743b686d106f54916393926b24a6491293cc5050ad149de36586dd0a7d49d63978245079a1a741b986d10ed9494e42e87550f061ac49295273917e2172922c7270b22163c31c92448eb71c943ad52718d1e1d6a937c3e324db22c4459880ca4d71c8c45e88c10f061dec457885f0b22163c31886b30e6549a6085817ca4cf042c0a3456d8dee14fa172c5070a1200aa170c2e500ea0b822b3c56d0d9e159a932c47f08fa00aa931d22b24bd498621987110c12136c26882b901ce032292fc7250e0e1a243ab525d844a18a292dc5df0d2e10cc3888608a4b311dc91a5257879a1d9a92ac5df0bc607da432c7831106190a3bfc77f10c9494e4578732a4a319c48e3c5a70e4a494439988af0f06217445e91c6a4a3169c237868f0e4a1ac4359875523961632927c8b310bd11ee23d84790055472e8e5885ea49b009c0be524b875219e4142524985a61aa2923c60d0be9491635c8754a48717842f1802aa4831c242d687549063224c418523f8b3619dc3a7523d8d5248ee45888b3111948e68d5888aa46f22fc44552358cf647e2919c8c10ef6217c45e8783115e1ccc359858ca4631a0c917c7250ead48b612282c0a457486c45e5229914a21f2913c22b05960a7a1a5c34b0c85489607582e6a4471c9c2c686b30e6d1d563928754a443166437b8748a43f217445f882ca43b217490dc8bf115d1f9e44987e682830344067801f00e6050290cc1f50d3207e290bc037242604c23c5c8890f1517e61f68436856301342fc82b103ed0cf601d8215037e0782199c3330d960cf290ac04d042e0ab40fa40b1806e09d405852138212041c36f521185e60dca907c6d10dba1592906d20d2046084c819520d841e0844820520b88a6113c83852098072058403f51eb8bfe116c8f546018bbe180432f5207837e077a902c2210c51480e02783f308ee10d2900c217042a0a128fed1fd20c2112483851ff9aaa110c6ab51fd88a2113482d51fb88aa115c25551f98e5e08fc32f51f78d2e11dc32f51eb809a47aa8fac211041a404a8f9c04d043201fa8f8c105026147be1e7869d07a147b60828161026147ae0fc8029087147a60b281aea3cf013c22d807ea3cb420c3529072a3c71cbc1e851e18bbe1cb438686dea3bf476c059867b0509477607481aea3b700dc05847c7915a1f1a8ebc04d23ad476610a804d037e07e28ebc1f9002e01fa411c8ab10454756279807ea3a71afc2c951d1847e0a2c1428379011203ac05951cf83a20e7c130482f91322294400477d820604d2130c4070de202942eb85ed10e21df43ed882f04c2190424651cd917e1ff28e5c77b1181098633a8260a377175c379866f23754726179833aa38f1c94347846f0eaa1ae42c651c5873e07440908f28902723241f187818f02204a8e1c6ef0ce60e8439a51bf8e4a46fc3c188af0e6e1ac435a875906b2470646087ff91661ffa8dfc7250ffa22f41ac86bb0eb109860528260a37b0bb41ab51bb83a217b28dcc4610c552216392885d10be1e0c3bd88af11821ccc3178754869722cc4424349869601e41a451b78dc619c439a51b58dd20d0438f51b38e4e13f42c651b18e4e05e41ad51af85921a441e083df0eae46b640591ab917e22f28d4c6f70ea1469e1cc80a51c3d46961cc80a503291896039807905d1188e311807d0c49) (ReplayFast.packedGroup 6 0x42c9aac15b027d4d4e9528027086d2206191834890a71b94307871c907b089c31545558e6e0e744fa44c788de13fc43d8881249e20f44298595098e065c2aa53518b3214fa9a7c69d057a0b0c12380caa69b0b04161824303f14d2e0b08130a69309141b948078792201c42f5347811e03429a2c37d06ed4d0e9098130a683183c949c66d25254cfe460924f117d477e8ef91a2a67b487439a533b8ce61cd299cc40722d1226e927877b11354cde09d87ad0ef14cd633b8748a667023c94a5331811e032a997c4ed08ee1342996c60f0bd14cae34e927aa6531a743b55217a42e163a993c5e9264b1464991c84d10e94c863388732a63f487439b531da57a2fca98dcbeb17ca188c30791a2a6331b8c98bc67126124c5690e8732a627039c06753118cee1d2a987c69b24f54c3633b859d0e914c2e33c8a9aa61313fc982c46d0b194c0e2ce8418a59311bc2c652c1804e04fa95ec5ab17b94ad6085813ea54f11b42c852a58ace1594286813ea527101c2f452618d361d92913c0e5019d485e0b789f489a7194426951dfa24e1c648cc51d187da10e28dec7730ef146be2b9871a917f11b48d948b38d2e4982456c047260922ae39192bc8a8b1ca42a248a58e5e4742451c0492605227600d92b491371c8c952489582be485a449c03723bd224639291ae91131c2c94942618cea0982443c72f259121e639491bc90e31764960486f8e524a9a435c15b068d21a634392268283012c0a0435b8e520d6a2f4c5d70bd1048e01881228be717642f941d5806607520e9c03303a5102e01a840a881300d4204440d806a1032055c02f0155029e01780a6815300bc054413b808604ea093c031024d030602080c083db01140f641eb808a07aa094c0310251103e01a840e83af00cc0eb41ef808a07ba092c031024910960238424884f011c2134423808e108a214c04708511d6639287588beb17642fa47d991661f623dac8b30f69216e459886e8fab22fc3ea4845917e21e23dfc8bf0f7d1dde4448776903b222440e47d191121f423e5c8890f951e5e4448796905322244224827911220a23c6c89d0f19206e44e881a8f5f22743d747a5913a1e9240ac89d104d1fee40a87fa8fc320543f047c1902a1f023dec8150f79214e4358852909b21ac426483390d620ca3ddc86b0f75212e4498886837b224c0de484791262242415c8a511451fde45287f6904322944254819914a21c2404c80910411fc6404885a8fdf202442347ed901220aa3c7c8690f1d1fa643487e88fa721a43e947cd90d21f323bac8ad0ee91fae45688188f8722ac3e14239915608e23b9c8ab0ee51f3e45587ce8d83226c36047d5912a1b02178c7ef05e11f0e3f582f08f1f1fc4178478d8fda0bc211cc7d5047106f63e181bc80c31e3c03047878f1a01823c2c78700c11de63c2806080231de400847778eee00423bac77500214c1e203866d0de2123404d828b039217b2403c807102a23243ae52478d021764923485f8b560f240bc83590d7e1c941ad86410d7618ec3ae88c11166217c2ca52718e4a49c21abc72906ad0d7e394835e86b31ca41ac435d8e520d72399c7230e651ce63918738a36f1c8c8db475d8e4a1d722c8c7270b21165639385948b1b1c9c2c6458f8e4e163a2c9c7270b2517ae2eb85ea8bdb175c2f651cf8cea473a976c04925d94ade02592b6a52b012494a52818d3a4a0293dc72d24f50ac610b82b0a433013490c40b181d602c28d4c72b235117e602785f8a49708fc92552678096499a91fc72b247d49063479240a4231cbc9085207842a481a8f6c03923d947ae10d91eaa3e300e48f841f5809a07d20fbc04d03ed07e602681f883fb01340fe4439809e10e221ec04f087910de0278436886b013c21a443b809e10ea3b4c72d0ed11d9e39687668ed71cb43b547658e5a1d923b6c72d0ed907ee02681fa83bf00ec0ef437b8e5e0dea3a6c72b0e9902de01b80b6816700dc05941c78bc6071a1fcc5e107f104d601c8134826700e40994131807204c2066c0490199034602480d08c13177c304477d80721df20a1c04b0285051e0258146828b012c0a240cf8092033a064c0490191032e02480ca816b00dc05a40b9806e02e209fc04b027d04de01c81368c0f177c30346058bbe18120eec03b03b9079601d81e483c300ec0f041e38076078a20bc03d082d105601e8414883700f420d4419807a106220ec03d08390dce397837286eb1cbc1ba43778e5e0dda1bcc72f06f1470e39191c28ea31cac3a8474f8e561d3a3a5c72b0e951d263958748a5d31c8c9745255809a49523b9c77300214c1606f8443257d47968f29034a607032404880930cbd4c0603081230f461e1a97fc613059e2bc297ec61317d94bee5f882cf15e92b5656a82cf05a629da56acb2b05922b5297cc4390bc20fd436f52f79c1a3bfc0c38f6aa5eb195c12582490dbe4bce285850d00554bc632b86550132490a977c027003e12021fbc3f70902007c28752ed8126032a975c66f03a20972974c7270e4a32f285dced9052e42ea95ac02308fe4ad2973c5050a814b9623b84d6a5c73a2c6f681871ced3d4600d801d02f939767a88ff9030e3972970d1ab10d91ff639187fca5bf1bac33587358e461cd296ec0a51c4d1fe63fc87dd91261f7296dd09d1e960c2488052d988de46ca96bc1871a51)) (q (ReplayFast.packedGroup 6 0x58419d52c381ca0acc96188a2a8d31f343c3546780f601f41a7545d80ea5172a32c07500e60d42a31c4ff09f63222a30c15b069d517e37386e916e94bce9798568a8bb01cc1a7545b80f60d3a8e8c45523a151663f382a2a8af20ac46154558362074aa29c27103bd51461bf8393072a26ca560c66b0ce62b02a27c02323b551361ca83e0a7670de49d98374a82708fca239412a897058c09b5449992a31445c58cc3239e2b5aa23c6cb06f1511617d8378a88703a405c544182b20512a1fc0e3019d50f634b865ea87702240be5439811e05f2a1bc1971d3550d637c83a705e61d2ca19c64b06f11f663ec880ca8630484188542f86f60bec0a3542d96fe473c564542b879a091492b86d106f550a63718736a7db19b49f654278f2e1e9aa12c2ed06fe0d627e3c4871f8d508e1e88fc4a84301cc173541f848a0deaa0ec46d0919506e090851ca83349cc3d954178e021d62a09c67907521d2a8d9c1e70549226e44d941311821dfc3ad863923654fee1ce93faa82b042c0a15413918e22e43ad87590c5e1ac439954118cf21d2aa07c70127cd503637d86de86bf219c3bf88bd118e0d7aa05c073026550260e485eaa80f1a5c38884330c095016233862ca8070484531540183a21bcc2f5435f87921d6c3ac863b0d760d7a9c7c4fd0e024e3a9ffc66b0e654ff61c58878a7f71bb439b53f98df21d2a9fbc70311314fd63198734a7e708ec32f53f189fa163a9f7c69d079a1db29f6c4070bd94fae1b486dea7d341641b28fd2a7cf1ccc9158758a5eb4bd41bc53e589da11dc34b939ea7c718f42c653e1810e00aa9efc6e30e654d963779364a7bb05bc53053db82ae04fa9e8c7110c0d4f3617c81f4a63b49ac3ac531b84960dda985c60b0c0d4af605f86930545485e3ea88ae97771b8c9904bad8cba0a22262c46f017e1a4c26247c182ba0512215c7c110cd046e98d811b08561dbc98e455580ee105a215cbad17e60f0c2aa8bdd0856046c98d89f502de1c043ac88c1249e1ed437b90792616163c2e2811709f214fa5d6c11b0ede4c6a2aac11b0b3210ae5ee931b02361dbc5f983c30e021d64460924f178e13f490b411ba6362fc408d93cd27a215545d686710dc61ccc45788b924e61eec4fa92bd17e60e7421545558aaa27d2215cbdd175a16a42d2816f08da164c5dd8bd3032613e42bf870f0aca045c217842b27b3105c29e455597ba16ac5f986e3073a16a42d2816f17762f4c39b869b08ee13b42bf85050e1e15a445784d70aaa04e43df80bb03554f563208594a7a32f745f893d1175a11b433893d513e94f5e282853ea7ab05bc9e5921d0b214f4e0b2834ea7a32f7498d8bf102364f344fa816f073a402483c913d02fe17141b29193229e0f0c5f985550d861b3c387870d0a762f4c933841323a23ed42a79178a79f104429d53cd8b7616dc2cb8bdd13ea2eb40b7846d0ce24f2c45788b911761efc8e692730f761e042c9859109f213fc2d585a917a62fcc5dd870f0ad21a6c09c8555073a06ac8e983e307c2065405d8b9d058e0d0404d80a509ae2d0454d86490cba0e9414453cb873a1ce29e4c16d06b14f1e1798336a78b0d940bf4beb84fa197a3d8c159027d15561db83bf0eda1a7457942a78f461e1208dcbf126362f7408d89f5178e13f4376816f073a1cdc45788b924e61eec2c78593032a16ac2d485a508d211b404d8bf317762f4c5d6869b09da1344256842f085610620f4c6310e65046e5f88bc717ba16ec27e86ed0e4627d40b78555073a22dc45a88af11721f9c3df91cd24e61eec2c7859323a6064c2d585a90b4a190423486390c7a2e7408d8121023e2fcc5dd8bd30d36135c387876d09a202ec1db83cd086606ac5798beb02760a9c38187b103d21e3c44c53c3874e1d429e0c2ed06b94efe1c093bd845a0d6a9ddc69f0cbd4c2e0c9837d07324c2c3a853b986ca0f429dbc23f06e54ed617986dea76709141ea48858e0222129d8c8c10ef61cca9d7c66b0dd61cca9d6c09101a14e9e11f9210a73309249cac24b05c94c6e98d939b17e64af49ca8bdca7271c049c95395a74e4c6c9cd8bf327322fc437b8bc7272a2eb42cd919ea74f4c6c9cd8bf3257a4e9c5ee53ab83b20a129d3d31b27362fcc9cc8bf126fe2eb49ca8bc70b32467a9cac701272a22fa9ccd31b27362fcc38093a717764e645e9871108664ea45e385050afe15929d4c4fd271d4e9e98d939b17e61a3c23792510eaa2eb4460924f23662f1c2cb919ea74b22e49d1c7bb03294e8626e939f88661342938c3c324e14e761f88414a7371c3434a8764a73313fc38488858dc622129cbc67307361cd2442c8850b1a18c431c873324561d529cac77f118e4e4a9c7c6ed113622142c688c1271d4e4e1e18758a7232054421538f8c721d529c6c60b083e18129c5c0bf1db14e2630585710e354e1e9158734a70b079c20f8608a7070fb421a53818e6a4a7c1ac537f8b364cd29bec6950e1a11649bdc4670c094de644c88610b194dde34a870d0c1218149bac21b0c594dce282853aa6e3105c29d536f86fa0dca9b6c21b03e94dae45c8732a6cf145c7b3531b97ba4dac5dd936726354dae5ee85a926354da6927858ca6cf16942d58bd3261e2fca9b2c3a30e694d8e204880900c14d8637285e8a6bf211444f535d867e0cd29adc08f01914d663bd88a0a6af) (q (ReplayFast.packedGroup 6 0x4da51ac5df146e28d43068a329dc7177c6478c93992a18346494ead91821ffc1ac4d25843e078267bcd491a860c2467c491f9b8e37642a78d24915b12ec456491b844e0d1a43ec1050112490a413c52d28951fc60b994248f5721f41f1478b8d061c04917460388b649fa028c04300a23a222b1c78b0af9158622784b908460d369c884e68653209c42c40518652011475a834d1d9a011c77485610bfe3bf402887191de501460228eb519ea33dc0238ee90ac2180c02894f30ac501460238ee9008a3ad42b085ff1dfa180c194805119ee33d4365834d067a3b3475687191de6528c2998ee3123e39fa2b0c0471dd2011475a856103f200942b18ef306520d3476687191dfa116c314456382ba52622b0c0471dd201f403c85611de6157421c8027028515860228eb504323b3410d87191df910b608181308653011c7748cf519ee014437d85611d49014e0ae855d2ac501460238ee9085a01448f58ee280a3158c73f80471dd20ca42ae8ef3008a3ad428b805112360cf47568309069a3b32028c5170a8e000c028805305fa049c3bec7ab0fe215f22b1c42d008e3ba4194855d1de6158c0228eb50efa0cac76687191dfa49fe10d927ea3d70fb420c442d808e3ba4194855d1de6151c0228eb500fa10b422d845708aa47640fc8efd1dc63ab401285e7081a145c73f94d70ba11036002805100a615f42068977903a2162194c0451d6a011c77491eb1dfa5594779832900f601f438c834f1d990ca6ab28ef3008e3ba40228eb523d63bf40a38563004e040c73f956708323b8c28b89770e32179c76683291d59559e0228eb5069a1c647665565808e3ba40ae956388b2162248fc3090bce247a2b0c159028a04fc08685608ac73a940ac80451d6a011c7748cf719ea158c30194f3027d158e0228eb5008e3ba467b8cf50f62009c012810d03f2158403e84388ac315842b186deaac31e8c091555f843207e2aaec10302ae050aaadc1bf03b94c3637b930caab303ac8ed555783c20cf41108606aaab0be41248372a6db18249b68604a9ff1b94a7f4e539ca6426c12b90d6aaa753c4258555181c64d6aaa7c16506a14ffe3bd93feaa9b087c0f2554b8bbe1c44a0655498a82129429f540d8a0a5032aa3d3870ea94f9e1e193e691131764444554582b2050aaa1d21d0b255506399921d259154fe4239248aa7b4e5c91d9248aa771ccc9ac871aa6d71dfc332936aaa7340ac82883db207554de20f84dd09a154d60ad8144aa6721144575531916e211c35353cd84364f329d8c4330e221592969c70925a549069d89240aa5f185c38d552d860a17aaa95c6170e3954a62ce91a8a3ef177c8fb5367a2d64d9c8cc5527843a0b7aa92c3d506e54d7e38d935f0be5548e917863b06ad14563fb882b11320c4428a871eaa431c74a8fc82b111d49263349248aa3b4b14431551b906621d2a8cc461082d545e34183bd2905545643e83deaa270b4c1ef55118ede220aa87c15b044e0d3a979c6830e02185c979922ea72b1b74a6d939506f14a1e2769286a6bb231446192c5105617ac38e81c926b954363688334aa1753ec46248138786204c917550985e6472419a81610265541e33293caaa0b216c4465479a8f2230a9efc66527bd540e30b85eb2a0353f438e54ff8c2e17a2a7ec85b114150269629408a9f7211c35454f98dde0e2c39a54f7870a1ce2979d2390d4d04f6012801f027a4bcaa7ad21329ad50f618481d2a40710e421a9203287953ce087810d0dbd53c604380e123b602cca4280c929df11dc34f94c2a9db1a6415e54eb804a1ec2a74c0e3035d539e29694d6a9cb534c3bc54e38a2e538607c8126a9bf191432884ae896b12d432484aca9bb12a424b865ea9b70be41248378a9b311041f5812529821022a6bc15f026553563e6881e869b056c10c834ca9a71f3c0f5828f0191534601780dd0ef1533e325865d096153360b280e32509532e3c980ab049a079226cc51707d61022269c4d309b11fa634a876c85b31e1c3f482d8a9930f041dc8ba0a84301e4a1052e58d364b92a63c6c30d9e14faa62c6450ca212c2a61c67b27e53ece2a88fb2a98320243d554bfa39a52f640583e0a9771a948d154b988ce18aaa5bc169069d52d608592b6a47b199491e54b380fa0b9aa58c66504671bbc1cb8734845f1144352829f054a08bc11980d9237952be1f386a9295b211c40854ab8c92197414244a38cf21be43a844938926128c32f54a9841600cc021814d2505529e1139404a94b054c07c854f0275528e28f852f0dbd528601180b2a93f044404483690305527608886dea93703e4092549589e210d23ccc1c303c10c8619081308663088401292130662078202ec21503e9003602e805900be074c3e687a90f32001e0918007014d002602e805900120034a4a54998aba050a2fdc5fb0c51525e0828132a92b029ca138124a92703ec0c38124a9230224059548f812a05f2a46c7cd0f51522e0d881eca913020406054878a5a04caa42c08701c2032a3abd1ab239a1d5aa41c7290d6e212c40188c50ead1ade35b86bd290348bca3fd1c106ad48f691e8732a8fb4994a1e547b843e077a942c03d250951e6415871c910b168c442450f8a1e1b7a417c82f10f151de3ea889ea8eb4aec2f454738d760d5aa38c0d7205551be0b0832506a151b606c8e94a8d7) (ReplayFast.packedGroup 6 0xcc6b0090d31b12361c19890cf0bf64334797814b01ee00940f082fd29c61e843d6813b0a9a435a2fdc45b003e007400a8025004e577c17281e105ee1bec2fd86de86633cbc0a580430062016c07b801f003a00540128027102e58048698331219a1184aef84170a220b940f082fd0df6049c29f95490f4e126471c928301ba4342198c14b006200941f580bd0662538a05ec54f0086016c00f87a10f4e208c941842301a612dc05e9610902f11143bed60121a5017e0a5804300b6007c232846121a24334a6888171c71016e01281ff2ac23e2cb1090bf0416084c84490d90efa116c2338461219e434c866805f1e5e016c198c2fd03c1017eb1090bf042643641059089040a429c0ff80251b0e362402f8330ac4b059cae8477dac4242fc10990d903fe18b202fc5fd03f1016e2a7805f00b6538c28b877c92ef25dc2be56238bfe07e2b10c1ff2c3f4f4c812561d83ea429ab04c1872c11586e22d8438ac33061c71c80e92c2b12940595561ac2a5582b0bc0e901655856b0a81592049585610990d903fe009410290a703f217fc8678027041642246c38d890bfa53cc19e86fb2bbe43341f582fd0bde040c797805f00b603dcb0a90d30a2e049c3d08823084e151c0a25615842643640ff9404aac3585485f4825aac22092b0ac15b03fe0d3ab09c0e923b558460658eb6ac1f02cc71c560d87da115420a560b8d3a4884aaf82bcac13020c05456078e1e5732b02c4430845580e22c8434ac0357dc81255ff810e038405955fd8442479aafdc103028557e634d876aabef171486d55f58112224aa43c105290d57ce00a801d00fd57c6009801b00fd57be9098132abdb110c25c84e6800f1e4c00355eb87de105aaf4c04707d64d8aaf3c6250476508218cc31903c157961f691d1086a578e34b8606abc3044c0c1408b8116023432f55df88c21062aadc2152ab556b601895acabbb00c40a9844f2b59576e13b82e08157020424380aaabb31664aebc6f70e9957560ae9414aba703848ed55d1806e03a403f55cf88820fac21184090fd62092ae6c69b0ed921e61bf83b910f1572e1de822d0ead128e1d584a2899f1334267865e902f10fc03b881709b2120c05955c981f60c2409155c784ae02aaae2c4610c5957060d887d30f9a5702ae1c1b1008a1e143c387c70fa657060e982c903d556fe01481e0ab7b1df4092548782c6521aaddc07300ee1622adcc03508964a0aadbc6f903c13406142828b01d602ca435c22310d533ee67d8d691b3e0c2c68055b58d4a355a51ac6d90d8e0fec28b8541146956ce67c81531ab1322e3098c8aab630c1c0a88122a597177c5c1861317094ab695692cb1ae156be1859454ab5b4a0c3d38124ab57038404380c8ab5300ec01b828aab4b195c36d85e30d8e0a24142887d2b49369604180a691a7234c33c86c71b4a1d442db874aab4f037c06b8ceca6074c0c20b55a5866e0782ad1c157020604ca469c8d30cf21b1c6d2874b0ea216fc6ac85bf0bbe188cad0cd490e32358267dd5a11a060c1467d55a1860e0c246b5559f9a92352c1ee8d4691a7234ca2dc5df044e516c3145597894202caa35c34928d60d3a956c20d040e359267fc1b12559234e33c86c71b4a1d2c3a885bf11a5001e3d18006942f285c3078a1491a719e43638da50ea2195c67f9597050a0a2c11188d302c20d3aacec537094a106a469c6db0bc21b1c19d958906a205a40ad88d3094a105a63ec51718f9234e36c86c70a821b342b586db0676352c67c8d551a8634544698d590a9e0c2c5b555978cf21b1c6d2874b0ea216ecacb559b81ca0acc17355999a96358467c8ccf031a55b2acbc6791b4a34941938cff0d8e1d2c3a885e10b32166c2db841b2add564e00d8063016531ce326865509a231cc686556f8d9a1b642b2864d0caa134467c8d571aaa3564469956f1ab933fe33c86c71b4a1d2c3a886570b7633fcac982852b2b0c9c69255938cf2369436387510e9616ec67f959182c24806111834e99cb01140208ce499ff177c2f08cff28ce10da6bad20103f133fe6d28d7519fd563e6a58d61199e34a40c5956c9aeb088c36d85e30d8e352c6b08cf92ada0634667945306760d2267fc6790d8e36943a8865719fe0a22687cd0f1b32080c6c04d0f8422081c6ba4cff8c9a195426b80e1010e166c0594c738bbe343c6838cff19fa1a9468284b90be231caac6c8310915562eab68deaab1301ecac44ca78bbe328c30b8ca6a5e7198c979556d8bbe55b26d2c3ab06923692ac4c07d06a155be25c854b18a9369636386792ade36942e285b90e9156160af81aeab07171c2de87489b4b3694ac195851bb5561e0ac81aeab0b559c38c8deaab0736943a18dd70bbe188c38c8de0ab03057c09b4dab86b2064c3dd8804986330c43078c2e8ac3152c2b04da59b4a36aaabfc105026955b6ab6957d8c26185c529442d82ae10b26d2c7431b4934962f18d24aaf71d0c6f05579a39a1fcaabbc01f016555d62f38d5298ff011c0218d1c98fb177c63f860f18f955ce6eb87191b4955c66f58ddb0e3236aaab7cd630e86356aab6c5df2ad7296c3078a54aad3177c2f181f8aacf177c311556586ba19042c953278cda101c99354999b7e145c6ed48d39aa6145c6ac45298bc214a420c48d191a2234c03f5391893249fe22e841690fb00e443e4efd82c2)))) (q (q (ReplayFast.packedGroup 6 0x321a9fed4f9253e4ff29e4c2ed07124f22645c617191528d62b88a34a8fb177ca3e52f58e5e4bd2459c5df116525de2258976ab83082cae055e9888257a2ad2c6472b49131e2d484c6a5f3013c97c562188a65882a66c66529995276332949cab970e04ae54f8b8e023e2a09ec06d02794f6e08193daa973089ca5c564588ae18b235bc6350d6d201e2d58806ac7b1a54b1e412982a204a2957c04b255d57260a895c8ab8f036cae355e588aa5792055c0d9015556be10095ae89b3111426c54e3829e538aa1ec20b2879214e3818852837b17740de427181d609c2b1ac15d2c69590e11081e0a50b0e9c9424319843e0c62ae2c2212b89590638793eea8ab0804a2a54ff8cc653fa444c68b1111504e1d49412a9130354a445453843a514aa38c0d928e151b606f946c90e31c1c438562d81c258b2ae9c0872ba558fe0af949680a3010402851eb88aa47aa294c45f0a511fa638687e8aa5319dca94538388aa4e0a2fcc4550bf1481e01d9206ac7b1c349b6487986fe0b3c43c52cf872e0b3c96794b0abef0bdcafb55bd900a1dfc2c9551582a656f243cc3b92a2a21e2262c5a9098958ee45e88bb0e6d58e68e68356a7f30eac9fc5637a46e0d72317c62f0c6652020c0c223030109c610e827105d158d62af81428657058409b832b2bdd58ce22780df0ef1535607680b883ab11342f380b323b6120c126840f29aa0752b18c4630b1158be33b8750aac30dfcab045398a4e14e436f562d810e521434f80c88653152cb1683290af958b62a584b9084558ae021814f0f11075610385e703620752b14c00b0181589e32484d6ac47088ca10834eac43084c0aa8788ac3f00d440d8789000a1022b0ec0eb214d0036072935a801300240064129861204a2b0cc0ed09425242b08d3770c450ade15b865eac1f19143298284ac0b025c04a865eac03025c24055f785ea00aaacbc2250c5955e601481de81e703cc27b405d837e0172ab0c2ed10f255e418852af82b24aba4bbc97708114ed639793b4aa9f0bd417b9264aa8f11ac24454cd85a64e5ca52d23b0d55527616786a8a93717842ef86d90d9a159422b843698cb526c63285a91941526e2d785a518dd0b0e396869d0eca1b3432f42bb8586194c15d42a38d0e0a8a587c69b0d3a1a5458754958bb21a044325285a4221be48c1c64b0ea138e671c84aa895b47ac2565173916e436696285eca1a7178420c50d182b24ad2867c0e32661433607490a78112476a7c5c6e32a8d3ade7789183097645ca71cc67b23b612d26c4c1d12111361e0a5949a92371054b0683ef09a1205e2df90d48efb10d4af184388227044ca4e46038102035405445fb84d6197a02dd02500b617be03c8075035d0cc624980b2851b116403f405b80b6040c7c581051fb2066c86b41ed88ae132c21a405b80b64364b0090d30e32587c85f40bd81da565a02fc4830829016e797801d051a016c0a9805e80b70a3400e805b00bf434c05e902480b70a3402f8f2f00b603dc0138331024a1e843d387cf103a1df424185fb219a112c26c8409219e003c22d86030c52429c2f781ec8efb3cbc02f9285051a009c198957700b603dc06980ed2bba4342198c5110a2e433486a8461094a1052146cf2f0efa38e4146805f1e5e03dc00e8015024a0cc406980dd01aa40948688eb708ca558403f90d302b2246c40b90ce92373e2c3d087ad2949205e00f843f8996032a198cf2f00be38e4146928501ee016cad6843f0c590a36942805f06624224797803100b603dc00e80270a22580486981530a2e433486a8461082a120c24c90d101ba113c94187850f4e1e4c09180a90612020485f8eb7299a409204fc1691235017e797809f204a205c71c81871fb243540858f8b051a017c28880270a2e10648664817803e007407480b3017a434c28b90cd0bf7129486a40bd88ce589204fd0251e5e17ec40b8f8b0662422486a809f2be602f4146c5b921a502f607890d101a6052c021803100b603dc22792830f4e049c17e83092a9e42fa04fcf2f066217ec40b8f8b1b0e38e486a814b00864224018805b01ee00940b3816521a642fc18481270f4e1f2c04f81d328aa003c85380bd2c46433a05ec4450179027e02d809f2506113c2de90d085070a0c325828c9b0f052c844805b01ee007c00e80252ba203a48ed81651126093485f823b0612049c3d387cb28aa587240bc01d02163f640c390251c720564ae845fb80ee10fc22d846508ce118486790d121a643340a9805f0bf63e2a02fc46721a61184866845b219e0fac23290d1087e01dc00f854f00be208cb0284b7097658422fdc03100b6007c6c38d8902163f640c38e3929e202cc75b84832bed0cc6797803100b6007c00e8d871b120cc47c5810b1fb2205c81281590efa52542fd81871c724354ae880e929e202cc250961908b63adc24190d1219a433cafbc0d92bd1525601385112bbe433428b95f721a517ee79783311f161df4942902502b2205c02d80f7003e007400a85fb2b5a4334069807f23ce119486790d129b20374241960e8efb054c3be5285804a52522fdc3311f1640940ac88171e5e016c07b801d1b0e36242fd9285219e034c02395aca92b011c02290cf2c46429a40bc3311f16009c6c38d89087e205c86785fb219a112c22490d321a205742ae94952be555860b380f12be5) (ReplayFast.packedGroup 6 0x43e61d496970692144411f867911a61cbc1bc83770d960becb178751026a16fc81b90f9058e0b7415a89f91c0243ee04580b29c03380487e50f9851257fc7e0903f033e3a5a7a4c23f075219e47a4859b21f2340487d937b843a592c0f050fd872a2e04b538b62a1f708fc144808902fa0444a9250f9847e0f541bb4e018312062c7004f49875208fc33c87510d965492680cd0101120a2a6cfc6630c2e53fca8286a8845308a43b847fb81d602e23fac6450ca212aa114c67f0e5e14449bd822905c209147a485b70b361cec39f87f505e659cc1bc47f58c4a480417085112d2e04dc3fa87fb21f2367c87e8f39056a145c32f90fb07de106a7a4c67f293608a49bd8f490df25422a8ec34f066d542628896729e932a7c3128f48a93719fc114937b05c22a7c122862506f20bcc7a4d28f2d2e1fec87f42618cee4a1a114d37b0a2208a40b58f490b361cec2df951d2caa298c661949b18a20e648e48261004a0724a8456558a220b4cb3987fb204954765688ad7159a2acca2fc6f10cc6185c27e840708da517c2f44f4984524dec7a4545faa3a164a7a4c5111e921be48e4962f0052009420d950903922a7ca2f8a63198631441cc8260a8bf0b4c86a839914b2287420390e09e931444abf87f50ff643541698b8b14c60d24b4b81211e711feea2f96a08feb2b4456b8a89138a185c090834128be3d24b2a8f3884534deca6d85110fea166c39d85bf0ff60bccb368379004e08a4122841b0d5a016cb55839914b2298c50e8a51138e175c331861708da1c9c343966ead572b44559840720511feea4d96a30ff60b4c81247f5a6f61fd417986f92307460c1bc47f58fea5a8eb51945f87320e54544537b8e860e9ca2f96970c4a4a3c9bd545f86fa1fd6288945f153e5aac5c58a63198604840e883410fea0c52b55d6ab153d5ab634386a8ad570b4c1a49697218d1fee288945f15a22a244e28ab30cc6185c0908341080e17a443a8877109a1fec28e86bf0621205e40b9024ad5305bc7df524d80464932b53c4fd08da0f942c9924f10195a967df818b1c355a8e4f1839313895a861c989e2ad3f409c2df90dcad2705bc7e6568d80c21fbc273568b80ee5a2603d81aead0b05bc7ee56818e0a15cc38f555586221fd61f087f510191ab6356969315ad448e79e8fe7030e393233fc67f22461dbcb4551238cfe0edcaaa823f274e0dcc1bb86db05f65a345fa8bf30cf20d24b4b912302fa1a6404b91f8aaab19fc5fa83b70a2255541a48bf32d2e448c28883b72aaa5a349a4824506ee0bec36d83490e5e1a64b4b83b702fa025c047865f05821cfc9bdd11d2079448e311937b2245526e5c58ad714c6330c8e78c50a24741042df9122a6f7185c65f4d898726362294ec07d0b112fb62c4956326f519fe33f949b2d020e9411f96890d3a0edc5f88be70dce198c30b87e90eda2fb437f86812d0a229c43f8847253a491ab40d68917e22a7416983b70fd24fbc5f686ff0e1e5a02b4ed207057a0b14b48c21d2cf5526e33f8770a8ef21144455463857a0aec34f9330a58305740a1511d8c4a3e5607781ae9b43089417446ad85a60b24596467f874e1dbc3a1867f0b8a51da33fc3a706921dbc288945f07521d0c3a083b70e5e5a5ca3182451b420dec7ca957f0d5a19fcb4d817d0216159c8f5969e8cff1444abf84f509da19fa356d6970a22368c8f5841d0836159c03d92c08cff429c99896971f2a526c26e8bf328c60edc288969d2d220b1c31282e9042e0b14328867f09660fec8f586ad0dfe4a927cad26717ae15cc88e81a71f29443e88e8f950aa2443ab4fd6971b451ab6b4f888f0d5a1aac30b866915a15a7e40c882b29fe1c7465fc613197d5a76b4b86990cbe123c6d1546385c25a426d0d6970a220bac17d8da1026a2f5ca31920ea8ef0d24a3b569b812e02242585699822605f2a3bd6972079518e8f58da3a2363cf428b91089b431444a3187050ae61c7c6d18da128ed5a5e1a08b44ad2b13f42c9569197e62a7cb488b44a807500c5c55693859e29e2b48c2d30682431ab47c2f92c960deab46c3bf15ed5a2e3b892752d130efc57a56878cd2097a44bc72709fa225ab42c71d2d070d045a156818d022a745ea86e70c2619a42b986a92a3f547c38d567f869e0ce2b3ec2c52cf703941745679a1d63ccc28b90e091630f0c2d888b0acef0f0c2d58758aceb0f0c2d5875aa6d34b4c27f85a326d22302b39d64b239159c604480b6acdf4924432888aac5f166cb1746af8c2e198c96287dd108e53fc12f84870d5d502630b86e50cc6542c3c582c7118a502414251c985e64722aaac6f92aaa0bcc9d38375239359b408291c928f60cdab36c2f32a12077c03c821f02660cdaa86c72b0cf2197c04b817ca7571b0ca86423d847a4eaa0adc15b028559ae1229210acd30b3ca855667a68e03440488378accb185ca4e56638cd61bac2f5549d8d0e5272b30c03b00de00e4036834f066558f6015804f2c79475627a91d4acbf542c38083dd2cb1597611f8284acb7592ca6d56598c2e595ea3c878aacab5624b29c2270c59542e34186630f16185ca855651872a0e4c4dc5639915e18ecb1c564f8b5605e43ad87590c7618e435c8544ac9b116c21a564b804200940be5521aa421aa2717c0a5073e38bab24d4570f15591e3f088baa70f4e1c91754f98b56)) (q (ReplayFast.packedGroup 6 0x50843b78c171f2a5a7c1e796bb1f8934b63b78c1702d65a7c16389f707065adc57a4c1f8e1a57324a2d07f1d4606947c249418c921974145481788ee5492151d6b30ede025c15183b1102e27dc0b68bf125f63f641698a9c902f1dbc1d88aa9183e282c1cc82d3102d0a8e08d809705465acc60b876f17be0eec3b78179121a120c33d89f71282251415b96b905ae0b5469642b78d3a1dbc39685bf1f9e3f1469485a9056e2ef260bc76f173d0ade23b82b72a4924365f88bdf02f22432488c2d307c524365ef8baf28be2f9a405c03b006e0a0a151c76f012e5acc1518ad50762202c58389cf25f605b47ec480b8ede0ec456a969f10164bec1188fd902da298434390d690171dbc1d88ad52d3e2aa460f8a0b073208ac34390d71fb10a8e04b96b30ede0a8c4e7880b2d722c7a405c0970ede2cac16a82d7139e2c1c0b6890d12222c7c40584831a5a16dc2df85bb1f963f3c60b8fc89a5b5a4c2e285c72012400c7fe8c178b5215e42bd968c90175a7c288859f079e3fca151c76f2d3e0a8c60f8a6104620e0c0b6880a85471dbcb4f8c17059e08c43b785112d765af433d82a3149e0e0cb5a87e485473f6c3b18d2d0ede1cb415195bd2d0a28ac27684772aa65492b5ec59f1fb95aee0b68179149d305e167876f1416305cb5cd68502de56f62df8fbea8b313f40bc846d2b7a46c286bd0d707c6067ca2c8810890b121435556b78fca08c4b5ac80d0ffe0d6a97dc3830702270a405c35b239a202c97d87e4ad67025c0bf56a980465aa2b58c4ed2d5f11dc25856ab8ffe4efab54c02703095a860898184ad3f0eec1df8b06ace7101c6cf566da22a121c72647b58f6a2032aaad46523d14af605f85a91d911f961df83e2835b02fc2d481ac8cff40c47df819b1ee50a8e95e966d249e1f92114c6751095025e33f82290ede025c15183cd25f5537674c8f77034a412a240c18d20910fbe1f78480a74f1bd409083952aa90a8e3b793a70545025e3b782a3012e0f349d3d0c12d060d249d34e479d3e3e040d29078924740fc7ba81a51d2d22967e0903f03363dd204bce470ec60a8c3b785112d5205ac1b2836f114a248cb119421001a525c7ca8333066e09c413986c723f211a404b817d021627dc5ef84fd0b26219c3c083e31e773cec0c68eff1e42069473b4f3b9c5237b40d28e0c92470dbc1b287630ede144479d833f13ee248ca6e95a32c7e525cb39951ca9bb3c4c2df8f329247205c08b8333066e1b1c11f872f0a220634a6e85b70b7e40b44918e1b0a2e01dc057841d205153768178e3d0b8a03a413f949121d647e428b849521c13cee79d945d26b647a4a8e810b2d3d248e6a3818d1c36248c8174e1d82c2525a491d4dd2921229672396a906de0d943b182a3047e1dbc397851106925a0cabf96a128423e5481b8f151a9227dc090818d1246387481e827904e2537445256a985461dbcb5396a12d4e50847ca8511026e5a0c1a489f71686048478a56a7847e0bcc1d28378ad431dbc1a496831e77408c2df90c69c8f0a8c860876f0a22391cabf83492d063cec4fb812116854e9e88185bf207143061d293a69c8f08fc288837b06ee0bcc17d90c106925a0c09a82751c8e3cec7f2818713ed43061a4968321815a7e9aa945d26b65472b39c07326b559b627e85a908de1652911c685244559562d488beaa3b40c47b981a51d29540e30986a885471dbc151950324ea2b52a81c2a30ede540c1e6951d13ed549627684d6aa3b0b84a9285bf2a3a4092a92d0d52a3b0e6454e550da3d201d49e95503854649d4170969e865f153452242c1848a0dda151c5110ede0ed4151836506d60cbc3f482f32a1a2b5434e93ef05820af4361808f2a050cbe17982e10c4a1a749f794970d860cbaa86c2a306ca5a7a660ccc10c1e3312a81d1d92c9605f40fc810504320ce2197d2012d3a0ce2151c76f065e16fc1da82f31c022b5417082a314c25aa465c42a386fa27dc7df83e3206205bc0cf881115962c7c3f382a2865f1dbc1da82f31c022b54170832f14c25a1465c432f8ede0ed41798e0115aa0b84197541f9e663f740c38e3c865f1dbc1da82f31c020df439785112a0636547ee90dd06c61d843b190ef205e17141f190eb10221f9ca0f832f1b2a145c0c390e11c7a542624a84a70cbd540e1da82f31c020df43978d951fba43743b090ef205e0f8c40887e7283e510c71e8187065f3ccc19794f4a83f270c4e7819f054708ac1514e01879a507a114c67f045238043b8530789fa43e287ec16f1e114366a108f949c0308fc1d486792b52380437395030b36314465d84fd08da43f41798379114a05ac0e485931986218c203866d21b143f6531851117160d041ca8121260e0bec09a90fcaa0708fc1d4867909461d44365930786f22e2c1a0851114c655fc1ca812121fb0d2479c4f49a58a20c49834e0191a619e41d4823f0e5e380417993a70df20de4b178d0103921b9c7a490fd020a044c19b86ff067e2fa4a4dc6632a0543f6469867902fa543404482b505113d2611f82f306f234040ed85111e92525ca8e50f988da164a7a4c073284252441444e0187523d24b4b83490a2219e411f90f902d655fc87e859b0b7e3404a4d9509058e09c47008a1d2d4e2942a84d64b1a020a24a48807503c1526eb4b8349206d43f61d49697069243fc5a2839513f1) (q (ReplayFast.packedGroup 6 0xd0c1a282a1161e03fc37f87050e2a1c5c3b6923d0d4e146416b84dd0892139c01f884281ff13f424186ed0cca1ccc45792730b26190431c863d08e611bc15083450b1e158423a84690f7e22d441588b7108e1c8c3ea87eb235e48f4353871b05ae0f6c2bc84e7108620fc3d7879d018206ac07f813a8fd7169457242a186821bb43328733116a208445b88470fce22bc3919665293a0b3c30f87190e2a1aac28c851b0faa102c07e87eb103a0bc442081b909ce036415040ad8dda120c2b086650e6622d44158821116e211cb408b33161e2b9491e86a70e3a1c8416a82d709ba1bfc2bc857b09ce1db4421803f0a3a00c43c4894b12a64e7c4a7403f8cf60fec01a84af0f1202b401f894b12a622cc4a74ae58c16185c5724b338dda199439982cf11761e04b65481f853e19ec04b86ed0cca1ccc4579273116a20ac45b884710fe13f411f881f02d65a9c3e88b3306821cb459f91f720362cd2599c16b047e19ec37686650e6622bc93984fd0e5a494c5998af123ee2b9c80dc5a925912cce0b5823f0dda199439988bb0f020b3c1f283e7076e4d123e8c7230bb21a0430987030bea364ca4e87d503720d041a1810103d61f44178481f853e19ec1268483012e1bb43328733115e49cc45a8821116e211c27e85930b1e11a431c863d08e611bc9b78341068615845999665293a0b3c30f87190d56146426e83fb081612ac257881f0b6e16fc3e681d7205a09c480d4b33961e5afc59991f88ac3199439988b5105622dc423887f0c261c0c2f9923d0d4e1c6c16b8560a6df19ec37686650e6622ec3c088b5105622bc3918d9326de1bfc9f796bf059e5b2e1df83e4ad7f2c3c8fc85df15e14dbe6c99681047e1c743ea860b0c2e0bac57282cf07ca0f9c1db936e9b27184c381871c981b2d246244b03873a0f9a572cb0f0e5a2b9458194c30bbe306a581cafb15fa501c5814ae5961e2b9491a8b338d9a4fba572cb0f246a177c591429f812e0a7c5998c0d171e05ac92982e10a221cc42cf86ed0cca1ccc45d8781116a208445b884709fa2a344f38ae507360b4cb6983e6981b0a7c59996cb02d6494c170846d0a221cc42cf86ed0cca1ccc45d8781116a208445b8847115e13f43918c0d1b265b4c53482d3014a5afab69c6ed293a0b3c38c96bf030e146a6c9c6650e4630341ce83e705a60b3c5344c0d9362271c169822b0d0e364c4324bff82d6494cb694b338dda199439988af24e622dc27e93070b2618e44238a8d2492185c5d5429f853e2ccc5ff816b0dda199439988b7108e494c60696d382de271a606d49d0c2605bc4e989f306822d249674b3382d61bb43328733116e4b14b538b8f2d262e6214fc5110e62167c37686650e6622bc9399307053e14441a489e716660d040908fe2853f1bb43328733115e49cc9838b8f074a49d414f4bff8dda199439988bb0f0222d44158c0d17fd5b461df92cead9f184ca4e56cd876e3122b65c6ed0cca1ccc45d8781116e211c545839b05a6544c3f48b9b0d02184c9245513876e0f8a624c39b2a25303634e8b31072e0d04b408b950e1e1db41db83e097ff1bb4332873311761e0445b884715c62cc4a4e82cf072e0d0430983df17362d261db87e895f3137c5a4429f8dda199439988b7258a0a7c0b596a717fe2be4b498b0097ff05acb5386ed0cca1ccc4579273116e211cb32949d059e1a1c30586130d56306c5fc88bf09be2ffca0385a518190a7e37686650e6622bc93988b7108e13f498385930c8218e414f8af92cca2fe214fc8b721820edc3b0876315ca211c3f39665293a0b3c14f860b0c26079c3038c48ad9301ccabb56c7a42604d2b62c179260e48dca1256c3848e090c01556c189be551a991d3230bd91a8620386f10bae11b433392c51062212c94986a109110a8e38185f2812f0a8c04b8bf2a8630d04a18551baa365072b5fd5651c795af60528e50ad6f0e0c1dc82312d6d5ae62ec868b10955ade0b995bd246e0d6ab5ad273260d46be37391aeaa3f547c92456b38b2619041ad56818dce5a028dec6630bae1ca4962884b29fe08d411b8405080246f2b55c6852615554eaa987f2ad3f19041ae543185da50c2b49c40729fd5a160448182ac6f1f3c0f555bd82e64c1aab2d443205d1f8630b87e0aaa749cc8e69564aa4b0f7482655058d3e13428d7c705235d526e35d831090ef01ec03c862c8fc319a42f5887710321f84447825d277f18ec35448738cd2074430b949b0bd61aec439530b89be1a9a86bc6850c2e198c20384df182f53fc3efd5050d4d025e1518097182e1f7c5d04fd9ac6e4c1a3efca9f13f22f841dd8fd884bf097c0ca87bb0fbd3f660b982d307021eac9df4f398c4a480260bc2a30ee2144460b8fd92d2e0d245a2837f1e721d0c4fc812117c205cc7f1cfe72afe3cf279ccb45069214444fc81211e7255fc7f18fed82e62f827eccc1705461dc404b83ab07a205fc4fc8be1070605e41dd8fec982f025c1518ba090d31a1c3f3884710d2305c9244d2d8fce211c14f86a9182f079c985490d8d2a1c34303480d8d36205a28ac6e70a290ade890819f1d8d0a8e04b82a3056e0b1c3b78b9f25f60eec4fb816d07c62a74b55880c898f10842638888856f025c3b782a31a5a05fc60b83bb121a19ecb5d876f17be0adc7f9876f17be1a741598817177a16a48044d2d9a5a) (ReplayFast.packedGroup 6 0x5f2578c17309fa1b9c176955328612b960b68fc295bf5814b504ad3831a3852567c3a9276d281e567860f15a521761a0885c93fb0f349a446058d2a18124a9c67911a64fca4a7c2cf2d59252e8988743230124ae22f841c91671a0430987032a3d21e6116838107765162434c2cf10d121ce1a0887890d31a1c355485d872621ca41fc70f0ac9207e3738407264a5a4a40ec5d927ed20261cb839d13c51fae0b681948fcf13b42e547d1847e0ed23e1c4fd02e6164a35ec63f0d7a0d5a3c7c4dd0b951dd60bc816d14a11c5e2df913c8e2b0dec1bb82f307691a8e0c38e26812f1cc43b8400f812e1cc400787708c7b054428d400f801e046a30fc5a125b117760cb8ef485df12e42f9400f801e0eec17743438e36144ca7f42ef812e003c37683850cca1cd4457885d116e473445d878111721eec4f7816d03560d6c1ac83e3032a0d0c1a2863b0c820bbc16b802f127246f45ec45db809a013c304458b8cba0a1a0dcc1b92c6e58ca2b0c6812a0511ce2d492d8853f22ec3c083e0845f2b7c1648a8483df2b241648b1c801f003c08d41bd82de064a007c097001e0a7c5cb83410cca1bb40f781bd116e08ba0dec34103de06f2205c6810c261c0c2fa42a18c2e2f620f7c1ef116e0a820f7c84703de430459d43fda58a5a4a0dec84707fa102c0de83cd15d9102e0de83b70ec21d8c54a886917b50ff6340861324922a521f2c2cf0fc907be1e681ef15d90a7e0078097053e2e5a117c739272e08ba14fc6ed054222dc45a884710565a046c981ef053e1c349f78aec8543199439c839d13dd0a7e58d9641193508be1ce89b083df59945ec41bd8fd22f6a0d5c39d07c103fe93a89c6815b02b42df85bb20dd02b68c485c720f1003e04b829f0906003c05680ff068a0d0c37684fd0cca1ccc45a88210f7e22ec3c088af24e620ac45b884710fe1f744958a8b07360b4c0d585930fa22e6ca8987e883570b4c1cd86410c7211bcb4394cd2492037430f968c81ff02b400780970dda199439988bb0f0222d44158d9317361fa4b668a8a815b003c14f8483012e02b407f8bff035506ee1ed905283571bb43328733115e49cc45a8821116e211c3ee84fd0b26163c320863908e611bc2b081ab07360b4cb4394cd2492037430b861f0e32139c1f28518835729a454c870d27dd03fe1a2834306821bb427e86650e6622d441087bf090622bc93988b7108e1f9c3919665293a0b3c343861f0c261c6438a86ab0a3606ac2c980fb01fe2f8a0d5c68709fa190431e847308de0a82056c0970dda199439988bb0f0222bc93988b5105613f4b408d93015a06ac0b5925315e2303453441ab8b2611bc58781ab18920edc3f4876d0e1e2f420d5ca932c8229a20b8c3bf21b902b65998096807f03ec091400f853e025c40f80ad007e08bc1a18341067e1bb427e86650e6622bc45b887f108e22d441587d1049a22ec3c08821258a1cb43918b9b12561a543f483b7001e05c4354863507c60df41ce89d503561c5c3ea81011732598c3f581b50f861f120d5c6ed0a36045c19981c92cc62e620b8c6ed09fa199439988af116e21fc42388b510561f445cd870d0d2a24ac1a28343068220843df848324e62144391860b0c2e187c38c87150c0a146428d841f01f605c40dd92d90aa606aa0ddc665037a1aac34281ba837b13840ddc5a5035505c6030878710121e3c205400f8bbe0d141a183410dda13f43328733115e22dc43f8847116a20ac3e8824d090649cc41082d70d4646bc00792d90b1a11a431c94c30d4e2bf49d08afa801f1bb43328733116a20ac27e88210f7e22dc423800f0af21c6c28c851b0d76112420283fd01f61a9c31d816f02ee048c3d087a70f9e1dcc3e581ef03ae06f2007c58b0dda199439988b509fa20843df88b7258a22bc391877900c24a0c3c387850fde20243d387cd103a1c5c00786850fd606ec2ed85dd0816147407d812302e21dd20ddc7d510ca04040dd87c28fd71c8c2eb96630faa06d40e9400f8dda199439988b5104222dc42392c5115e13f439184e70d4e05bc0ba863502461f5428e87c3001e06d43f5481d8dda199439988b5104213f428d80fb02de048a3f5d66308151a8e37684fd0f7e199439186170c3e1c64351877900c21464404840b0bb6002c007847304722192117c34506860d0437684fd0cca1ccc45788b710fe211c45a882b0fa220843df87e70e465994a4e82cf0d0e187c38c87150d56146c07d8c1b01ff1c3430586950c0e079c34387e901fe0edc02080d9045e1e1c3c7c5db001e1e3c3ea40ad812e1bb427e86650e6622bc45b887f108e22d4415803f0fa220843df848324e602b43f587210af215ec40e92d90b1a18e491e86a705aa0b5c273884312561e2240ecb9b0bbe16a4396816f13fa53bc4e347eb8dda199439988b510565a0427e88af116e21fc42387d124e61fac96c81aa8fd71bb43328733116a20acb4084fd115e22dc43f88470fa216a40d547bf806200d428e41ab95ca11dc5c840ad812e1bb43328733116a20acb4084fd115e22dc43f8847007e1f4445d878124e65274167860b015a4b6458181aa87cb210c40d840a835727f45039407140103fe34a870d0fd2181c1db91b2815b06841f2403f89061bb43328733115e49cc45a8821116e211c27e85930b1e190423486390c7a11cc2378561015a))))) (q (q (q (ReplayFast.packedGroup 6 0x5b49c386bb27015e6631191a2a7531c249d457958d061d6abc6c6c30e17003c3b244c78e16131abc5c00f24c15dfebbf9320a613169498442ef85de1a9ab69c4fd0cd65502346c6fb0d1a2f129c4c6e10d924e22346d7950d1a5e2c5ec468d8d1a2fa49b7c00f273544c622d82210c59224645a87328ecf194c3b6468d97c65e543b386e102361a34898476795de22449b78be926de1b0c34e800f0ecd22469b796d326de2fa4bca8891115e47349398b9913e22f641c891d2ada70f345f4536fa6de0edcbca89f10dc22f8cbc6925ea6df2bbcbca86e10d960f0c9b796d318264d241be8737115e46acbcc56d3af2a4dbcbcc88c10ef65b4c5245799a4be32ba9b7c70126de5e52448d7950dc21cdc1c2837d0d9627f44488a04aa771c0c33286132a7554ce332840b2a661ccabcbc68f0b4e1d520d6c3bf03595e5637c8be6a8f31c04a3c96e2992332343078c90af2722dc423949caf231d4c007425384a61232bbbc17f2eed5e3e34d84d0af1b48ac448578b8b564e3abc4c6832ce95e1e34185b10e121d52bc2c4d12f07116421c5315859e488a96ac34125a94c1633886b90d624c5498252d587864b54a0b5781a84e361abbfd23b10d15df634182d30732204abbdc16f1f9d5de60bf85ab2eef05bc807577582de4022bb9c17f2de14da62369368aee30d04374871caedf1a0c9b4576d8ef64ebabb5c46f0d1e4da2bb4c2cf04565a1a7ffc4df0b523ffabb3c76f26fd5d961be9528aec70f0c5064cff840233fabb0c2752c395d7e22f803d009203940c0575da1da3cdc28b90e2aeb7418c83b85171e495d661d4973caeaf057c8f8575583363e5aba9c2fb06f55c0e0a980fb2e055d463d38126aacb1fecab2429f853e4b7aba7d293080e546a84ad0990e864252ba6c9c503a22962ba5c39514c95d2605b967104960de2194c44506514eee12293baae8f13fc2d092c8ae8b598c95d93aeae8714f42838416ab5b03e4ad6574188da212a8e0c3c923815b4e37696d2ad1f0924b4752fb870a4beab34c3c12cd104f6032813ca7db1bc49f654018dda4c824a9c72b12a54a4e37892928cdf19bca00431983860c628f3d1e700fe012426954e5808a53929aec6e526b9570e01995c2ae7f01d4316573d8cf246a2a7ec66f0c1e5004a7e8852ae77183c661573987120e345445737955a4fe45ad556182425582302c70d0c0918fe4308867113222f431f835ca3df1c3c8f7573589ba12c299ac6f9266947be3b291ef0ed15cb603d972cae671be49bf57318c26183c5c2572f8d2a1c3402e8606ab1b1374ac6572d80e613da1abc23106ad488e3339222ae4f5c9c564572b938a4fe44f15729959a4fe45c05727a7f22dfab92c38306fe2762b91c38306fe2782b90c3ed082d5c7e34186a69563199c558412f8df614ec29f8413025d5c7629f85430b0a105ab8dc1bf2c855c6632884b2ae2f1be43a657158ae21732b89d4ff2a5e0fec2b8853aaa5f1b94a9756ef8e565bbab88c45f0a855c3e23f84d6825f04bc03f570d87f6150ab27c57f0b914fe633c93f8a383217c8e0964e993f16c464f570b917a2324402877f09fe168c3ae86390b295c26052867509155c1e2b487110bf15c162fc8540ae070a9c09348898c262222b80c5050afe4ec2b7fc17321f15bf61a983aca7474e8c40249cf871a273ab7dc5cd2c62173a131c26304e6197ab7cc18b1c595bde35486a72c661c6a3c7c71b0d4e15c43c756f58c2621c2b79c62f270d5bc60b7900caddf1a7c4a956ed82da4e02b75c10d028d305e30b8c16a7e716ac0b793f30ea9485e3328732885f175c90b93ae87f310bc1fc56e9807a00dc259434386861e2a9c6c46b0d4e4e3426056e7a3b20af2114c46b04514d063739340adcb184c2f956e38e0249f2b70c68325a54f8e393875511864f8c46056df8ae6169480256dd8112585a794c1d1073e3ca2a40c3c70d2208c4a4042ff8bd60bfc38e43438c2e175c38087250dce231446192c510560d0c44c56dba39a21b2b6cc69308d62192b6bc6530511548e8d591cd2a454e26a039389276107a6927877b03d25a52b6ad31525b15b4e1c88736ad9b1c3c36f56cb87a241623ebd5cb0fad1ade1a087010d6d0c7618e86de9b3f1a1c6cf56c588661c4434b936ca9670f04a59533facee16ac99f56c39ce25afea21907cad5b0decb50c6d10ed95a06939816f260d59563c592e12d250d7e0bc85ab06be163ab1bc3bb2d89554e9399654aa3f088c9e95513883a540e7b291970a2e45a28e5d1cb2987169c96c53f78e024fda9f1c899249e4f8a360c7250d814ea62d193a8a9671a449175459915e46ac3c5544d8d0619949c3543186825132448c39d0e6d1ade1c988908a2b0ef4380872506820bb41bf86b70a2a2004a1846c18d6e1b0444c88bd2863230ca9146b78c7e1ada9fbc5ab2cee05bc9f9d1cb27e14e8689d912d0a2e3d2a9cfc67307364e1a9b7c5ab27514d16364856ea37b15a42b3850b086d0b7e10b82de966715a42b386d50db21434285804f166546ce3c087e4a30315cc83b51318c26442e167923ca05b01dca59501b8a2e442a64dc1211893449477e8f6498370d049674c0d82da3f4a5ffd1431da606947d147d18fa20dea5cdc36b0cbd0d6e1dd835a96675b0c32f454588de05e41dd85a90a892c3e22e841c960705e49834afbac0a) (ReplayFast.packedGroup 6 0xe00181012f5a05da080c29f02ee000c08086f90d8611c4270978b18d913860c887050dc205dc2b9868d0c1e1c6c9ff88a088e35e2c634429f82ee06442b984fb0e0a000c34686e1053e16bc23888511056154c38d952f083e182c3028cb488e31b8434697ab0cd622420c8c1910d1a4ebc45b884708e2599408d419189d6046c37c800303224c3c23881770d1a2f7c30b8663129e22349278473177906465e9868d09c211c4343819089c31be45ea447189d611c45e98003261e1be49958b2b1622138458e44eb82ee0404007447189d61a3430b81770006040437c800f17aa4c3c9958471163e16a458944eb800605dc2758101001e2f349958aec89d705dc080800f0d1a4ebc457927302ee000c08086c324c213ac34e978c89d711cc57344e182ee1a3437085a92da51016202861b0bd105de2c692d909c21a3433581770df61b845c983850e7222bc939838508de0eec0bc85a905e24e02270c58d02ee1bec5c986fb176605e434692d90cd6000c37086c32b9a0edc1c28739270222bc35f9273239a5aca23ac38f10de4a7c96f4471a7365e62178c6bf0b290a7e38284210d164d7a100c39d053d06d69cb926d251505de08d86f90df62f240bb86870d1a064630b86e1221505de37d8ae900061b0c9f7400380061bec0808bca82eb0e44b76411f8d0a4c2a001d7b102021a342eb86f905fa1b840018ccb135a26a433192e9197a047c2bc857b02ea1a1423797b310c64b14423884b0bd61aa435384eb041205da0bac6f90006040408f8573195a15ec2bc85710d1a332c33189a9135a5ec437086c90d8631ec9d885651992107c38186810be621ec914887f10b6223c45396930bd61aa435388530416037cb46411f8202000c37c8cbd09fa4ba44d489ad19965ec434682fd0dc229940b7881f18a605d463d8191023e229c8d7952f195a1c0c9f28cc8823f198c2eb92c50bd217ac202811e832313f431c86810b26332443093e5105646bc656411f908e05bc27e86a90d4e082406f84e7108621043e487890f2613ac08f884b0a3611d442795c70f7a06420baccbd09fa4ba433189a9135a175c17e868508de11cc0ba886310c21c849628847109620842f485eb0d521a9c27581b5080a082c0bbc4e128d105d6450924f2f65000e34693af2f5e05d410097b1116a20ac8d7800302ee0404178868502022efa0bbc10117ad000e45b88472f621a3433584710d521a9c06f92c52cc6082400186b90dc217a42028033116a20ac457927310421c8c08085d705fa06d43bb87870f9a13ac432846f02ed13ae104824f0366074a238c0030d725ec445a882b104222dc42392c502021a3437081b5129219ac35486a701be598c10485e9080a00cc95d968c836b15ec31e872082ef04045f0400382ea0804346866b2f621b8445b92c50bd210042029663006622d441591af108e22bc95d87230202175c17e871b0e3a15ec2898899085e06d40bb84eb247a1a9c06f800308e2139c2fa884313121e22001d663036a226401980030f0e1f3492481d28beb139c2fa884327ca26843c444718e3615ec939872308e21dde239899088e31a9c06f80332dee1e1c3b987cd08e2074c12788648beb139c4b992aa82ef22d441597b102ea46bc4579273020232ac663938902ed13aebd88175116a20ac10091af02025ebc3428bbf17ae0bc69f28bee82ef31e465d41758d1a19acbd886e1116e4b142f484012cc600cc45a882b115e49cc391810105fa1c0c38d8513085e06d427586390d02269c65d859302ee05e40ba877705e113ae370868d116a20acbd888b7258a19ac38185e90e3615ec2b88405235e211c43f92bb02021b2436185f3083e13ac3538565195513ae38197b1116e21fc2fa88b510561b8434692c510a62264b31810105fa13ac06f923d17e513ae02280330f12570c421923d09d50806346866b2f621b8445b92c50bd21014b3188b51056211c43f92bb02020bf462897a9189e1c0c34092470e361aa435382010af6037cae157b58cd651d49d757b388e632f295dd2bb25255ec634686172f5f04045f94c7988e631e216fc0e5055e0b7abd4d7a902022ec2bd4d7a92f5b1a54080978caf531bec5d257a7814206529f3c4070e021a0c30b94ff2ce621b496291ab114e48bc1ed871ca4bf1c049f346318c62497ab24c41f10e3183c4384101820216ac37c8bdf0d1a1b849ee811aa7cf5924a97535f8c1e4d7a9eec66b0c2e4ebc9a0c6830e0222dc45a88af108e20ac8d586a90e3a0f6c3c552bba57650023c7c8a70f1d4c2e30b930aa5b31bec37c8bc89133187410596628e4b1c943c6c5c10b864202392d18f0b8a41ba318d2e12681163637d8bc282034e4cbd397ad27ce5ea434686f90dc2230492793f109fa163431c86310bae1c0439288c31132040496c88bf118a211c96282fd27ba185cbd286a70d5217ac2bc80df09ce06d43c68842af5b4f9cbd5c6f917bd2c5e5898b1727ca2ca2bd4c7010d1a5ea4bd592df115e46ac1de8758af575ea437c91c117bd5ea61c286f9070627dabd3c6f90df62f249f3c7010d1a1b8433593e6af4b1c04b7194572a5d5e8e37c89f6af4322d49d750b5a1aa3b4414b90b4af3f05fca48823f0511094e3208252af3b03aca4854738eb61d6431d9472af374cf496c551b89fa101c28e5387880e546c9f646bb8722)) (q (ReplayFast.packedGroup 6 0x193432b8cdb057a2bdc1df8097a396177c5f78be9012e182c404837d11662fd433592df116e211c0c782c7197e2fca0c7cad117d222cc5fa80970c1620241be92df116e4b14b3181c911721eec32b8647050e026c4fc88ab022e31d41d28ba11fda063a63acbe911662fd4404837d25be22ec3c08c7491572fa44598bf5012e182c404837d25be22ec3c082510db61b1c4558c75ad2e0f82568cbe911662fd404b860b153e1bac2ef8bef18ea2fca459c09711a633cc2f18579153e20243a18be91ada36540e882c9168a2bdc1d38ad09013025c5f482510db6178c36388b317ea234c54f8579066a2d1440492cc9167182c2ef8bef17d21bacba281c926a20b1c5f986812479025e2ef8bef17d2183c04b8bf511a655ec1288da70db61b1c6d9880907ba22cc19a535197d2094432b86db0c8e1b1c1428335153e4d445a251cb8bbe188c8e554478bbe178ca01c21703f14e460719584a68334540cb8ce2a55700e42f185e1011e04140154d7186ca0eba568c2c70c9a195c66d8ad099e733cc6d04cdb8bbe178c10d81f898471b6c2f186c706560cd419b945325550e2e1c583a30712308a1c5ca6507162832404c80911a65a8a404c8092e962e3265fc6810d512b461e882bc91674a2c6cc4251a8b6472c3b88cbf04a21754a2d864d0cae234c1a492d9001e3ce48b98d711b321ab415f95d319b6095c5688ad711662af296cc6470bc21b1c441937f0835360e6c18d54a39737ac8b9d2d90bbe5cec6634ee38bc24e426c1cd450be23582193c3271bd532feaca821f04a21b642f086c7296e0d3c03d934121a51d4633586eb22e64eba2eac5df0bc6557a193cd830be2372a128c251043e349419386d90d8e1754a5b85408bab1754128821f1a4a0c9c77191cb296e4e922eac5e304a2087c0ef88d328b61dc46f5425197e64b6465f800f04a217543b8945b0ea23336abd8db28ea30e641ce94031579175665f86470d8e175466685990ea133363b88cbe8bab17543a187708bab1b643638543064a0d22128ccbf28b6003c6b886d90d8e28ec128877111a61d0cba68543064a278a128ccbf28b6003c51d8d71199a2fcc6d9877114b2198c2ef8a5f0d0217544699529138a2874528825108da59baa22c3251df935ce6f58dbf0bce35ca98dd31b1ac132fea2d8deb1b7e35cc2f38cbf198550660829438a807234c64b53ff826e4d2c2cb9576a48f330c9238b8aa7930894346528b8bc64a2a9e0c5df044e46e29ded549082d4e96a4c8d10a747333c6a382571a854e266a18d49060a352a96bd2d719f1359e105820f1acd4e061fd85408d6711bc3594d77893a105a6b2cd650bce35da9afc53125d14d461d092cca68314fc2cb8416a63755d46a151a981c201fa459c6470b3246a446986550db2178436383250a7e5c742b885c10962574c4594d9b9ae6366c12b8cdca617086c92a4cf38bbe189e03b862698eb1a04a9e48b38c9a195426b85df0c2e374c6f38cf3097a31d455b86e511654ba622f90d2a5b3185c65fc5df197d4aee3528d9aa557040c978529f8bc609bc945c21d03bd49b66b095b51a8d491e0e88ad68ff30bb4379822d03a24bac3fc830ea45f195436c86470bc21b1c22e845f096214fc20d51cb801e3b8a313c0750c4d46fea018c94a36714142bf86f726a146be52c860f14bd45e685090f504ae39ca885c665238d1f463e883749c6b1914b134c7985920b4c4854c698a0a15b2442c4ff1109314e33886e30c2654c49904bf1a3965e5a5d9d1891dea12ec8bc4b119dda12fc8b849ad8dc654ea4d4d18f22fa12ec77d49a78d3611dc26d49a19cca40040c38f588bb71a5438685da90d3116423184d087b31b8c33286830e0221a44d083d707b254824d0c8690dc6199434187010f16595c46283dd29f521a633286e326821ce207ec2cf01fa21a24c8c03b2bf9262671a8e4b043207d24b9d3db0ad1252627684b491330d040d548918cf64a1a437c54b0a9e3eea146c04f0519219632e864b2dd1216e33c875090a70e3405293a3071a4ef2275c46d02de13aa428d12b1e8a145c89c484f872a04840de479f87064702152c0610f121fb43cf962908490a76152863b053907660ec81768c7b1a4431e48258e125c2a40fc349220d1ff61d3966a8f9b19e41d4823f288e1d423bbc3951e2d1d761c891be8df703249ad931a8df3115c21c46b5871205cc9e046b38b521642346c5df0c5118f63fe863d0d6a51fa31ed22f0d621ff2317c3bb2791186e33287348c0f19b437587348beb1dfc4638867117a0ef4a39458d8c12181c1f9964c8af7000c02e81f504320cd22bcc22103bd154e23684ea8a374e948e1451380060cec19b821f27a513ee93991ab0b22163c31c86b90eb913ae2c894192349138637a8121062511c609a957f288910be16791b311751016044802a88031afc35c86b3070a0ef431796f32c721cd2195c003007600e419c429f800601bc01d803900da59fa0c8c003066a0cac19d4177a40e040630491310c0d03f6a5683e280070bf4370868d032205dc38284fb0ae6000c39381010cd64ebc21788b7116a22bc962882110a220ac93984050a32146c38f871b080203f40a8860f0c3e13ec2d2855327e210940b7882482031a3437c81010c2e2fc2080c17703221c1437085730e362284927800309f616942c7816f2f45) (q (ReplayFast.packedGroup 6 0x7362ef84b70bf2355425f8d5c8183080406081cc857f12946ad41cd9166191c2ef85e1039a117477185e9082e0afcb58956710290afe2f0845d082e177c27685f8839b02ec459864d0caa177c4b386550c9a02ec26a88b3039a11842ef86290176193432b82250436362c6bc82bf052e272240ac8dd1b91073605d864d0caa34f426a8dc90bbe2372060c201017622cc32686550bbe107c0e680c12ace205426a8dd311bb289c3078a24902b1b64363845d1dc6434c3a887918b8614fa3a8c15f01e206ba308d23b0d9a1b649af85648853052cad640c18bbe17846ab845d1dc617a48698417199e120c017808101aa02a43ca87910f3a030414784292616351414b925d1a8d10a63d288150a2201046b084470c2235649af8cf91b0e34542148d4902a2084c3c444298baa3584223841f1b0610a42a395348c23111c02086d90d8e15c4b10853f1a9256546a1820d2c564f6c68a41cd883e080405d864d0caa137426a81cd1166356c2f08a250c22182c23093031a3a28aa308c5df144e28943078d60839b195420f864d0176137426a820111660734308875125d223742bf8a2091bb288c2d28ddc8ea3377420f86cd0db2375c2b2854b1441184607486cd0c9a1b6429484a50172234c51585bf0aca1d945118a21110a025a0e6c8b30402195420f864d0176137426a81cd0c2214a436686d90aca48ec3a846118caa191c2f084b1025e36f420b41cd8caa107c32680bb09ba135445988dd007a191c9788c63039a12c445641cd9166107c32a864d0176137426a88dd007a4bc46318cd10c2203dc06c80410a5231c445985290a2226dc512841f0d9a1b642f185651442152c68695dd03fe07340ef8d6e99a31b3436c92e9143e1594510857318e334dc0cf8dd898c7107c36686d926be040c2b58751923e2882308c6550c9a135451288d314561bac33585df144e1d441be86108ea3234c5158a250cae191c3a8828a915b1b642f086c70836105c22f853e8aab03a4ac242d981d2059c0d74201916615544568d2918c6356c2f48d5701b2010405d864d0caa1784294959d094a35646bf8cf90836105c90581531ac2358c01881890a2201dc22a8d4b017213546aa8743049a09ec13a84bb1a86351c8fa926d2e0631c463b82d906120a641004c639a52178466792d703164d7c6ad8d4b1ab214dca2295df2b4122b62aa80bb1166193432a88ad1a2214a47718d4109aa341466885372b46247c6cc8c6299a737ac95d8dd499a322cc05d8d111a8234cc68286551dc6193426a8cd111663b8c2948d09030e33546698d7719b134264598ee30a52341c6868d091aef12ec6904d059a8214a436686d90ac9334666881871a0935067718d3d8c9a19542ef89669a6722cc6888ee31a6a02ec69984bb1a6619544598ee30c9a13542948d370d9a1b642b28d3d1a43152c6314d11817600f46888069245e4bc40818d39032e348a688c6470caa178420b8da7096104be01e86d90bc201ec03c806500e6059c869812f082d22b605d88b30c9a19542ef85e9115a259e26b85f8915b1554456412f825e1b6436384130a7e057caf98130915b22cc2f088ad26be567469c86d90d9a15946e148ad916622b432a85e90c9a02ec26a89671a22067c69c4d118d9a1b6445980e90a5212942b280b911a616fc6e58ddb1a8234442a5818923fd22b62f480e91a7a371c6e88d771b62348468680311bba14a42528d7f1bb202e46f3815304f609d46b78d9704121a944564d218bc234826e1c1972aba348a6bbc5e103123434690d59d1bb9259e2f485df096e17e46cc45e98bc211746bb455592ce17a469091cb116615546ee81a51a45348645986550db2191c2f086c71a4248bc86984170a7e170c2584d21817622cc32686550bbe3b8c26b85f91a4236666cc8dd10976371a690c8b30a52177c2fc86d90d9a159491d891f18c5347637597b498c722cc2df92d918c5247e68e891e98c7318c1ce91fe9a3b34842a5854d1a3934866e185511a4148ee0ac9414a3ff177c62e8c5f18c619ac37586118e6a22dc962932c8bd3259c02080bb11661b3432686550db2177c6ae8cf9006245cc26b8d570bf2036425e8d5523fe356c2948d590aca054c2a58c5d18be17442aa8ccf031a352c3a18c630cd61bac9d788b7258a17a43068611257d15562f08089094a1554b0a51cb8096042c20251739dc6356a7f6c62324d935fe36c85e10d8e11849de95de92cf22cc4b38d7e9b7f47742584dbd80ee06ba6bfc1051afe14dc6ee4967916604146bf85371ab6259c6d3c5c71bc9259e32a81051afe14dc05d864d0bbe135c2fc8d9912cd35fe869807b0265259e9af86d90d9a177c2fc8565020a00f432385e30bc2375c6e2854b18be259c921969b082e01f42308de10be207e46bf4d99897a12fc6e04d958d9a1b64025804f0ad535b602493e09aa70a1c1da4cf38206490a50bc5df142d336e17e842c999b0124955475183921d4237cc5df0bc21be2459c8b31aa510162f185e1006e101265fc217055f0abc92a4c758106036c0534ad185664d6a459cdbd0b7e36fa455c0e923d1202607191e887af0114103878484a303e498040b1810e02c20c7c6a92476186a04bd1cb0ee2063c4698cf322e6025c1288da707ae33346f5418f8bbe2fbc5f4809704a2063c3078da707b636620c7c097076e) (ReplayFast.packedGroup 6 0x4cac2c48039006e24cc2b990071ebe39ac0c388d68f53003c49847919262251c3c8800f28551e461228947079a003c3c84529875214a23c8c69d00da01ac03780712442475c162801528711e1e1a091248e4325642d1895a8df34d6439046298de24c9a308c99b0b5a25aa2fcc97f0b5a25a22f4c5e90b4616844b845e9930e169c4b24579880e46ea2b5c039007a15fc29e4529847619e4ad444b39f063eec2df8fb488b71154b904355a87a5234ae441d587860eec584412ba896000caf740bd8a4214cc36f40598c2e1a0c335870124fa23147c59479258a54b202bc05722be12ec8ad4057897e12f48ac405580aa345402c800707f6195432386291a3e036466f95ff095616fc693405580aa184402a805901a602f48f48056817b001c1fd86550c8e12acaff8dcf01b233ba02bc05700aa001c1fd86d90d8e02f42dc8540817b015402c80bd28860386469859e817b015c02a8059000e0fec366864d0db21b6c2f186c7017a514c19c859b0b7216fc2b48765012e04ac67d93a501c104ae13a83b481c32db45b5888516e502f602a8059006e034c05e8087290a0324366864d0caa191c2ef85e10b722ccc26896890871015e02a815f00ad02f6ad38ce701b2363a02bc0d3035d015602c80d3000e0fec36686550db2195c36d86470bc612cc02a8d2900ae355c06c80df19c6351c0248087197e109caff94530162351408a84ab1a86352c1bc812b104e356405e82231dfa482428881d51ac214a422d8d4f1aaa15ac1aa854f172902f66a5938916620e444e9405780aa02f4694857900b1015602c80550bd2355a02ac05900aa015c06985e301c112ce02c805500ae034c2f184b30bf2355c070c0d901be338c6a38427199a514c56880e08bf3016425985e9ac32356a259c0591a5212cc2bcc427268112ce25980bd80b2007c05e8d5a896734a402c80d30cae1b6c6ab80d901be338c6a395d30162234c6a583790a52353c1aa8b9e82571b6c363833502564802213c0370bc617846b640598af2016421385c30b6a356a213c0dd1aae17146ea40598d9a1b642b485790bd217e421384b300b23454314c5bd1a4512ce6ac85bd1bad109e00383fb0caa191c25984238b7a16ec6b1405981b6035402a8059000e177c3088ce31a8e35542118cbf07d6153c6c184271872328c411840710aa15f2308c5c70b7a37922fcc5e90af2035406e864d0caa347c6768dd109a2034c0cd93311a6917a62bc80d501ba001c1fd86d90bbe178436386f92c36347c6768dcd1ba637442a6819b1a6a33342a08c7d1a0d15e66678cdd0b7e335a294c08705660322211c4652791104e1f5842287af178c687945325590e360728ad0857f012c67941cd889e139c42b857c825f019c34640c18a9e158a003c8b3000e03040e6812e855f329c309860f1949073600385bf039908062ef92cb0c1e185c5c440c18182073400385bf19dd001e06088b319c6001c23093c9278245cc45980c119c60abc00384610d1a35246a38d5719f205442f095df0a22118420b8049007a195432385e3043608846a28d4319ee08046ac85290962021c01580f7024e57043d44201808a351c06f8cf9006215c42278d7f040233fa157c5e1000e0afcaef4007a2e635840038d43041a00cc024803d0bbe178c6ab8451055e4d7c6ac838d1a8e568406f83d70f9258ac68a81032486021c9d1955f1a8a336ca2a43d7999a34a43ca8d5b0bc214dcace841b199e120c04195c6871b0abc6ab85e1071a0374667959d1ab50e360038d43197e35140d880e5055e4d7c6ac8d611aae11441068033009200f42f185e1071a333c043802b020634540a794e4871b35140228d611aae11446a1820d006617841eb87870fa60e3404d8d451ac2083432a8647096214dc8f58d8329150f5e9af8d5902aa053c6a48d15044648241eb84132b450f5e2f0838d88360afe29b8d5a855f35846ab845119f20abc66780dd071a0afc0a881531a925d7c6ac42bf800e350c65f8d45036201146b0820d006617843c287930f460f5c6949609057e524a1ebccbf1a8a039404794e4871b0abc6b080070cae191c2ef926d27460a1c50342bf8a22120c20d40e19a8632fc6a281b101ee021c0708cf90db2195c36d86c7022a5d84a698d4b06760dcc3d087c5061656bc091838d16610abe15f95fe800f356c6b080071a9214a438c8d58800f35848b98d570bc6087c692959503be0bf41918cf90af235640a98d5b000e1294aff40078062352c12684510cae191c667828901ba063400383d7055e35122bcc049007a195432385e108be14a40b48417235212c20e6c0c1039a358a100c5e3049a15e49d141cd916607342f485f904021b3432686550db218a48f586108c53193445986cd0caa1b642f08597082e1154308c56509a2372c6ea8ddb1bd212e469045f999ea04be09794e88bd322cc7718de48403170c294935f115a4ba432686550c8e177c258857f23a21344a428cf4839b559cac540c19166177c2f08201018212dc2fc81cd0bd2434caef845d0c2117a645985e90bbe12dc2fc86230c2355b46e984bb1b9117a645985e90db23b8c36387908bd322cc2f485df096e17e405d803d0c52012c081861125e118a6459935f0bbe12dc2fc86d90d9a15ac26e864d0c8e1b1c48f85c72b061d9404b868f147e2914521866b182d)))) (q (q (ReplayFast.packedGroup 6 0x2654294895d0bd225d44418599104e19e493082e311e625ac27b82cb014a137c71d45e98ad600b4037806d00d601c44cd898b11c214a44ae862d132a005448380370bd20b8c479860f059602944c986131c8117a600a890700d600ec03782e724965adc4a845298ad62654037806b11c2005448382d100724c342cd97330a5225d448e82e311e604841658f328ad70b4400a806d00d600e403780710ad6234431685e911fa4c342cd97330a52240447c82e311ce04843d48f328bd300544858617120a00dc2f489011106166433c8e6f014a239a2f4c6170cc600e401e945f2e9e101c0c38f528a5319e400a806b006e00ec037859b10ca14a22b5c01500d601bc17386e50bd20b3c16482d10076238c47a86790ad6492c441892112aa25e41a095608c1f0b449cd45e985a2183c2cc859b0c2201bc038862d0bd225e420389608c230b4401e90e28c1f0b44016806f00e218b42f489a521e2183c9cd899c8bd3185c87b42d1805a0054035806f00e21dbc4898999134a0b9c316800f059e185c4bd859921e100b601682d10e021c8446487810782184431e85e90ad6598447a837d251118f6308801500d601bc173802d05a200ec92588f50d6e18f44904611802a01ac03782e7005a0b4401d96690c22254492588f30d6e18f448e461185a259a41e087010e4223243c0802d10e624742b596610c2223ca390d4b305a118f61d396608c230df448845e98e020b444aa89210bd20e24471402d805a268c1689669132d17a617694808ad70054035806f07560b9c40544e38de62172166c67b0cca00dc01d803d0506250416384af09ba529490b402d802a23ec016893f0cca24a4166839111ad00b601684e30bd214ac2b588ec8bd31bb437589748ad724fc16882cb0456138c3328683006e00f41e09397073653349cf9263116e137437f893d29be34b2295c01500d600dc01d806f0cf608fc294c2e7050d138e16883c1127e138c49694592801138e016893085a3005447d42cd878e18f2016c039006e00f401682d112be138c29e82cd0a521e3425a4529807200f4271853d0ae200b4168895f059a24fcbd2895c89c70b444af802d127e1a0c2cb88db12b625643908709073a1e0a168c02d05a2165c295895712b90b46016893f007200f429e856b0ae20b34bd28610859b00dc01e8721129217a2016cbbb127e22bc8d5802d0dc21ac44af9231078224fc341801512064da4482402d90e222d441588b7108e144449f86650d0600540168905119614a44a387010a8e1aa4353871b0e3a0b3416884e302aa158a438c93f0d064da492889370d921b0c45b887f126615fc49797010aca107c49d8871127924de45791ab127e1a0c4af89368a5322bc8d5893f0d0614a249bc9370a5314a44bf4937927e1a0c9b489328c7b08c431e4919a5521d6a48bc1211e8523a634186a891b31a0c92445f98cea4a32214c043085114a69698936802b24fc00a85290dc64f7449d4529930a250c2fc852911d917e62fc8943130226144c688e9122e0d04037806d06a200e40388951129a255431688d90c2e04847a04917802a145449848e9802a00dc01d891d11d2246411d867b050e14a449082c7130e245a4c6c943130a59841d588ec930f0ef4a854985928624ec037806d130a0bf41a881d10076261c1a083932125261e01d8341212926164c29661122926164c28915074e24a24c2c24d0bf25bf44988015053e0bac1de8343127d260649d8981002a1bc49f3893e930317e4498495f807200f4282857f0a8117e64af85f9002a1d4c0378071131a1dc43168987140e494444289810c1e185c4ce8985280e25b24c0c99512d6260430997011325261e4c391a10b7a420a4c6c95f002a251c4c683d9131d281e4cb86171345257e01c803d0b3214f42b891b3002a17e449b846d12be2654bb7898092bf24fc00a97a50b4624ca392c68326d117e600a85f90c2325743a9806d00d600e401b803d00de01c42cb853d096a15ac26e84ed1302184439245f9802a00e401b803b007a01bc038892d0b2e14f425a856b0b8213b431685e92542468a2f4c7530bd217e24abc6e5007200f429e859912b6258c442866b0e6625648e388b70a0a255c43f85412e021b0c4af96490ac927260219336930f00dc01e8e7522da121c8c8497185e60a7a4a3c98d0c2e262a3c8c5c1096900563c88015128d25a62eb92b292cf0964846432b9e3a38940c38fca830b199439c401580da01ac0d7801500060cac01c803d053e1b740c28540915b067c0cb8f82902b3a840cd8e80830b1a7414f86d10b6e1d9200ac06f00da0d4440a88dd125200540098185115a24da4b2d015061640da456c1791f810cae037806d069e0cac413869d0eda1d9401c803d0a7a20543b785c5115a0acc49483af10164bec46e9036915b00f401c853d0d3a209c3b285c50ede01bc036834f0656205445648dd86822452456c8ad12510cae01c803d00060cac459c6dd0a8522b60368015027e0ebc4a1838529b9215e1c29722902b20549f78827807200f4411c6c30d9e150a40ac3cd007200f440a86cb10461b742a048238da216dc92b4815848a0054009817d06f51f4e7e294371ef11f1680c90710bce416a351cf1f0d463f323d4c039006e00ec70482571e551e464a387910f52005400981828f531ea4498806d00e2) (q (ReplayFast.packedGroup 6 0x474426a49078e4e5d02482c0b70172007ca054903805e00d472f8e490e32396a480c0ed09ed1fe626f87f88f7f00cc01887be91ff00cc01a86f30bd91efe41087f70f7e1afc18942bf872e0e145a3401380260afa146c013051923f600991e691f7004c8ea48f9802658f247bc013255d23d6009954e91e7004cafb418180260602476c0132731239e009939491c7004ca3e48e180264bd246ec0132561236e009926488f7004c23d42e580260b9246bc0132485234600991f28057004c015407f802601fa465c72f02fd03060a780c0898f38f4873848721c109064db89bf098e26f20bdc289048208fc0bd48718db25c3400348658e5a5b3242ed31f0b1d07de34e869503ed20e6adb874a904f3a940d18f869017053c2a784bb0399146e1d1851a8ff319c4bbf412b82c604aa08fc663023d094e31982528e171d4c38547eb8dda5b523f0c6ed2f3517de2fb80068fbb1cbc9dd47db870e1fe22c6c6510b191a2e378951a898f1a2c26347a98cda4e1a3c1c6e32a6507a637681e886af1b941ab40178296005a166c0fb059910fe073843e88271104209406b85e601aa01ec47f0079142e387876887f3142c1fc42618b36098237ec003278d1ade00193b4866b000c19a433b80060cea19bc003066d1a8600186fc8967010c259469380064d72308c0032391183e37287e08bef045c51a452b87061faa1dcc7270d4106b60b781ac837706ec81743a18dca597a1b4c7012cad0d5e3809658824700d4af440a98cce5b0200bc0f902450006243961f0f2a02a4000800b002d0d5682c908103523a92123c39d048d0d462438e26868f3edc0cb8ef886735b8c97094fe861b389c836848720b90b8e276932f09a658b4a6241b183620d52168c27d04d2133a166c1892b610a7e1d883b506d20a4e0018338851709640c58c74817b058c05e812a848f0e5c1cd89ae8467179c28b8b6e8457198c3328be6845300bc06a877883831cbc179954a81fb1c1434284210c2617cc41c84c0819b1a14423883b09be4e3204cc08f113901c614c8297217101be75d8eb3052a3b5a036c50902f901ae00183a50669015e82c83db208500f612380c7013100ee87987fb1ce100e633c8283051207040f04037a4e647348e9402d886a1df421c85f709ad0066376933d2d29005e01a848708924d8a00ac6450ca60a2a009c01511f6004c00c89288027005c009838507721b8c14f82eb2c760d5a00cc9710025005e168894280270b4400a801700de00b400c860b0026268c4cb860d0c1e267a009c013006e2574009803712c2185c00c4037803200e401b88f50c2e23ca01bc019002a00dc4858617120d00de48a83a1006e0b2c1158610806f00e400a806b00de0b9c48a82d10076265463c83b51b1100660098915003200dc4b0803911ea1f6c4ca40378032004c48a82d1006e258c01c88f70fb6265a01cc01500d601bc17382d10a561ada01bd7932961006600a801301fa2454168890f121623fc47e86ef0d0a54f4473852b075e0b32009c0fd002a004c47f896d05a225bc48a94b1116e211cb32896a802700b400c80150026242c26f868505a2243c3388915002e01bc01b88b7108e1a9c305860e806f19c41194019802a004c48584df0d0a2424168801518a6243a009c0570cea08ac235802d122a0b4400a801309be268c39183a1238622dc45d96b90f0226743f483b7068231e41ef401380d60054037801905c601c407e848309ee004c0668915006e00e43c18257007a37d201cc675045601ac00a806f00320b8c349846b00e203f424184f7122a0b4401c803b1b223cc48458d8d061a0c2c1a58229111a22dc35587351345015e00c82d111ea0a4c47b403d802a00e401b80170076381c7188e3b06120a5c4c44019868e01b41db80bf00d601c407e848309ee00b40098015019a00dc00c803d0fd210dc02b84871bf212e46f9406d86a20d1c16889a30ce224549fe8955017e004c035801501fa033403787a905ce004c035801501fa03340368039006e202c4718365035e4b8a3d4c037007a3b542438df0868f2454035807101fa120c27b8013002a0334036803900de1e0c05f8e7b06120d1c762478380d601c407e848309ee004c00a80cd00761e0a1a8c06b00e203f424184f700260054066803b09be0d443c1c0bf1d510d461a8801500d600e403782e7059e3cc21a8c915002a01ac037830906a20b9c16790c486a301b403783508527199c48a87230dde1ccc26f86670d2611ac035807101fa120c27b802d00260054066801700de22dc457883b108e1aac353860b0526130c675841f2db2181414881f71d610a4e26f8667002a005c0378293052e5b640fa8d7a81fb03f4016c02d134a24544cc802d002a244c16889ab296222dc423966481fb24fc07e8015059e23ea07ec2d10f06268c00a890f00d601bc173869b122a01b401c8037002600ec01e80c9077e205c1a889630682199c8438f2d218638dc185848701f91e3618490128f0724fc48a83970dde0054a5888b5117620ac3c087830682364c1ef8909076e307a3c1c91511ba5b42390c5a526311ade1d7880a8c7b13fc2c94611a38622dc3ee92eb1275183e0fa890c8bd31d2433c83ac8ad70d048944529886a4dda02bc0571dba3b8425c8eda85a315ac4708015120e00b4037806d00d601c44cd82d1006e) (ReplayFast.packedGroup 6 0xa966c487cb20e225bc81d90651d3a2be458590210062054422385f1054925964b28f111e2a0c1478b4d8b9b163c6a3c6cf130f1a408a57cd06f1d3a12fc83242bf857e0e1457c4ab18cca19a455846ef8cca54c43774d8ba0760c2480c41b183623c6a377c6ef0c353626023804500823aba6c3c5c11aff34448364d7b843a59f41704d7988ce48126bbcd111a0935be0188035005e3812103c129040d336666c8eff029a3c5216bc12923fa0b5c3e54d6d83fe07ec4cd42db81ca25b416d80c9019e008c0498d4f88725e3a16fc2df252a071c46d84d0997f32fc78f4957850634444ab9070994b177c7f6400188920002094cca501be036c711400998f200243528129207510a66518f1f197e41c481d8213085135160188033005e37fa004d01d208240cc79183090011350e8139031034e3dca4abd04720b6388c4ab90189a830dbc36f4d3d89a6116467f4d37a6364e8c54b4d35811e135a699d0570d4a414263cd20d0f9640ac63c8e1a8c332c2c4cf861899bf1b1c43848b38d9622ca63acc751d3918863118cdf0c42410246bc11511ad348e46d865e9a433dcc3528f849a2340bc687c6a520f534361fa96109a1334243e541b1a04240ec7e481b12031075e352952503ad34268fe920d05af0b5c2144d05a05640ec1ee904699ff1a6c67bc4d709a611f421c4cf5897e4432631c6650c2e305a456c7e90d3a4d323e9c7d3115a3a2c0d18f6a8f971f2c78d4b0b9616318a103c99f040d33ce1fd8007050209b4af5865e944b1cb43b083610dbd267e4cf90651efa3c6c512907099df08241079014933f1a944cf4b0b81be2c2a568c22515a133b678d852d20d9186678990291ee61864819499f933e110c8344c7989ba037463c4ceb8416084c84747cb9e261a9479142d789ba267c3528c7883af408c3529040825340ac9068f7d1e3641c480c830902521e9c16b82d30f96075ca54479d8c0a0fce1f98434845308a43ce9488885347f42148f7c99cf116c1f6920299bf082c109901c8003389c000905c99bb013410b807e92cb25941838309202d32fe26e8ca31f0241ec65f903c904f209c82c4243848608ec0ef4cdb82a2054c88f42079e26407c819820718f133660a8814b1ee926360b48219069d02067528e2d010226324b6c04912d9335666a9191088e45c266ac451088645fa668c0d501ba3ae265fc451042610a2653c21d04460cca652ce1b01ba40aa651cca301ba03646f64ca39c46035474e498585ca150c08a898498fb3f4c75281971f0d31e681590331ee611442144c759efa06948374c718aa2573a631d47128da3ae261cc21d04460a4a0c7c6650dc6063a60fc2d3059e29ca4c6ce2d1e4a26347c34c17a5be1baca3a4a6d85a60b3c5364bbb800624c48f0862a94d70b3c5354b89818a03d25b9c14d1e0d2dae5b5904e96db3e747f581971d992dae1ee904296671b3c2ed81d905c92c2e06b8e9c95a318ac2ed807e893b1274a8c4a3f888645d251ac72d02861d84a7940099c56036c004425781f204ea004d01d1f0a38ac1048257001210a2513c1c705c92896223842887eb4e0c21a83f50a85030602180c094430b4c54b4a079f0a41347518e2b01ae0964040898c9357054c0a58f7e934b1534a8a4619889a10a20ebc61903ad268e2d28a70933f3c8c2148f84933b00d49b149838a9e260a257c6470caa12ba4cdc99b133a084410190b0933b266c85282072191266e1028213041e42aa4ccd0b30406432a37cc6e3072e0d0437c8738932f51444ea8381135d26560c4818b1bf9264e9688f16915b1f4c0ce81991d0120564c988ad1029264e7458f6b034a3f3a4c7c5a518d52636bc080a69317462c738848722d126264d484bd09723ba24c3c2f313c92616208802a930305e493991cd27aa46c24bfc2d314dd25ee37a941a92f311ec91a4975875248fa4a9c4ff0b4a163a18ec00306391fb634c89528b0314142c085408f370414a1d44618d961b7429d444184ca09dc2674425aaf254621f5c4a5292102ae22083eb097602ac21287ed0f350ac60df82b1009a1184903826308f657aa4b8c0032785090612089ba92df3a748108297205525b6072807e92d739b480481871ec11a5e23b869709a9259e026821b00fd070e0e181e292c70634790496186e60bec0be495f89e213bc03f425b8de21bd45c342559ca6257c12a825b1c7d257e4b38e3292bb16ac2d98a2292b7168c2d38a2092b33884822818d1e31255e12d85e7152d2556552816f136525467f09001129b1a948084949834e3dc24a3c00305e60e9c8c147378dc60e1439b49438dbe14ec1fd8006927f1dbc98641918322000c03c821f2bde0cda40ec5ab0786213c0b784fb0f6517ce306866e8a931c14914882b103a17cc2a4871a927b04140be471d8dca206441585eb0e3a072419f83349277101c99293ec926f0e7c241824d202e510c71744858d0608b416983bd0702572c3eb948311161212499c8af29ed24c61108227052524beb88853e925b0c8c0ee49298446087c141492181de09bca93491d866a0bd40fa433181160cc248ad1ab2dc518d631c863526f1244e3248651092e022cb0b485d85a60b2458546b18d621ae442e46bf843a0cd21acc6bf06b11f5e116868305a61f5cb4349118ede5444487c6450ec9242e2369543264117f62fe91d89213))) (q (ReplayFast.packedGroup 6 0x35fa172c0150b0a17042c3869b19fe134c26b870d0bb60b945d68941043a44c403f95e305ba0172172c5c10b0a005467f876f0b8a1f0434d84d709a60b9489895970b150b9634d84d708fe1fa42ed870d2bc6258400183a511ea478417281f3079d25863f48d7110292476b8780b28fa34124713818b1f991f2ebc784d3128208744b64621a05e33cc352906c8c333e0482981991f9901c6038806e8b1b075c63c40ab852602aa214c32d050d0fce141827f03890c86044806c84d7085c66e82dd123909968f880ab8fa20eba00ac0ab04ca0054299852102c614c439685c10b0a171419085df0e1a4ddc8f081c5242610d414194ab0262008c18d826b00ea18b46bb43218b8a02ac3118d8684ff191c32b8288838b058c9098321017902ae00a85210a661614acb80ab0fd2478448681c5242902ae0559485002a058c2e280ab0f3657ec40a40ab8b0a170400a816305b602aa0c0cd0d20f502ae66785852b2e17042e280150a42058cafd80ab102a058c2c291f1020a05f400d95f1030205fc10e806a815757ec03a82dd102a09348f8827f0ec205fc35b81fb015509fe860817e84d738e4059401584d600542e28587028a09cea42881484d717142c285c10b0e0994288826304d61c3434a937707ea4e0c21a8003004e00a4aab81430506565c947890d042e25b4214426b8b8a188c132826300cf55f483d402d90461db200ac58704ca171400a8067282a00b43b785850b82337c288826b015e09cca5584951046521450381ff042a163466786230c32099e311826720f509ce91a817e84d7099400a8067005a161439694912c9601d4135827328ba161403a862d01a6161ca0a876f0b8a17042888ccf04fe55f48198621133d09fe13383f284d7022466f826b04fe078432f800312dd0fce03a862d20f5099e97e839d204a1a9482340678112194c3b1896102fd00b600a80890ede17142c2858719be0994288872d058e03ac138826704f23374568949107e6120c667802d282a197ca8488b310460cec0e38a07251e019c66c82e508f61b7c07b86e10f9655f4791906929b241823e5d07b0eda0edc97e839d24de186a016c0eb292202242e0872d0ca21d7c71c852f2d3100562c285c104ca00541418bad0f961c343f48beb06de49d402e9377249a599c01647cb8b82099400a8587282a17141418d79175a36f4131957d0f952eb63248bac8f970a0cb2587cb249a023c02482e52e3a000c0f0807526611f2e13185110f95281e7a8807e8f971f2c503903289031914b6b40158b0a0054139d377249a10d2131cf1f0902389a00ac5c10b0e099400a8273043a098cb4d937b069e060e19b86fd05ee060a131c015043a09cc66f872d1a1e098c396960525de05f2687c76302fe592c86081e0802b161492e876f0b8a17042c38265002a25046de94151a1e364428888b310460cec3b6928f071a10a26c8d24d082d343e686904d1e4606347154d0da5464bf2679cf231c56061c7e84a35946a3c6a667c45908752faeb54852884d309a45f54ca5a94612d251acfc9030e388a3e9c15d14691e360b193428c030acc40a42658ede0992152c7e90d3a5b9a13ec99b1a220a92132c5870b82171413285330a4209f413a8601025a0c7c1d2878d194a1cb436f87612c6a52143e9478d825a5a12300c13123e20ebc08387d1194a289213ec2650a4214cc2e285c104fa0c9418f832d0c021e343238657050d1e368f0872d0dbe1d846c7460184ca09f430085330a420c7c2e08585025a17142c38d5b23c21cb436f87612c6a3642300c3a502fd02ae0038d8319c6355c6aa80ab199d09f629085330b8a161c09891f1075e041c3e88d5b144909962c2826504fa0d240018d0d04ea36c2255d4a3095509f613e826504da0a0466f85850e5a188c38686950cbe4dd42c6427d84ca09ec66f85c50b0a161c396827d052622cc17b949f290a18040a187630fa509f62c28265050209b41f9827c8c0309b4a848cf287e71cb4486860507e6180213ec26504f609d42e285c104fa343c836427da0661e3422342658b0a0994b29827d1b6136f633d84b09b6317146c3427d84ca161c90042658b0a0994311827d1b2f000c1fa937684fb09f46cb82650b0a161c1d783cd028a18b403a80cf0f3b171440a42658b8217146bf8d970ec6337c2c2872d04ee099432f879d0b0a09f42e285c10b0e0b6c0a288149b2f16143f4843b2c22365c13785c50b8236226cbc27d1b2e36c41d782930da21db432292c69b6308fcb568645050d365e3f4827d0b8a16142e085871b620a4c17b8d969b631fa413e85c50b0a17042c383af0fa20bec6cbc1431b230b6c3e94d8d84de362213ec5c50b0a17046c6827d04ee19ec6c88d7106ca0a4cb548417116536463f48d8f8c4636226c6ccdf0b0a363c45988231b2e1fa46c68d791b21365e3968d710ec60d94149831d2c0a57826c6c5c10b8a16142c387e91b1257546c64d8f8b0a4e0cb088d8e9b231fa492e828706d605fa6c7c52f0a3e337c3968d8f0ec61d845128ade9b1f4e0c30285c50b0a17042c394151b12363616d8e469b133444a9c4b67a0620f6c82a496fac020fbc4b74b5f96be137c5b34b83a11242fc1848f2e94f70b4c53d4b0b85a60b3c53345fb84fe17ea2c5c6490b152be67cf9135034a3b3a4b7c5070a85111eb9886171705) (q (ReplayFast.packedGroup 6 0x4fbc17091d9133636240558181040d1a860b880010ede0ec417982931af2000c2db8cdf0b821714396851f294628943af91d91b120b841228d7a8c430e0c1ce83991551071694581c48a1f0ccc19b95c511650606688850e82e31cb40b8852d02c604c408385c51ab602f43b080010ede0ed40b881630262041c8f883750a5a1714290853323c211ec1da81808bf74e0c9bb41718ede17140b88001076a16dc2e0858504c612d49c1961126ee019a0b8c34902e216dc2e280010ede0ed413185fb05c20acc93a89970f8253722fdc5b70b8a00043b783b504c617ec4cb8ab10b8215c4682902505a61a944d786f9138517ee1da9275138e0b3c2c5c479204905c61a4876f0b6e171400083b504c605c4170927508f7265c82441718b8a1704000876f076a16dc2c285870fd2098c0b889971b1235e43138967269e11ea0b8c26324ea271c167817085970b2c4d7450f9f92388c0c38cec88f70ccc4b28b0b204911e612389c30726278217ac871194902ae1b283b0802b0a6c8544001800216dc23c80150e5a02ac34d881711224ba4a7840ab800209aca0280aa83af1cb4b4c40ab80020b44055847900020054135847b0a1e1d8c2c587610ede0bd435081d68b1748940edd27502fd075e33d872d2b4a044c0eb94ab03b5143e00087e90b8a16dc3a9858a88f7171423c9485057f1f0440a423d8db61b6446b41d78cf617ec0eb823d08f509c60c48fcc83af07843cc8029004a143a00ac4790b82000400a81632ac6075caff84d284d33e1483f819b1fa1075e000801508f252140b194970b8a557440a4015800211e42e080152b76188200ac00104d650143a980010b8a16dc0eb87630ec200540b48bed0b15005600095bb08f2005430294a12c0500560008479290a1dbc49585c50b6e170413580ab199e35fc1389225066649d43e0892329ba00544b282bf2d05075e0eb800105a1075e3a980010fd209a42e285c104d611e405581d7244a1a7423c80ab0b8200042e287530fd209a40eb82792b761cb43b686cd21f5075ea9c81d720651886aff869b123917fea5584d68bb72e0c1858307210d11e6000875308f2058c2c4937d02c6162423385c50b6e162e134907a88f302ac00085c50b6e1d4c1318441801e27aa1fbd02f20920f7481e40ab80021d4c05585df04ee16dc1348de087e7177c6ae8d551a2a360c2a88bd086a311e420c40ab800209aca028001015617142db875302fe41ec1b287e904d105760ae858884d701f413542f580d201942c442e585ea0a4a10bd24d082902ae00085c50e5a02ac1368281042e119c13b858902ba0b948fb827285cb085c000827701561cb41408695011656ec05942d7808e010c7bd4217815609d413240ab8ede00043508001042e1c34055827788ce18ac135c0790b1102ae000821705a216dc3b0876f0b8a17040554269801e322a055c6d10156568c8299079034e3e02055cd8d0155085e2e085b70002085c33d94c51b7a5ac425a876d08be1f4c2c4807325da1e7210bc0010b6e17142e082170c8a194c34e87630d2a07dc1438d791102362210bc0010eda09ac3e982ad0eda00042e285c10b6e09a46bf821703ed09a63b6872d0b8a17042db826905ae08ec172865f04ee35fa172c5c50c02162a16bc3cf0ed90b460b4929d296d09a639682690ede00041d783f7063909ae00093ef04d60ab6233858900f25012135c00103ee09962e285c1044b16dc6bf41f7a05a50842c441bf837e07da10bc2ad0566243469e40018b6e00020edd1f915bd030e4c9899515a63c2200ac7c520ca362c8378f7d0aa22de2000c72d002a1a6c2e08585000214cc290853101862244ac995ff19fe135c2ef870d23c223d43c640c38002148429985850b0e1cb406181db0bbe1c348f083f3038a1e3418d826b2b2e24320c0c6230301076e00a85c10b0a161c67f86230b8a0b6c6c340c38b0e00042908533002a1dbc2c285c10b8a1cb404f8cff036201fc3b082db018501fe03f80bc8363178432a8d4e81871a6c3b686d104ca0c946c7409f8e5a177c38691e100ff0c7c3c64001802a1cb466f800100fe53c4406407f800200542e0869b2bfe135c23f80b301d601d42c285c50c5a361a000c015000219ecb5840018b0a17042c380150b8a0b94000809f2f1e01fc38691d1104501fe2c38585013e5e3c06187c100fd030e06191310505030e112896c80ff027cbc780490d361444396845b116606c4001833b03b6150c97c807f01862cca0d8c09f2f1e116c13181b112da085c48682da83630a0c19e877d005207840ff82d6813f13343e58bac80031f0400a85850b820004386882323a257acbc7400185ca337c3b785850b8200542e2869b0e5a0b4431185db2f1e09a422085ff086200041d79519294e22cc149400182521cb434d8cdf04d23514ae68585096e144412683a506ca0d8404f94a30c5a33640ff835119b206c4000905c86a304a497b905d20da010c22480610fde0d4427345db899a4dda168c01505ca337c3b785850b0e171439685db0c0a10c4af1844105a218841d780032e3a1b74149945d11a118862e095cd0a220e941b286208bb70054ae682e519be1dbc2c285c10b8a1a6c288872d0bb65e3c134844123a222cc97c80031ae218861a486210011176e17285850b82161c2e285db05b6162a2edc5c104de) (ReplayFast.packedGroup 6 0x8f602494f1010e08f213ec18703123952135c67b0511099e7de8f8f0d4a3eb2121c6a522ad089e3229718844b51441cc8a7c840f286c26f8a2a83633aec7c681971fb905c61a3900c826731f4095c2b3244d04465b59034813f14b404f41099c8639d43528e64820f3cdc7b486a51eb1027e000907c80e3462c87986a5234101be13a87fa802b01c4037801521b9019e38a83b0805b3d5c73181871ff90026146905280031704033800902c6525c016869b00ce00240b195bb2aba000439685c5026e04cc00180270212041c8f082772f06134432a812b0ec209ac174827c80cf170401680090a5a1714290853300021cb403385850ede027c3b082070db61e3403f82650485027e3f48623005a002403387e90a5a0004132876f0b8a027c1d882b8813f00b400480670b0a1fa40d880010a5a171492982e1013e3622033c02d0a4214cc0b1869b020a47c40bf8f512c9649340be82f311b6023c8f0978309a900262e085b7001205fc00081112b76002413582e90ede0b44033935b079a05c493a4067805a000408895bb001209ac174876f0b8a57549728d3d00ce1fa4386822506ca0f3400182632c96271c0fa90b5048e2b54a8e42258d364fbc9ad84d70caa11fc0eb4111801200b4000872d0b8a09942db876f19be05fcb258225011e05f408882270ec202ac1e6838d29464d6c03a81df280a255a113c009005a0894047806d0d3616dc92687e90eda5e0c361932f2e39089600485b70b8a575472342078e5a1b7c8f081b083e3592c7a8818182fa236c69a40098b820024135940500020024add826b05d216dc37c40098ede002207ac367049609244c24009805a000400485c10c4a0b840a285c504ca00f4300862505c2051434d87e90eda34f436186d10d9e0124b4882ab0b6e04542a191d105bd00263e08001001200b42e082650b6e161c2c285c501ea07c41d880c3079e2e2447e8227030107c62e28001005a170413280090762030c2c285b70fd220f40c0c50f08f503d62e28001005a170413280090762161c2db827d01ea0f3ca5b834903e2087c19d820723a222ca07ac02d0b8a1704004800104ca0ec406185110b1a3412004c001005a170413285b719be171434d925300124cbc25a94cf23a214bc28f96ad0e1a05dc35b8a250692030c4e3867f12ca0b2a004d253005a16dc66f85c10b0a17140008009030203d436486cb000604541da86232c22536c1bc8431049623e207ac7610d36170413285b70b0a1cb407a8049044a337ca6d88e70dbe19f41b682fb1a4508961da8361126218b207accdf0b0e161434d872d01ea134c26b89671322013c324865d08fa11fc673971d1166289a0c0d2530d361cb43f496ad1a7a189c32588a28013494c01680010b8209942e281290b6e337c2888181013e00242978d08813f1a6c396945d131a243469e88a30192192401197848013494c000802d0b8209942e285b7030214446c48761102a012404f88e70a864834133800900ba579204fc7610b8a0004929802d0b8209942db81810b0a144404f82250d410a961da8378844b0ed41b08224851b3e040d18e9e84fb09f48288f7d03323f2213ecd2104fa1a9469981991fa109f681381991f7d099e094899f18f10996ae9869b09ae4b9423f80b6844b1cb4149972f25f102d623b8677096100b601680b482e30ec414f8245054900b601682ac816b000401695bb04d60ba4132409f876a0ec417983cd00ba0a4a033c089016900b6033802d0f360892016c585013e00b49bb924d2c0500b604f8067005a171400090a700ea58742db95d30b82333c311817f28ba49d40fd827c813f1614033800102e2027ca02937700ea513cb01409f82e2171400080672ba61814b018027013d05c6016876f0b8a16dc00080672ba61704311826702e25562133c2672afa09041699032838b0bccba4402d8b6e337c3b780670b82000439683b1076a0bcc0e2822501560dac146950900590a3639686450ca21d7c25542258002171403395d3057d071600085c500ce574cb3880b702e3007c04fd2c11029019e2e085b7013e533c0e280670ec2000436886cf02e2000c4978bbb0e1a1d7c2e282251e7235fa112c29323b235ec6c441c58a621e42033c09f0b8a05c40018001038a098c2e08585096a17ec1fa961100cd0716001872d0b821dbc17a82f30761027e04f822502e204b429685210b8a000c000872d0ede071418d91e1297219f46ad80bd0ebe1d84146817f05731f44033428d95f60dd20e2c225013e1dbc0b8852d0a4217140018001038a177c38691e10d6e05fc121c7d1130e4bec82441f18c0a24340f882b901ea0a320e2c225013e1dbc2e2817100021e74170869d038a1d849d591d9043a090c6bd41c585c21a74aae812d00061cb40e2876d066a19f415986db15f620523cec623044a14b46d846f98b8a35fa04fc2250a4205c4001809f2aba14b42e085c500021dbc1d886f905c2494c9998e468df3188c6bf42258b6e08940b8937d1b2d08962e085c502e2000466785b70b0e1dbc3e082250df24804103d4b90b6e098c28894b703fe086410346f984c6144419b83330a1e261c8ec92fb0d42329cb3d8cbf15f11a864cd8206844b161c35092010b8a170435094b904491a860b880010ede0ec417985b70f82333c2e085c50a220a4c6bc86a11046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c0f649a9833606847bc49a79fa63a940ce9058933f230c41588c5258a185c34986dd2e25265648e8b969327185c3494081895a02024c8c41d083601f4adf46cf9f9e06647c1453b8d9e14ea4c6d121233a1c648c949898e1227b24c2c6650cd2270a1c5c38b16a60e445c6496f81da5242489c0772e7d0f1648983c487970f241e5496d8dc6503a1e5c3cb160d25961ca92d48c4359444ec42ad8c420ab2297c52f206125868078e73030e3d9a4adcf4d1fe6061c72b49579e4238a40c38fce837706ec81e45dd9f6a17748044941833a068c7b7401d86822cd200dc01d00360124025817d051124be024804f09a524b646d84d692270ef4489491d85da2cea489c3cb16090f1661083c51659243e33195209213199492242a985520ad432f48fd833e3a6a14ad0bb052a0a6475a48fb834e06a474448f99e9e39640c38ff691af235c473c8e70332067474448e79d26068c7b848d79db23e9c0cb8ff691a3236ca8248b3830e254244ec20d0426266c19e9086910311dcbc748739abe34ac0d08d5090e3042ca1d46978d2e12d2434c17f06ca455a03fc07f017905860b093fe80ff1b2c03f483d8cd6305a3dfc6f50f7d121633384848e171c3c3854659829653821b6c0e906d9095e0a5825688fb083c67544258442109210fc6591225085610f892c837f08540df43f988fa0fe2411c6871a591aee1e486ba80b31ba402c47e18096308a3efc68118a51f4e7d28ff30336453a121c24322911f2e33287e08e2b1c540bf41d5877e07523e2c3bb2ec518a627e86288f3b3d547fd81871cc115be9ce960d0add1e4601684bd013d1e3636193448daf3d9c36b912680af015c81a476b8caa193426b47158e5e4faa2f8cfa91f7217c47c446f99336556c67546d786124282350d18f297643d20e3c65d038e236a03fc6d70db601fa34bc45f057224aa300d155224e0f6c87a45fb8fbe17aa2f4d1891cda121c8b245ad99de404c10590228a8727ec43989d68a5f40fc1ee904a8a3f147c4ad8a230b5a28f228fca4714a21684516450fa90a56acaff95d308ee5bba264d231247223a2258d5ff1122574a23fd07f20621a948374277a062037c8374271859e0b4c538417b9e3e09c482440818d2e02020b1c6630cd22a5a04fce7d1bee061c747408188ee531448484b4800300049cd808102c605ecafc869b013e56ec13b96310b1234f4434847f01920acc03885b923c912ae74882971fad12a67e68f81033641e224bce151c1a066c71443f59fa63e1c0cd9080844f039c9ad409f87ea027c040417b800202041138163092e5beca43955d0bf605ea24bc227010209ce0b184aa844f0204113955d092e1e6c1394497844e15540404227892e02042968531000205ec0b195fb0a1e089c3b2876b0a3e173c900817123e24f147a893ab043a23ea24bc08100025574298852d0b864e6c66785111316462c7db919f22f645a425c8c7086db55dca6b417b8102058c0bd963100024e6c13b91e50102058c0bd8001273609dcb18836c86eb1d343a786c3121d0d9e8d1819b1f7905ee0bd80810f3605ec04080010a5a5214aae817082f702042968531000205ec25a82df8b8641f20bdc0810a5a00049cd837502f6119c313852e82f700040bd8645010214b43b583752aba01c423182df09ee517425f817082f70dd4040852d00024e6c311807105be55740b8810506aa4f140bd836686eb0204296816300024e6c2e18375035d0d9e83d902f05d3185c51042df88c60d9a16dc2e922dd07de16f900081031f040408001099212c416d84a9092e150c2cb81f685b712c42648001273617a4afc85b505b517a604084c901d652442f480010bf7147c40a4543a6520aa416144c98bd212c42da80012736188c8f244b18bd20204000939b096217ec2318543199e1324265889d101a02ca2a1c001010217a4258939b0e5a17ec231854324c21a6c36694f1134e2274059454380020204a4285428bf717a400085ce8bd30b6404045db93122c444d4458d87620ebc13d82928a873be47db81a5233d135606c80df1d7912c607685ce826719e4a8840818f8200049cd83f50962135404081f70b6a4a0499482db02fe04ca040c0810b2e1352299c5970b9d14be27b85ce85eb3e1c84081a51d4902063e0800109620204afc869b24c21b44366853307ea14bc0fb928105e914beafc869b24c21b44366853327360b6c23185b5104647442974533871a0acc96183cf2bb650ca297c69b2bd6136a290cf5110290b6e69e82b305c240b4a1082da8103000425880810a3f04ac994922681030fd404082f582fe2052040c4d50b6a0fd46518001250220541aa836505ea02044e3450f8b9e161407944d580021352258c4b1000216d426ac3f520f912fe9e28110896300049cd862300020fd48f244abab7606ba23dc0db01ba43a21fac5b907e910c606d8cd087eb170c0b38001273606bc7ca83758c4e01c21b6c5b900e10d9e07384f686a30d1c37b83ae868f17a41d7431b8cca199c50d43058cca529430d42f59e765372174c4bf1dd50b7e776819f231d0b468068f65030e39c2146c28d17050b2e22d95eb09a9020600082cf206a0b840fb824d0a22020215fc0dd01be03646f742b9896a19dc1a884b0855b4bec4d9839b14150aae0a581511f390a362ed8f2d060a3c9a144d3411a51) (ReplayFast.packedGroup 6 0x2ae003803507f6158c0228d65081900166b186d90d9a15a403e80050bbe17840588ccd0ed610f40558623288e0fca055c0b10d9a193432b86470ee21db46b88429015502c66ae8d290336345203ec4af000b001443e807d00de02c42cb95a3102901f69ed832d02c204bc40a948509061b6436685691a2e347c6818dc1000e00d432686db0da6177c36384b7265e4be403e95691a0e354a097d5ff1029001636d8005253e5d8413a83b5025e0452002ca071ac600142cf84830db6163468195b31b82001c01a86cd0bbe178c311877127de07f4ad58d6d19ca01843f78214847b55b46b04215800e0fec6ab8ce31aba12f43c440059ac6178c10a80050d9a19343b893c50ed90016503859f090604542ea8d032b66370400385df0c464ab4a30807d084e521425b823d0a8e36b402280051afa25dc67e4dad800e00d46a9d68d1aad109e2ef8a07000e0fec2f0876b086e55ba08ac6db0db204542138814864b36041928d52895f12bc6d64d818bbe188cab84161864a51940b04d659aca36026d6ca070b3d35ae0038d6b0bce36ca6b9cd671ae50cb62f1827b065a078a6b9c6570c8e0a1c00383fb1ae535a652b83851409354e32b86471a4a354a6b3c5e328f5351e32b86db0c8e0cec14289969a07355c06f8d468bef36b46d985f71a05347e68f8d67041235a26e0c0070892112c6e64d99ab2a567a11ec6d32a6a08f26c2c517024d347e6b38d8481c303844824cf19b3216cc6784d179ab2053c68a4d07808a010c68b421584f6085226cc0071a3e37046e684d91a0d33e66a58d29031233e26cdce77031a37b26b9cd731b362a5a097cc3928c20a4a034c069025d37569ed829285cb017417281f49ba74f6c90d44d9a9c6530426c4dd1828631f26e4c213040a082c8424cf38a7257ba513ce6719e6400a4ccca271331371e03d80790c55370e0c38f069b635a948124d9783c20a0a6c8d64b03f1363e81386a520ad36368a8914b0e32440a6c4d30d1b11160682785811e49362e85782971d8d08ce1848232947f11442278a3e9b131bdc9b84d7b9af6413a682d1fb086d337e66f8d049b0f05bc0b68c149b07519405c4b738b3619dcb5842ab85562dca6bfd1291ed20c248514d7badf23f4a6bcc9ab224916060c48fd288af141422b845d0aca1b0c2c04d778a0a34acaa44495829a272214dc62709ed0a5614a90df215a0a6c75e43ef892a0fba6afcf61031a39b2198cd2b27ad03b6076833091c315a469586dd11c1355624381cc9aa3532457b4d358e062fba699c5670ad21c4421b4b9b8e5e2e6a136c26d0502197a696c50d05f60452258c4b50fea12c440b4d2b8d861b242b44d0f9ca2343c7f74b37a1fe3cf40c48fe694fb3d8c8ca851722cd26ae1a08b3685b70b6c25c84bd1dcd17fe4d58a7d029e3bfa226c5ff1a564614226915c92ef145c4bb478989ce17fe2278788856b583c2ff4135a4f204d2075c0eb056a43ea3c4c44908a2458a023c789008e010477247898f125a344218eb72bda12f47724d2b8896114c8b04d23801e2f2a543c247150d34867818f6d030e383a688c8d31a212d461ca8b5096171414b82883e827b113c2b14135826e04d4a25813c845f2c2c117422587060892688c23f0cf212045d6865e9a1f061c7a24d0d9e863fac0c38e4e92b7507c89183db12b534260af93429a0b542429e4b5187060e745a84cf3830e3d6a677c70106820bb41de9523297933b61a895d699d72afc0528c369297252c8c34cdda43e17e21a3c34706e933663a1900898f331e45664cd1ab020b422fdc6630bf52e265c48cba9443473c6214431a9fe288215fc431057e392a667cb6309c6312a660c85d155d2b0e1648ac2997f29cc58e8add09c62c62653c39507322a141d08a96994b1a8c1b290529947003c6444c79814a311a638c34116750bbe342861305dd314e1ce94288b43003c61a40fd8b4203f2611c0a51ce1305e06e968c97db121c8b54beba8ae46d25ddc3ad247d2cd6abf949115bd222659a8888971b169ca61877f118e49c2178c68f05e12e265c08acd09c632ca178c17308de169c17846abaa2e1aac04d84692e692e0e0078c9495bf3c9456f904e96f3568c90d4b6b9ce245040c68f64905f531425a91d1265d17d697e8cc08b3b1b8c38d453389da14ca178c3830bea0bc42ce46f58e520bb437a882e966b21ec927974692d348c4460877b2a0d0bfe41586e90cc6185c17f8968966705cc1acc3592d6518fe31f859496231dfc45c91b680770b4c01d4b078a0e4f3a337c6170cdd2bee89d8fa30a9a450a066c667019918fe394863e95f313fcb7f49418d9a250239ad2df0e6a19cc54b490b8dc613fc4854adf831a38b2569c6a30e86030a3adc3a910b516761de8ead0eb502d62ce80b492c7412c4b18e2884530104114489da43248b223ec47d113a425c10490c88487090c86f48b3820e22cc0844ad19f86066c7bb46cf8d9e4152558c54d0a963dea4d4c9a91f8a069c7b54aa99d32067c7e14a7d93563c72513c205041e42b2503c6c70db24e04003489d84222272257c00707f612ba2b6d7430ad9250e018802f1c05250636386db0db2250a37dc6fb1dae3e940cb8ff28df7250474781991d0d0b0616086fa859b43d47398f672286449c166942705151f4e8048fb503321f4a21fc14f02a6055478041ed887e)) (q (ReplayFast.packedGroup 6 0x22bc93988470b2205e44f29641138e59944f845498dc6485c4579273261227b20dcc59f03722f7c0dc8baf03720fbc0b7854917aa1414387927927b61504001968306922f9c7e08617256a21dc820454982de16944a9905f20de3f3c43384870f7a38a40ca979d29220df4a2e852e837316341f78ba90dc6485c45b884710fe06e4282883f083e177c257811f17b106e6371921711761e041ce83e511721eec5e68aed126a24e40dc8bdb0e1a4fbc0bf8b9702da14ac7e38fc883731b8c90b88b5105622dc42386650e461a0430989ad0f061f7c2b08d930a9215dc10281b88b1b17442c6877084731b8c90b88b5105622dc42388af0cca1c8c3408613135a1e0c3ef96cf0ac2364ca4a953d02aa011410281b7047258ca2c6c6e3242e22ec3c088af24e622dc43f851102de1acc19485050e1e20fc93c841f27b64b9c00185d50bbe16345d145df8e060f5a2eac83f083e1b8c90b88af24e605bc35988bb0f0222d441588b710fe43e435c83d70b1a0074a958bb88b1b581c9d883b711322cfa194c6e3242e22bc939816f12a62e9c3719217115e49cc0b7895311761e0423690f90b2213e435c8501065206ac1ce8037172906ae0028bd10e1a1fa435b83b7022a06aa194c6e3242e22d441588b710fe26b43ef83d71b260554194458182de254c359859108da30922b1c037126513669e584b1a43a254a257cbb727622f6a231c1550279115e2d5890882af55740ab443d82fe10f460c8775200110f662384df18dd10a60b7936b0d65109e2118a470b4a2942211c5ab0b6228f2206ca4f14364da4522440594ca28745238a51262e1bac52c43f38b56327a1f7c7710ba10f5e34096e485130e74144436d801e28e219dca65143a1fe4516432d908e4c52112c22512c50c9e82b8f85034e41fa192c00f077e2ba215cc3bd13c90abe6c790508557056c4ab4289830a245445740eb800a03aa13fc58100de486a13cc9a90d9d08f62b285670e22371c95a42258352366c74c4215842a08940d081a91d15089610a8fcf033a3a8210ad05511fa3f12075c7fb04f203aa0abd21b2bfe055a100c753088107f6341868f1451076e0078a3a82c35374a8e83dd1245056eaff812f1029055e63e812f828a5b240a3411586822ce2081c37f19dd03d627684b081c324bc46840c188c6115a057c33f0555006e107801a815708944cb409787021f5a046c7011a69021e04683ee80fb48cc982927c80d30dac07a404fa7c618dc31a404d81b2202a023c4450181006e19f86f880274c3415c40078de224ea002c005000e0fec32a86470bbe1784ab38de10036004c9438d05008d006e02785c50035004e003804f000a004c66b804d00d200143698941009e58fc69c8a17031636bca229572809b00146eb86d31282013c0038d0b0a2e0134034c4871b4e373a009c6d3000a2504027836d0025013e0028d5a809b177c6184047800a37742ef86231bc2375c36686d90aca37142a582ae8027177c31186d3000a25040038dd71bc2342c28b801280373794002c01b0b72006c00285bf1b2a01a4027804d0096177c6ed8d27064e260c6e5401b8036001621180050b6e16e46b140138bbe322c0fe4005800a234c2cd80130b7e510c88e80468027001446985990db6178c0098d630e8601f404394972afe387403c81df066901f62ef86232b31015661c967a8027166c46985990db6178c07096710ff602e403b80750d1a077c00987432e9233e46a385f680273604469945d0171001600293db00a9001600980050b7e01540af80ab0206333405785e10bbe1b6436685690ed610f448f864d0eca025c32b86db00fa0dcc1db8cf11b023174630833f06ad040e00285bf0026015405586570db60de403e80ab02be02be7ca827e8157057c7ca832480ab004c25740478bbe36043118d72802700142df80e923d23602002c00500264f6c25740058bc2177c36c86cd0ad2011c0028013015e040c666876b087a247c68b80551b821b6c6ac9567022a4a2c0978d49066a511c6e4957f0a2202aa097d28b0db61b1c111946a822b567c00383fb2b2a34da081c6570db60de41568d4a815f1b6436685690cae191c2ef85e30bc2188c6ba8087199a1dac21e83f2810f177c311958e808f12bc009c005008e21f405795a30026055c2168597010e040c90087e08207004c043876b2b3e040c36686d90cae191c2ef85e12b2a0a1405c8077086e15940ad40af808e21f400286cd0db2195c36d86d30c8e177c2f186c70ad202bc08a862328a6564419a8d75025e165c09b807b25f20fca08ac005008e21f405786570c8e366414240afaba60a2203ec2ad1b69011e00286570db6177c2f18047239633e41bc807d0c46514c19d886b19f627744ea88571ad501f68e58cf92b3e543c11e4047800a1b6c2ef85e3008e188ca29833b0401011e002959f000a04540b082152b661b6c044807d0676359c2028a070ee2167c24180af008e076c9ad404785fa1b64366856901ee01546e08007006a177c2f185e10ed610f463f84d92abe0f5c6398785008e1e8c6c2407d8cae349403e4215a8b6567a0b0c6db0bc60584a29833b2ace080610a8cfb0402358210ac2230db6178ca2986c728d50586503800707f6177c3118cd302c24e940fec5df192105862ef80b18c46420a03ed4651125001603e93db0009) (q (ReplayFast.packedGroup 6 0x14b634563800a58122a4c00529dd14e600285388a6b001435b408b800a022a089c0050225133e00284ce8a470014a0644d9800a53ca257c00529e1124e00294f4891b0014901447f800a124a217c005114510ae00288948803001432f43ef800a1b7a100c201011216ec1f5c5ab210108060de859f011216ec10082ab98f616a484042018b76332c84083f32e02332430980b0837b081c044820109da165c2dd8499073a50a445c87bb055606f408b975a85df05bc35942018112080417743e382de16ac1e18ff485df16ec0bf83d1042a57fc6e982788403081c1008c53115e49cc0b786b3177d08e663290808403081c2cf8353040214149d8839d18a605bc45c87bb037a06540188bb102362fbc236809d0471080662988af24e62f5c9848bb083571c0c177408987de06ac044859704010dce33285a90fd5080610085d0865710041af4327943e471c3358a32864b485c53141ab83560fbc3a980890b2e17440078bc285132c6c13bc39d085e541a0d5c3ef011206ac2cb87530ba2003c5e441ab87de02240d587530b2e09dc8f7839d18a6003c4578037172509de0d5817f0b2e05bc3a985d1073a314c0078fcf115e169401b8c0083571d4c2cb81ab2c821744007839d18a60c9445c88bb0f761e040de83e107c6045c19f89ab0dfa0e9408d83e512fd06ae0b78597051217440d585a50ea6003c5e041ab8ea609dc0d5800f18a906ae002816f0d36220492c841f0c6a2b043588739116e22bc45d887f24e61e049f8858f190213e41eb81aa84ef05bc13b8952835b05bc0d6431da52e5b8c66243178b564a5cbc48cc485af485c9d78cb0855f1dd47e942ab82de3164144cc53243a1aca07bc5a501ed09de3bf88b918a508961038225190e32749fd922b1161089614485b11799081e08d820382de115a0dcc16f09b103de0b793f112a6320a054c6830d123312044c59f07de02240dc83fb0a4603dc4fb8225107e107c3718733116e20c443f89f50bbe163405489e681fb0e142b140f7837214d429183ef011203f42e883fb02fe080c50d8a4f148a282cb5d8a6108da169431e831b1ffe0eec7fa886310ce28ac41888bd091a509404d80f713c1080e1018a3d14024a6c39b420393de169498c89e681fb06e429a85230a220fbc044827727060aac1018a1b149e29145308a2b040e297423580fc85571a54155427788b61a6c15589f70407080c5218a190e422932101c27711be080c50842ab8e1a4784302860927de4f3213bc6e3242e22bc93989ef2612279a112c6650ce228620c2d27d11821dec9ef418180fa27d20a0c5ab13dd04a699980568113167c0dc852307de022422d883e824f1a6c4964089811205fc1f785d1037214d429185370a22049c094821504f2051c0a2801f00e6032a094c005270605fc39687610dbe0014b7582d70bfe0aac0ad8815146a0cac061812b075e04a418e83170b5a3514558813c824f05fc29a85230a6e056c06183af01ee1fa413c91d1028a5e3c03d95ea81ef00143968761079e1b7c01e88f511e60fb4bc7408987de17440dc85350a4614dc0a081b907de144429b85230a6a174404480f70a4614d413b87e923a2499c29b8181024e57fcb3883eb0bc65174b418922824f001413b812727de1c549a38224824f1fa43af8126830332e463b8ca9198a16a42109066824f0dcc8378bbd09be152462240f78ba209dc3f491d124ce144425b869b2b9a134c0c086d101ee1fa409382af030a32e42d28ca8855f0d24b419039034e3dd20c2c5e3095e015415741278fd2474409383492d0640fa044c0890283494c0c28327042a050413c4327800a28940ad80c2830b0014396869b030a1d8451286df2cb6030c17d95ff1259061634d87e92d5a474432e978e8113061400282770e5a0c9c9f7871502264d1c0be808904490c9e002924d2c021cb4368875f064e050c13693b6864f1d7c3f4924d2c024e0c193811b06e7499c2158c7506e616a42d784df186d10ae99993310c4e0aba1b9c005249a58041128b9b06e60d2400e892286e7178c33e4327800a258c1be8b9b0cc21ce445792730b02419c5db8bdb08422f3213bc0050e5a1d846a04185800a1cb425b869b030203dc17d811323c21d848e8978f09a61924234865d06e60df4aff91e123a2499c0b58277064e0ed408d837d24ce592c0c288bb0f0210ac1439643055d10ae1be82c707ce31c42d28114864f178c257805502360abe19382af034e10ac6a14277824e0d2481f8c710b221dfc45c9428824f3c8483785ff05fa178c2578127147e1e9c414805504ee11fc27445e385e65a9c1d28337249a519c20b44af926246e2112c22512b10fce1f985e288c732ec2d28caa808b24d45e68045095d10ae3528f7c828759c40a144238b56284a202c4050856108c33883c312d9101621384048857118c50941ad8d6610ac0d64143abfe02dc05c8815003e01cc0a146378ae641d231ac39d07322b122fbc10512c5178e65685a5197917862d596968bab16c462d4181ac9606022bbd267104d152661e8c2911123132231ca1d110a2842101ca41008b1b8c90b88b5105622dc4238665135a1e0c3ef85611b26011410184e508c506e608d859f037227dc4f783ef13ce1b8c90b88b710fe1524282883f083e177c2bb85a90b1b27a49d889f28aef1b8c90b88b708da) (ReplayFast.packedGroup 6 0x28645078a1307865e5427e87010dce2304027924f05d60b5c9f841578786055c11f82c3149a502452442c3878616ac16197951182493c45f89ea82af0f0c0ab8a4d146259545244157878616ac161846d02ae5e5417988c1249e164416bc16b2765030604480450b3603044f385990b360a8c06589ef078616ac0ab82c3946e078e380933e82af1a0cbca88c1249e22fc4ec89b90c420d041698918818327e4044c0450b36166404480c10e7e1d0c2d08157047e078c62183c3281231020f1c5ab02de0f0c100904b0c7259d4460924f27e230cc1d08c2e82af055c62183171559055e3a185ab02de055cb388fce82af16ac0b789631f9e3874a4b86250a5d03062cd85990e560a8c06580c10e8a2ec40f18c43185a2d6c55681212efa3c9437f8580818316642cd82a30196055c06042a387520a820f1c2a30b32032c0abc3c3194e413a065c3a72cb6055a060cc51186a596c1508c4b1566055c1698b6303c60b5c8e24089808a166c2cc808905861cec39f85bb0e8608f406080cb047e11c418e8b7f0636321a18ec23f078650243c588c90f0250c45be431b82421dda065d6a7249a106c86083b72d4e08fcb2d872b0636321c65880cb080e18c464e905f196a16cc3888c6b0226238a18dd0c1076e08fca048c850196326418d8c6709be16cc837431ba1820edc3c588c510fe0c6c20f84332dea32ba065c5b10c6d030619280c101961c041e1977d06390c960e291a7159207148d383c301960c76b2a8a96863708fc39584d3241e12bc5678379071a344216bd57f08e2241409b95e71b610b0e0448045058616642cd82d707520e9c06083c320b24f1418d831d2b460fd218ecf2504fe048481a82d315050c6e55c83178e025df216bd65b0542055c827839507322a0a065c0cb15710b0e11e8088854705bc1e193e88543596c33c823f2826340441c821d80ea0874bcf423d88da08062d5816f0b221dfc46397890235022602285991a460222065c399014a0b4c06540898b3616640448c89197608041268679047e504c9fc83a91a025ca42388991072a4e82100cc79159a0e6416980cb074e2e048e78cb28197387c3fd90248113166c2cc85d10112032c26e846d02de4c1c431886710621ef410083a7075208f2100c16f260e219c3de886308da596c427820102de4c1c43387bd109e218c418846d1af6184411285f9170d032e2cd80890b3205bc0658e2d1fa616a40528c59157a13c49fc83a9166908f6b848225909e2a22100c679047e4fe47a48b8682af1844a1a40cb819619e411f941327f20ea46808b352c9601d441c40cb89d62af2060cc87285a32c2044d61928265352022c0c1008a02242dd80cb13de42042d489e881974c3c84089ef0b4a27b2060c225008a02242dd8201019608042dd859f2e5a030411e932b02ad08f698983cf042903069cd928126260302100c5bb273649340bf81bd2502080403d843705ea499c387850b278a08f2144cc77059e2c4a060c81527b603040a286c31615032e2cb84f50922127c25082892626032c04882c28537141441f428996f2205211ed39b237a4a949ab9421022103069ed8145027e03049a94225808a02242dd95f9261e13b4277822517be57e4987869b27362f542d281572c324934b2593c5013217dc0154225a73613741128289079a08f2144cbdd05121f7c5d4423d82fe055a112c59f0a220ca408d41818b4a403a054c465053501160228181011216ec15082d7044a08f42dd84dd0152167a11ec5bb09da08961128c6c81531414b808c45197232dc05486670c265c7c447888b245246ac151831d0f16107c0d09083047a3f4a16bc089008a16ec1f99080854301140c08cbc84734d6c17a42258b664202097c5b30ba901160448181008a13b426e86e3025e0b5c45b884717ba1994150971e825f32ec63786650d0a485c45b88470d4e185c6594045808a06044f740458b3e04bc0c080890b76089428285110a8e2f7425b8044844b5cb410083f527b60304480921a808b01145d44201837a4ad417a412f830202242dd812f0b2e13b41008a4d147a28c45288a230cca1bb49204201844a08e2097c18113de080409742ab830a4ee456f42018e020f0c4b4811a82af055c1fa412f811216ec840907717ae15347c3812f24ce374a0c2d081030a3e1a0dec0e7266106160d39058830306f40c08a65011206142cb84ed14722e3451541858112298434182010a8e16ec26e859f14360c6c288846d055628ac2d396e3118a2304418924f030a551a155ca610d061374b808a5d0c261a9c44591ab062d0806522840d2ed613b45154185a59246642c88503089605aca8a83f527b63d9a0c0c1bd011206042cb84ed05560c9c9c785a713d106061b981bd0112167c10081410e0206040c28a188403137450e8a6307d628b410087110dc60cec19289d1116e1a642d480cc87d71374b80820086e706f404485bb084e4202155ca3b145a0dcc5314201943a298c3ef8a5e837b022410084ed037a16ec1f582aa8c8f0f447fb463d8776508a076c3d11fe9001600280ec8c6b0014679426d800a09b2313c0051a111826002934280ff001403f42a9800a0aa22ffc00521f5178e0028ce683af00140eb45ad800a25e2158c005056106460028190843f001410f458f800a1f722c6c00510c902f600280bc8b03)))) (q (q (ReplayFast.packedGroup 6 0xcc413089dd0286277a195c3cb065629321e5d7a51492470450243c58afe0c342cc86f7016a1d2433c874d06fa4c342b88a63138a287452c81438c2e0b4ca978143114e18eca9f40b58b3215fc2e2876f016a109c83c4331935e2fac9c9432b94c64704504430d931227e2130d1b513ad050ea9786af114d02d6130876f0b8a17042cc857f016a0cac2b88c471976328438283311702128c5668143234e0c341d3853102fe2b4a198c395068246d445088a90ffe1e0431783e718320b4cbac8acc865709843b785c50b3215fc2b890790b620ca41e187010f165df44618abf1056128c8da8b76816b1dbc2e285990afe02d4097907884c31dbc2e285990afe05bc83c812f0b56169405a8fcd02fe5d640a18ac725ba30fa05ac72b0afe13b405a84af0789095612a84ed0b2e593c2e485330b0e53a41e242558b2e09542bf87e704c2165c12a857f0fce0bfc27696b129d238d217fc15f02b20cc2130c0e90aaa06bc0ac8d7684ab095457a826109da02d412695d30789098612a859704c21dbc2028a7684c30cac2cb87712a5209841fd840d08460f2c1d39759197e29c42d182fe87972bfc57e85a30795108e584975914f10bfe1e582ff2eb229c2206cb052eb229d217fc70909fe1c9cb7088c511864b141e583a72eb2299c17f8a9687970ce458042558e62165c27684770ee22034bc783cb080a0954206839b14e5095639887712b560b8412a89a30846000416985cb138e038caa881af02be507a211c5a51629106e1cd939705a649ba202c80d09da11dcad58dbc8797165c07a425585c21cc43b8869b23a21c343f48177023600042e595512b5629a43968255079e0d8429c896b138d0f162cb84ed08ee0b8c26b8e3523f6193c32985e30fe90e3e36286d50a7d0cae2cb84ed08ee12dc195838f045a0f2c5928b1f16560f144e7880d2f1e56ac20f84b507f653fc4368845239a177c8d88b4916510f2e1c7824d06a613b405a930d2a52026c3b7837d05c20f4c1e58b210d5a07540bc817f1fb50f2e8e0809716390f161a98b1f16562cbc0bc86830796273c42f8807104a1c1c58b438f8656165c1c784ed08ee36f45b98a76871f0cacad5880d071e29cc53c8a772eca47021c7d5ab101a0cac1a985971122271c1fd838f165e2c845938b2d09462b840ea94ff2db61fc21c7c597071e2c7c58c8b1d0792128c56e834106ad0e3e3cf89c686570e3c20d83c5071e106c1a9859709da11dc1958b2702f2108c53c88911b7a05fc4e883fb0722101441e8ffd04ea1a947ee442382f20d4c6a8847486570cac20d43c586a62cb41e285ab02f21d744e6438f8836165c27684770d36203426895ab083e36f425a83fb08462bcc116838f0dc61cd445b88af258a21fc8e694ff0bbe2c8c5a491b0884729d454b86171a39106e2cb84ed08ee106c406840d2b560e3c6de8a7288372c8458c86eb0cd62c7434186bb1395103658c859709da2034ad584b507f6318c58e4405872205cc7f744019d3e41e40cf8fcc87e73c8473b819f1e110fae24d848f08010dce2a7854d22250cee3ba8a0d02de30620dcc04503720aae000811a8373011419d87c107ea0bd4a4388cb095e0aac0dc8372867701142cb852d06761f041f5928107ea0bd411c800d268e517425f95f887d71cc420283f507d60bd219dc0450f820cea10cc21928c50cee0bf83f4847308e41fa43298652118a0dcc665067627e45eb81b917c10cee19d8bc3040627aa19dc6ed242e0fd4457816b2356115c19d43ebabfe0aaa1b9ca63148628dc9d48a4c86775e1c5e643298b5616c464e4327822605f2097cc65025e0c962d58c6483e70e5c5ad40e18a1a07cc070431d8b4a16a462a431b8b5622fc3bf88c72f2907be60f81ee85af024c20041db90ba29ac660404f859e25fa022c045009e076c161c2c313de05fc3b78c0d05861664601876f23de460460542c38b360b0c4f382c30b3227ac4f2963710f21dbc4d893f913a50b0e0b7817f0ede3f4a0edc045009e076c157c76f2501076e2cd85990ede0a8c06581db055e274c4e382e106920d041649022855f1dbc15189b0844b26fc309824083b716642cd876f0546032c0ed8bc3152a2cec5d491cf17b1076e2cc876f0b360a8c065816f03b60abc1cc82250586213c3d9927308e6254c5d1930f174d0b0e3b78fd320ee413c2b983650a162d62157c76f05462a340b7876f0546032c98388670f7a213c542945f152d076e0b785990ede166c15180cb03b608946198b5709c630ba112c46d014a19d48d287b92b1a17420edc16f0ede032c54083950682413c7e9904327d2592c1b2836b25220efcb058a6e81db21e44e240c182de4c1c43387bd234a0892027c0450b361664027817f0182076c4f787c50b560abc0bc80ec855f27ec0f189fe83b703040bf859b0b32076c3a182af058630546018bf70786595460942c387062b92157c5ab2ef5076e06083c32d9503062cd85990182283450e8a511476076cb1b88792e5503060bf859b0b3203043a18ca3001e05bc60483831f8503060bf80c1055e2ff2060c0c1191230641c187750776214cb94815785da04846d540c182fe05bc06093f902ae4c1c43387bd109e2d120abc63d18110306060930710ce1ef48d28a9e8183302455e80898776214a027c0450b36166404480c10e7e076c3a181570846) (ReplayFast.packedGroup 6 0x51e9958b9480f755743e08147028a14f4013807b082d18e6282857f0e1e25cc26a463782de254a2eac2d308a910f66528e9f035241e21f1c48307c616b421e83a912ea54a400785ba887b0f8c1a4969707a21cac5f0843d02fe3fa47f28d510a920eec2d48b9087c717542d683d102fe0f8c2d98b3a8bab17543658acf00060edc1d49529047e120c33c94090b761c0434193f30b662df2318c0af289504d62168134887b05bc21e46218de24c8c28c46118c46547497f89448bf32fe428a8b5c8bef145460a45e396e2040c60345d186fe1bd22ddc097174a16ec2e845d5875258ba2e8c9eb179626ac1a4876f2ece1b0c2e8897524ae013e02784548ba32f0c0bf816f1fd516ee04b8ba52e661dbc5e542f182da0d6c1dd87aa812f2e942cd872b0b76174404b8a9109462d2c2ea8adb0a922d944ec82f1178517563808683059e5c9440940978b3619dc04b8b928ba30f0c3c588c90f0250c44f545bb8b361a0c33b89710b761c044f585d1072a204a2e8cb6f0786542a2ddc59b0cee25c44f582d3059e0f0c3c588c90f0250c45408adb16de08ec1d494088b670f0c3c591ad2861019634180648b5b128c2b093f88b470d041dd94bf0c5d16863b780ca8b2307bc22a4587a182207a1e4c353079205b40bf8ff68b0b0a3c1ea45818afe27aa217c6530c96039c217456589ba17222b0c5bb0b7e16dc0da455f8006267a0ebc56303ad1246167803480930124248438180920e021e5c049079506d602481b4869b01241a641b9809206e2022c0490089049e02481268aa3012447041c78092071a034c04900d114ee02485ac8a4301244af4469809258921acc0492ba10a4602488ec83d7012446e41b78092236a015c0490055018e37186650e6622d441588b7108e21fc2ec86810c261e0c4d687030ac2364c031808b0d4e0554234963310961f3c14881b703d5018e340861307ae54dc353404b82e619949e588af24e647341ac404980c6012402585208a6702f419b44ab89563f7a297d19910de45f2275cfaf032e3bc2182c3850dc60b3c18244bba29212ec8a34065ab96222c46c406380ca018c0d744d99ba60fd226ad4c70a7a116c2b242db85b62eca266c76f2735086ea03925b0436501225fc2e10d5a00d2164c2c9138112e65618b14895b0b3c4e344a189da20ba24fc385073a2792248c00311e60fba21cd68b0871121e42b848716a2282a243cb51072e0e144ea447d96224c221c0c4ed0369025e341866905a608b4ae58381012e222c355447b890e305a23ac5671a561414b8393728117083c10986a8807b022c01e445585c200d21f9c81527b60fca207c7b128821c3c26c4405880a157c3e044098d8614ea0ffc3dd0069073622794d08277257452885a9145900d6879800b801643b42dc90348017002c7c7804b0ae201140ac92b500163e3c0258571008a3f8487a800b1f1e05640cf94e91d79002e81a800b1fc2066c87a400b88ea43cc005955101c6561479b8d9d095e390c09c85b902fe43d42b39281084e06340d390db06ca437a005cd9d095e433c00590e3099a00d422d859721e500d600590e308aa124401a84ad2c1900d600590e3092216e487a90ed094243d4b1f8f3721d2367407184af2aa2433c721869f096e11ec01a84832d12246a01ac44f0a9a03e40a584e710861ebc09d400b87f612e4005975d0b7243ca005c4b91e6e052c24890e9093e367425f800b095e390c23d90f30b7243d40e690ec8017124487484b91e6e052c25f849f089200d402184d509ce5a34421884103fe1e9440d8659081e102417e81cf00164244a65847d1c8512fe25b90cf1d7a12f487a447d88fa477225cd0f5283212860d28ebc893f120c24396dd1c8512462de90f288fb05647c784759d7a069487a446581f252a41849750839b15340e6446388c63b2488b84bb2225118e2318ec309723b12231c4bd19e90dce1b9910e88af16945d3424787320e4c12389e088871dbc285443d8eea3062211c5510a963ec2209cc81261e315a206c08b23b5101626c92b687974c3c000834d808a1732151c97505450cc62218487069a104a12ec6732676591c12e432b85a62a32192c34114f50b5e3718701289906d602285ca83030efc0da40d1a75a0b5c06841438bae185c32140b789fe16944c040b58cca03f2057c1430dee166405a874d016e0e9c3a48679261a16142c3857f064a41f42e18f95035e060403a80d328ca038c489898b03ca014423e8531082e116c8928d45004e49342ed8cd52a8a462c45980af257d0c9633c96be83031bdc2cc80b50e9a02dc1d387490cf24c342c3857f20fa3e540d7807501c6244c0f28e35030204bc0008c430b52309a0c0c6a122f22aba05bc57f0b321bdc05a87490cf24c34395858702fe060425780b72886007c6e84181828615fc0bf85990dee02d43a48679261a161c195833120fa170c7ca81af01c6244c71a832518460602192c0010d420c9421e41819876310c0b7818086630f2c564800115990cae0a185990dee02d43a486790ae20cc41e5832b15910f2e0bf83c5a01a05cc4aa4331828605fc2cc80b5261a1c0461196f12efa310a195caa5152e0f2492f426182e640320a1c57f028600044fa4143878a15fc2cc86f7016a1d2433c874d261a15c4186837d084e050c1d3832a82874e4c461882b236a)) (q (ReplayFast.packedGroup 6 0x8d60a189f0814716d405141d3937a019452841cf8906167a0d9c1b32961072e26f89e8836722bc8d581738d0659d44f740658cd20b4c38081b300ca13241e08173138d06ce30b89f082e70f644fb89e50cd20b4c38084c9076e1ff433482d30e0223a4447882b2ee2274a08ec76f13f10466340952081ef1ba41de834106d10306371839706824b7c41e88b507f61fdc415853d2ee2045ca4d40a78a0a11d421684d4814716f402240a1801e323a04ec705158d0216b2d81e080c301845a28bcb010a027433180a1165e299434382cf0c2e0d041ca94ae814352c445b8847014259944e340a1877252c204ecccb14c619ac246406180c202161a49697168a2f2c00389f9024205bc2cd8fe280c301845d08b45179613f412d808517ea19ac04e80a102de04ecaa040a182de28b204ec09d145a04849b283a311721eec0c9409d88de0e5c00c408597ea2d140038085238622dc45792c524e602745f793e517ae03dc4fc409d8be62fca042c72f0a922a7a030c17900c202144f189c514c60bb41c3822d06ba200c962866e810b0214030973906a605fc0bc80070b360eb47f7408580c25ce41a9817f02f20ecc042406186a605fc0bc8bcb000e27e4030838b075e02167f785611fe1018603083e3171501860bc82ed071201843d9884e80c349cc8e6969f0f8500461c485a2800f2f2c030840709fa00440d98007141a25ec19d96b51091001e030840708da13f400381b30de608fc04e886310c21dfc962882111724fb4042851d0616181c0508a64813b01840e988bf013a4c1a050c3a90cf23d2204ec60b02de04ec2139407235d01860e9860b036628740b7809d08e6254c6158c3f280e018204ec8670f7a213a030cc4f0c1a3142008c1d3036601842f380a31092004461a8a1d010b13f44bd40118146212441681d300c2179c0d981cf0396179401982ed000e0934379846d002213f4a0e897b0d160b8c28c848901ba0c2c22988e50f0a1e4c6d280a7010a3f62008c46d12fa28ec0b9941d0142122404e84510c5e20143bf96ff15f24a9c35985010a06320c00882530fde322c27440a3979606cc05192732b7a27e2051d1cd24e630d450e86b50c821f0a030c0610c82028c93980c1186a1f0c50e40c18146018431981b305da074c3798bcb0bae1c9c27e84070faa1c4c31040a380c208d411b863303660bb40e986f310da1ecc3f980a30bda23fc9f6840307fe28ec4be817307120c4c187811d0232084c3b997a70ef101860d981d300c213f427f8ba5190611b451d81730d6a20143bf92a704a6324a030c061036621b405193ed14765bfc91b86b481471fcc1768c35143a0e2427040618366473435a8a1d0366473435a9273160628ea003cbb1062a2f2c0e981b30182473c03088e5000d018610882130fb62832003c57910ea213437982e30cda11b42038833091213f40e8800708a61ea4051802f10da01843f795530c2e13a2060cbcb0182271218ac9f903660c540608abd0cb2029464b816f0a350c563798c35156604841cf81d1109e1edc3fb83410629074e0e98bb0891b4d941dcc8b90f76213a0e9c1d31795094e2d4817918b2164c27c820d84364ec20e9c1b3252621d4426840709fa25ec4fc41b396c62dd40d9929310da49cc0e941b396c62dd40d9886303a74c1c0b789e283672dd412d866d080e11b44928927258a20c49f68489283a083406e845103a6021412981b30f8e1f243c2879505c6029cb40884883a7074c5ba42e389fa101c34581530a31074e1dc8b8a836706cc12981d280d302bc4a386f70e565554346968b0d1e54a433b8b072ece5104352853d00d20fec24682e30d1a04bc34c86888d4b251caaa868d0d1e1bdcbb380af02be15540d78b73122604bc4c64699ad2e0d0408d833916791a3eb4589470dee02bc395856d0c4e057c0988409004e105a2b6d68b015e15b2346c6f7015e46cc9b9842d0aaa11d42b38b7308b51a2609791208cfb1f049ed94c68ceb19c445243ef8a120bec1f746718682274a32cc04f178d025e1ca90fe809f013c04b85610545025e0278659012e198633c83a90f9a087611f8d012cb608740f040978b5a013e02780968cb3120c2dd431787320f9c3da91a4812f025c18b458f8ac240f218bca97191e0c5c5194097812e013c55e858f00060e9cb1786588cbf185c16986630c1e072419a833f07be204442393bf0d5d196661a8abd147607141cc80a51ca2158472a458f89c62dd2027c76f25021dbc02744e588ee163a04bc0971785093e1d382f30e39025e37280970b561c9430b86630bae1a0cb7197a5067251e4462844b02aa4b1442389070afa17ac35388e901162164272824f11e256e232bc6570cb22dfc5b08a85170a13f4236816f19ba43e232cc1210cb22a5c65885ab073e3d1a32cc1211e522b242d58f668caf2aec5b88c8d29f20e7c0e8909a8cab357c89e464f8dce1ba43728b6e8c9b18c4ac080448c73158431c414780761dbc0a38b9e8c7b169480441478076051c24185610c722e543908b96828f1d4c01d800f172500ee31e803b028e151c2cc817f0c9a16e45cb8b9313ca05bcb6f464d85560112325d4410757466c7de854d234500ee0a383ab0a8e046c000803b232e4fe42b98643869235e21d5cced2bae0eac01dc483151627945ce80a5007518f65cb8b9f0e42) (q (ReplayFast.packedGroup 6 0xdca1c7d3f900710e2e6528262813f0c3c04f41d78ab6075a066c6cb01990b8e37882e2807b158c01e4247849a091a1c4c72d081d0bfe0b382fe870f1cbc688436d8cb610ba0c4c72f07dd00fe0a98189007d020623b808086d30c3c3c8435d871e337a1a5cf65060e449219bcff703123d3a199c5ab16990cb609f81450a1a04342c6431f8cf61cb440684af0ac25ac2187c165061e12bc69d8db90342377a18ac3c306750c3e0b291e3095d0c162bf847485ef0fc420c407f8b96173c3b0807e82cb0bdc0b293db095107363d681cc85ef4e440b242c782da2552137c46712cd05964b586a302ca084c0cd820b9e0a061c70841658d46038c0d786a31e1a385c13781652246063468782f704160b1a137c6a302ce289c0ac8f6f0a9a4022105c079041e082c7ee826f1fa90bde06e8ffd0b8e4032163c1490d4605647b78f0d1c2e03e40b38a2702ca448c03c802f13921c64227844520163ff4b22879c84df09bcb3d421381c6561a0a7c14f1edd081608b809b0d4617bcb458153030e00c40ac82a7027e23dc7ca9123004e00b4a0f820f0e3204f480585110a2e577c72e414f8136045c0c3809f034a4022092c187007d0366a3281ae8067413c01981251da603640a741259b6e12bc0198e5501ba053a019c2c7024a0ac40199141008a20245ff4125824a084c0198fa301aa3d2c07c803122021254158913b00663e8c06a8f4b029608149d0857d05ee2152109c2b122760354227844b08a60c1489b912d228a546424e849916d504961588125058e00cc2b389ec824b0ac489d80d5058e04948a093a10a2200cc7d1960d0906126425291371caa113c109914303363fc418787951086180c2738ed3096e433a187c0331f4603547a587af04ad084e1588212824b00cc7d180d51e9603e40a581250f420bde3d68256858f0ac40198afa85630bdc82740d5a09e03540a7c2c7226d03560198fa301aa0ac47f840d5a28200cc7d1904f020a539c89d814f2c7e14dc89685112832165c8a18afb1da65b7472a80d5097a3552158c19b2285075e22c81d72f0500ce019904e84fb12bc56f4033a7b600cc7a58159035e03a413e82b08067450c8688ff11b6e00cc72a84af033e3b4a019c2f72882151c89d82c7226e113c7a590d11fe203eca8a93a102a60374153910100661c6484e95c522890bde2dc9140856343447f842a7a8c201d48f44205a202082c102909c842701148a04205a20236dc102820f042642dc86d91450562009c17b40339e9600cc0e4910125b60ccc10595c911aa0a9a17bd71b2bbe0ac417b812d066d0c16222844b225e0fb489642c78b7a450214ec48308490a6e387927884b70884abc95de846f141426a41d78e2216220e7c0030809047e88281a51d810336368831f0c1102a605486850dc653344d840a9801602a44fc86850cca1cc408f860b0c26185c5298a150e1a1a5433d81cb1ad21ce445b883b0199072e396800303ae5a9a08fc6850dc61994353888d11161dec41a811f0c35050e415881900065c4c36e871c823f0df41c28987093e27f426289c681531a1433280a9023e1a9c446877b2962274a08fc6170c161a14abe80cd106e1deca5889dc819b11bc302841f0b521302054c9e3072e0334377400b93d2002c054811f028649444f7411f94ca293c3809797118a211c08f8a56828702a44fc40cd8c2e296205fc0a30ac2463a054c0a90a22002c4f481cb017e050c38180cd083e108452285810535050e0e589e9001602a405f86670c261c0c06696ab083e1084447882b0b3a15c414d89ec819b199c30983d728ee5aaa05fc0cd13e61c3434a87e927de0edc4e380bf08d61a14167931511161f8c41a829d270a130a066c4830286073c4e3869d13e61c349cd863913da16bc06688b713ee0e148db41cf8d0a073c1828a5c839f1c3434a87e9076e0b3c118872908d61a14333922310462234401834b0bae35a435e41439416051c37187f9138d02a600581cf13d61d4c9b781cb13d227ac37380a928021f7c4578a4b24e6187cbc887f914824cac4e340a98016120c0e5814314ba462c30980a92341050e3a9836c801727a40e5800b046e27c486b876f2bb219644ff8143062a504211bc00b13d2072c187825b014616642b0918f046e169c86b8a4884b70c3c12d872b08d6199c4f2806502e6231441888470916047c911809b152e0b1c688425b84b6216c03283bd06274bcc54b425b80061bdc12d430f823a5764187400b80161d1439e800313d20c4c18ac6f721ae27aa189c1cb090627741a0912523165174ac484f682871ca423586850cce435c0a1822d13710c3e52c90d71475096e1de92f3146614544ee400b80761d1c00585b52b060112005c03b0b321d0c4f481cb04b6463c00585a91785002e86b874306fa0c3c995800b138e0cb4408430f8002252c2b989ec80171d0c1be844326560edc4e382cf00160f7c170834127f2277212dc59913d2072c8c7823721ae296486b8b8d149108de5e185a7147508d603289b8807727a40e5803b046a08dc2d682538206274a11bc065136108d623586850cce04743a4867913621ca41168234807727a411b811d0e9219e41298a0d136600ec2ea4253823a1d2433c83a704a6175412d928114b1096e27189d284a71d2433c89b0846f01940b988c5108e047c502875b152d) (ReplayFast.packedGroup 6 0x166408d88b30212041c9e2817f0a1657e432c814503fe04842238238856b2f0c2d285a908250a965bf85a50b522dec9878b6885135a2c0d780f11f2a17bc9cd862b0b7201c408d42858b7e00ca141ca8702022d42120c3db229d05560aa81511eb508ce29e8eef1cfa3b7c75582331ded086628b8e088417533c6de82a483ab075447c41e18b7e25820a7c09f029e065c105414f9c2e053c786408181021052084c10702120634019413f80ea0862059c07500f202cc00f813f1c8d05ee238859f03c205ec4388e4683c3167c4e989c7216a391c438837907e60bec18393552046271c2cf8d8a82e308fc04296a729b617bc0b8867b03c20a120b8c10101d208fc04283790d961b440d7816702e216fca0986dd2d161cbcb53842b0166167c01184170a8108e676581a51f3505c611f808506f21b7436882fb0f62040407481af02ce15a4b4585ef0e5e12bc8f486cb2d4e10aca6d927703c25974449867b004610740b885c7056a10d416d8239003a448211cc1ff1b460882042c10101d222ac3cd86fd047e0214afa4221863a2f0a0ffc01d0b5231c2042c5ef010902fe05f8bed1ce5044629e850724fd040611c8101070e1dc40ff80328203090408086fd04720e1c9ed87711f3a0444893958501c6069476640df81be115c6234101850608e41c387710202088431694052d160d32080c32d047208fc1c38771006a00cc08086d106f20904240828307ba0bfc3b8803500660f74893811105120cf48688f9d224a16e44e9826b223e0ce49e8832e865b08e411f83870ee2090408086d106f25d5c0884101848208e4141838709020cb41a783fd067a04043118771051203521fec32d048208e41c396a70a6a0bcc39783fc869f0cb41208239070e1204141872f069e040419e96a705e614d41fec5330ee20d34b1f87510a4a17221a7c239070e09ac2fa8771073a00ca19cc3970ee200ca196c2830902090437e833d0202188c11c83870ee200cc01a828907ba09ac17fc0331c9e06347a1426baafa55aa120c92927a608e449483870ee252dc1a642398902090402e87610e1a08e4135892927a509ae93a826a851300d41ee912884d7046c3118033006a0f7497f9128847308fc02e848104821b441bc870f24ce1d8493a811128ba08e20b0d35b268e089c03b8d4e80bb1204120823f05060bfc1bc805d27b64d5c95a86fd00f2596c6cb405d89021d941c38241047e15841418bad04d60bfc1bc924d24ea01740b085c50b8e5544b4585ef09ae18b420b93d3121a10dc14489f50016279a144c2db06320e746148289098d0c6687f91390e3244fa0b0c481048208fc14182ff06f249d43978319065a02f40da822702c10cb693a86fd2cb60784aab807526b6184408d431989021d94120823f0ac20a0c17f837924ea51749ad8e4685ff0dbc17d82f30f320c6403c813f0bde04c4061867484835a849db4225844a4f147d0422582be08947cb85ef069d08960af8f9507ba3e3210bc98b096a275c50a89b503a217bc0f2909e823f0cac5b04007800e312a07fd4432d160ed45438d0f042e214207ac11f1f21037e2d88ba6818312ec76c40a98172129c206408b85e614e437e4059938201644e28597127e270c4c2808b136e03d41fd8a970c2e53fc41e881906fa223c156894f01fd022e0458059138a12dc112870d13de01644e2808b00022a5c25b85971222270c30b80c1015209044e984dd000606d4583968b0a51022e4f784b700b227142cb85110e1e0a6c2c08911152e270c30b80a909ba06d417f80c113a6000c196405993de16ac4e0808b138626143418597152e1c04b7183390c2e5e9402c8f8b07f615c44e9837d08c21a4a045ca970dca165c4f789c107fa058c54b86f70d06233446784832dc60ce430b97a528f223141fd81550896211c9b986a70d52022c4dd80df2ed65a321feca970ae25e921f8c06514a90fbe526806513790f660328a2887af1dbc98743c5859e367a1dcca1b00162982154c2a905c10dce32c97731785035e044872b09060ee433c874f0e921bdc1e283d7095e09d413d83d920fa5b74074968b2aaa0b640d7841d02b22f0c0b78e8f1fba3f547fc8f0d1fce400c7b780d708960dca1ecd07d077219e41eb83c50e921bdc241968b05b2544a1ebc3b90cf21d3c1d4817f05a20f161dc86790e921bdc044958120f90ece37b80890e5618241d9845d08110ee61dc809b20fa0f140448cd10112575c0348350878b41f41dc817f014a120c1e2968b083a2a5c99c8658878b02241e0d7570ad90ee624196c2876702240988137004e14246c44089ae2e128c99a83a70076074c0448aa717f602946c3817f1c2e510c7e643a382de16ac2a94089811200ecb8b83a704c305fc130408983a60bf4b9381d300765c5c1d393351886361c04441d38946074c01d9717074e05fc1e28a9483a7128c16981d285e308b417841d3806a18947ca907c80774cd44f389f50946000c1cf97170076074c99580010745074e0e989f5094627e40b98065118a2a5c1fe89b883a75c5c00184a313ea00ec05783a7074605fc3e2864703a60cec0bc806512a90e8e4fa84a300060e7c1e5932b27360e244f686232afa0eaa1cfc2e1059200d21c8ca19136a019450e42c9938e12b4164404b8722012a138c27109710dce0a684648663037419841398272))))) (q (q (q (ReplayFast.packedGroup 6 0x56a029c58900a6031c69681fb038d02ce2b0876f0ec60c7c0e583cd047e05c408094db06f257fc17d81b7024e136c2e0845b08c205ec05981f483970d9408095ff12de38d410e405d879a0d24a2e9623074a5a9ca48805c81a3271c39683b9145619ec06881cb149e0d2495e41fd83ae41f20f3c63103ae17242e6815f076656020ebc5990c99075666c900e83a301644dc41ad8c2e1a0c37481d10aca17ea0b4ca9700c22b320abca130016293201ec69f0079052e60e8c8f170e0eec0b6815682672f9407ec14b17d227c409985610ede003c5f3822b178a0e743718739116e22d443f882b01fa1c3c386867d179e00045f1862302d103f64f8814b17d204cc3b78be7073a08ac39c88bb0f020f9457793ef17b203f45cc41698e0a184c2ef840b0e36107c21181e70a9e17c2099c9f102962fa49cd8be30c46184c8d181692106000c099838917ce3ef41b3839d034e4044434803282d32cf41a4856a8267052c5f497670265052e0d6814b17ce1b8c0b4414b829627c20d6cb3d0b6627c20b4d21702d222ba099c13317b105a68d586832cea2f62099cbab08da04cc1008be882672eac099816915de1a74995870b0c722f120b4cbe5026606b413b8bb907ae2f9a099cbe500022f3c0b785a52632154c5f38a9702661dbc1518bc502fe5b7a0a5c70117ca16b4bbe8a96818f10cc10d96c50ace53ac0da40bf8296075205cc2230d7d00ee395950d0e021d4c19f834900064fe401d874b2622191432495d9008a028c2b88169125602e42c0839f07221b9c38f889f235602fc26b84d107f2031c0eb8557009102fe0fe800b0eaa29342d38a28817305a401d875301464fe4ab195bb09a202e428f80bf0721084630b890e84130ec401941d5808600c4128418d88764e6c09740d9aa024d82040c5050b1901c69ed93d680bf017c038819b1cd901c602f81591c21017e0ac805f0b7e384a02fc19b0b7e39ca00dc2c705a6361a009c0d91f2a5a2c2f781af06b2038c078805f003602040a880130b7216642cd8071031a244c0ea41e59a1a31c42f0896083ab477c0ea88b3278a05fcb25889d057507560ea91bf17160d047a141d5a9f21c040ea8b61267e2dfa0eac341122d042665d8061198501c61c781e51226042432b9448802703c4b45801301ae244c038878716c106360a880810036017c0d7968b0bde0d6406c8f950b72063425f83a907a605fc0ea418d831a244c8ef418d806a06341d483d302fe0f0c47c418d8b5607ba0a8c081003606bcb4585ef06b203647ca80f101c600d40c68151224a3d0c17f91191d9a393c2dc8cdb1ae2449c88f9107097a113c14c82291332084410491292e3642620a8c18d02a208cc6b8860082a3038c10c8035046635c40a883db1db1054601a80f102a20f6c8a44151806a083c071805101e212f41ed8f4f02a209048a9844f0b724532120c02f01a64afc4898242843300d410c8233850600ca10ccd7107b639620c6c0e31a1a063410c819f12c1086673f81871bf5063601a820f01e22684071805101a63c3c749803102a20b442dc8961200e12f422792bf122622ca040c01b085a5d5c0d780e301023dc474981a5201d02062168081027b067c0cd8e888103020409bc1971df502062168fba803716fc02f81af01c65a2c2f7835900360204bab842d0bb902062df80e31dea25ac32a93b9229e068c8688fb4803716fc0d780e32d1617bc1ac80d91f2a006c040813d21a204da09ecf9501b25a2c2f78359035e038c2df801b010243440d481a71d0d04de7d281a51dad02064ad842d0df500e61838fe71d8e065c7cb401b8b7e171402f81af01e2038c069968b0bde0d6406c8f95003600e409b9123283e0554107801d0b7e00b42e28a272d16134c71a96af027a01041f6818d01010106227809f008235bc72e847b033e385a09eca27089e027c0208547046e58346b78e5d027a11ec10c413780be04dc0c6c5bf07a201a43b840c188ea04ba01cc4b706d210b409b8305025d006e2df85c501e2038c2f7968b2eae49349dc801b096e0b6c21a84b70ee231a412083d103fe368c32c401b80363cf4726818d21fd006e92681550ee200e448981e500360e1c12080c10465090620c9529082d030622685850451017e0d780f101c6034cb4585ef06b203647ca80c10b8a16fc3b7831d2eae493419e8155048235c4141865521aa39448998ed12272250c197820f008212f4227847b2d1a017c89542418b7e1dbc19e834f04810fce25b843705b5090612090ee869f17142df968b0bde1dbc19e87e90c560d3a1c3ce670e3239ba1a7cd8d03520f6c75d433da2423b1c19c8d710352440a19cc28321fd0cbebab968b249a4f6440681fe863b03042df85c5035e038c069968b0bde0d6406c8205085a0c74196d1212eaa3f9a18ec42d060f31c42ee816f05133a3c0d28f6e840b25ac513809f029e01040cf94411e1a385c2a38204808f3e5c88880472235030614485ef2d1606bc0788f95273618ac071835901b217240608599026e0c1a060cf95035e03c4b4585ef273618ac06c91df01c6034c1ac811b01825d5c216823992a2066c1334145a7364c3c67f40c1a73618ac8ef88b30212041c1d78d712502142cafc81451ada10ec1338239003a069c0604239829603e40188463047204e462f861513910c1e8ef85c92736) (ReplayFast.packedGroup 6 0xfcc00a8ae680f70bcc004833f2aa250640168292809b00142e285c700121584bab804d219e5734a639791135501363f4805d07e60072006c07f0df500260028561001201ec00182f30712013403f837b0bde194c9e9800c809b002403d80030712001486085c50b8e1dbc2f7911d009a4f4c456966b005a506414f404daaa21fa4926968b0bde01749e9804c80f70024002807b010f1ec4a2090d1021a1c3c3b3837a80f70d24002856100f50036929876d2d5a1c3c11f800c80ff494c07180cf01921a6c04896ac80f73e5c88181a7224101763f4960719fd013621b8567009a118c5da405b8d3a48b202ccad504e207bc48581da80a7581c933404d8272443c7cc854b1f25010649e94c68013163c00483488073409c81881a91d290096a0182c4801300143f48039004a0bcc004808f0082011e49e82928083430479c945d26b6091434e82bd2c9604fc0fc40098072009417980050ac200249ab8dd48073001486080390d2a1c340bb4039800a00940168561218200e4329836b0eda1c3c93380950cba4934a478161020a060ca2e90a704c6010201cd211064640f2016c0052182091434e969c804b0014179837b1c02158410a836d275a581c2e587c104f100860cd819f1d0d003617090c703de09c42d28fe91d92065c7cc40058ec21d8c2b0876f000a00841b78365079a0edc396802d004a56ac006935b044e0404a2e81b5059214cc2c5402586ca0dc41e6872d009a011c9ab94b5256a1bf40da94210ce200940808038808f0d941e6872d0082014c1a4805d0006044c023405392461bf4338404d86de0d941b883cd0e5a02f49ed8105036a0094020804700ba0404491902d284203cc33880b90a41011eb25853a80830b84164951c805b00b472393db021650ec1c5402dab56089c1c580bd0369009623f896e804300142b080211f9a41e40cf830f1d3d00863a98441000a15842888021004a0e0425493db00a500862b08511000a0f343b087630ede1cb401080258b020aaa010c1b5262620549ed80530a7a126c20883eb091e0d8c11f824904960a4415482c900b200ac29a824700b500161e687610ec60edc2b0876f0e5a17142f793d3000a50fc01090d9004a00b402090c7008e271c4e982c901a2013495e89ee809b4b3c5144047802601cc0af853d22462cdc054808704d9010633881ff2eea31c2016c3cd21b217bc9e9968b06ca4934868975702e20a6c21a964b03ba4db4315802d150e0c62016c9d305920a32012c3cd21b20084002943f0bde4f4c2b0876f2b0200941b28171219a00b201cc2c908f242fa016c02d067a01ea016c67103fe1952012c021079a0014a1f85ef27a617143b08561004a00b400981590ad215843a9830700824482016c671056e3f9a012c021079a0014a1f85610d920e242f793d3007201fa010c3cd000a50fc2f793d30ec21584396800305e60e2401684930dfa0a4c1d28365124200840a780248043584c01081de8083003c110402d80060e243b0853505e60f34002943f0bde4f4cb4585c50b8e1d8c2b0876f0e5a14442918507086a00b41b2964b0642144c045857b26da057cac2862b12063e54069899b06ca089418c804707ba3aec87290eb21ce131c026402dad161d8429a850705e61cb429184350522000c1c483cd287e1d8cb53837905c20df4016802505b606c456a81ef04e250a445b92c5008211f40ed4041896a0fec2938431131e25aa016d4430aaa0d72002c5ef27a65a2c2e285c7079a1d843b185610e5a001400182f30a6a0e2401685230312141c0f896a705c20994020881719ee049c0ec829302be18d40d881db03de09c42d285e880831cb429193d301c60324ac2809305260b9429e978f2b8a1df2016c003071214d417984b70bde4f4cb4583cd0e5a124c37e8293074a0d94490826505ee12d404f81af029200b40b282c9098e59e45d2402d804a507c8918a2712d600b41078040813f038c012941f2246289c4b5802d041e05540204025859206c2002c5ef27a60f342b0876f004a05447ca8671000a01ee16490c6804b01ec1e680250bde4f4c2e285c70ec615843b7872d00e6508404f88171c6a17fc00283b52cb607d4059833901fe26aa059c3b5138e11e485a409f879a508403980250bde4f4c2b0876f017656ac9ad8005013e0b2423c83b50ce242fa03dc3cd004a5a2c2e285c70ec615843b792770a7a02cc039807b2b5603249ad80932f1e082c22d407b80f614f2059c3cd004a17142b0853d2d16171c3b181af01c601ee40b82ca804b17bcb4585c70ec21d8c09a815f026206bc01280e3122607d44868cf6800b1d843b7831f00ba158403d800502be5d5c0a8807f8ce20cb2002c761063e017403f807b0a2217142e38561000a19c479e911b222a44847cb80f9089e269203fc5ef2d1617142e38761063e1d8c2b09581016601ec03f85690a1a07c2059d5812d160c7c3b185c7123617143b0805d0ac251040028671223644846d18f970a9a28ba002c5c50b8e1d8418f805d079a1d8c2b080132842072c059830f060e001415f820480ff246c02e83cd018e1544315800500fe0c3c183912280ff09ac53e89ea80f717142b0876f0ea64f6c0ac805302a21102029c23700f500161b083cd047e1cb4aff826d04f60a0400285ff09a601dc03a807301d206d403f80530afe)) (q (ReplayFast.packedGroup 6 0x44743168fde809f3efc7e889131b410036043800f000a00341d483a7009e32545ba8abd09c60282027c087000a2fcc02780af001a1cf42b0800500da04bc03880c0809f1cac043811d001a1cf43a083a9074e02bc027809305a60df42728b7304aa026c3f287d92ed101b600683a70ac201b483c975700d101b6006873d0e8202bc02785610a7e41e42e380692d3601b2049c561000a2b340b78acd15121ba41a08163152e02642728ab708de16a404983fb0a7a10240c48627269640fa049c61729fe036443686b924e61652027c0af010e047400683a707521584002804f19862b5c5c58c51068253f46638cbb02de154c1949701014d013e043811d001a0e9c1d48561000a013c1698ccf2aca029404b8e26809f021c006800507522a7a006c087000a013c2d68a9f000a021c007811d0ac20034049804f0b5a0bcc94283b7013a058c0e28399013e5af4625409f85a60bcc39586170cbe183c0e48335067e0f7c407824f0dfe1c142918ba6813b323c5d28abd0732197a027c087001e00340278087023a0014007800d0126158439580af0dee5d6404e86d124ee1824b4b83490c4e189443b90c705d241ea04ed7590dee460cba483c104c647b48f8862507ed00362b08087023a001400697592a522b5c6288399014a02745c59247068224dc0e1954d2e92391204ec087023a00142b0800d2eb22b5ca948c51014a0e640e28e5081331b9456b86ad14f20f1434383fb04224dcc04e4097a23a38f204ac5b10b562f32049c4832a5216ea045c38305a60bc2043c08b13ea158404384a30692024c1a08095012d024e2b080870946022c5a04087810e2a6c045c561012a021c04c809f077a1e2c54b861702c6230c38080930286022a049c3bd0f162a5c0b187010126264c17583431521027e04c8561012a128c33c83bd026659a430b940901ee08ec56c40998ac2025404c84a30cf2027c42d86cb0cf208fc56783b7281204ca04fc9e5013e16cc5a7409facd22b8c11d83c3281102660438a9701320f0c04540998ac202540438a970c2e058c38080032c5e0f0c3c5950b118a230c2af832b258a093cb498aa2812b021c2b08741012a16b44b88a8b012a16b40438a9b077a02542d6837d010e1e2c460924f0ffe26c41de8b331529025604a811b01322cc42d989e481330df408191c11675025639e80870ac21d6c04883c30127022c54b4091950a27044b285ab1591022ea85832506ad021e08d87012efa019203fc7010d06185c3378819258a223c3c7407b8026059c28895812d160a8ca81841900464934b0982d080bb0ea488e83a90ff60e9c39582e1048a41f43a3805d0146075c2cc80452102486c839892b278a418c1aa85a90b4a4ccc2678e2d066241aa02ec3a707521fec31282e10e5601ec90d93c520b20ea4170805d055e0f0c659407ba3e24f6c066888718f901761d4911d00ba166483e405d8752447402e859b20f901761d383a9223a0b840fe8bc30ff641f490d8045055e4f14495905920c6101c1e18c4680b70f541bb82c10ca6197426b40598ac200d202ac0050ee10136b4585ef0c55012e15180ca808f2cec2b08005008e00144e9816f16a605fc1c18037061e3f343d98013032a057c0ac809b029d011e4e9877107c61982020c2ad041100e6002850a805b4344a5a834c802b09c401a400d9706001608d876f0ac200e40208005009a012a002c76f0ac2001401c8041002a000c016817f001a2f545ef96bb0c79003602980050ac200e40208015000605fc01683850cca1ce445b88af117222ec42391cd0f761e04a4e80550d520b541dd83e1068a011c4f7800d1799011e1dd8385016e011a02ac63b25320d6c0b689ee80a7185c099404b93a62d0c3718665077605d4025891c809b00541bf86e906820bb402986650e7222dc02688b480a70bb41a086e906fe00541dd8bdf02f250944018801009b4b143fb8311022e14f41fd94ff0265011e02589ec80831dbc2b0800500820ab41d8817f13ca2e5c0b78fee808300143b78b9f02361b8c0208147171e0c7c5cb8b9108522792020cae304ee279201cc753001e00145c98753001e1dbc08d8bc9016a2f0a016c071053500562bf8000801b05b418790091d1e14ac80185af0aea08a2004c385077602dc27f8545115e4fd2002c561000a003400a8619002a003400485610ede00b401c801d02365a0c3328c7103fe1fac4d5829b000206d40de8e4680730024016811b000a1fa400685610d36581cae68001036a13bcbc88099008226aa016c0050fd205ac0068009067e15843b790c1009a581c01c808f00a600b4ad584a100b240ba016c2f300120cfc016804680a7023c17990c1127a015201cc69b0fd200e412280528073430401c404d800a1fa4026934726664cc4122869d057a01d46c8404d800a1fa402682450d3a014e162805b2c96500a026c00d000a4304004833f0ac200e617081ba802b0034004833f000a15849ed8015256a014c933807900e64cc4b2082e7009a430437e90a7087a0b2401c404d83fe2d9a00ad3db001200142b0876f0e5a0054b56837b06ee1a6c36586dd05e60df4202853f02365a0c00e8c7103fe1f2c4d54015a4a60034002872d0ca61db43618405036a0db410a400d800a021c2b080050b8e1fa4006924d2d160134860911d00f601742f788ad03f6) (q (ReplayFast.packedGroup 6 0x1c0bf800d03ce00ec266816f1e1e048402584472021013e1d680ab0065011e023800d000e0a8c94085a103ce013c051803b099a046c00682a305c2188c01a810700bb0484117404f85c2003406b81db205e5a2c20e809e8077011c32c800d007616640448cec807700ec003800d0569012e0268fd28077001c0bf84cd001a188c01d80478b3202da01dcc8b02de4042003c04b008e001c01d804f27ee274c006923f0cee1c0428a89e507520e7c2728bf107b226da027c03b0b3601c4003804b001a19641b9806c807701740258061009e01ec0388007008e003403f86710066274c327803b0e0201ba03fc04b069100ee01d8f4280df36a4180830b112e4264450899120361c7a030c05d009e001c0258047001a1c040198399072a0184150933f14fd0186003804700ba1c0499f806080bb01c4003804b008e1964037404f80e2001c0258047009e0174037cba5047a01b64e9810313fd0176023805d03c6001a02ec04f000e012c02e80618096001c02380610f3e2d1a030c007103a011a02ec9d3020627ea027c04f13ce013c02380710cb20ea4003804b001a017401a881d023d013e03886590752001c025800d00c2035c0eb805d006a013c0b182d300de2a5a030c3a9000e01b4025807113a6011c32c846d07520df4003866d080e018443188610efe4b1441888210f7e231c8dd9293091250741718173119e114430e80dd171a4afa030c071008e196400385ab117d001e0258047001a001c030859919d9018603089f9170e0e540a54007808e012c03889f900c205bc00682a302d22e1c1a08bcb02420424624859b000e0b4c18b407180fe012c038407f8096011c00680a3010e1bdc03f8659011601845c38341193627e2045c7010096021c37b807f0116274c023865909fa1b840518727001a0d046f18c49224a00eca8683a92a9a427c18187d5113e5c548da408b808e021c37b807f27ee196203fc0a3008e003403f977313c901fe00680470096028c043807f0cf21d3c1be86f7011602441b9825281230034023804b0146021c03f86790e9e0df437b808b0dc209844e982ed09fa0ef438086c0811701845e58c1d170e2bc44fc407f8096003402380a3010e1bdc5dd8b0f00fe024c8b4407f89ba022c00385f90136058c03f80910b862d1c0d68aa081372fec28a8b60812713740458407026501fe32780070bf2024403f4087801a012c0f3800d01460b7c0434091877a4bcc2fc407f968e01fc550408b974a2f2c2f1808b169630142718aa281170ef42428312810f00349bf8087161e028c0069503001a1d2433c804b17960dcc04e4087801a4dfc05180af00f6044429f407b801a012c0f3406f880e1bc434187010c2e5954b3983db01b101b61f88a968097003404485992e6616b4025806f067601b403d8aab184230245fe8399013501ee023800d0b5a5ccc0448599009601bc036833b0776021c429807b1579021e00680890b5a5ccc2cc804b00de01b4559808b18a101ee43c8a9e80df00340448599008e012cb9985ad00de029427e835f01222822037c047001a02242cc804b2ef101b65068a1d012628ea023c00d008e02242cc804b00da01ec5ee800d011216641e18bc32e660bf40378a972caa5cda037c00d0112166402583ef02fe5ccc1cc82d3006600d488e806f09b101ee5668a511976022c60c404780da02d40388bc3008e2e22038c00d0b3202bc98680690ba5011e1f78071001a00cc1d680470b3601ea023c3ef0786021c3c58cb1008e28845644087918a2324962878128622df45bf969316b501c60388a83072a26f2038c3990726274a034c00d0b3257641a883c100d101b600682a300da166c059406d801a0a8c0bf867911064fe405a872b017a075c03880a900da08ec043850f0182032c02291e50c4621dc489826f07a253b2065c00d27f2075c33c8883178616e4b0b968b0026087c011841d02b21fb4b77843726ce159c09740c184ea0b74075827f006606bc19b815911cd01b600693f903ae19e44418bc30546093403883d301820484b9483c300d903061e9817f1e1e0cec1e18f4e817b003415180b28177028c83e40b58146003405982a3016a0fbc52840b5814602d405bc00d0112079c057930d0ada0d3205ac00d014602cc5e1808900f701ec83e40b3801a022467680a9016601c406b8c470b662d6a038c07114a102ce006923f075a0f8c4f740a9978604242fb8b7e814f59b488440a5846a28da050c6711b45027e04483730026059ca81409d93b226e451981ad146d01c603889da8137029433482d304be065411687b32d6a306204cc2e10921025e17082c900b1024e0768a50812327fc5068a0313f60ae418d4087a43655540f2407197861454501406d87920ccc8aa404f808e048440e8c4301220d040528f431b06382a023ca8513be2d841d18b7e80235554785400d800a021c0068bf2801f184c08c400d801a021c0078561000a04740278047157a3024251801116e9011e043811d009e00342b0800500da01c4b9e8047012630440438005001a0cec0bf8c190b4a0752049c005001a021c5a983410ac246cc0bf842d06920cb2023c005010e0474006804f00da01c4008804680e32aac0088a8880db021c02780050b5a2a7a027c2d3049a021c08e800d000a022c60e8617067605fc027968b0bde) (ReplayFast.packedGroup 6 0xf3c007403b84620f1c3488756804b15840dc401b800a4ca4007c11b000a142c0008005014a00942858769001e006c0bf4025807650fc0224023800a01741a6400b8e1e001400582ab0699002e00d83cd00160d94002803321b200d4042808b073a0b22005c01b0e1e51041e683b7000a002c386811b0002009402b85a5201e14bc0cb8efb01c60324011843880af021c2c88aed2d4e306c59d40259ee23eec0cf85a51d12164407196a723d231c47ce401b814a0014368801b1c02015c03f968f004901fe8678128804b091434e870d004a48b202bc01b0da23804122869d014a1c34a2e93312d1e557c162401b8e1e001436880a5011a006c2bb89a68037436436880a5011a0014005870d0036015c30085ef03f60a542d78ae68037001436880a5011a1c3ca2e953523d20bd2007c9a72882235a005c00525021c3c386800f076e02841a9807f17a22f4c371866518360b3c005801b167102863878aea801f0014007870f0da20294050808d014e29c49c58ab4814f001438790c10692045488340a5800a57e2050c3bf15d5023604d934706f5003e126870f008e00e4007407380e6296433581c105e60e948d7808d0e3a5e82020c041018d01de0498063006501d601c85cc80db1714ac2807704e614b429880e301de03a407880d300ea02844c5946f06fa55742968531096a144401a8051224a083c1ed80a5014e06342ed806d184e0b5c0008c2a814f051406f40a59ce63eec8b5918f005e0534224899d02465a341f4917d096e580a050d58504e614b4077807501aa00d41ee94b72249027e80781371f7502767b881a51d25022e0458454813709149d6409995a2412a003c00708f1024e00384868123001c5434067800e019a045c00715a9022600383b0810f001c5ef407f800e2f5203ec007138501ee00389f680e7001c5324071800e2bd2037c00717e901b60038c2880d7001c565406981b64ae2031c007075d018617d802a80bb0174002939b261e1c3cb458061237a01cc9a987b080c35a2cac391bc80bb046c2dc8005261e4caca1f805d00c2001493d932b02ce001c0d78f9501d200d42408ad480c300142dc85c302ce49ec32886451b7e018400285b90afe160c2e1927b0ca64cac1e7837d0cca4e6c987870f00c605aca5a963f2dba0dbc2b785130c86262c1a481f303d20d2c8c5919f10f622345af81ab16a9018e1be837905e60d2489281ff233d018600285b9261e4caca1f82b100bb01741b2900d233e067c77c405d800a4cac1e74055800a4e6a027d00f0ac24022025c007076900ee989943f0ba500a60039682802b001c54e8015153e2a6c014803b151e13b45468a950b5601f201dc007153a005454f8a9b22162a52014c03b000e2a7400a8a9f1536199439188eb11de00a45498a95238e2a3c34f804100c62a62020c20d24b610cc0704029800e010400ac015000a00a200ac015008f00149404015800a0052020ca9f153a221454a403b805200e6003805480532a6c04c8a688037001c371828f067e199434382cf00aa00d41708053129e063c447839d01fa20642f581c900d6279200ac007008100468028f5d030e39a2007c2e1002900360e889b480171c0c0074007800e006c26685990b3600440068029265600e41eb8097138e0edc01d815727f20a8c27e89d30016296c50485d90e061742005c00b0a8500a6003801b099a16642cd801100525a2c0228571000228dc50c8a4d14aa09ac3144029800e003400d84cd0b320044311826b00524fe42d0817f13da011c2dc864a808f01140ae826880530d2433891288037013c003800d00964dfc3619261003602249869581247e0df4370801113a613342e484f309ea561c311826b237a0174014841914fa0884023405d8036001c00680110112012c9bf84cd0bde55541358623261a56044e995b71afd013e006804b26fe1b0c98680070036170c0b386970eca03a43fa958723d6117c3c685888097001c00d804f099a0034025892b0b860224008805d07ae34f41a48671000257fc0538a1880bb003400880070036013c266826b0c460dd4025892b02ce170c04481572d160b647ca81af0b12038c995803924f6271c9e286450ca6085c151828713ca06fc0bc84aa809f006c00680890096560400895552d16107402780a10cb1013e00d80072d16003404485c9068e03c4361926109ed012e00d800d011201a2023c0111786287c32c89ff145e05e427f846f05da1c1431f403b946e002c5d2401b801a004400384cd04d602c2008c11b000e00ec006801b27f20044023804b17862bb44ca8c7116760efc9d3404b97864ca44ca8c7116760edc9d3401b80760044003800d0b224cac0bf8001009e022405182c3099a006a023c00d0b32074c676403b8022001c00682a325021642008c007001a004401d8599008e0a8c32c92810b420b840eb803500ba3d9a023c011001a5dda01dc00d233e0046003800d00224dfc91f859b0d861da49e296f08023001c266800d008e004404493f9014600ec0bf804b26560004161801ba23a013401a801b12a1012e0038047002200ec0bf800d0112028c9fc84cd05c200d400d89510b5201341e58a6c8077003400893f9008e00ec00385a523de2a6c5d38879181d0046023803b000e00340f3817f00960a940b7812121fa0d04008404b808e)))) (q (q (ReplayFast.packedGroup 6 0x12bc07181af00be020c0088809272210fc25985710b7e028c02c91df1ece3eec07d9127041e036c0178571231e3d9c22795dd00d202fc288824d00cd007e010828522790046010801f00ae0114a2082ab0036008c01080251f5e00440cb93911de1007e00f91990ac2464a012c5ef2d160d64257815909d5007e0108167035e038cb4585ef03d61714a8684690036008c038809f07a24f6c0e7800500960b3200dc04f004200e401b801b00ae510404e401b807200842f7968b00464f4c021815911ee51043d88f95004e007c0878feb004a006c02487110099010e01b8039013900de01c80210bde008c25780e304264e4440481af0292059c02d80a3006e566c021405b80424e4401184af00e6016c168804480e7008407181af02ce17249c88213004612bc02b856709960b4409d405b861e109a007c561001d010e80380351ee238647f590011e1e15340218257041e0732022c001001100de4a48ff6804b400404380348047478c397872d004636ec18a8d3e8047008401181a1033e066c68d821319d1008e0108d31034e06a4689821319c10086010872f0e5a0f4443940218046008402284008047008401185b70801008e0108815039e01840108815039e001401d402180424f6c03c4021895e008401180450d460022011c02101220182010c025014612a40108037000a008a01bc025014601d2012c021000a01e40da8023839e02342ae804b006e0de2010c4af00420184045809304f2125c04b809900e6008c33f810104b201f401284a8804704ac15980e50046016a049c08b0f8206d2045c02100c212bc0f680370126022a04bc06300c1024e03081ed006e024cb7583610132025c1598101000d025e07380cf00460f52049d42f04f1008601080918122000c20284a8812315841fa81cf0089023636584048117018c1bc407980720fd2031c005009500de329865d013609141b684d0800b0234031808b006e01e40028349034e00e47ce4037847e022c03180050692023404882130126068401b8fc08127018c046807881230244049903903523a5a049d0d12ea61ec2048c0f50352069c741408d80c60d24002808d085a02449c8806f11490246031808d085a0d2400289232eae00e45b6408d811a022c000814113f102360318349000a1cbc04685610122410c6868013095e2db2048c06306920014045806f005a3b340d28f9c811b018c1a480050116023476381a51f2e004c81e408d80c60d24002872f095e01bc891408b8072018c1a48005224d021611c86a080df0d9439784af00dd018e01c83a500c60214a8f8f9502be1bf2042c3a502e2018e1d2808b2d4e1cbc08084af05ea018c042408b874a0bcc11f92112d4e02e41c6808585ea51849ed86fc80f300e4002858680ef099c8ef81a70486046a030c17f00c1018e03c92b480c3018c03b80931a9a01dc04980610109021e4a6811a810b01dc049904a80ef024c03b80630e2e024c0048087010a004e0ac8012810f01dc0498009010e34bc74684af0116057c2df8d0e8117024c04394e91d19021e04980090336004c0ac815f1d0a34642578d20810b067c0d28f6c80e345540ce8efa80c300245688aa9085a12bc061403b800e00ea014c41f10de3ecc297401d85a6447401a4005800a006e01496970ce2081c63840058002001403b400b85f20182000c00b003602141e6811b00e2021c000877f11724f7a000c001138e002c08d82ef0c6e2c34002801c810f0004576407180e2000601c808702360a3c248811b000243641a6408782360a3c005930f003b015c043801d07ea4d1c17a401d8e5e156420285350dc20d248218c71003a00a42148670810f015c1a640078122001a042c00524c1020606284f11c6901fe1848ea6807f0a2ca13803e80e712bc04c80c300e64e44257837d283215846bd4073a7220df425794190fa101be1c68100804700140114067a6ce096c36b405da2aa3bec0d18fba80af017400d400d801a01f202ac00d006500de047926880330df40378bcb13f21b8c9fd88af00322e8401b8be0803301bc5e583a5002a006420d811a803301bc4fc93fb11721eec45d8781074a00540c08af700aa0cfc122867305e60df41db83db00ce05ac0c981170526072412e864100322f8202ac01506fa0f9c169811a80a705bc5f040479f6e467c0cd900c8077012c019402380164982010c039069900360108023073a0e6c4de89c50e020f0c2d5889b2cee48cc0064023873a00841cb849f13a65a9c860816b076e00ec01180470b5627e2023c39d00422f8452483a11499008e86083b72d4e05ac0238be10e02008a023d0c1076e5a9c0b5926b008e22bc9d7941714b1011e86083b72d4e05ac93984fb27e201cc51d403b884e0c340118be114b2291c25893ae80471d6498e88c12eda2922010c397093e0e744e98385130e0df40058047000a4984b33965b0af60084011800503721d942898555012e43642404021938e3be485e907d052e436401a400f8bba0084144400980f6279401d803913f2014c371800f13ca4cac4f689e9001227ba029c00f13ca0e1402b80390066018c00189f9265601544f689f500a600041e5804d07120eaa02bc9e500770e141de82d713e9003e00789f913ca271c1c2803b115e50a2011c01b0e5a000c040870f00460644a5b8532801f) (q (ReplayFast.packedGroup 4 0x2403281b313a60e9400a400d82fe001e010801b001a066c0d08039000e084c7d3801b001a066c01085ef023600e400980a3000e008c25782132722038c0d7805f1b865a2cacd8045010a003c09d80410c55001e01c801b001a066c0cf8e89004205640d780d32d1617bc1ac8f9527b6004c2dc80a30072006c006819b033e001c02881f71de639fc01a8dfb05fa0a9c227803102a6049476687a7041e4a0a009c039004217bcb45801b001a066c0cf8023002604f447b85c9039e001a009c03900b60032003c0610bde5554002804b000e3a14a6d8ebf27b6004c0ee8e7900fe274a007c427012a014a006c021001a05647ca8027001e046c1698011800a0052007c009004200349ed968b02b217bc1ac801e801b00343e9800d003600842df8fbb03324552006c0110036008c01085ef002e0df400784af01c64e44404959b035e017c0c58025004e096401f800d05fa0404030402780b243ba012cf3f07ba3cd200bc017001f003c04f40178042008c2579391002e007e0f0896a802f008401184af0036038c0d7805f0bde566c40493910022007c0128047087e12cc2e3832d21de3ed41078f6101b6020c0178017049a01a422780ac802f0224025836105fa0a4c00b80bf0f4e114c225844f0f2e46348af829d2c11009600d80210046) (ReplayFast.packedGroup 3 0x1600390d1000a4f1400b40058006003c002911c801f05c401d4003800e43441798003002e0d94289400385e6000c00390d1003616e4397801f2aa2038c404808f048a1bf41498327278a0e94b4894630bfa003a00dc01f0b9e006c86880068037007c2e785c902ce003400385ef2d1653a4234801a803f007c05d800d0ea2001c86880a316d6467c7db8365034e454a00dc01b16d5007e05d800d000e0014866400f80ee046a004c11b00f6002400089f90072003c02a401d805214bc7d5854d22ed006e1b2801780ba23ec76c81a51f4d00560308005007200ea009c00702fe05ac1e193e922aa00742d5806a801f))) (q (ReplayFast.packedGroup 2 0x14005d3db00050016002800d07320042002c00500020032002c015006600341d2800b002a001400c400b800604b400393c502fa023c00b4005800e4f141018012800700343978003000e00b4002836504fa0bd2002c007005a0614001c007249a000c0029551011e002c007934900de00ea007c00300c5) (q (ReplayFast.packedGroup 1 0x1e6c015808f05ea005cb1f815f1f2a0d941ea81712b0a5a2c5f0800f002201b404a84350b9239cc00e859719d500462bf85051a65003e040803c800b) (ReplayFast.packedGroup 0 0x9023600e40058003003e001400680070e5e0004926964b020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34503 : (runProg 6 (evenMask 217) (s34503,get4 s34503 0) p34503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h60 h64 h78 h91 h96 h109 h111 h112 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34503 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R Z7387 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z4817 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1720,Z5542,Z1720,Z1720⟩,⟨Z2658,Z6737,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z176 1),Z3791,(R (R (R Z7487 u16 16) u64 64) u111 111),(R u1 Z176 1)⟩,⟨Z1122,Z5078,Z1122,Z1122⟩,⟨(R Z1919 u109 109),(R Z5757 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2807 53),(R Z6902 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4214,(R Z7696 u64 64),(R u1 Z404 1)⟩,⟨Z1294,(R Z5229 u114 114),Z1294,Z1294⟩,⟨(R u57 Z2100 57),Z6126,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7042,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4598 u114 114),(R Z7833 u46 46),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1502 32),(R Z5396 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2270,Z6442,Z2270,Z2270⟩,⟨Z3339,(R (R Z7198 u16 16) u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7417 u16 16),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z4850 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1782,(R Z5583 u120 120),Z1782,Z1782⟩,⟨(R u60 Z2684 60),(R Z6784 u16 16),(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨Z243,Z3859,(R (R Z7565 u64 64) u111 111),Z243⟩,⟨Z1152,Z5103,Z1152,Z1152⟩,⟨Z1965,(R Z5795 u109 109),Z1965,Z1965⟩,⟨Z2865,(R (R Z6943 u16 16) u111 111),Z2865,Z2865⟩⟩,⟨⟨Z459,(R Z4298 u120 120),(R (R Z7727 u46 46) u111 111),Z459⟩,⟨Z1322,(R Z5291 u109 109),Z1322,Z1322⟩,⟨Z2166,Z6214,Z2166,Z2166⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7079 u16 16) u111 111),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4707,(R (R Z7851 u46 46) u64 64),(R u15 Z721 15)⟩,⟨Z1518,(R (R Z5430 u27 27) u91 91),Z1518,Z1518⟩,⟨Z2412,Z6513,Z2412,Z2412⟩,⟨Z3412,(R Z7253 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3690,(R Z7442 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4871 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),(R (R Z5681 u109 109) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6827,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z304,Z3882,Z7634,Z304⟩,⟨Z1179,(R Z5159 u114 114),Z1179,Z1179⟩,⟨Z1998,(R (R Z5858 u114 114) u120 120),Z1998,Z1998⟩,⟨(R u57 Z2929 57),Z6983,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4361 u27 27) u91 91),(R (R Z7765 u46 46) u64 64),(R Z541 u79 79)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R (R Z5323 u27 27) u91 91) u120 120),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2186,(R Z6290 u64 64),Z2186,Z2186⟩,⟨Z3199,Z7126,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4764 u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1562 32),(R (R Z5464 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2497 112),Z6630,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3467,(R Z7296 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3737,(R Z7466 u16 16),(R u4 Z158 4)⟩,⟨Z1101,(R (R Z4899 u78 78) u120 120),Z1101,Z1101⟩,⟨(R u68 Z1860 68),(R Z5721 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z6865 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4026 u78 78) u114 114),(R Z7663 u46 46),(R u68 Z361 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5207,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2040,Z6040,Z2040,Z2040⟩,⟨Z2946,(R Z7013 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z586 68),(R Z4498 u120 120),Z7806,(R u68 Z586 68)⟩,⟨Z1474,(R Z5359 u120 120),Z1474,Z1474⟩,⟨Z2230,(R Z6342 u16 16),Z2230,Z2230⟩,⟨Z3244,(R (R Z7167 u46 46) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R Z914 u114 114),(R Z4797 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R (R Z5487 u27 27) u91 91) u109 109),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,(R Z7342 u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R (R Z7392 u46 46) u111 111),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R Z4822 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,Z5550,Z1734,Z1734⟩,⟨Z2665,(R Z6744 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z206 65),Z3823,Z7502,(R u65 Z206 65)⟩,⟨Z1126,Z5087,Z1126,Z1126⟩,⟨(R Z1945 u46 46),(R Z5767 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),(R Z6916 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4234,(R Z7708 u46 46),(R u65 Z422 65)⟩,⟨Z1302,Z5234,Z1302,Z1302⟩,⟨(R u121 Z2119 121),Z6150,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3011 57),(R Z7053 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z658,Z4619,(R (R Z7837 u46 46) u111 111),Z658⟩,⟨Z1506,(R Z5408 u120 120),Z1506,Z1506⟩,⟨(R Z2292 u124 124),Z6456,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3353,(R Z7224 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R Z7426 u16 16),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z4855 u78 78) u120 120),Z1023,Z1023⟩,⟨Z1790,Z5661,Z1790,Z1790⟩,⟨(R (R Z2716 u114 114) u124 124),(R (R Z6790 u16 16) u111 111),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z250,Z3864,(R Z7574 u46 46),Z250⟩,⟨Z1157,Z5113,Z1157,Z1157⟩,⟨Z1970,(R Z5812 u120 120),Z1970,Z1970⟩,⟨(R Z2881 u64 64),Z6953,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z466,(R (R Z4314 u27 27) u91 91),(R Z7732 u64 64),Z466⟩,⟨Z1329,Z5305,Z1329,Z1329⟩,⟨Z2173,(R Z6234 u16 16),Z2173,Z2173⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7085,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4729,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1535,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1535,Z1535⟩,⟨(R u15 Z2416 15),(R Z6529 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3418,(R Z7275 u111 111),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3707,(R (R Z7449 u16 16) u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),(R Z5693 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6831,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3886,Z7641,(R Z328 u79 79)⟩,⟨(R u32 Z1184 32),(R (R Z5168 u109 109) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2009,Z5868,Z2009,Z2009⟩,⟨(R u121 Z2933 121),(R Z6989 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,(R (R Z4367 u27 27) u91 91),(R Z7786 u64 64),Z546⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5329,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2191,(R Z6306 u16 16),Z2191,Z2191⟩,⟨Z3205,Z7135,Z3205,Z3205⟩⟩,⟨⟨Z864,(R Z4773 u78 78),Z864,Z864⟩,⟨(R u15 Z1569 15),(R (R Z5471 u27 27) u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z6646,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3491,(R Z7301 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3756,(R Z7472 u16 16),(R u68 Z163 68)⟩,⟨Z1107,(R (R Z5058 u27 27) u91 91),Z1107,Z1107⟩,⟨Z1871,(R Z5727 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2757 53),(R Z6875 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4126,(R Z7677 u64 64),(R u68 Z371 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5212 u27 27) u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2055 u48 48),Z6068,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7021 u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4522 u109 109),(R (R Z7814 u46 46) u64 64),(R u68 Z592 68)⟩,⟨Z1479,(R Z5369 u120 120),Z1479,Z1479⟩,⟨(R Z2238 u111 111),Z6358,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3260 u111 111),(R Z7172 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z930,(R (R (R Z4802 u27 27) u78 78) u91 91),Z930,Z930⟩,⟨Z1659,(R (R (R Z5498 u27 27) u91 91) u114 114),Z1659,Z1659⟩,⟨Z2581,(R (R Z6706 u64 64) u111 111),Z2581,Z2581⟩,⟨Z3550,(R Z7350 u111 111),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7397 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4840 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1743,Z5558,Z1743,Z1743⟩,⟨Z2670,(R Z6760 u46 46),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R Z7511 u64 64),(R u65 Z213 65)⟩,⟨Z1130,(R (R Z5092 u27 27) u91 91),Z1130,Z1130⟩,⟨Z1952,(R Z5779 u120 120),Z1952,Z1952⟩,⟨(R u53 Z2821 53),Z6930,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4247,(R Z7714 u46 46),(R u65 Z430 65)⟩,⟨Z1311,(R Z5264 u120 120),Z1311,Z1311⟩,⟨Z2136,(R Z6166 u64 64),Z2136,Z2136⟩,⟨(R u121 Z3039 121),(R Z7068 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4647 u109 109),(R Z7842 u64 64),(R (R Z674 u16 16) u46 46)⟩,⟨Z1510,(R (R Z5420 u27 27) u91 91),Z1510,Z1510⟩,⟨(R Z2319 u46 46),Z6471,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3372,Z7239,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,(R (R Z7431 u16 16) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4860 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1803,Z5667,Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z6800,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3874,Z7586,(R Z275 u78 78)⟩,⟨Z1162,Z5136,Z1162,Z1162⟩,⟨Z1974,(R (R (R Z5824 u109 109) u114 114) u120 120),Z1974,Z1974⟩,⟨(R u57 Z2914 57),Z6965,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4330 u27 27) u91 91),Z7754,(R Z487 u78 78)⟩,⟨Z1334,(R (R Z5313 u27 27) u91 91),Z1334,Z1334⟩,⟨Z2177,Z6260,Z2177,Z2177⟩,⟨Z3158,Z7112,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5453 u27 27) u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u15 Z2420 15),(R Z6558 u111 111),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3428,Z7285,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3719,(R Z7455 u16 16),(R u4 Z145 4)⟩,⟨Z1081,(R (R Z4882 u78 78) u109 109),Z1081,Z1081⟩,⟨(R u4 Z1837 4),(R Z5704 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z6844 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z3982 u78 78),Z7646,(R Z333 u79 79)⟩,⟨Z1192,(R Z5182 u114 114),Z1192,Z1192⟩,⟨(R Z2024 u111 111),Z6002,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2938 121),(R Z6997 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4398 u114 114),(R Z7792 u46 46),(R u4 Z560 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5338,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2207,(R Z6316 u16 16),Z2207,Z2207⟩,⟨Z3209,(R Z7148 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z882,(R Z4783 u78 78),Z882,Z882⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5476 u27 27) u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6662 u111 111),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3503,(R Z7305 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,(R Z7477 u16 16),(R u68 Z167 68)⟩,⟨Z1114,Z5064,Z1114,Z1114⟩,⟨(R u53 Z1887 53),(R (R Z5739 u114 114) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2761 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4151,(R Z7683 u46 46),(R u68 Z378 68)⟩,⟨(R Z1256 u27 27),(R (R Z5217 u27 27) u91 91),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u112 Z2065 112),(R Z6090 u111 111),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2954 57),(R Z7028 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z608,Z4550,(R Z7822 u64 64),Z608⟩,⟨Z1487,(R Z5378 u120 120),Z1487,Z1487⟩,⟨Z2242,Z6394,Z2242,Z2242⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7187 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z950,(R (R (R (R Z4807 u27 27) u78 78) u91 91) u114 114),Z950,Z950⟩,⟨(R u65 Z1694 65),(R (R (R Z5504 u27 27) u91 91) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6722,Z2623,Z2623⟩,⟨Z3560,(R Z7361 u64 64),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7405 u16 16),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R Z4845 u78 78) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1762 u114 114),(R Z5565 u109 109),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2678,(R Z6778 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z225,Z3837,(R Z7521 u64 64),Z225⟩,⟨Z1137,(R (R Z5097 u27 27) u91 91),Z1137,Z1137⟩,⟨Z1961,(R (R Z5790 u109 109) u114 114),Z1961,Z1961⟩,⟨(R u117 Z2845 117),(R Z6936 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z446,Z4266,(R Z7722 u64 64),Z446⟩,⟨Z1316,(R (R Z5286 u109 109) u114 114),Z1316,Z1316⟩,⟨(R Z2157 u46 46),Z6196,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3072 60),(R Z7073 u16 16),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4690 u114 114),(R (R Z7847 u64 64) u111 111),(R u15 Z717 15)⟩,⟨(R u32 Z1514 32),(R (R (R Z5425 u27 27) u91 91) u114 114),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u112 Z2386 112),Z6486,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R Z7245 u111 111),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,(R Z7435 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1044,(R Z4866 u78 78),Z1044,Z1044⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z6819,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3878,(R Z7601 u46 46),(R Z280 u78 78)⟩,⟨Z1172,(R Z5149 u109 109),Z1172,Z1172⟩,⟨Z1982,(R (R Z5833 u109 109) u120 120),Z1982,Z1982⟩,⟨(R u57 Z2921 57),Z6976,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,(R (R (R Z4339 u27 27) u91 91) u109 109),(R Z7759 u46 46),Z493⟩,⟨Z1338,(R (R Z5318 u27 27) u91 91),Z1338,Z1338⟩,⟨Z2182,(R Z6278 u46 46),Z2182,Z2182⟩,⟨(R (R Z3182 u46 46) u64 64),Z7118,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4758 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1555 32),(R (R (R Z5458 u27 27) u91 91) u114 114),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2493 112),(R Z6588 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3455,(R Z7290 u111 111),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,(R (R Z7460 u16 16) u64 64),(R u4 Z154 4)⟩,⟨Z1090,(R (R Z4893 u78 78) u114 114),Z1090,Z1090⟩,⟨(R u68 Z1853 68),Z5716,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z6855 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3994 u78 78),Z7650,(R u4 Z341 4)⟩,⟨Z1205,(R (R Z5193 u27 27) u91 91),Z1205,Z1205⟩,⟨(R Z2028 u111 111),(R Z6018 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2942 121),(R Z7008 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4478,Z7797,(R u68 Z577 68)⟩,⟨Z1470,Z5354,Z1470,Z1470⟩,⟨Z2219,(R Z6330 u16 16),Z2219,Z2219⟩,⟨(R Z3234 u64 64),(R Z7162 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z895,(R Z4789 u78 78),Z895,Z895⟩,⟨(R u32 Z1608 32),(R (R (R (R Z5482 u27 27) u91 91) u109 109) u114 114),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6678 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3528,Z7333,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3784,(R (R (R Z7483 u16 16) u46 46) u111 111),(R u68 Z171 68)⟩,⟨Z1118,Z5072,Z1118,Z1118⟩,⟨(R u117 Z1903 117),(R Z5749 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z6891,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4190,Z7688,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5223,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z6110 u16 16),Z2083,Z2083⟩,⟨(R u121 Z2979 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4574 u120 120),(R (R Z7827 u46 46) u111 111),(R u15 Z615 15)⟩,⟨Z1498,(R Z5384 u114 114),Z1498,Z1498⟩,⟨(R u60 Z2256 60),Z6422,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3327,(R Z7193 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4812 u27 27) u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1706,(R Z5526 u114 114),Z1706,Z1706⟩,⟨Z2646,(R Z6728 u111 111),Z2646,Z2646⟩,⟨Z3568,(R Z7373 u46 46),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R Z7388 u46 46),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R (R Z4818 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1724,(R Z5543 u109 109),Z1724,Z1724⟩,⟨Z2659,Z6738,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z180 1),Z3801,(R (R Z7488 u16 16) u64 64),(R u1 Z180 1)⟩,⟨Z1123,(R Z5080 u109 109),Z1123,Z1123⟩,⟨Z1924,Z5760,Z1924,Z1924⟩,⟨(R u53 Z2808 53),Z6906,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4218,(R Z7701 u46 46),(R u65 Z415 65)⟩,⟨Z1296,Z5230,Z1296,Z1296⟩,⟨(R u57 Z2102 57),Z6130,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7043,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4604,(R Z7834 u111 111),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1503 32),(R Z5403 u114 114),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u112 Z2273 112),(R Z6446 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3341,(R (R Z7199 u16 16) u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7423 u16 16),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1787,Z5586,Z1787,Z1787⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6787 u16 16),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z244,Z3860,(R Z7566 u64 64),Z244⟩,⟨Z1153,Z5105,Z1153,Z1153⟩,⟨Z1966,(R Z5802 u114 114),Z1966,Z1966⟩,⟨Z2866,(R Z6944 u16 16),Z2866,Z2866⟩⟩,⟨⟨Z461,Z4306,(R Z7728 u46 46),Z461⟩,⟨Z1325,(R Z5298 u114 114),Z1325,Z1325⟩,⟨Z2167,(R Z6218 u46 46),Z2167,Z2167⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7080 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4714 u120 120),(R (R Z7852 u64 64) u111 111),(R u15 Z722 15)⟩,⟨Z1519,(R (R Z5443 u27 27) u91 91),Z1519,Z1519⟩,⟨Z2413,Z6515,Z2413,Z2413⟩,⟨Z3413,(R Z7256 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3691,(R (R Z7443 u16 16) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4872 u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),(R (R Z5683 u109 109) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z6828 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z311,Z3883,Z7635,Z311⟩,⟨Z1180,(R Z5161 u120 120),Z1180,Z1180⟩,⟨Z2000,(R (R Z5859 u114 114) u120 120),Z2000,Z2000⟩,⟨(R u121 Z2930 121),Z6985,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4362 u27 27) u91 91),(R (R Z7767 u64 64) u111 111),(R Z543 u91 91)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z5325 u27 27) u91 91),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2187,(R Z6294 u16 16),Z2187,Z2187⟩,⟨Z3200,(R Z7127 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z845 65),(R Z4766 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u112 Z2498 112),Z6634,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3483,(R Z7297 u16 16),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3738,(R (R Z7467 u16 16) u64 64),(R u68 Z160 68)⟩,⟨Z1103,(R (R Z4900 u78 78) u120 120),Z1103,Z1103⟩,⟨(R u68 Z1862 68),Z5723,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),(R Z6870 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4034 u78 78) u120 120),(R Z7666 u64 64),(R u68 Z365 68)⟩,⟨(R Z1231 u120 120),(R (R Z5208 u27 27) u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2042,(R Z6042 u16 16),Z2042,Z2042⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7015 u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z587 68),Z4506,Z7810,(R u68 Z587 68)⟩,⟨Z1475,Z5362,Z1475,Z1475⟩,⟨Z2235,(R (R Z6346 u16 16) u64 64),Z2235,Z2235⟩,⟨Z3246,(R Z7168 u46 46),Z3246,Z3246⟩⟩,⟨⟨(R Z915 u114 114),(R Z4798 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R Z5494 u27 27) u91 91) u114 114),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6697 u46 46) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3536,Z7343,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R Z7393 u46 46),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z4824 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R Z5551 u109 109),Z1735,Z1735⟩,⟨Z2666,(R Z6747 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),Z3826,Z7506,(R u65 Z207 65)⟩,⟨Z1127,(R (R Z5088 u27 27) u91 91),Z1127,Z1127⟩,⟨(R Z1948 u46 46),(R Z5774 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6917 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4238 u120 120),(R Z7711 u64 64),(R u65 Z424 65)⟩,⟨Z1305,(R Z5254 u120 120),Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R Z6154 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),Z7057,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z660,(R (R Z4626 u109 109) u114 114),(R (R Z7839 u46 46) u64 64),Z660⟩,⟨Z1507,(R Z5414 u120 120),Z1507,Z1507⟩,⟨Z2310,Z6466,Z2310,Z2310⟩,⟨Z3355,Z7228,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7428 u16 16),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4857 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6791 u16 16),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z251,Z3866,Z7576,Z251⟩,⟨Z1158,Z5114,Z1158,Z1158⟩,⟨Z1971,(R Z5813 u120 120),Z1971,Z1971⟩,⟨(R Z2883 u64 64),(R Z6955 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z469,(R (R Z4315 u27 27) u91 91),(R Z7744 u46 46),Z469⟩,⟨Z1330,(R Z5308 u120 120),Z1330,Z1330⟩,⟨Z2174,(R Z6236 u16 16),Z2174,Z2174⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7091 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z4730,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨Z1544,(R (R (R Z5448 u27 27) u91 91) u114 114),Z1544,Z1544⟩,⟨(R u15 Z2417 15),(R Z6530 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3420,(R Z7277 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3710,(R (R Z7450 u16 16) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4878 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R Z5697 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z6833,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3943 u109 109),(R Z7642 u64 64),(R Z329 u79 79)⟩,⟨Z1186,(R Z5170 u109 109),Z1186,Z1186⟩,⟨Z2010,(R Z5871 u120 120),Z2010,Z2010⟩,⟨(R u121 Z2934 121),Z6990,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4379,(R Z7787 u46 46),(R u4 Z548 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5330,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2194,(R Z6310 u16 16),Z2194,Z2194⟩,⟨Z3206,(R Z7136 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z873,(R (R Z4776 u78 78) u109 109),Z873,Z873⟩,⟨(R u15 Z1573 15),(R (R Z5472 u27 27) u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6650 u64 64),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3493,(R Z7302 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R (R Z7473 u16 16) u64 64),(R u68 Z164 68)⟩,⟨Z1108,Z5061,Z1108,Z1108⟩,⟨(R u53 Z1874 53),(R (R Z5728 u109 109) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),(R Z6877 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4129 u27 27) u91 91),(R Z7678 u46 46),(R u68 Z372 68)⟩,⟨Z1235,(R (R Z5213 u27 27) u91 91),Z1235,Z1235⟩,⟨(R Z2056 u48 48),Z6077,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2951 57),(R Z7023 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,(R Z4530 u114 114),(R (R Z7816 u64 64) u111 111),Z599⟩,⟨Z1481,Z5373,Z1481,Z1481⟩,⟨Z2239,Z6362,Z2239,Z2239⟩,⟨(R Z3261 u111 111),(R Z7173 u16 16),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4803 u27 27) u78 78) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u1 Z1663 1),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z6710 u64 64),Z2582,Z2582⟩,⟨Z3553,(R Z7352 u64 64),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7399 u16 16),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z4841 u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1749,(R (R Z5560 u109 109) u114 114),Z1749,Z1749⟩,⟨(R u60 Z2671 60),(R Z6763 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u65 Z214 65),Z3830,Z7512,(R u65 Z214 65)⟩,⟨Z1132,(R (R Z5093 u27 27) u91 91),Z1132,Z1132⟩,⟨Z1954,Z5782,Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R Z6931 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4250,(R Z7715 u111 111),(R u65 Z431 65)⟩,⟨Z1313,Z5266,Z1313,Z1313⟩,⟨Z2138,Z6172,Z2138,Z2138⟩,⟨(R u60 Z3060 60),(R Z7070 u16 16),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4674 u114 114),(R (R Z7843 u46 46) u111 111),(R (R Z675 u16 16) u46 46)⟩,⟨(R u32 Z1511 32),(R (R Z5421 u27 27) u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2320 u46 46),(R Z6477 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,Z7241,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,(R Z7432 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z4862 u78 78) u114 114),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1808,(R Z5668 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R Z6803 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3875,(R Z7587 u64 64),(R Z276 u78 78)⟩,⟨Z1163,Z5137,Z1163,Z1163⟩,⟨Z1975,(R (R Z5827 u109 109) u114 114),Z1975,Z1975⟩,⟨(R u57 Z2917 57),(R Z6967 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4334 u27 27) u91 91),(R Z7755 u46 46),(R Z488 u78 78)⟩,⟨Z1335,(R (R Z5315 u27 27) u91 91),Z1335,Z1335⟩,⟨Z2178,Z6266,Z2178,Z2178⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7114 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4754 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1551 u78 78),(R (R Z5454 u27 27) u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2421 15),Z6562,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3451,(R Z7286 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3722,(R (R Z7457 u16 16) u46 46),(R u4 Z147 4)⟩,⟨Z1082,(R (R Z4889 u78 78) u114 114),Z1082,Z1082⟩,⟨(R u4 Z1838 4),Z5707,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z6845 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,(R Z3984 u78 78),Z7647,Z334⟩,⟨(R u32 Z1197 32),(R Z5183 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2025 u111 111),Z6006,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2939 121),(R Z7000 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4403,(R (R Z7793 u46 46) u64 64),(R u4 Z561 4)⟩,⟨Z1447,Z5339,Z1447,Z1447⟩,⟨Z2210,(R Z6318 u16 16),Z2210,Z2210⟩,⟨Z3211,Z7150,Z3211,Z3211⟩⟩,⟨⟨Z885,(R (R (R Z4784 u27 27) u78 78) u91 91),Z885,Z885⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5477 u27 27) u91 91) u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u112 Z2506 112),Z6666,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3505,(R (R Z7306 u16 16) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R (R Z7478 u16 16) u64 64),(R u68 Z168 68)⟩,⟨Z1115,(R Z5065 u109 109),Z1115,Z1115⟩,⟨(R u53 Z1888 53),(R Z5743 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2762 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4166 u114 114),(R (R Z7684 u46 46) u64 64),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2067 112),Z6094,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2955 57),(R Z7030 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z609,Z4551,(R Z7824 u111 111),Z609⟩,⟨Z1495,Z5380,Z1495,Z1495⟩,⟨(R u60 Z2245 60),(R Z6398 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3317,(R Z7190 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z956,(R (R (R Z4808 u27 27) u78 78) u91 91),Z956,Z956⟩,⟨(R u65 Z1698 65),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6724,Z2634,Z2634⟩,⟨Z3563,(R Z7366 u46 46),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R Z7406 u16 16),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z4847 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1763 u114 114),(R Z5572 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u60 Z2680 60),(R Z6781 u16 16),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨Z228,Z3841,(R Z7528 u111 111),Z228⟩,⟨Z1146,(R (R (R Z5098 u27 27) u91 91) u120 120),Z1146,Z1146⟩,⟨Z1962,(R Z5791 u109 109),Z1962,Z1962⟩,⟨(R u117 Z2846 117),(R Z6937 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z447,Z4275,(R Z7723 u46 46),Z447⟩,⟨Z1317,(R Z5287 u109 109),Z1317,Z1317⟩,⟨(R Z2159 u46 46),Z6200,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7076 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4692 u114 114),(R Z7848 u64 64),(R u15 Z718 15)⟩,⟨(R u32 Z1515 32),(R (R Z5426 u27 27) u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2388 112),(R Z6490 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3380,Z7246,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,(R Z7438 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4867 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,(R Z5676 u120 120),Z1816,Z1816⟩,⟨(R u53 Z2729 53),Z6823,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,Z3879,(R Z7604 u64 64),Z281⟩,⟨Z1176,(R Z5153 u120 120),Z1176,Z1176⟩,⟨Z1984,(R (R Z5834 u109 109) u120 120),Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R Z6978 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4346 u27 27) u91 91) u114 114),(R Z7762 u64 64),(R Z517 u27 27)⟩,⟨Z1339,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1339,Z1339⟩,⟨Z2183,(R Z6280 u46 46),Z2183,Z2183⟩,⟨Z3196,Z7119,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z828 1),(R Z4759 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R (R Z5460 u27 27) u91 91) u120 120),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 Z2494 112),(R Z6592 u111 111),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3456,(R (R Z7291 u64 64) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3732,(R Z7462 u16 16),(R u4 Z155 4)⟩,⟨Z1093,(R (R Z4894 u78 78) u120 120),Z1093,Z1093⟩,⟨(R u68 Z1854 68),(R Z5717 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),Z6858,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4002 u78 78),(R Z7651 u64 64),(R u4 Z346 4)⟩,⟨Z1209,Z5198,Z1209,Z1209⟩,⟨(R Z2029 u111 111),Z6022,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2943 121),Z7009,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4482 u109 109),(R Z7800 u111 111),(R u68 Z580 68)⟩,⟨Z1471,(R Z5355 u109 109),Z1471,Z1471⟩,⟨Z2223,(R (R Z6334 u16 16) u46 46),Z2223,Z2223⟩,⟨(R Z3235 u64 64),(R Z7163 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z901,(R (R Z4791 u78 78) u109 109),Z901,Z901⟩,⟨(R u32 Z1611 32),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6686 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3530,Z7334,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3786,(R (R Z7484 u16 16) u46 46),(R u68 Z172 68)⟩,⟨Z1119,(R (R Z5073 u27 27) u91 91),Z1119,Z1119⟩,⟨(R u117 Z1907 117),Z5752,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),Z6895,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4194 u27 27) u91 91),Z7689,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5224,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z6114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2982 121),(R (R Z7035 u64 64) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4586,(R (R Z7829 u46 46) u64 64),(R (R Z646 u78 78) u79 79)⟩,⟨Z1499,(R Z5386 u120 120),Z1499,Z1499⟩,⟨(R u60 Z2258 60),Z6425,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3331,(R Z7195 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R Z968 u91 91),(R Z4814 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1712,(R Z5528 u120 120),Z1712,Z1712⟩,⟨Z2647,(R Z6730 u64 64),Z2647,Z2647⟩,⟨Z3570,(R Z7379 u46 46),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R Z7389 u111 111),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R (R Z4820 u78 78) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,(R Z5545 u114 114),Z1726,Z1726⟩,⟨Z2660,Z6740,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z181 1),Z3803,Z7499,(R u1 Z181 1)⟩,⟨Z1124,(R Z5084 u120 120),Z1124,Z1124⟩,⟨Z1928,(R (R Z5762 u109 109) u114 114),Z1928,Z1928⟩,⟨(R u53 Z2809 53),Z6907,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4222 u109 109),(R Z7702 u111 111),(R u65 Z418 65)⟩,⟨Z1299,(R Z5231 u120 120),Z1299,Z1299⟩,⟨(R u121 Z2112 121),Z6142,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7049 u46 46),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4606 u120 120),Z7835,(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1504 32),(R (R Z5404 u114 114) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2279 112),Z6450,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3351,(R Z7200 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7424 u16 16),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R Z4853 u78 78) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1788,Z5654,Z1788,Z1788⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6788 u16 16),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z248,Z3861,Z7567,Z248⟩,⟨Z1154,(R Z5107 u109 109),Z1154,Z1154⟩,⟨Z1968,(R (R Z5803 u114 114) u120 120),Z1968,Z1968⟩,⟨Z2878,(R (R Z6945 u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨Z462,Z4309,(R (R Z7729 u46 46) u64 64),Z462⟩,⟨Z1326,(R Z5301 u114 114),Z1326,Z1326⟩,⟨Z2169,(R Z6222 u111 111),Z2169,Z2169⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7081 u16 16) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4718 u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1531,(R (R Z5444 u27 27) u91 91),Z1531,Z1531⟩,⟨(R u15 Z2414 15),(R Z6518 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3415,(R Z7261 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3692,(R Z7444 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4874 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),(R Z5685 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6829,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z317,Z3884,Z7637,Z317⟩,⟨Z1181,Z5163,Z1181,Z1181⟩,⟨Z2001,(R Z5864 u120 120),Z2001,Z2001⟩,⟨(R u121 Z2931 121),Z6986,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4363 u27 27) u91 91),(R Z7768 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z5326 u27 27) u91 91),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2188,(R Z6298 u16 16),Z2188,Z2188⟩,⟨Z3203,(R Z7133 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z851 65),(R Z4767 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1567 15),(R (R (R Z5467 u27 27) u91 91) u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 Z2499 112),(R Z6638 u46 46),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3488,(R Z7298 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3739,(R Z7468 u16 16),(R u68 Z161 68)⟩,⟨Z1104,(R Z4903 u78 78),Z1104,Z1104⟩,⟨(R u68 Z1863 68),Z5724,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),(R Z6873 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4047 u78 78),(R Z7669 u46 46),(R u68 Z366 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5210 u27 27) u91 91),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2046,Z6050,Z2046,Z2046⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7017,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z589 68),Z4518,(R (R Z7812 u46 46) u111 111),(R u68 Z589 68)⟩,⟨Z1476,Z5363,Z1476,Z1476⟩,⟨(R Z2236 u111 111),Z6350,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3258 u111 111),(R (R Z7169 u46 46) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z916 u114 114),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R (R (R Z5495 u27 27) u91 91) u114 114) u120 120),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2573,(R (R Z6698 u46 46) u64 64),Z2573,Z2573⟩,⟨Z3538,Z7344,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R (R Z7394 u46 46) u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z4825 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1736,(R Z5553 u114 114),Z1736,Z1736⟩,⟨Z2667,(R Z6749 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R Z7509 u111 111),(R u65 Z208 65)⟩,⟨Z1128,(R (R Z5090 u27 27) u91 91),Z1128,Z1128⟩,⟨(R Z1949 u46 46),(R (R Z5775 u114 114) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),Z6922,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4245,Z7712,(R u65 Z427 65)⟩,⟨Z1308,Z5259,Z1308,Z1308⟩,⟨(R u121 Z2125 121),(R Z6158 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3036 121),(R Z7064 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z669,(R (R Z4634 u109 109) u120 120),(R Z7840 u111 111),Z669⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨(R Z2316 u46 46),Z6469,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3357,(R Z7234 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R Z7429 u16 16),Z35⟩,⟨(R u53 Z1032 53),(R Z4858 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1799,(R Z5664 u109 109),Z1799,Z1799⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z6792 u16 16) u64 64),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z264,Z3868,(R Z7577 u64 64),Z264⟩,⟨Z1160,(R Z5130 u109 109),Z1160,Z1160⟩,⟨Z1972,Z5816,Z1972,Z1972⟩,⟨(R Z2884 u64 64),(R Z6958 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z476,(R (R Z4322 u27 27) u91 91),(R Z7747 u64 64),Z476⟩,⟨Z1331,(R Z5309 u120 120),Z1331,Z1331⟩,⟨Z2175,Z6246,Z2175,Z2175⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7107,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4731,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5450 u27 27) u91 91) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2418,Z6550,Z2418,Z2418⟩,⟨Z3422,(R Z7282 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,(R Z7451 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1076,Z1076⟩,⟨(R u4 Z1834 4),Z5700,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R Z6835 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z330,(R Z3977 u78 78),Z7644,Z330⟩,⟨Z1189,(R Z5171 u109 109),Z1189,Z1189⟩,⟨Z2016,Z5947,Z2016,Z2016⟩,⟨(R u121 Z2936 121),(R Z6991 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4382,(R Z7790 u64 64),(R u4 Z554 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5332 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2196,(R Z6312 u16 16),Z2196,Z2196⟩,⟨Z3207,(R Z7141 u46 46),Z3207,Z3207⟩⟩,⟨⟨Z877,(R (R Z4780 u78 78) u120 120),Z877,Z877⟩,⟨Z1594,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1594,Z1594⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6654,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3495,(R (R Z7303 u16 16) u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R (R Z7475 u16 16) u46 46),(R u68 Z165 68)⟩,⟨Z1110,Z5062,Z1110,Z1110⟩,⟨(R u53 Z1879 53),(R Z5730 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R (R Z6878 u46 46) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4130 u27 27) u91 91),(R Z7681 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2058 112),Z6078,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2952 57),(R Z7026 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4538 u120 120),(R Z7817 u64 64),(R u15 Z602 15)⟩,⟨Z1484,(R Z5374 u109 109),Z1484,Z1484⟩,⟨(R Z2240 u111 111),(R Z6386 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3263 u111 111),Z7178,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1689 65),(R (R Z5501 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z6716 u16 16),Z2585,Z2585⟩,⟨Z3557,Z7353,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7400 u16 16),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z4843 u78 78) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1760,(R (R Z5562 u109 109) u120 120),Z1760,Z1760⟩,⟨Z2672,(R Z6764 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z218 65),Z3833,(R Z7518 u46 46),(R u65 Z218 65)⟩,⟨Z1134,(R (R (R Z5094 u27 27) u91 91) u109 109),Z1134,Z1134⟩,⟨Z1957,(R Z5785 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2843 117),(R Z6934 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,(R (R Z4254 u27 27) u91 91),(R Z7719 u46 46),Z436⟩,⟨Z1314,(R Z5281 u120 120),Z1314,Z1314⟩,⟨Z2140,(R Z6174 u16 16),Z2140,Z2140⟩,⟨(R u60 Z3061 60),(R Z7071 u16 16),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4678 u114 114) u120 120),(R Z7844 u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u32 Z1512 32),(R (R Z5422 u27 27) u91 91),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2321,(R Z6478 u46 46),Z2321,Z2321⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3680,(R (R Z7433 u16 16) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4863 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1813,Z5671,Z1813,Z1813⟩,⟨(R u53 Z2726 53),Z6812,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z277,Z3876,(R Z7593 u46 46),Z277⟩,⟨Z1164,Z5139,Z1164,Z1164⟩,⟨Z1976,(R (R Z5828 u109 109) u120 120),Z1976,Z1976⟩,⟨(R u57 Z2918 57),(R Z6970 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4337 u27 27) u91 91) u109 109),(R Z7756 u111 111),(R Z491 u78 78)⟩,⟨Z1336,(R (R Z5316 u27 27) u91 91),Z1336,Z1336⟩,⟨Z2179,Z6270,Z2179,Z2179⟩,⟨(R Z3180 u64 64),(R Z7115 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4756 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5455 u27 27) u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2491 112),(R Z6566 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3452,(R (R Z7287 u46 46) u111 111),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R (R Z7458 u16 16) u111 111),(R u4 Z152 4)⟩,⟨Z1087,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1087,Z1087⟩,⟨(R u68 Z1848 68),Z5708,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z6847 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3987 u78 78),(R Z7648 u46 46),(R u4 Z335 4)⟩,⟨(R u32 Z1200 32),(R Z5188 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2026,Z6010,Z2026,Z2026⟩,⟨(R u121 Z2940 121),Z7001,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4406 u120 120),(R (R Z7795 u64 64) u111 111),(R u4 Z566 4)⟩,⟨Z1450,Z5352,Z1450,Z1450⟩,⟨Z2215,(R Z6322 u16 16),Z2215,Z2215⟩,⟨(R Z3232 u64 64),(R Z7154 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z887,(R Z4785 u78 78),Z887,Z887⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5479 u27 27) u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2507,(R Z6670 u64 64),Z2507,Z2507⟩,⟨Z3517,(R Z7316 u46 46),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3782,(R (R Z7480 u16 16) u111 111),(R u68 Z169 68)⟩,⟨Z1116,(R Z5069 u120 120),Z1116,Z1116⟩,⟨(R u53 Z1891 53),Z5746,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2763 53),(R Z6883 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z384,(R Z4174 u120 120),(R (R Z7686 u64 64) u111 111),Z384⟩,⟨(R u121 Z1270 121),(R (R Z5220 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2071 112),(R Z6098 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2956 57),(R (R Z7031 u46 46) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4566 u114 114),Z7825,(R u15 Z612 15)⟩,⟨Z1496,Z5381,Z1496,Z1496⟩,⟨(R u60 Z2250 60),Z6402,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3319,(R Z7191 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1700 65),(R (R Z5508 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6725,Z2635,Z2635⟩,⟨Z3564,(R Z7367 u111 111),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R Z7409 u16 16),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z4848 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1764 u114 114),(R Z5576 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u60 Z2681 60),(R Z6782 u16 16),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨Z237,Z3854,(R Z7530 u64 64),Z237⟩,⟨Z1150,(R (R Z5100 u27 27) u91 91),Z1150,Z1150⟩,⟨Z1963,(R (R Z5792 u109 109) u120 120),Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R Z6940 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z452,(R Z4290 u114 114),(R Z7724 u111 111),Z452⟩,⟨Z1319,(R (R Z5288 u109 109) u120 120),Z1319,Z1319⟩,⟨(R Z2161 u46 46),Z6206,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7077 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4694 u120 120),(R (R Z7849 u46 46) u111 111),(R u15 Z719 15)⟩,⟨(R u32 Z1516 32),(R (R (R Z5427 u27 27) u91 91) u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2391,(R Z6492 u64 64),Z2391,Z2391⟩,⟨Z3382,(R Z7247 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,(R (R Z7440 u16 16) u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,Z5678,Z1817,Z1817⟩,⟨(R u53 Z2731 53),(R Z6825 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3880,(R (R Z7629 u46 46) u64 64),(R u15 Z290 15)⟩,⟨Z1177,Z5156,Z1177,Z1177⟩,⟨Z1986,(R Z5837 u109 109),Z1986,Z1986⟩,⟨(R u57 Z2927 57),(R Z6981 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z523,(R (R Z4350 u27 27) u91 91),(R (R Z7763 u46 46) u111 111),Z523⟩,⟨Z1340,(R (R (R Z5321 u27 27) u91 91) u114 114),Z1340,Z1340⟩,⟨Z2184,(R Z6282 u111 111),Z2184,Z2184⟩,⟨Z3197,(R Z7124 u46 46),Z3197,Z3197⟩⟩,⟨⟨Z833,(R (R Z4760 u78 78) u109 109),Z833,Z833⟩,⟨(R u32 Z1557 32),(R (R Z5462 u27 27) u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2495 112),(R Z6614 u46 46),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3458,(R Z7292 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3733,(R (R Z7464 u16 16) u46 46),(R u4 Z156 4)⟩,⟨Z1098,(R Z4896 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1857 68),(R Z5719 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R Z6859 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4008 u78 78),(R Z7656 u46 46),(R u4 Z347 4)⟩,⟨Z1211,(R Z5200 u109 109),Z1211,Z1211⟩,⟨Z2030,(R Z6026 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z7010,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4490 u114 114),Z7803,(R u68 Z581 68)⟩,⟨Z1472,(R Z5357 u114 114),Z1472,Z1472⟩,⟨Z2224,(R (R Z6338 u16 16) u111 111),Z2224,Z2224⟩,⟨Z3237,(R Z7164 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z911,(R (R Z4793 u78 78) u114 114),Z911,Z911⟩,⟨(R u32 Z1617 32),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6690 u46 46) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3531,(R Z7339 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3787,(R (R (R Z7485 u16 16) u46 46) u64 64),(R u68 Z173 68)⟩,⟨Z1120,Z5074,Z1120,Z1120⟩,⟨(R u117 Z1909 117),(R Z5755 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6897 u46 46),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z395 1),Z4206,Z7692,(R u1 Z395 1)⟩,⟨Z1288,Z5226,Z1288,Z1288⟩,⟨(R u57 Z2089 57),Z6118,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7036 u64 64),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4587,(R (R Z7831 u64 64) u111 111),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1500,(R (R Z5391 u109 109) u114 114),Z1500,Z1500⟩,⟨(R Z2264 u48 48),Z6430,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3333,(R Z7196 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R Z969 u91 91),(R Z4815 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1714,Z5531,Z1714,Z1714⟩,⟨Z2648,(R Z6733 u16 16),Z2648,Z2648⟩,⟨Z3589,(R Z7384 u46 46),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7391 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4821 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,(R Z5547 u120 120),Z1729,Z1729⟩,⟨Z2661,Z6742,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7501,(R u65 Z202 65)⟩,⟨Z1125,Z5086,Z1125,Z1125⟩,⟨Z1937,(R (R Z5764 u109 109) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2810 53),(R Z6913 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4230 u114 114),(R Z7704 u64 64),(R u65 Z421 65)⟩,⟨Z1300,Z5233,Z1300,Z1300⟩,⟨(R u121 Z2117 121),Z6146,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3010 57),(R Z7052 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z657,Z4618,(R Z7836 u64 64),Z657⟩,⟨Z1505,(R Z5407 u114 114),Z1505,Z1505⟩,⟨(R u112 Z2281 112),Z6454,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3352,(R (R Z7201 u16 16) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7425 u16 16),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4854 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,(R Z5659 u120 120),Z1789,Z1789⟩,⟨(R (R Z2715 u114 114) u120 120),(R (R Z6789 u16 16) u46 46),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z249,Z3862,Z7568,Z249⟩,⟨Z1155,(R Z5111 u120 120),Z1155,Z1155⟩,⟨Z1969,(R Z5807 u120 120),Z1969,Z1969⟩,⟨(R Z2880 u64 64),Z6949,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z464,Z4311,(R (R Z7731 u64 64) u111 111),Z464⟩,⟨Z1328,(R Z5302 u114 114),Z1328,Z1328⟩,⟨Z2171,(R Z6230 u64 64),Z2171,Z2171⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7083,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4719 u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1533,(R (R Z5445 u27 27) u91 91),Z1533,Z1533⟩,⟨Z2415,Z6526,Z2415,Z2415⟩,⟨Z3417,(R Z7264 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3696,(R Z7447 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4875 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),(R Z5686 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6830,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z323,Z3885,(R Z7639 u46 46),Z323⟩,⟨Z1182,Z5164,Z1182,Z1182⟩,⟨Z2003,(R Z5865 u120 120),Z2003,Z2003⟩,⟨(R u121 Z2932 121),(R Z6988 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4366 u27 27) u91 91),(R Z7781 u64 64),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5328,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2189,(R Z6302 u16 16),Z2189,Z2189⟩,⟨Z3204,(R Z7134 u111 111),Z3204,Z3204⟩⟩,⟨⟨Z859,(R (R (R Z4769 u27 27) u78 78) u91 91),Z859,Z859⟩,⟨Z1568,(R (R (R Z5469 u27 27) u91 91) u120 120),Z1568,Z1568⟩,⟨(R u112 Z2500 112),(R Z6642 u111 111),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3489,(R Z7299 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3741,(R (R Z7471 u16 16) u111 111),(R u68 Z162 68)⟩,⟨Z1105,Z5057,Z1105,Z1105⟩,⟨(R u68 Z1864 68),(R (R Z5726 u109 109) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),(R Z6874 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4122,(R Z7674 u46 46),(R u68 Z367 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5211 u27 27) u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2052 u48 48),Z6054,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7018 u46 46),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u68 Z590 68),Z4520,(R Z7813 u46 46),(R u68 Z590 68)⟩,⟨Z1478,Z5368,Z1478,Z1478⟩,⟨(R Z2237 u111 111),Z6354,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3259,(R (R Z7171 u64 64) u111 111),Z3259,Z3259⟩⟩,⟨⟨Z917,(R (R (R Z4801 u27 27) u78 78) u91 91),Z917,Z917⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R (R Z5497 u27 27) u91 91) u114 114),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2576,(R Z6702 u111 111),Z2576,Z2576⟩,⟨Z3540,(R Z7349 u46 46),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R (R Z7396 u64 64) u111 111),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R Z4839 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1738,(R Z5555 u120 120),Z1738,Z1738⟩,⟨(R u60 Z2668 60),Z6754,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,Z7510,(R u65 Z212 65)⟩,⟨Z1129,(R (R Z5091 u27 27) u91 91),Z1129,Z1129⟩,⟨Z1951,(R Z5778 u114 114),Z1951,Z1951⟩,⟨(R u53 Z2820 53),(R Z6928 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4246,Z7713,(R u65 Z428 65)⟩,⟨Z1310,Z5263,Z1310,Z1310⟩,⟨(R Z2131 u109 109),Z6162,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3037 121),(R Z7067 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z673 u16 16),(R Z4642 u109 109),(R (R Z7841 u64 64) u111 111),(R Z673 u16 16)⟩,⟨Z1509,(R (R Z5419 u27 27) u91 91),Z1509,Z1509⟩,⟨(R Z2318 u46 46),Z6470,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3359,(R Z7237 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3674,(R (R Z7430 u16 16) u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4859 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1802,(R Z5666 u114 114),Z1802,Z1802⟩,⟨(R u53 Z2721 53),Z6796,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z270,Z3873,(R Z7584 u46 46),Z270⟩,⟨Z1161,(R Z5134 u120 120),Z1161,Z1161⟩,⟨Z1973,(R (R Z5823 u109 109) u114 114),Z1973,Z1973⟩,⟨(R Z2885 u64 64),Z6964,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z482,(R (R Z4326 u27 27) u91 91),(R Z7753 u64 64),Z482⟩,⟨Z1333,Z5312,Z1333,Z1333⟩,⟨Z2176,Z6256,Z2176,Z2176⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7108,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4752 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5452 u27 27) u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u15 Z2419 15),(R Z6554 u46 46),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3425,(R Z7284 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3715,(R (R Z7452 u16 16) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1077,(R (R Z4881 u78 78) u109 109),Z1077,Z1077⟩,⟨(R u4 Z1836 4),Z5701,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z6838 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z3979 u78 78),Z7645,(R Z332 u79 79)⟩,⟨(R u32 Z1191 32),(R (R Z5179 u114 114) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2022,(R Z5970 u16 16),Z2022,Z2022⟩,⟨(R u121 Z2937 121),Z6995,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4387,(R (R Z7791 u46 46) u111 111),(R u4 Z555 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5334 u114 114),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2198,(R Z6314 u16 16),Z2198,Z2198⟩,⟨Z3208,(R Z7144 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z879,(R Z4782 u78 78),Z879,Z879⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z5475 u27 27) u91 91) u114 114),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6658 u46 46),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3498,(R (R Z7304 u16 16) u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,(R (R Z7476 u16 16) u111 111),(R u68 Z166 68)⟩,⟨Z1113,Z5063,Z1113,Z1113⟩,⟨(R u53 Z1885 53),(R Z5731 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R Z6879 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4131 u27 27) u91 91),(R (R Z7682 u46 46) u111 111),(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5216 u27 27) u91 91) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2061 112),(R Z6086 u46 46),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2953 57),(R Z7027 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z603 15),Z4546,(R Z7819 u46 46),(R u15 Z603 15)⟩,⟨Z1485,(R Z5376 u114 114),Z1485,Z1485⟩,⟨(R Z2241 u111 111),(R Z6390 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u112 Z3293 112),(R Z7184 u46 46),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1692 65),(R (R Z5502 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6719,Z2613,Z2613⟩,⟨Z3559,(R Z7358 u46 46),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7401 u16 16),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4844 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1761 u114 114),(R Z5564 u109 109),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u60 Z2677 60),(R Z6775 u46 46),(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u65 Z219 65),Z3835,Z7520,(R u65 Z219 65)⟩,⟨Z1135,(R (R (R Z5096 u27 27) u91 91) u114 114),Z1135,Z1135⟩,⟨Z1959,Z5788,Z1959,Z1959⟩,⟨(R u117 Z2844 117),(R Z6935 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,Z4258,(R Z7720 u111 111),Z440⟩,⟨Z1315,Z5283,Z1315,Z1315⟩,⟨Z2151,Z6182,Z2151,Z2151⟩,⟨(R u60 Z3062 60),(R Z7072 u16 16),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4686 u114 114),(R (R Z7845 u46 46) u64 64),(R u15 Z716 15)⟩,⟨(R u32 Z1513 32),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2385 112),(R Z6482 u111 111),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3376,(R Z7244 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,(R Z7434 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4864 u78 78) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1814,(R Z5672 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2727 53),Z6818,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3877,(R Z7596 u64 64),(R Z279 u78 78)⟩,⟨Z1169,Z5147,Z1169,Z1169⟩,⟨Z1977,(R Z5830 u109 109),Z1977,Z1977⟩,⟨(R u57 Z2920 57),Z6972,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4338 u27 27) u91 91) u109 109),(R Z7758 u64 64),(R Z492 u78 78)⟩,⟨Z1337,(R (R Z5317 u27 27) u91 91),Z1337,Z1337⟩,⟨Z2180,Z6274,Z2180,Z2180⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7117 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4757 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1553,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1553,Z1553⟩,⟨(R u112 Z2492 112),(R Z6568 u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3454,(R (R Z7289 u46 46) u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,(R Z7459 u16 16),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z4892 u78 78) u114 114),Z1088,Z1088⟩,⟨(R u68 Z1851 68),(R Z5713 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R Z6852 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7649 u111 111),(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),(R Z5189 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2027 u111 111),(R Z6014 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2941 121),(R Z7005 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4470,(R Z7796 u64 64),(R u68 Z574 68)⟩,⟨Z1469,Z5353,Z1469,Z1469⟩,⟨Z2217,(R Z6326 u16 16),Z2217,Z2217⟩,⟨(R Z3233 u64 64),(R Z7159 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z890,(R Z4787 u78 78),Z890,Z890⟩,⟨(R u32 Z1607 32),(R (R Z5480 u27 27) u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6674 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,Z7330,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3783,(R (R Z7482 u16 16) u64 64),(R u68 Z170 68)⟩,⟨Z1117,Z5071,Z1117,Z1117⟩,⟨(R u117 Z1900 117),(R Z5748 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),(R Z6886 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z387,Z4182,(R Z7687 u64 64),Z387⟩,⟨(R u121 Z1271 121),(R (R Z5221 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2079 u120 120),(R Z6100 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2978 121),(R Z7032 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4567 u114 114),(R Z7826 u64 64),(R u15 Z614 15)⟩,⟨Z1497,(R Z5382 u109 109),Z1497,Z1497⟩,⟨(R u60 Z2252 60),Z6418,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3323,(R Z7192 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z966,(R (R (R Z4811 u27 27) u78 78) u91 91),Z966,Z966⟩,⟨(R u65 Z1703 65),(R Z5524 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R Z6727 u46 46),Z2645,Z2645⟩,⟨Z3566,(R Z7369 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7411 u16 16),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z4849 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,(R Z5582 u120 120),Z1765,Z1765⟩,⟨(R u60 Z2683 60),(R Z6783 u16 16),(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨Z242,Z3858,(R (R Z7563 u46 46) u64 64),Z242⟩,⟨Z1151,(R (R Z5101 u27 27) u91 91),Z1151,Z1151⟩,⟨Z1964,(R Z5794 u109 109),Z1964,Z1964⟩,⟨(R u117 Z2848 117),(R (R Z6942 u16 16) u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z453,(R Z4291 u114 114),(R Z7726 u64 64),Z453⟩,⟨Z1320,(R Z5290 u109 109),Z1320,Z1320⟩,⟨Z2164,Z6210,Z2164,Z2164⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7078 u16 16) u46 46),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4702,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u15 Z720 15)⟩,⟨Z1517,(R (R Z5429 u27 27) u91 91),Z1517,Z1517⟩,⟨(R (R Z2399 u78 78) u109 109),Z6494,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3385,Z7251,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R (R Z7441 u16 16) u111 111),Z88⟩,⟨(R u117 Z1058 117),(R (R Z4870 u78 78) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z5679,Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z6826 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3881,Z7633,(R u15 Z301 15)⟩,⟨Z1178,(R Z5157 u109 109),Z1178,Z1178⟩,⟨Z1995,(R Z5856 u114 114),Z1995,Z1995⟩,⟨(R u57 Z2928 57),Z6982,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4354 u27 27) u91 91) u120 120),(R Z7764 u46 46),(R (R Z540 u79 79) u91 91)⟩,⟨Z1394,(R (R Z5322 u27 27) u91 91),Z1394,Z1394⟩,⟨Z2185,(R Z6284 u111 111),Z2185,Z2185⟩,⟨Z3198,(R Z7125 u111 111),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z840 65),(R Z4763 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5463 u27 27) u91 91),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2496 112),(R Z6626 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3460,(R Z7295 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3735,(R (R Z7465 u16 16) u111 111),(R u4 Z157 4)⟩,⟨Z1100,(R Z4897 u78 78),Z1100,Z1100⟩,⟨(R u68 Z1859 68),Z5720,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),Z6861,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4013 u78 78),(R Z7659 u64 64),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R Z5204 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2033,Z6034,Z2033,Z2033⟩,⟨(R u121 Z2945 121),(R Z7012 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4494,(R Z7805 u111 111),(R u68 Z583 68)⟩,⟨Z1473,Z5358,Z1473,Z1473⟩,⟨Z2225,(R (R Z6340 u16 16) u111 111),Z2225,Z2225⟩,⟨Z3242,(R Z7166 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4795 u78 78) u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z5486 u27 27) u91 91) u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6692 u46 46) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3533,Z7341,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3789,(R (R Z7486 u16 16) u111 111),(R u68 Z174 68)⟩,⟨Z1121,Z5076,Z1121,Z1121⟩,⟨(R u117 Z1913 117),Z5756,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,(R Z6900 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z401 1),Z4210,(R Z7693 u46 46),(R u1 Z401 1)⟩,⟨Z1290,(R Z5227 u109 109),Z1290,Z1290⟩,⟨(R u57 Z2095 57),Z6122,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,(R Z7038 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4590 u109 109),(R Z7832 u64 64),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1501 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2269 112),(R Z6434 u46 46),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3337,(R Z7197 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z970,(R Z4816 u78 78),Z970,Z970⟩,⟨Z1718,(R Z5536 u114 114),Z1718,Z1718⟩,⟨Z2649,Z6734,Z2649,Z2649⟩,⟨Z3591,(R Z7385 u111 111),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34503 ok34503)
