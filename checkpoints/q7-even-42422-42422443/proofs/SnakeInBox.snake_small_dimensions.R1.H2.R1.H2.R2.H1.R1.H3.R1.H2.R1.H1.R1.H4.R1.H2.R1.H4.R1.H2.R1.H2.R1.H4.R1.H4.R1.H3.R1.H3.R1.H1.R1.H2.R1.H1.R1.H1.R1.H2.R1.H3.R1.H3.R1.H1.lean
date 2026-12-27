import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29649 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159246352389) (lf 14765309990) (lf 90117)) (node (lf 1335331) (lf 1144050653250650140) (lf 1335331) (lf 1335331)) (node (lf 44535523106831) (lf 1135019264605536332) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 103363488743436) (lf 958547) (lf 958547))) (node (node (lf 1384601) (lf 95666437521454) (lf 1818686) (lf 1384601)) (node (lf 33538393350157) (lf 117653515960364) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798002144061571270) (lf 1022408384407977998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933496) (lf 9529966606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7674638256168252850316) (lf 1144016568389681157) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11584834533905444192282) (lf 139649654702126) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709890961617) (lf 1130506871569350692) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 7969714098252183502870) (lf 3227927) (lf 3227927))) (node (node (lf 837756402512576650) (lf 126450682658844) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 118210990497987) (lf 1144052852273938484) (lf 118210990497987) (lf 118210990497987)) (node (lf 893003) (lf 124809469624400) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 96767761055776) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 102263641554972) (lf 108863462883376) (lf 1335431)) (node (lf 125355399856260) (lf 9150368773764572102686) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 1026938369496236110) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 14765096972) (lf 2023635) (lf 2023635))) (node (node (lf 13624270987) (lf 425989) (lf 14765654096) (lf 13624270987)) (node (lf 97318524510375) (lf 102259816349740) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564384969) (lf 1130506870495608852) (lf 14564384969) (lf 14564384969)) (node (lf 1139548161054703836) (lf 6936669407425293664276) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 83417800140907063963435012) (lf 138546787237893) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 9298122879135705120814) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280644) (lf 1022425978204897318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 936831191234363414) (lf 3277089) (lf 3277089))) (node (node (lf 10478020867438799962124) (lf 138546787024924) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7047094345) (lf 14362001486) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 16846225512) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1613957) (lf 136348368306204) (lf 999913478834225208) (lf 1613957)) (node (lf 7046766631) (lf 139648580960286) (lf 7046766631) (lf 7046766631)) (node (lf 14564237461) (lf 9371981935014948159574) (lf 14564237461) (lf 14564237461)) (node (lf 16712114405) (lf 990876589946519566) (lf 16712114405) (lf 16712114405))) (node (node (lf 81604190059559036492267526) (lf 136347495333895) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702697) (lf 1026938369496236076) (lf 11879702697) (lf 11879702697)) (node (lf 23220338762) (lf 1130506870629826582) (lf 23220338762) (lf 23220338762)) (node (lf 1148555360443678942) (lf 990888684977258516) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 963857191877664902) (lf 1035953267547095140) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12617973936) (lf 102259816349748) (lf 12617973936) (lf 12617973936)) (node (lf 131407277777095) (lf 16845766704) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227961) (lf 720660606935629850) (lf 3227961) (lf 3227961))) (node (node (lf 88521357615247) (lf 1135009369000722460) (lf 88521357615247) (lf 88521357615247)) (node (lf 647243) (lf 136354743648356) (lf 647243) (lf 647243)) (node (lf 2072813) (lf 666609714825691148) (lf 2072813) (lf 2072813)) (node (lf 3391851) (lf 828752495550857252) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598033) (lf 1105964) (lf 14765490236) (lf 598033)) (node (lf 15637881001) (lf 9150548917749667250206) (lf 15637881001) (lf 15637881001)) (node (lf 122610110882003) (lf 1022413881831981068) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 7969741115451901263886) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731789) (lf 16644104312) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 11677368366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1144037465621446814) (lf 1022407286104293408) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260685) (lf 9932619796) (lf 3260685) (lf 3260685))) (node (node (lf 14563877015) (lf 86864371630108) (lf 14563877015) (lf 14563877015)) (node (lf 11953940559313576148996) (lf 136347495546932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 15235252284) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 114359544709146) (lf 3293509) (lf 3293509))) (node (node (lf 18144022470681) (lf 1008923970718318620) (lf 18144022470681) (lf 18144022470681)) (node (lf 121509793849485) (lf 1116994970222968890) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7674566187574735667212) (lf 16040911023) (lf 16040911023)) (node (lf 3219847) (lf 990888686185218086) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 8925839388) (lf 8560118009296671146032) (lf 155659)) (node (lf 12013838499) (lf 10603560990) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 9298122895628379537484) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 120955674804236) (lf 974899) (lf 974899))) (node (node (lf 1138699) (lf 837765192095219717) (lf 108864805060676) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 139646432870444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798002144061472918) (lf 1022431474152505358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121530463204868280) (lf 114358739402766) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1812127763) (lf 1035940073407561804) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 8264979110216524578862) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764496) (lf 1022425978070679588) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162395) (lf 738672806421889046) (lf 3162395) (lf 3162395))) (node (node (lf 102264984453258) (lf 11677319196) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466154191170060422) (lf 123157785346106) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 124809335472216) (lf 909355) (lf 909355)) (node (lf 3490135) (lf 846764695037116448) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 8926117916) (lf 122060556075056) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 837756396002246686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 1144031961552699470) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 990873291411587086) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 112155286732805) (lf 127557845188696) (lf 1155085)) (node (lf 131403519221903) (lf 1116994970222805036) (lf 131403519221903) (lf 131403519221903)) (node (lf 136904298930391) (lf 1022435872601735188) (lf 136904298930391) (lf 136904298930391)) (node (lf 9335178535360133824700) (lf 84672327663636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268876947) (lf 1008923973201428566) (lf 10268876947) (lf 10268876947)) (node (lf 68723570745373) (lf 9150620984139798331438) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132901) (lf 1044959919260631078) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375405) (lf 107762206408726) (lf 3375405) (lf 3375405))) (node (node (lf 18144022454295) (lf 639004) (lf 18144022454295) (lf 18144022454295)) (node (lf 14564270279) (lf 16643981390) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 6493893502061884063756) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 114359947362336) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 139646903238684) (lf 1044956072177893432) (lf 581639)) (node (lf 3825606697) (lf 9371783745845017919518) (lf 3825606697) (lf 3825606697)) (node (lf 16443482261) (lf 9298194964217533874272) (lf 16443482261) (lf 16443482261)) (node (lf 2007269) (lf 6493974567954688507918) (lf 2007269) (lf 2007269))) (node (node (lf 96217938927759) (lf 139647037456436) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450129) (lf 1144031961552699436) (lf 1450129) (lf 1450129)) (node (lf 190221015138330) (lf 124809469149206) (lf 190221015138330) (lf 190221015138330)) (node (lf 3416479) (lf 990893083023835156) (lf 3416479) (lf 3416479))) (node (node (lf 2214797335) (lf 1135032459483644004) (lf 2214797335) (lf 2214797335)) (node (lf 103366442483872) (lf 1116994970222805044) (lf 103366442483872) (lf 103366442483872)) (node (lf 131407143297191) (lf 1022425979412856888) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 90170288537626) (lf 3391803) (lf 3391803))) (node (node (lf 122606352326799) (lf 1008918473160097820) (lf 122606352326799) (lf 122606352326799)) (node (lf 1679437) (lf 139653412798566) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 675616914080448524) (lf 16980484301) (lf 16980484301)) (node (lf 3539307) (lf 103365099356196) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1106053) (lf 8926117932) (lf 936856480001851454) (lf 1106053)) (node (lf 3020251171) (lf 9372062969021915398174) (lf 3020251171) (lf 3020251171)) (node (lf 135804653084887) (lf 124803965501452) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 7674638246268285353998) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5436088337) (lf 17046741118) (lf 5436088337) (lf 5436088337)) (node (lf 1405189058262794264) (lf 1116988373152989230) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1843297) (lf 1022420480244023328) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 108861583835156) (lf 3244303) (lf 3244303))) (node (node (lf 12416458905) (lf 86866653331484) (lf 12416458905) (lf 12416458905)) (node (lf 13758931139) (lf 1117010363385823284) (lf 13758931139) (lf 13758931139)) (node (lf 16712016103) (lf 15235530814) (lf 16712016103) (lf 16712016103)) (node (lf 3260743) (lf 14899429402) (lf 3260743) (lf 3260743))) (node (node (lf 53328528777233) (lf 1144031961552699420) (lf 53328528777233) (lf 53328528777233)) (node (lf 121510062301325) (lf 8412679170193105797178) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040730801) (lf 738667308863750156) (lf 16040730801) (lf 16040730801)) (node (lf 3441021) (lf 8560118003799113007142) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548883) (lf 95666571690012) (lf 882802288551772208) (lf 548883)) (node (lf 8338730055520019054755) (lf 1116979577059901470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396576851988690042896) (lf 9150611993433217990732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13651122103079349665842) (lf 990899679556829196) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812062219) (lf 95666437734446) (lf 14765555780) (lf 1812062219)) (node (lf 1433647) (lf 14362001452) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 16845488142) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 1044957168870948878) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 1144026464464650316) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 9150503890549486485550) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 1044959919126413348) (lf 827491) (lf 827491)) (node (lf 3440925) (lf 999895884366217238) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 1135002771930857500) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 138550948364346) (lf 4899528773) (lf 4899528773)) (node (lf 13355938164704931299370) (lf 16846094424) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3277145) (lf 891800691847708704) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 123154228576284) (lf 103366441533496) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1134993975837884446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832836819) (lf 1144050653250650190) (lf 14832836819) (lf 14832836819)) (node (lf 2007157) (lf 5903633721598635327502) (lf 2007157) (lf 2007157))) (node (node (lf 81000833945388945089052676) (lf 5234917383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 1117004865827602476) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101272265) (lf 16845537300) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563640382) (lf 7969714097152671875092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517438318590189256710) (lf 1117010364392734806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705583) (lf 13690830900) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 1130506872374657072) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 7969930271034297679894) (lf 3522861) (lf 3522861))) (node (node (lf 34636831121431) (lf 16643981340) (lf 34636831121431) (lf 34636831121431)) (node (lf 15638012101) (lf 126458199326806) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 990869992742436876) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 14899478560) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 1134993975837704197) (lf 972880879511126076) (lf 1630343)) (node (lf 11879653543) (lf 9298077834343338311710) (lf 11879653543) (lf 11879653543)) (node (lf 1098999269854691476) (lf 9372081032898448162936) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147479) (lf 990879888481452046) (lf 8121147479) (lf 8121147479))) (node (node (lf 783705509597364358) (lf 1105998) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824083) (lf 1135032458745249836) (lf 12550824083) (lf 12550824083)) (node (lf 16980353229) (lf 1022405086678351898) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 103364025614356) (lf 3211529) (lf 3211529))) (node (node (lf 3825410069) (lf 1135033558861054054) (lf 3825410069) (lf 3825410069)) (node (lf 13624713411) (lf 963882476215304244) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 15235219512) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 828746997992718362) (lf 3522875) (lf 3522875))) (node (node (lf 122606218043535) (lf 1144026463994478620) (lf 122606218043535) (lf 122606218043535)) (node (lf 12248998395249496195084) (lf 7896125300132025040954) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927727) (lf 693631312589963276) (lf 7449927727) (lf 7449927727)) (node (lf 3506547) (lf 122056797044772) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1646727) (lf 125353251864620) (lf 972886377069330494) (lf 1646727)) (node (lf 12550791339) (lf 95662746484780) (lf 12550791339) (lf 12550791339)) (node (lf 135804250415255) (lf 124809469067276) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 828740400922951694) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879456911) (lf 102259816349701) (lf 11879456911) (lf 11879456911)) (node (lf 136351858360472) (lf 112161863598126) (lf 136351858360472) (lf 136351858360472)) (node (lf 193520556703776) (lf 1022435873407041568) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178773) (lf 14765162516) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1144001175226662940) (lf 1269787) (lf 1269787)) (node (lf 15369609413) (lf 1135030259721961524) (lf 15369609413) (lf 15369609413)) (node (lf 16712016101) (lf 16845930564) (lf 16712016101) (lf 16712016101)) (node (lf 3440973) (lf 90170691190816) (lf 3440973) (lf 3440973))) (node (node (lf 10625756950164750401552) (lf 1035953265466703900) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130305886822541) (lf 9298167921729048674362) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723298000) (lf 792710504392294412) (lf 130857723298000) (lf 130857723298000)) (node (lf 3359103) (lf 882796790993633318) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 1089564) (lf 11811668016) (lf 1335429)) (node (lf 55528894341157) (lf 783713201815928862) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027432081) (lf 9371981929517390020684) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 114358605185036) (lf 2007251) (lf 2007251))) (node (node (lf 11476770955) (lf 1026916381478387758) (lf 14899789894) (lf 11476770955)) (node (lf 34637770711055) (lf 16643981356) (lf 34637770711055) (lf 34637770711055)) (node (lf 12691900403601495359512) (lf 1022407285298987028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 208915598770236) (lf 6789077440436839301140) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12013756563) (lf 123154362794062) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 1135002771931119662) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859779) (lf 1022418281623388198) (lf 1859779) (lf 1859779)) (node (lf 3408159) (lf 846759197478977558) (lf 3408159) (lf 3408159))) (node (node (lf 33537319477269) (lf 123151745187868) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436416069) (lf 123158993305676) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 127558584352872) (lf 1941707) (lf 1941707)) (node (lf 3440987) (lf 122056528609312) (lf 3440987) (lf 3440987)))) (node (node (node (lf 565253) (lf 125353251864604) (lf 122058139222072) (lf 565253)) (node (lf 1384489) (lf 10603839518) (lf 1384489) (lf 1384489)) (node (lf 14832836805) (lf 9298167937122211463254) (lf 14832836805) (lf 14832836805)) (node (lf 8389566565) (lf 990874390923231246) (lf 8389566565) (lf 8389566565))) (node (node (lf 112159649513604) (lf 125351036878855) (lf 112159649513604) (lf 112159649513604)) (node (lf 1450033) (lf 136347495546924) (lf 1450033) (lf 1450033)) (node (lf 16711884953) (lf 1022408384944848918) (lf 16711884953) (lf 16711884953)) (node (lf 1148555360443678942) (lf 90169885884436) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 118208171532435) (lf 1135030260326170720) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685090993) (lf 15435874356) (lf 12685090993) (lf 12685090993)) (node (lf 57731273252903) (lf 1022435874480783408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 122060555862038) (lf 3309873) (lf 3309873))) (node (node (lf 34636696870927) (lf 963872580610506780) (lf 34636696870927) (lf 34636696870927)) (node (lf 8560262142083443769540) (lf 136354475212896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 5903624713299868942348) (lf 8389501005) (lf 8389501005)) (node (lf 3457383) (lf 91270471270436) (lf 3457383) (lf 3457383)))) (node (node (node (lf 139269) (lf 8925904940) (lf 107764756545596) (lf 139269)) (node (lf 12416524453) (lf 1026907583170592798) (lf 12416524453) (lf 12416524453)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 999889286759481358) (lf 17114800375) (lf 17114800375))) (node (node (lf 1140973581) (lf 15301927012) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 1144040757645852716) (lf 33538930286613) (lf 33538930286613)) (node (lf 140202833862815) (lf 1022431474957811738) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326217) (lf 972858889278570516) (lf 3326217) (lf 3326217))) (node (node (lf 5973155865) (lf 1144052852273938437) (lf 5973155865) (lf 5973155865)) (node (lf 1613893) (lf 1144026463994478644) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 1022431477239513148) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178821) (lf 120956614328346) (lf 3178821) (lf 3178821))) (node (node (lf 999887088878043278) (lf 126450682937372) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 121510062301387) (lf 9371864826031473524794) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958119) (lf 84671790792716) (lf 1958119) (lf 1958119)) (node (lf 3424633) (lf 1044956070835716132) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646725) (lf 138547391594540) (lf 122060286918718) (lf 1646725)) (node (lf 837765199679471754) (lf 426028) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804653068487) (lf 1022399588314824718) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238713) (lf 103363622961166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14026940557) (lf 1008908580172857402) (lf 14026940557) (lf 14026940557)) (node (lf 11584834534455804051498) (lf 125356003328046) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025212065) (lf 15235022880) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293461) (lf 999883789738131478) (lf 3293461) (lf 3293461))) (node (node (lf 3959676955) (lf 102258474057756) (lf 3959676955) (lf 3959676955)) (node (lf 98530627489893313900199942) (lf 1117019159478976564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 15235334214) (lf 16712016073) (lf 16712016073)) (node (lf 3440975) (lf 8560036935707285307424) (lf 3440975) (lf 3440975))) (node (node (lf 15100813471) (lf 1117019159478976540) (lf 15100813471) (lf 15100813471)) (node (lf 8707800064226900869260) (lf 9372062984415078187066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130857454665904) (lf 990893082486964236) (lf 130857454665904) (lf 130857454665904)) (node (lf 3473791) (lf 1044926379994890278) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 155653) (lf 86870344319004) (lf 14899527718) (lf 155653)) (node (lf 2617548835) (lf 1144052852273938460) (lf 2617548835) (lf 2617548835)) (node (lf 12322920481182758551622) (lf 1144026463994495052) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958515) (lf 882782497342472204) (lf 958515) (lf 958515))) (node (node (lf 1646745) (lf 95666571739182) (lf 15570108478) (lf 1646745)) (node (lf 59926672416781) (lf 123151745187884) (lf 59926672416781) (lf 59926672416781)) (node (lf 8191327264458147414166) (lf 1022413881966198798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521802424) (lf 107761669537806) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 1144016568994218042) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 7527109347266800336942) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890961569) (lf 124805576114212) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277079) (lf 990879889018322966) (lf 3277079) (lf 3277079))) (node (node (lf 86871821664394) (lf 136347495268380) (lf 86871821664394) (lf 86871821664394)) (node (lf 127008023060679) (lf 112162668904506) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971)) (node (lf 3260753) (lf 7969822190140798730272) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1204363) (lf 112155286536197) (lf 999913478297354288) (lf 1204363)) (node (lf 125355601207428) (lf 9297942726354516951070) (lf 125355601207428) (lf 125355601207428)) (node (lf 712787) (lf 1035945568885194830) (lf 712787) (lf 712787)) (node (lf 2023603) (lf 14899314700) (lf 2023603) (lf 2023603))) (node (node (lf 11476885643) (lf 1089588) (lf 14899871824) (lf 11476885643)) (node (lf 97318524510351) (lf 963872580610506796) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711885015) (lf 124804502372372) (lf 16711885015) (lf 16711885015)) (node (lf 1139548161054703804) (lf 693635710636474388) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10182728842672787832836) (lf 138547391594574) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661785629) (lf 9371909855430677545006) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280612) (lf 1022431475763118118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 120956345892886) (lf 3227943) (lf 3227943))) (node (node (lf 10478020865789331144716) (lf 139646432870428) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7047159881) (lf 15033172046) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 5460875833932270125068) (lf 1958059) (lf 1958059)) (node (lf 3375457) (lf 7969885240535582031904) (lf 3375457) (lf 3375457)))) (node (node (node (lf 122887) (lf 136348502523932) (lf 114361557975096) (lf 122887)) (node (lf 3288670245) (lf 837756397344473118) (lf 3288670245) (lf 3288670245)) (node (lf 16443449493) (lf 9372062999808240975958) (lf 16443449493) (lf 16443449493)) (node (lf 2040053) (lf 999883789201260558) (lf 2040053) (lf 2040053))) (node (node (lf 81605370651179753903570950) (lf 138547391594548) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702673) (lf 1035945568885194796) (lf 11879702673) (lf 11879702673)) (node (lf 23220338714) (lf 1022425977131155478) (lf 23220338714) (lf 23220338714)) (node (lf 3195139) (lf 999895884231999508) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 1117018060839911524) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12617973920) (lf 963872580610506804) (lf 12617973920) (lf 12617973920)) (node (lf 131407277777063) (lf 1022420481854636088) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277113) (lf 990879889286758426) (lf 3277113) (lf 3277113))) (node (node (lf 122606352326811) (lf 1144016568389681180) (lf 122606352326811) (lf 122606352326811)) (node (lf 13758980291) (lf 139653278580836) (lf 13758980291) (lf 13758980291)) (node (lf 1941709) (lf 990873291277369356) (lf 1941709) (lf 1941709)) (node (lf 3441003) (lf 990893084097576996) (lf 3441003) (lf 3441003)))) (node (node (node (lf 335897) (lf 102258474057733) (lf 14899707964) (lf 335897)) (node (lf 8560118009301034123428) (lf 8486529181489698734110) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119311441748167) (lf 1022418279878557708) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 990883187016384526) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473613) (lf 16912449541) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 95662746533934) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 139653010940062) (lf 1022408385615937568) (lf 139653010940062) (lf 139653010940062)) (node (lf 3326221) (lf 990899680093700116) (lf 3326221) (lf 3326221))) (node (node (lf 10805780629) (lf 86864908501020) (lf 10805780629) (lf 10805780629)) (node (lf 11953940561512800755716) (lf 138546787237940) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282196222757233557544) (lf 16845865020) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3342661) (lf 118757591285786) (lf 3342661) (lf 3342661))) (node (node (lf 18144022470673) (lf 1035945568885194780) (lf 18144022470673) (lf 18144022470673)) (node (lf 121510062301381) (lf 1135009369000886330) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718383) (lf 990879888347234316) (lf 17114718383) (lf 17114718383)) (node (lf 3375485) (lf 999895885439959078) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286731) (lf 2953019399) (lf 101166881374256) (lf 286731)) (node (lf 11476983971) (lf 837756396002181150) (lf 11476983971) (lf 11476983971)) (node (lf 53331750412365) (lf 9371909871923351961676) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 122055186432012) (lf 811091) (lf 811091))) (node (node (lf 1006739467) (lf 837765197128482862) (lf 7969930296323065118788) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 12482723884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798001593970114710) (lf 124809334865934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 118756785979406) (lf 2072827) (lf 2072827))) (node (node (lf 10134659219) (lf 1117004866700378188) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450858) (lf 8412553062806469427246) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1013431976714764448) (lf 1022431475628900388) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277083) (lf 90170020102166) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 95662746484764) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035945575462789254) (lf 125356808634426) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811083) (lf 124809469689944) (lf 811083) (lf 811083)) (node (lf 3178841) (lf 990895282852429856) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597587) (lf 9060335644) (lf 14765391920) (lf 1597587)) (node (lf 10847144904496058220550) (lf 918821190502875166) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728659) (lf 1135030259721961550) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 999880490666328078) (lf 1859763) (lf 1859763))) (node (node (lf 24740957888523) (lf 112159112134708) (lf 1818844) (lf 24740957888523)) (node (lf 131403384938639) (lf 1144016568389681196) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709622509721) (lf 124809469132820) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 6789122476433113088020) (lf 2089087) (lf 2089087))) (node (node (lf 83572884127876) (lf 1026938371845161046) (lf 83572884127876) (lf 83572884127876)) (node (lf 16980091067) (lf 9298194936729743179822) (lf 16980091067) (lf 16980091067)) (node (lf 134705812644005) (lf 15235072038) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440941) (lf 7969885235038023893014) (lf 3440941) (lf 3440941))) (node (node (lf 18144022454287) (lf 14362001436) (lf 18144022454287) (lf 18144022454287)) (node (lf 15638012103) (lf 16912449614) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 639588117061419020) (lf 2056363) (lf 2056363)) (node (lf 3375461) (lf 118757993938976) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1171591) (lf 10604306462) (lf 14765457464) (lf 1171591)) (node (lf 7046832169) (lf 918821190637289502) (lf 7046832169) (lf 7046832169)) (node (lf 16443285653) (lf 9298194966416557129828) (lf 16443285653) (lf 16443285653)) (node (lf 2023543) (lf 720654009865863182) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911371) (lf 12483354682) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 1035951066443415596) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 1044959918186889238) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 999900282278576148) (lf 3514795) (lf 3514795))) (node (node (lf 3825410071) (lf 1144039658604183652) (lf 3825410071) (lf 3825410071)) (node (lf 1597507) (lf 1135009369000722484) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1022431476971077688) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440955) (lf 91269800181786) (lf 3440955) (lf 3440955))) (node (node (lf 87421577519247) (lf 1026932871938015260) (lf 87421577519247) (lf 87421577519247)) (node (lf 42336231399437) (lf 138555109113976) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 999881590043754508) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 882795691482005540) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187975) (lf 9060335660) (lf 122058944577598) (lf 1187975)) (node (lf 3959791659) (lf 9372080983420424912926) (lf 3959791659) (lf 3959791659)) (node (lf 122610110881943) (lf 1022425976460066828) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 990888684574605326) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5436219409) (lf 17046757502) (lf 5436219409) (lf 5436219409)) (node (lf 11511308765289616048152) (lf 1135002771930906670) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287299617) (lf 1130506871300915232) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 999913476418306068) (lf 3260687) (lf 3260687))) (node (node (lf 14563942553) (lf 963857187447488540) (lf 14563942553) (lf 14563942553)) (node (lf 15369543875) (lf 1135024762163740724) (lf 15369543875) (lf 15369543875)) (node (lf 15638257865) (lf 1859646) (lf 15638257865) (lf 15638257865)) (node (lf 3293511) (lf 6125057710773940551712) (lf 3293511) (lf 3293511))) (node (node (lf 10625473221738958618640) (lf 1026943867054456860) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 130306155323533) (lf 9150548933142830039098) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906709681) (lf 7231862344203410636812) (lf 15906709681) (lf 15906709681)) (node (lf 3473789) (lf 101166210285606) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8925904924) (lf 120958090723376) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1134993975837818910) (lf 1351717) (lf 1351717)) (node (lf 12396644407632368042000) (lf 9298185946023162839116) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023669) (lf 107761535320076) (lf 2023669) (lf 2023669))) (node (node (lf 2885804043) (lf 963865986829303854) (lf 8560262136579375169606) (lf 2885804043)) (node (lf 34637904994343) (lf 15033172012) (lf 34637904994343) (lf 34637904994343)) (node (lf 66526963769417) (lf 1022399588717477908) (lf 66526963769417) (lf 66526963769417)) (node (lf 208915598835820) (lf 14899331086) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10403111059) (lf 117656670355534) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 963865983540903982) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843875) (lf 15235055652) (lf 843875) (lf 843875)) (node (lf 3473693) (lf 96767089967126) (lf 3473693) (lf 3473693))) (node (node (lf 33537051025429) (lf 426012) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436416071) (lf 139650460008506) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 15235530972) (lf 1958125) (lf 1958125)) (node (lf 3342681) (lf 936836688792502304) (lf 3342681) (lf 3342681)))) (node (node (node (lf 106501) (lf 123151744991239) (lf 882806686598283320) (lf 106501)) (node (lf 1035920284480454790) (lf 1144001175226843166) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564352197) (lf 1144052852273938510) (lf 14564352197) (lf 14564352197)) (node (lf 8389599349) (lf 6124994650483552600078) (lf 8389599349) (lf 8389599349))) (node (node (lf 81000834017446539126980612) (lf 9060335668) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953480082866318) (lf 1144026463994478636) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16711950553) (lf 1022401787874983958) (lf 16711950553) (lf 16711950553)) (node (lf 210015244697662) (lf 990879888884105236) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10256777027746147745798) (lf 1135024762768031830) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823216705567) (lf 639028) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 124806381420592) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457327) (lf 999913476552523798) (lf 3457327) (lf 3457327))) (node (node (lf 34636831121423) (lf 16912449564) (lf 34636831121423) (lf 34636831121423)) (node (lf 14564335817) (lf 136353804124246) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 999877191997177868) (lf 8389501029) (lf 8389501029)) (node (lf 3359079) (lf 127554087092256) (lf 3359079) (lf 3359079)))) (node (node (node (lf 204807) (lf 95666437472300) (lf 122058407657532) (lf 204807)) (node (lf 12416524455) (lf 9371864810638310735902) (lf 12416524455) (lf 12416524455)) (node (lf 1098997070428668052) (lf 1022395190134030348) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800679) (lf 999887087736193038) (lf 8523800679) (lf 8523800679))) (node (node (lf 783713206245908614) (lf 14362386518) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 102266595197074) (lf 1144039658134208556) (lf 102266595197074) (lf 102266595197074)) (node (lf 138553499295948) (lf 1022420479841370138) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227913) (lf 882786895388983316) (lf 3227913) (lf 3227913))) (node (node (lf 5972893717) (lf 1144040757645852677) (lf 5972893717) (lf 5972893717)) (node (lf 13624729795) (lf 1026932871938015284) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 16845832248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309887) (lf 990893083426488346) (lf 3309887) (lf 3309887))) (node (node (lf 720663361889681550) (lf 117653516173340) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12249124497688531386380) (lf 8265060181606887161914) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 990876589812301836) (lf 8523735119) (lf 8523735119)) (node (lf 3252619) (lf 1044925280483262500) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187973) (lf 126450682658821) (lf 122059078811710) (lf 1187973)) (node (lf 11745452171) (lf 963865983540641836) (lf 11745452171) (lf 11745452171)) (node (lf 122609976631495) (lf 1044959917515800588) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456441) (lf 999900281875922958) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14026940559) (lf 102263507501114) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 11677581358) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 124809335013408) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 14899380244) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 95660598984732) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412634141899923931268) (lf 1144037459110920244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 1022435875957178438) (lf 15638241481) (lf 15638241481)) (node (lf 3457357) (lf 6494001599448057430048) (lf 3457357) (lf 3457357))) (node (node (lf 10805829785) (lf 1117018059967332380) (lf 10805829785) (lf 10805829785)) (node (lf 130306960629901) (lf 9371954898024021098554) (lf 130306960629901) (lf 130306960629901)) (node (lf 130857723297968) (lf 990888684440387596) (lf 130857723297968) (lf 130857723297968)) (node (lf 3383707) (lf 936839987327385638) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 1105948) (lf 7969876242132420296752) (lf 1597573)) (node (lf 92370051022980) (lf 7895990176750040891422) (lf 92370051022980) (lf 92370051022980)) (node (lf 15101206729) (lf 9372062994310682837068) (lf 15101206729) (lf 15101206729)) (node (lf 2007219) (lf 999917873928011788) (lf 2007219) (lf 2007219))) (node (node (lf 13624254603) (lf 1035923578652311557) (lf 8560262142076933308496) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 16912449580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103972048137830297584074776) (lf 1022408384810631188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436585663037500) (lf 7969669061156398088212) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14161240211) (lf 125353251864654) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 1144009971320078382) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 1022420480646676518) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 999902481436082198) (lf 3178785) (lf 3178785))) (node (node (lf 33537319477261) (lf 125351036878876) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973286981) (lf 136353133035596) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1859806) (lf 1941675) (lf 1941675)) (node (lf 3473755) (lf 1044923081460006944) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1155205) (lf 125353386082332) (lf 1044936275599540280) (lf 1155205)) (node (lf 2751782949) (lf 123155906297886) (lf 2751782949) (lf 2751782949)) (node (lf 16443482329) (lf 9371954913417183887446) (lf 16443482329) (lf 16443482329)) (node (lf 8389566517) (lf 999881590177972238) (lf 8389566517) (lf 8389566517))) (node (node (lf 112159850864772) (lf 125353386082356) (lf 112159850864772) (lf 112159850864772)) (node (lf 11215841098488869093392) (lf 138546787237932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930377) (lf 1022413882503069718) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204511772910) (lf 747678906165018644) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 711652314142883974) (lf 1135030260460388448) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685090977) (lf 16643981364) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563847118798918) (lf 124809335144496) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 14765178902) (lf 3375413) (lf 3375413))) (node (node (lf 34636696838159) (lf 1008908577555300380) (lf 34636696838159) (lf 34636696838159)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 6051198665889813790732) (lf 8389500973) (lf 8389500973)) (node (lf 3260777) (lf 792723698531827748) (lf 3260777) (lf 3260777)))) (node (node (node (lf 335877) (lf 9060122668) (lf 108864268189756) (lf 335877)) (node (lf 15637749925) (lf 1116979577060179998) (lf 15637749925) (lf 15637749925)) (node (lf 48934106488855) (lf 1022405085738827788) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 90169483231246) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731791) (lf 15436128358) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 1135043453861691436) (lf 31339638464533) (lf 31339638464533)) (node (lf 140202699579551) (lf 1022435873004388378) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178765) (lf 120956211675156) (lf 3178765) (lf 3178765))) (node (node (lf 10268893333) (lf 1144052852743716988) (lf 10268893333) (lf 10268893333)) (node (lf 55530505150531) (lf 117653516173364) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498665) (lf 1130517868296405052) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195205) (lf 122056125956122) (lf 3195205) (lf 3195205))) (node (node (lf 999887088878010510) (lf 136347495546908) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 114912724082829) (lf 963872580610670650) (lf 114912724082829) (lf 114912724082829)) (node (lf 2089199) (lf 6493974566855176880140) (lf 2089199) (lf 2089199)) (node (lf 3449251) (lf 14765293604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253521) (lf 138547525812268) (lf 14899970110) (lf 1253521)) (node (lf 26941055131661) (lf 102258474123308) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976533143) (lf 1022401787338113038) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641107641) (lf 120955809021966) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 11879587985) (lf 11879587985)) (node (lf 11584834534455804051482) (lf 126455514972206) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025179345) (lf 1022408385884373028) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326229) (lf 84672461881366) (lf 3326229) (lf 3326229))) (node (node (lf 85231410240267290920763402) (lf 112155286667292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217785703672605851654) (lf 1135033558256894004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016041) (lf 16845946950) (lf 16712016041) (lf 16712016041)) (node (lf 3457359) (lf 91270202834976) (lf 3457359) (lf 3457359))) (node (node (lf 15100813465) (lf 1135033558256893980) (lf 15100813465) (lf 15100813465)) (node (lf 8707854109071898132620) (lf 9372080998813587701818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 129757943038128) (lf 101164465455116) (lf 129757943038128) (lf 129757943038128)) (node (lf 3506559) (lf 11140579366) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 90119) (lf 86870478536732) (lf 828759092620623920) (lf 90119)) (node (lf 11208532131) (lf 783713199668428830) (lf 11208532131) (lf 11208532131)) (node (lf 12322920481182758551566) (lf 8265105227498765598796) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974947) (lf 936825693676224524) (lf 974947) (lf 974947))) (node (node (lf 1646761) (lf 11678031918) (lf 7674737355146901635140) (lf 1646761)) (node (lf 33538124849165) (lf 125351036878892) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571222) (lf 1022420479036063758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9187586568371679461560) (lf 999907978457432078) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1543675923) (lf 1026932874152804428) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 837765193437495342) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890896033) (lf 137999715647524) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293463) (lf 999887088273063958) (lf 3293463) (lf 3293463))) (node (node (lf 102265185853586) (lf 138546786959388) (lf 102265185853586) (lf 102265185853586)) (node (lf 963880284776317062) (lf 12482887738) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909411) (lf 15235416144) (lf 909411) (lf 909411)) (node (lf 3342673) (lf 8560118000500578123808) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 112159112134684) (lf 114361021104176) (lf 1335435)) (node (lf 1368103) (lf 9371729702649489375262) (lf 1368103) (lf 1368103)) (node (lf 679955) (lf 1117010363385823310) (lf 679955) (lf 679955)) (node (lf 2056419) (lf 666610814337318926) (lf 2056419) (lf 2056419))) (node (node (lf 13624369291) (lf 102258474123269) (lf 14765719640) (lf 13624369291)) (node (lf 97318524477583) (lf 1008908577555300396) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564384921) (lf 1022425976996937748) (lf 14564384921) (lf 14564384921)) (node (lf 1139548161054572732) (lf 990876590349172756) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10182836929063844724740) (lf 138546787237895) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570810925) (lf 8486511175887282241582) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 1022435873809694758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260711) (lf 122055857520662) (lf 3260711) (lf 3260711))) (node (node (lf 10478020867438799912972) (lf 12482723868) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13490512069) (lf 15301640270) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 5903597691702104670220) (lf 1859787) (lf 1859787)) (node (lf 3408225) (lf 108862389141536) (lf 3408225) (lf 3408225)))) (node (node (node (lf 188423) (lf 138547391594524) (lf 118759604551736) (lf 188423)) (node (lf 3825541157) (lf 9150422816960100646942) (lf 3825541157) (lf 3825541157)) (node (lf 16443482309) (lf 9372081014206750490710) (lf 16443482309) (lf 16443482309)) (node (lf 16980549861) (lf 84671925010446) (lf 16980549861) (lf 16980549861))) (node (node (lf 81605370723237347941498886) (lf 138547525812276) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450159) (lf 1117010363385823276) (lf 1450159) (lf 1450159)) (node (lf 23220273178) (lf 1022435872735952918) (lf 23220273178) (lf 23220273178)) (node (lf 3227907) (lf 96766955749396) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 1117018059967332359) (lf 1253401) (lf 1253401)) (node (lf 12617908384) (lf 1008908577555300404) (lf 12617908384) (lf 12617908384)) (node (lf 135805324288167) (lf 124806918291512) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309881) (lf 999887088541499418) (lf 3309881) (lf 3309881))) (node (node (lf 88521357582479) (lf 112155421147164) (lf 88521357582479) (lf 88521357582479)) (node (lf 13758980235) (lf 136354877866086) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 8559955859918876213260) (lf 16980484325) (lf 16980484325)) (node (lf 3457387) (lf 846766894060372004) (lf 3457387) (lf 3457387)))) (node (node (node (lf 598057) (lf 102263507337260) (lf 127555966140476) (lf 598057)) (node (lf 1400875) (lf 9150611968144450551838) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 1022420478901846028) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050661371723990) (lf 999890386271125518) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5435957261) (lf 16912523388) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 963865983540690990) (lf 1515577) (lf 1515577)) (node (lf 1144037465621446814) (lf 1022413883174158368) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162383) (lf 107762072190996) (lf 3162383) (lf 3162383))) (node (node (lf 12416393365) (lf 10603446300) (lf 12416393365) (lf 12416393365)) (node (lf 112713432342723) (lf 139646433083444) (lf 112713432342723) (lf 112713432342723)) (node (lf 15638257893) (lf 124809065988158) (lf 15638257893) (lf 15638257893)) (node (lf 3162439) (lf 122060555894810) (lf 3162439) (lf 3162439))) (node (node (lf 53328528793629) (lf 1117010363385823260) (lf 53328528793629) (lf 53328528793629)) (node (lf 114912724033677) (lf 1144016568389845050) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927441) (lf 87970325725196) (lf 16040927441) (lf 16040927441)) (node (lf 3391869) (lf 8560081975002093977638) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548875) (lf 9060057116) (lf 999902483180912688) (lf 548875)) (node (lf 12013854883) (lf 918821190502809630) (lf 12013854883) (lf 12013854883)) (node (lf 53331750412361) (lf 9371954907919625748556) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 1044912086343729164) (lf 811059) (lf 811059))) (node (node (lf 1812045835) (lf 837765197262700590) (lf 8560226106682844512324) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 13690830892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777753) (lf 1044959917650018318) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 122060555796494) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 1135019265209892940) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486450842) (lf 918829986730311726) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1013431976446263456) (lf 1022435873675477028) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375389) (lf 91269531746326) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 1008901980485435420) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035945575395639430) (lf 126456320278586) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811051) (lf 1044959922616074328) (lf 811051) (lf 811051)) (node (lf 3211609) (lf 103364830920736) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597603) (lf 117656670355484) (lf 14899609648) (lf 1597603)) (node (lf 127005338427555) (lf 86866653511710) (lf 127005338427555) (lf 127005338427555)) (node (lf 14430134467) (lf 1135032458745249870) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 81373390077966) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 5234917381) (lf 15571058792) (lf 42334217805837)) (node (lf 792729753094504590) (lf 963882476215304236) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 136903762043081) (lf 1044959918052671508) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975227967) (lf 6936696429023057936404) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1237015) (lf 1035945568885194757) (lf 1237015) (lf 1237015)) (node (lf 16912982202) (lf 9372080992216517935150) (lf 16912982202) (lf 16912982202)) (node (lf 128108474179749) (lf 16845684774) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 999907978994302998) (lf 3457325) (lf 3457325))) (node (node (lf 34636831121435) (lf 15033171996) (lf 34636831121435) (lf 34636831121435)) (node (lf 14027399365) (lf 17046683726) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 7674485122781442850828) (lf 1663147) (lf 1663147)) (node (lf 3424613) (lf 122060555943968) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 1026907583170199557) (lf 14899675192) (lf 1237127)) (node (lf 7046897705) (lf 7896125284738862252062) (lf 7046897705) (lf 7046897705)) (node (lf 1098999269854691524) (lf 9372081021903331885156) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523817079) (lf 7674566188674247294990) (lf 8523817079) (lf 8523817079))) (node (node (lf 6420178585566483398790) (lf 13691297868) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959857203) (lf 1135030259721961516) (lf 3959857203) (lf 3959857203)) (node (lf 16980386013) (lf 15234940950) (lf 16980386013) (lf 16980386013)) (node (lf 3383707) (lf 101165002326036) (lf 3383707) (lf 3383707))) (node (node (lf 5972893719) (lf 1144039658738401380) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 1144016568389681204) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1022435875017654328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 990888685379911706) (lf 3473723) (lf 3473723))) (node (node (lf 122606218076311) (lf 1117004865827602460) (lf 122606218076311) (lf 122606218076311)) (node (lf 44535388872717) (lf 139654620758136) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 5903651734897633214476) (lf 8523735143) (lf 8523735143)) (node (lf 3482023) (lf 891802890870964260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253511) (lf 123154362794028) (lf 13153894462) (lf 1253511)) (node (lf 3959808043) (lf 11677319212) (lf 3959808043) (lf 3959808043)) (node (lf 135804250415303) (lf 1022431474018287628) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 999895883829346318) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956877) (lf 918836583665713157) (lf 9731956877) (lf 9731956877)) (node (lf 16711622825) (lf 1144009971319865390) (lf 16711622825) (lf 16711622825)) (node (lf 193520556769360) (lf 1022425977802244128) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293455) (lf 114359142055956) (lf 3293455) (lf 3293455))) (node (node (lf 14564139161) (lf 1116979577059786780) (lf 14564139161) (lf 14564139161)) (node (lf 13758963909) (lf 1144031961552699444) (lf 13758963909) (lf 13758963909)) (node (lf 15638257833) (lf 1022425980218163268) (lf 15638257833) (lf 15638257833)) (node (lf 3342663) (lf 6493992592248802672672) (lf 3342663) (lf 3342663))) (node (node (lf 87046200935750735069642768) (lf 1035951066443415580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 130306960629957) (lf 9371909862027747311674) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906513073) (lf 90169349013516) (lf 15906513073) (lf 15906513073)) (node (lf 3506557) (lf 846767993571999782) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 9060122652) (lf 122057602351152) (lf 1138821)) (node (lf 55528357437477) (lf 1144001175226777630) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027432137) (lf 9371972922318135263308) (lf 14027432137) (lf 14027432137)) (node (lf 2056437) (lf 108861046964236) (lf 2056437) (lf 2056437))) (node (node (lf 9597722763) (lf 1008901983103090734) (lf 122060556255302) (lf 9597722763)) (node (lf 26941189316623) (lf 15301640236) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526963769369) (lf 1022401787740766228) (lf 66526963769369) (lf 66526963769369)) (node (lf 1711436585663037500) (lf 127552879132686) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12013723795) (lf 117656804573262) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1008901980485697582) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 16845668388) (lf 1876195) (lf 1876195)) (node (lf 3490077) (lf 828744798969462806) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025421) (lf 102258474123292) (lf 33537051025421) (lf 33537051025421)) (node (lf 5973286983) (lf 13690847308) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1859804) (lf 1941731) (lf 1941731)) (node (lf 3359067) (lf 972865486348337184) (lf 3359067) (lf 3359067)))) (node (node (node (lf 172037) (lf 123154362794012) (lf 891813885987242040) (lf 172037)) (node (lf 1035923583082487942) (lf 102265185058846) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832787653) (lf 8412724221582542372950) (lf 14832787653) (lf 14832787653)) (node (lf 8121131109) (lf 675618013592076302) (lf 8121131109) (lf 8121131109))) (node (node (lf 79174300680324) (lf 125351036878853) (lf 79174300680324) (lf 79174300680324)) (node (lf 1071953480082833550) (lf 117653516173356) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101272217) (lf 1022405086409916438) (lf 15101272217) (lf 15101272217)) (node (lf 210015244632126) (lf 87970862596116) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10256777031044749778950) (lf 1035951068523839584) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 69823216607263) (lf 14362001460) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074083391570215076) (lf 1022425978875985968) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178801) (lf 114359276273686) (lf 3178801) (lf 3178801))) (node (node (lf 17044242358287) (lf 17046683676) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638077641) (lf 138552827412566) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 78074720927756) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 747687702258040868) (lf 3408231) (lf 3408231)))) (node (node (node (lf 335879) (lf 95666571690028) (lf 1044938474622795836) (lf 335879)) (node (lf 15637749927) (lf 963857187447881758) (lf 15637749927) (lf 15637749927)) (node (lf 1098999269451923604) (lf 1022398488668962828) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523800663) (lf 87970459942926) (lf 8523800663) (lf 8523800663))) (node (node (lf 783713206178758790) (lf 15033491552) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538930286643) (lf 1117019159478976556) (lf 33538930286643) (lf 33538930286643)) (node (lf 140202833862871) (lf 1130506870898262042) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 891794094777942036) (lf 3260681) (lf 3260681))) (node (node (lf 3825475609) (lf 1144040758115811430) (lf 3825475609) (lf 3825475609)) (node (lf 14161600707) (lf 1035940071326974004) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 1022424880169648188) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 101165404979226) (lf 3350935) (lf 3350935))) (node (node (lf 8191075032088930599054) (lf 123151745400860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12249124496039062568972) (lf 8412634134196832010298) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 999883789067042828) (lf 8523735087) (lf 8523735087)) (node (lf 3375481) (lf 11006361636) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253509) (lf 126452763508780) (lf 122059749982270) (lf 1253509)) (node (lf 12550758563) (lf 1116988373152940076) (lf 12550758563) (lf 12550758563)) (node (lf 122609976631447) (lf 15234859020) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775325369) (lf 101164599672846) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715085) (lf 102259816349703) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 117659421818926) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025212121) (lf 124809469231136) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227925) (lf 693636810148102166) (lf 3227925) (lf 3227925))) (node (node (lf 2080612379) (lf 3490021404) (lf 2080612379) (lf 2080612379)) (node (lf 1630279) (lf 1035953265466703924) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 124809469542470) (lf 15638241449) (lf 15638241449)) (node (lf 3490125) (lf 6789149504627947126816) (lf 3490125) (lf 3490125))) (node (node (lf 123705863954585) (lf 1135032458745249820) (lf 123705863954585) (lf 123705863954585)) (node (lf 8707854109071898132676) (lf 9150611983537613340730) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469257216176) (lf 96766418878476) (lf 1071986469257216176) (lf 1071986469257216176)) (node (lf 3408255) (lf 120957419634726) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138823) (lf 102258473926661) (lf 107763951239216) (lf 1138823)) (node (lf 1026913085091496068) (lf 8412499010814847860766) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15101206673) (lf 9372081008709192351820) (lf 15101206673) (lf 15101206673)) (node (lf 2056439) (lf 118756651761676) (lf 2056439) (lf 2056439))) (node (node (lf 10403045515) (lf 1135002772535476270) (lf 118761215164496) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 17046683692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12691900407449987383320) (lf 1022418280415428628) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 139104664395965) (lf 82473304375316) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7748434236364146507923) (lf 126450682937349) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064438813) (lf 8265105211006091182126) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 124805710331942) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 103364159832086) (lf 3211553) (lf 3211553))) (node (node (lf 33537050976269) (lf 126450682724380) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028805) (lf 138552156323916) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 2056414) (lf 1958115) (lf 1958115)) (node (lf 3490139) (lf 10737926176) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1220741) (lf 126450682527749) (lf 12348538936) (lf 1220741)) (node (lf 3288670247) (lf 136350046027806) (lf 3288670247) (lf 3288670247)) (node (lf 14832836757) (lf 9298185951520720978006) (lf 14832836757) (lf 14832836757)) (node (lf 7852564533) (lf 82472901722126) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171471) (lf 126450682724357) (lf 1171471) (lf 1171471)) (node (lf 1369121227842846736) (lf 139646433083436) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 136904298930329) (lf 1022418280549646358) (lf 136904298930329) (lf 136904298930329)) (node (lf 140204511772894) (lf 91269397528596) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 7895918115861830975622) (lf 1144037459715145824) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685025441) (lf 17046683700) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563847118798886) (lf 124809469362224) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 14899396630) (lf 3424565) (lf 3424565))) (node (node (lf 10551816850933027127310) (lf 1026922976333217820) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 5302231115) (lf 139653010145376) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 6493920523659648335884) (lf 7315497005) (lf 7315497005)) (node (lf 3309929) (lf 999895885305741348) (lf 3309929) (lf 3309929)))) (node (node (node (lf 204817) (lf 360453) (lf 114361826410556) (lf 204817)) (node (lf 12416589993) (lf 1134993975838097438) (lf 12416589993) (lf 12416589993)) (node (lf 12618104419557713788998) (lf 1022407284762116108) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130775) (lf 747675607630135310) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473615) (lf 15436144742) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 1144050653250650156) (lf 33538661720085) (lf 33538661720085)) (node (lf 139653010940118) (lf 124809469181978) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195149) (lf 122055723302932) (lf 3195149) (lf 3195149))) (node (node (lf 10805780631) (lf 1144052852273938439) (lf 10805780631) (lf 10805780631)) (node (lf 11953832472922519257092) (lf 125351037091892) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500754985) (lf 1022435875286089788) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227973) (lf 10335272986) (lf 3227973) (lf 3227973))) (node (node (lf 999886538786652302) (lf 138546787237916) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 121509793849541) (lf 1008908577555464250) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958063) (lf 6936696424625011425292) (lf 1958063) (lf 1958063)) (node (lf 3506553) (lf 14899511332) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1384593) (lf 139646903238700) (lf 1802302) (lf 1384593)) (node (lf 33538393350181) (lf 112155286732844) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804653068439) (lf 1022405085873045518) (lf 135804653068439) (lf 135804653068439)) (node (lf 136904835801273) (lf 122055320649742) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14027071633) (lf 1026922978682372154) (lf 14027071633) (lf 14027071633)) (node (lf 11584834534455803985946) (lf 136351119769646) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123710025179297) (lf 1022418281489170468) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 6789122477532624715798) (lf 3162391) (lf 3162391))) (node (node (lf 102815008776339) (lf 5234851868) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217821732469624815622) (lf 1135043453861691444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 1022435876628267088) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178833) (lf 792721499508572192) (lf 3178833) (lf 3178833))) (node (node (lf 15100813457) (lf 1144040757645852700) (lf 15100813457) (lf 15100813457)) (node (lf 8707854107422429315212) (lf 963882476215320652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 990895281510252556) (lf 974965) (lf 974965)) (node (lf 3539327) (lf 114360350015526) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548871) (lf 2953019397) (lf 999900284157624368) (lf 548871)) (node (lf 11476967587) (lf 86864908615710) (lf 11476967587) (lf 11476967587)) (node (lf 12322920480632667160590) (lf 9150548943038434689100) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974931) (lf 972854491232059404) (lf 974931) (lf 974931))) (node (node (lf 7379454317793767374980) (lf 11678048302) (lf 7969885260326791331908) (lf 7379454317793767374980)) (node (lf 90671650296583557193433100) (lf 136347495333932) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9076770979996205891734) (lf 1022425976594284558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531562716496056) (lf 108861181181966) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1812111379) (lf 1035940071326973957) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 7896044228741662457902) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622460577) (lf 1022424878559035428) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326231) (lf 87970996813846) (lf 3326231) (lf 3326231))) (node (node (lf 102265185853578) (lf 139646432804892) (lf 102265185853578) (lf 102265185853578)) (node (lf 1035937878814244998) (lf 117660227125306) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909387) (lf 16846028880) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 101165807632416) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 112159246352412) (lf 118759067680816) (lf 1597579)) (node (lf 10846892702916925472774) (lf 10603626526) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1761491) (lf 1135024762163740750) (lf 1761491) (lf 1761491)) (node (lf 2056403) (lf 7969660050658608447502) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 102263507337268) (lf 14899937368) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 1026922976333217836) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709622509769) (lf 1022431474555158548) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548160517701820) (lf 8559982885914686996500) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10182836931263069331460) (lf 139647037456462) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570810909) (lf 9298167915131978907694) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132933) (lf 124809469280294) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 10066837526) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 13690830876) (lf 1302559) (lf 1302559)) (node (lf 14027399367) (lf 15435874382) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 6124958620587021942796) (lf 1859755) (lf 1859755)) (node (lf 3490145) (lf 7969930276531855818784) (lf 3490145) (lf 3490145)))) (node (node (node (lf 319495) (lf 138547525812252) (lf 122060556140600) (lf 319495)) (node (lf 7046766629) (lf 9297996769550045495326) (lf 7046766629) (lf 7046766629)) (node (lf 14832672917) (lf 9371972933313251541088) (lf 14832672917) (lf 14832672917)) (node (lf 2072821) (lf 6125039686479826386958) (lf 2072821) (lf 2072821))) (node (node (lf 87420906365067) (lf 139646903238708) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450153) (lf 1135024762163740716) (lf 1450153) (lf 1450153)) (node (lf 190221015138330) (lf 124809334931478) (lf 190221015138330) (lf 190221015138330)) (node (lf 3260675) (lf 7969822183543728963604) (lf 3260675) (lf 3260675))) (node (node (lf 1677910037) (lf 1135032459349426276) (lf 1677910037) (lf 1677910037)) (node (lf 12349472928) (lf 1026922976333217844) (lf 12349472928) (lf 12349472928)) (node (lf 128108608413863) (lf 1022424879901212728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 87971265249306) (lf 3359035) (lf 3359035))) (node (node (lf 122606352326807) (lf 963882476215304220) (lf 122606352326807) (lf 122606352326807)) (node (lf 112163810721930) (lf 138553901154406) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676941) (lf 81373255860236) (lf 15906676941) (lf 15906676941)) (node (lf 3506539) (lf 999902482375606308) (lf 3506539) (lf 3506539)))) (node (node (node (lf 79791760605869320014184452) (lf 112159112134700) (lf 891820483057057854) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 9298275992726942973982) (lf 3154485291) (lf 3154485291)) (node (lf 122610110881991) (lf 1130506869958737932) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 91268994875406) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 16912539772) (lf 3288604689) (lf 3288604689)) (node (lf 1405154423310975000) (lf 1008901980485484590) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139652943757470) (lf 1022418281220735008) (lf 139652943757470) (lf 139652943757470)) (node (lf 3211535) (lf 999907978860085268) (lf 3211535) (lf 3211535))) (node (node (lf 14563877013) (lf 918821190502694940) (lf 14563877013) (lf 14563877013)) (node (lf 13490495683) (lf 1035945568885194804) (lf 13490495683) (lf 13490495683)) (node (lf 136904835916005) (lf 16846127166) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227975) (lf 14765211674) (lf 3227975) (lf 3227975))) (node (node (lf 53328528793625) (lf 1135024762163740700) (lf 53328528793625) (lf 53328528793625)) (node (lf 130306960662733) (lf 8265105217603160948794) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040927409) (lf 6936714439023520940044) (lf 16040927409) (lf 16040927409)) (node (lf 3416479) (lf 96768163708966) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 95666437472284) (lf 103365904662576) (lf 286739)) (node (lf 12013887651) (lf 86866653446174) (lf 12013887651) (lf 12013887651)) (node (lf 101553310987325458780586000) (lf 8486529206778466173004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 9395748876) (lf 679987) (lf 679987))) (node (node (lf 2885787659) (lf 918829990421299246) (lf 8560262135479863541828) (lf 2885787659)) (node (lf 90673421238059478307602444) (lf 639020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53332287348809) (lf 15234875406) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056379) (lf 14765113358) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 1144026463994478597) (lf 12013707411) (lf 12013707411)) (node (lf 1126003273486385306) (lf 7896125293534955274286) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1013430876934635680) (lf 124809469263908) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391773) (lf 6789194535126662774806) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477275) (lf 1116988373152940060) (lf 33537319477275) (lf 33537319477275)) (node (lf 1646665) (lf 136351925076026) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 15235481688) (lf 614443) (lf 614443)) (node (lf 3227993) (lf 882793492458749984) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573212) (lf 127555160834096) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 1026907583170379806) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14430134419) (lf 1135043453861691470) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 5682272792713718054926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 80999653353768227677749252) (lf 8926117940) (lf 15571075176) (lf 80999653353768227677749252)) (node (lf 1071953480082866342) (lf 1035940071326973996) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 136903762043033) (lf 15234924564) (lf 136903762043033) (lf 136903762043033)) (node (lf 210015244697710) (lf 720657308400746516) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10256524826167014998022) (lf 1035945571099918422) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576082975) (lf 12482723892) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307497435301) (lf 1022420481317765168) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506477) (lf 108861718052886) (lf 3506477) (lf 3506477))) (node (node (lf 18144022421519) (lf 15435874332) (lf 18144022421519) (lf 18144022421519)) (node (lf 14564270277) (lf 123159664394326) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 7969633027961332547596) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457381) (lf 14765260832) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 1035914782559158277) (lf 936852081955291196) (lf 1368199)) (node (lf 11342766245) (lf 9150503881753393463326) (lf 11342766245) (lf 11342766245)) (node (lf 990910679371776148) (lf 9372081023002843512934) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121147495) (lf 7969714093854136991758) (lf 8121147495) (lf 8121147495))) (node (node (lf 711647915559436422) (lf 1089614) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550824099) (lf 1144037459110920236) (lf 12550824099) (lf 12550824099)) (node (lf 139103322218701) (lf 16845553686) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178761) (lf 990895282047123476) (lf 3178761) (lf 3178761))) (node (node (lf 2214797333) (lf 1135033558256893957) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 112155421147188) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1044959920468590648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 96767358402586) (lf 3506491) (lf 3506491))) (node (node (lf 122606218076303) (lf 1135019264605519900) (lf 122606218076303) (lf 122606218076303)) (node (lf 12249124497688531386436) (lf 139654889193596) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 6936669403027247153164) (lf 7449927759) (lf 7449927759)) (node (lf 3424627) (lf 936838887815757860) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1384583) (lf 125351036813317) (lf 936857579513495614) (lf 1384583)) (node (lf 11745452195) (lf 837765192095219756) (lf 11745452195) (lf 11745452195)) (node (lf 119311441649815) (lf 1022435872064864268) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 96766553096206) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805715087) (lf 918836587491065914) (lf 10805715087) (lf 10805715087)) (node (lf 16711622809) (lf 102266258800686) (lf 16711622809) (lf 16711622809)) (node (lf 193520556769312) (lf 1022431475360464928) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326223) (lf 122060555845652) (lf 3326223) (lf 3326223))) (node (node (lf 7969822190145161576596) (lf 1134993975837704220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125907840344261) (lf 1026943867054456884) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915977) (lf 15235317828) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375437) (lf 738678303980027936) (lf 3375437) (lf 3375437))) (node (node (lf 10625756950164884619280) (lf 1135030259721961500) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121509793800333) (lf 8412724206189379584058) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638077617) (lf 747674508118507532) (lf 15638077617) (lf 15638077617)) (node (lf 3539325) (lf 103365233573926) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 229381) (lf 1044931877553029168) (lf 1204357)) (node (lf 55528894308389) (lf 95668115193886) (lf 55528894308389) (lf 55528894308389)) (node (lf 15101206733) (lf 9150621000632472748108) (lf 15101206733) (lf 15101206733)) (node (lf 2007267) (lf 999913475881435148) (lf 2007267) (lf 2007267))) (node (node (lf 10403029131) (lf 1026916379263352837) (lf 14765572166) (lf 10403029131)) (node (lf 34637904994319) (lf 15435874348) (lf 34637904994319) (lf 34637904994319)) (node (lf 12691792317210438467608) (lf 1022405086275698708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 208915598835772) (lf 5903633724897170210836) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 14161207443) (lf 123154228576334) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 1116988373153202222) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 1022413883576811558) (lf 1892579) (lf 1892579)) (node (lf 3522845) (lf 101165136543766) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 112155286732828) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028807) (lf 117661435084876) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 2056412) (lf 2056429) (lf 2056429)) (node (lf 3391835) (lf 120957016981536) (lf 3391835) (lf 3391835)))) (node (node (node (lf 303109) (lf 125351036682245) (lf 936849882932035640) (lf 303109)) (node (lf 1035923583015338118) (lf 112160789856286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14161584277) (lf 8486511197877514797142) (lf 14161584277) (lf 14161584277)) (node (lf 8121131061) (lf 7305586271203111387150) (lf 8121131061) (lf 8121131061))) (node (node (lf 918813498284261508) (lf 125353251864628) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071952929991475342) (lf 123151745400876) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16711885001) (lf 1022407285433204758) (lf 16711885001) (lf 16711885001)) (node (lf 1720444884563640382) (lf 738671706910261268) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118208171548823) (lf 1035951068658057312) (lf 118208171548823) (lf 118208171548823)) (node (lf 1432179320012783646) (lf 15033172020) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1892455) (lf 1022431476434206768) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 118757322850326) (lf 3244337) (lf 3244337))) (node (node (lf 34636696870935) (lf 102259816349724) (lf 34636696870935) (lf 34636696870935)) (node (lf 15638143177) (lf 139652339056726) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 5682263784414951669772) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 8560036937906308562980) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598023) (lf 3490021381) (lf 12616974396) (lf 598023)) (node (lf 11879653541) (lf 1008893184392675358) (lf 11879653541) (lf 11879653541)) (node (lf 1098999269854576788) (lf 1022399588180606988) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798679) (lf 738668408375377934) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 15301910628) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 1135033558256893996) (lf 33538930286629) (lf 33538930286629)) (node (lf 123710025162911) (lf 1022425977399590938) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293449) (lf 936830091722735636) (lf 3293449) (lf 3293449))) (node (node (lf 5972959257) (lf 1135043454465704056) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 1117004865827602484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 1022425979681292348) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 103364428267546) (lf 3547567) (lf 3547567))) (node (node (lf 999887088878043286) (lf 125351037091868) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12249124497688531337228) (lf 9150503897146556252218) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449731119) (lf 8559982881516640485388) (lf 7449731119) (lf 7449731119)) (node (lf 3408249) (lf 107763145932836) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384581) (lf 136348368306220) (lf 13959299134) (lf 1384581)) (node (lf 12550758539) (lf 1135002771930857516) (lf 12550758539) (lf 12550758539)) (node (lf 118211661586583) (lf 16845471756) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 999902480899211278) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11879456909) (lf 963872580610506757) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 123156980039726) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212113) (lf 1044959918857977888) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277077) (lf 990876590483390486) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 360476) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 1135032458745249844) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 1044959921408114758) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408207) (lf 747685503234785312) (lf 3408207) (lf 3408207))) (node (node (lf 10805829777) (lf 1144039658134208540) (lf 10805829777) (lf 10805829777)) (node (lf 8117504253868195217548) (lf 9298185936127558189114) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723101360) (lf 828739301411323916) (lf 130857723101360) (lf 130857723101360)) (node (lf 3441023) (lf 122056931262502) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204359) (lf 102263507337244) (lf 999907980739133488) (lf 1204359)) (node (lf 1026913085091496068) (lf 8486285987109820284958) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1008921229187940496) (lf 1008923970718318670) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023651) (lf 122060555780108) (lf 2023651) (lf 2023651))) (node (node (lf 11476787339) (lf 1144009971790233646) (lf 122060556337232) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 918836583665713196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101272279) (lf 1022420479438716948) (lf 15101272279) (lf 15101272279)) (node (lf 139104127525053) (lf 5903651739295679725588) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1220629) (lf 136348368306254) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 8486466139891008454702) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 1022424878693253158) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 882787994900611094) (lf 3244321) (lf 3244321))) (node (node (lf 10478020867438799962132) (lf 136347495333916) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5973352521) (lf 139651667968076) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 15571116136) (lf 2056431) (lf 2056431)) (node (lf 3539291) (lf 107762877497376) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1351813) (lf 126452897726492) (lf 999907981276004408) (lf 1351813)) (node (lf 3825541159) (lf 138549069316126) (lf 3825541159) (lf 3825541159)) (node (lf 16443449541) (lf 9371972927815693402198) (lf 16443449541) (lf 16443449541)) (node (lf 16980582645) (lf 693632412101591054) (lf 16980582645) (lf 16980582645))) (node (node (lf 43433863667727) (lf 136348368306228) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369121227708629008) (lf 1008923970718318636) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9150593986187843141784) (lf 1022420479572934678) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204511707358) (lf 792714902438805524) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 963853893275631750) (lf 1035953265466703877) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416589985) (lf 918836583665713204) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563297027211302) (lf 15235153968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 6936696432321592819738) (lf 3473717) (lf 3473717))) (node (node (lf 88521357615255) (lf 1116994970222805020) (lf 88521357615255) (lf 88521357615255)) (node (lf 630859) (lf 126459138850916) (lf 630859) (lf 630859)) (node (lf 1941733) (lf 6936642381429482881036) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 96768029491236) (lf 3359083) (lf 3359083)))) (node (node (node (lf 335889) (lf 1089580) (lf 118759872987196) (lf 335889)) (node (lf 15637815465) (lf 1144001175227056158) (lf 15637815465) (lf 15637815465)) (node (lf 12618104419557713788950) (lf 1022408384273760268) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783975) (lf 7305658328797149446158) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957263) (lf 16644087928) (lf 5435957263) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 1144052852273938476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123160269340830) (lf 15234973722) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244301) (lf 1044916484390240276) (lf 3244301) (lf 3244301))) (node (node (lf 12416393367) (lf 1144052852877934716) (lf 12416393367) (lf 12416393367)) (node (lf 97926681079912863791333380) (lf 126450682937396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738601) (lf 1130522266342981692) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 990899680496353306) (lf 3260741) (lf 3260741))) (node (node (lf 1318945) (lf 139646433083420) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 1026922976333381690) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 720652910354235404) (lf 17114718439) (lf 17114718439)) (node (lf 3187075) (lf 6789194543922755797030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646737) (lf 139647037456428) (lf 127558247841854) (lf 1646737)) (node (lf 26941055082509) (lf 5234917420) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804116066455) (lf 1022407284896333838) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933528) (lf 1044913185855356942) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14027202705) (lf 1135009369605242938) (lf 14027202705) (lf 14027202705)) (node (lf 11584825526706189451290) (lf 138550143057966) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025113761) (lf 1022420480512458788) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 720658407912374294) (lf 3211543) (lf 3211543))) (node (node (lf 102815008776331) (lf 123151745122332) (lf 102815008776331) (lf 102815008776331)) (node (lf 98531217821735768226848774) (lf 1144050653250650164) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 124809335406672) (lf 909421) (lf 909421)) (node (lf 3211601) (lf 7674638256163890004000) (lf 3211601) (lf 3211601))) (node (node (lf 1008894837821472912) (lf 1135043453861691420) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8707854109071898083468) (lf 1117004865827618892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 999902480764993548) (lf 958563) (lf 958563)) (node (lf 8925708295) (lf 118758396592166) (lf 8925708295) (lf 8925708295)))))))
set_option maxRecDepth 524288 in
private def p29649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18542bc85f1076619fa47ec349196247e44a48d530d1e358c16488fc929332c48fc859f0d1e17dc2f985691292358c5428aa7168d2a1618d8a8491fb23f487e88fb063622da47ec8fd063622ea4a4c4090d1a1a3c6268bf7128e252462580870b9a10645bb8c2d18262b4411183c10b7a09ac18b8d01230609fc69851fb81fa021a1a4ccb123f2187430a86810af615e41a44d53928e25248f343499ac60d24542831706362b421a4c59f0d1e23f447d91fb010e17dc07e8348950b2a145bb4cb1a3f218743478615240615c46b182ef0d06354c0b38cb105b22ddc5a38a85863e2a12901c61d0c2a19fc0b68680954f0c9455352019b2e13d46ce51ff89721a0a8fec4dd1b3947ee47e88fb23cd47e6347832ca3ef127436ac0670daa1e423c0c7810da547d61cf815709d61274209878f0f031f4c3c051f3867217ca8f8c04b056d25364a5894d010d47be0798086a3db05b404351eb858a0d1a8f4c4a309091e7632a842309861e743d4874f0ff60bf40c3c5890d6d06160c380230309479e16482c7010d47962ee82b289931604349445785fa4784264444f889e186422b435586aa0d3c22651e385a20b3c8b451058d1a44128f0c7510eae1e7a8efc68d0cbe177c35d51478d16451a8eec59b0b2e164c8d9d1b30d751e1e3ed8786a1e743cc3e051db82da09748ecc0ff010d475e0bb9102a3ab1d5c3a847b98f9a1ee28e9c4d921711fc63f8874723a31ac430482f8a39f43dc3f151cd82f21312877c68f21dd472e3f387a48a7f144c29f51c98ca6173435751c781e2033a8e2c3770a7545863d39160a387073c04e8182a1df43bc18546a38b821a8a8e0c5bd015a43c28c2c3b1010d1f063cb87c1230946fe1e091bd88461302384c7df0e1146ee39091b98daa019a3a0c7d30e811d163d0874488bf108c22f51b78a8e15f2366c6cd0e5146d62e185f0a367188c18551b182d20bc28d7c0ad150d46b62ee85f68f8b1f142c846b98bb61ae28d5c0ad1c4546a633086b88d931b243f251a786522a1a8d2c68f04e20c3a8d1c2710b5d1e563d3879522c145de30d862d08a11e563ca86af0d9a17f48bb51a18fe61e528b0c4c50986161c8b0519f80fe020c0ff519d8ba61ad23d3c7f10fea1b3436487e30f2e4672365c6cb0f4d467626284c30b021804349519b8226060a8ccc11302851afe2ed86bea32f134c85551958b8216ba8c9c68f0d7d455e2dd9156a32310a4215802e86271a3c18944898d1e198435e448389121884241518f8ca61734358518d9c160674829518b84aa093c29951898a2e146c1185187a1761aba8c2c4c10c1616428c1c3d3228a1dbc30587bf8d9a1efc2c8518189ae143234dc69b22ff16443f187f30f7d1cbe3ba87a90e5d45f61628344a2f713048bcc6cb0f3945de3f18692a2eb16e48b9d16f0d2645c63f186cd0f2a1fc4871516f8782174c2fe86010d5e45b68b284c0a2d71f9c3cb5169878a0f0c01751678d5e45968798796a2c700ac0c150bf878242fa8a5d14b0fed458630386aea2bf146428d802ea2bb195435747738f9a1dca8a1d14307a9456e12682471f81456631c8692a2af1a648aac7e322a71b343f886aea2a33e7477081971c1d453e13882b2a29b44fc3f8514b8fb61eda29fc3770a7d45262c8879b0f9a1f12874d0e90d6d43ae0bb90eaa28f133432386a0a28b13041e991438f2a1fcc3b751418f2a44fe3f987e28e671f34399513d81aa034c011807b027944ee11785e1046544e617480670e861b563e586d4a26f0d3c1c35135809e150c1538230843b00fc127821ca2671bcc898c7e10e3944be07081ea82230444087862e80b7017c02d808d015d44b6311862d09013e9e27f85f69f471184234862e9f433e847d183931f4d3e861ca839f1f4144ae01e8165010d44a62a383ab22390876102821ca24f01441a983849ed708f41218f6aa23b013c88e5125809e094c0435123821a04aa890c24905cd447e086816502554476119802d0711446e23c84730c5d446602883ab010d445e1788567043d02d601d80b4a22b0cfc80c5111809e4442889c24f009e0814119511184660064043510f809e094411a510d801a0014000806706f21b3c3b2c7df0ec9442e34686592209442636687e30d35441e3a3874f0d9a1b2c3f1879d0986131430085810d3544162f186ba837b0cbc05f81bca2070bfc880c60f098d43fe34585c50c8a1a8a87ec2ed05de021a87dc3b5010d1dc6395877121f3433c2c783d4a1ef1fcc3a350f5a1aa1ac2879c6c90fe943c620583bd07a543be30d86a2a1db102c27847498e921d3c36486cb0fea1e7435785870989433e2de90cea1d70cc42ea826d0d6a43a686a82fca18f144431e85b7218d4326347832b21921a8a873c5150a61439638087d30dd1438e2e983c10d5e181c26050e1863a09ac17e50df875e19fa86ec1790601436e85a87a28d4b1a2c35250d98a2a0dc429a50d78c7616ec1928694a1ab1fd4869c7e70e91434617d86090d65433e056828ca19b0b3417c50cb8d161a8a864c59b0615431e10c8524a18b102c27650c38f2a1e5c36686c90fc61fd4860c6930afe1aba353c5c90d161344353477d8dca1f7c3be50bf8c16130285ec6b1217716443fa87e70f8142e634686bea16f05e417e50b58fe61fc2859c353071942c61de8377080529d6136826b14e9) (ReplayFast.packedGroup 6 0x1b0634686c0846b013c11a40b9807602e2108c51b04210d5e28c8356825700f409540d18096034206ac04b01a9154e28b8552827b013409e413f809a04fa0a1c04d02850506026814081a7012c06940cd80960332067c04b019d02de01d80b6817700ec05d413b809a04ea299c5150a65154628b85508a9f145c2a7454d8a2e153210dc03f0435088e01f8222843f00fc10f4221807e08821b9c04106e50c2e347830a861b1a3c186430f8d1e0c3a188c68f062114d628a85348d531a2c35446a18d161a82910c04b24413b5601f8ed48c3b16fc30e5189809e462285bc31f02f2441c85b5237850209f46f652358d1a196435d52338c861a02918c0cd013e48be05085ae8fcb19ac3eb87e70fca1a4a916d02f204e19a4805522b8c5e0474913442d885a10bc01752299f1a4174275905ea44f169c913520582a600e490252278b4a029c8af522589ee107a911c5cd0a794886079921c86a70d4c1c3521f8c2e187c33f521d8142033a90dc04b009e0ac290cc641242f15c433f42898b6e086414451ff8c8647fa86fce81052a3fea298c64121be14c290acf4f031a37d28e5c65d090a186434151118cba190c2518682965717542e68b2a9b0f109c22946898c86361a343c6870c261a227cbce091db6065c7cb4f9187520ebc1ab4d2d897634b27a1c18b032e374a781c16102be1a0a775c643086a18ba773ceef032e387a76ac06f0042087a728ce251dae100476a4d919dd638ac2008ee6950b3e4472584011f2525267a18f03036a39423f7c643096e19fa034c07900ee01cc03a88e500d21ddc2b48a850fde25223a8c7510eae36424a4c06911ca010430e885f11ae1ddc2aa88a30c7214442dd821912912a1616285dd04e2444415747478c7209b4198874680d301a44724885a3961f923f8c1f9068d1fbe54288a7064a21923a3c5d50fe11cc60a891388d9b1b343a340698082187446b88a3110a217c2d9821904ce0c943988289110a01a403b8019045e00fc90a82931f711cc639887570fde435a90ac03f1fa91cee28887ab0e76148c170855505ca1a02909c6390b661a523e0c5170f811cfe39f872d8f9a1cb2908cfc91da20b6c818520f8076010420b83fea41b064466850cd84da43323e0c5690cb61f02905d207044a0ae414d52099d6a37940c88f46a40f15a48fec5d90be544fe21184c28fe31a5489f87f08ef71f343bd4f3f9dbe38340cb8f9a9bbb373c6ee81911e7d373e0c581971b9d47e617c9109a2121d1a898c4630c5d42f6169862e9b231ff48c747af85c21ebc3e6873e9ae30a243d687db0e5525462d185f6921b3b4c16d9032921308ec69448fda262019a3e0c5d90a9d1ae626d86b88f6f19643dac5db0d751dde2ee82c50be5187628a861c8d6f1edc3ed87788c3b19042b885308693187447e85690aaa0d2434685ab0b3e1a3c48484090bde1adc3bb890d10f91dde2d9890d22e621a235bc51112b623fc4a88879124609ac32985cd0b6e0f043e087e70eee1ed43fa84050a7a1adc05e8299044a0ac444e4d1589461202486c03b007e243263bc7cd0f5d24366a08d1504fe31da484c61d0076010447e856906921a342d4859f0d1e17dc1fc890d1ae2244448488ef10ce194c2e68a8522ad35c601d80411ae1361e25984529ae3361c6b883cd18ed2436288895b11fe254448686530b9a0b142da83bf10f2227413583312179333e0f787830f961c82369c7d30da6019a3c0c78100cd2526291869510f71eb43ed87e88c4f057c043461d869221ec3138ccf0b3e17dc4a4868d0c3a185416491e721fa1a0c25784bd23f935ee5a38ad10d051f7e3c586fd8fbe1bf2696c4bd010d2b460b48ad0999f16cc34688d122e623aa609c45b1229189e47e894923f2187430a8c130d0617bc31390fc989707b4449cc4b0e01189e6c88d410c4e18742d5859f009a012c0278051199e324469682b11af6121c14a845b1125481690081230f1b1e34379c7e10de547e620e841923f1480e18d8aa4a4030e6c24e51f989a6365a898cb770da11e3e3c787d321e71c7c0f84c1398261074251868d23f9304e2f7857b0972021c2cf804b0b56013c1588d41192234b414a888691cf0414098487b91fa15ec4a4859f182617dc43d88e69b43058409d4741857a0ba43a087368dbb44c436e4d05897a2a9e20e808691cf187430a868311ce2a9c043816b068d2a9e07e834690f7167c60985f7129221ec47385ab0b3e2a9c15980f321f92a9e346868f17222a9c5e7487b91fa167c60985f70ad215ec1a4894905de14741118da110f634144624da18a3a088c04384190d1a2a6c2db90f31a0a2e045bd86531b41341610c8d04a1e71a3c5a582191a293686135868d179e2e742e686b7077e43ca6a9c63d0f9f1f6c3e786109a631f4c3c74d018e361b963ef86e499631e3c625c7d30e3d304e4a4861d0c2a304c34182ef11ce479a609c68d240236745fbc4a309b91dfe3bf8b778fc21b725a3c16b15a303ec0434aa786622bfa47ec3491292167c2f985f111fa00fc0208da11a2a147c6b84a85863e0c6c42c48fd81fe185430e868104ba480c312859f010e4494028854f11ba368469685391af50d264a486250c3a167c30a8cb1069215c42f985f10a621a04299825d01fe0104043802104ba086a1a4c9490b3e0d2447e825d0af617ca4a4c61d0b3e)) (q (ReplayFast.packedGroup 6 0x392e0da8e4aa6530c4c1688142a64f091c8dc532584e24414991c62306254c863198696a63f0c3418786230b461aea98ec6e10ded4c6e1388312a6330efc1ea5315a3724c5298bc64d0d654c563c88498a6271954359477f8efe02ca988c11302794c3e3fd87ed0d6a1acc2bf85fd0d254c362d18312a617084c1ac8534a5f7193497d52db8f3e45e48ea87fb25b54c2610c863d0a454c1e19a86b2a5b70ccc35a86b30b12182418051dd86564b6c8ee90caa60b03ec0ff50dd865e09b486e53038782175c2035301860a18ba97fc3bf23994bf68b284c4a5f71a4c8a686b2a447128c32184270cba4444242862f05de488a96cc6bd2172188c96c518b8c82462a2c5c58b09814be62dd8692a5ef198435e52f58cb21af23cec1770f394a7631d929ca4e316e493852f382b604ea978c6630a9d42c62eb90b0a5df09dc18752ed864e18ec34b429d817e175c14e52eba34213128ddd1bb03d54ba61a78452a5cf478426252e58c664972971c3c1017e175c20252e182c2050296fc25304694b7603e808103fd4b6e309861b0d764b662d1830aa5af178c13887cca5ab109c22852d3a2821312968c15d02754b3e16682fea59b17341949156a5970e8412687818f0210428acc5b322b14b261828184a58f027c06a52c584ea09dc8c852c3813202d28c5c65b23154b0632f85df0d814afe21186550c66455686184c10b02161c8aa8692a57b1e943d192bb8d9242d486052b9a16a13042c386aea56f155433f52b5804a0b4a8c5c56723154aae8bc84c2a31715342a885930bc2462c955822ea567123433552b1a29a1a52957c5e10a994ab6104821aa557081429952a9869e0e12933d1a10981133e2679266a54f1f3c3cc84c0a54b16cc8b952a383523c9a950cfa91f4a100472a529f84aa08ba94ec3270d294a6e8a49248a5330d743aa80668f5319ac3d487d48aef3eac7d2845b1e0d14c62bb853086df171c1b790e68c2345e430852698b8a49a294bc09d01994a5632184b70d054a4e36487d6a5230ef434d528f82264a360af813aa51700ac1c352898c8619fa943c2b3056a09bc119528588ba1e1c3cc52838e721b42940c165025549fe138830aa4fb49c4262527b813a035293cc11102553ece7d98fab0cd23e1a93bcfb11e7a06c484052758da21ce415e4dcf9b9e42ba939c4cb0a1d49c68a08694a4df1b0c373526d82661bf4363526b8c92439a934c64521cd499e2e486a0a4cb027406752638d2a450489f526189661a1a161c2c30582021a8d4c5e32351497e2f190b8a4bb16e434951d78b8e475a927c5c90c8e493a3e5c40b0f9543fe19590fea4b717148a352598c66495e2dc924922821a4a8e7d1cf05f9495607980d2a4a71dec3cd52518b92493e26886a0a49b03f40ff524b8d9613b2924c423248f0efc260469b84da0c8434d52459ed206a479e52439caa06c471e524183be0d1a91fc257044548c631f8680a44b0f042605223822a04ea8fac1130275475e324837121cd471607582bf8da21ce415f51b3892219aa89ec26d060144e612b821aa22f06bc7d847798ef21e1c22e50b781e2034a858c2670f79373e8268669214d34161a7838895a30efc3de48e782aa44e239dc63d0e751fce12c91168fcf09ac85b47e1809648c23edc41b1a091f661df91d68a63145429847d381d247d23e8c65723891f3634691b28f97173c85847c987b248923e3c51324451f160cc8dce8f87011447346b98d1a1ae23ddc25d15a11ece026913c8a4314442904121806a048229dc5130a750d7e01c835e86bb00e41ae436180720d82059c033016502be01980ae816300cc0584133808a04ca098c045026104d60228134825f01140974125806a0492060c0430181031602180c48187010c0614229808e08a2115c0470455089e0238226824f00d4093436380720d8a091c03502450dee024837a86fb01241be437980920de21bfc04906fd14f6289853c8e1f1f9c38747a98fe61eca009c7cb00251d7e3e5875e8e4b1f2c39246e18f961b823c1c7cb0f751bae3e586ea8ed31f2c3c147678f961da2362c7d30d891d763e9875c8e471f4c39147018fa61c0237ac7d30de91d5e3e987668e2f1d5c38b47898f521e223bac7a90ee91c563d487148f7b1f343e247ad8fb61f6239ec7db0e791d8e3ed87ac8eab1d543b147938eaa1e4a3c2c7550f091db63aa876c8f431e843de47538f421d4a39cc7a10e711c9e3d087268d871f84361475b8fc21d6a308c7d10c2116463e485908db31f1c2c846d78f861642033c6d900cd1b4636b80668d9f1b4403346c78d9e019a009c6c700251b1636280128d871b0c00950e9866217540bb826d21d11e5e199817905f6183c17e858f0c12162435887f50fce1e5c26345238a22148a292c5110a490d4e0288352a43b012c90e4f918a323e426d0c04d1b411ede34687b68f6b1a343da51c78096471a907c5c3241d0d2634583488d7f1a3435f46a38d161a8a8c9c5e3232546a634691a8a26b094489a513b809e44ea91ec0f70169462e28a918aa26f014489b5199809a466291dc5d322b942ce02890b2a23f00f488f512984aa44a2891c03d224548e604b80b4845f013c1174231809e08c2119c04f046508de0278236871301441c4438d80a20e321c3c051070d0e160288384871701441c546bd8d1a1af235dc68d0d75) (ReplayFast.packedGroup 6 0x48a954c3a5255143ee07f90faa8470a94118802501a1508601c839b237136de04880c08f8b1f146db818f1b7d327e64f819b031e3162a0fc45b1995350e04e915e99fb0b5c67e8d4305ba3272a0ec147282b04140974909a82a2424688541ba3721bdc091534381da02540664c9f99a606346324c998a2a146c9a14c8981d6037464442d989a20dca16bc2d9193e0b5c64c42d985b20b6c67f541981e60254a0bc3e9016d5056123824119f5504e07080e918d9504600e806b016d503e04a80d0a81b062c0839204a8170a5464647df82621f7c24b540981b246e22a4c15b0a91501e37280c0a80b1b740f654038e361bf40974d4b8a2a146c6484d479a96351c1e68c62a803008c05b53ff829204c2661c049008a330a9fec0e7057d4fee011812aa7f3187c31485170a320e1c24353f79b3e363c3348d50a7eb145c28d8232a7e70bfc2c784c6a7e3145428d93ef84b6087a9f6c177227d4fae4098815010d4fa64078811010d4f9e6c78d8509d633e29f2c3e327b70eb41b94783807a1e0a9c7cd11195a0b6c6a751b780ce1d541b1511d87ca113274ac233055d332607c841e9923096410f49458c7a147c17048c199ce338416d8c96917335d46c5845b19911e0e086809722bd1b563cf91d505f515861e084c488ff0eac8db4053808a014c71e40578daa125a02ac5930b360aca029cc91191e01240238e871cce11fc2a3854b1172014c33f868108de4e3a029cc8f1922011c73380491d0e11fc2a588b9022a014c9ae8e8a80a7230428e80471cce4e1473a8c8f19220124743847f0a9622e408a85471d2a14dc02b80550cd215843c1879127ca014c09f48c1808e399c9c28e75191e32440248e8708fe152c45c81150a8e3a5410e8e5b128a3a2c33488c127b60b6c0958e2c928b011c7338c8f19220124743847f0a9622e408a935c9173012474380471cce11fc2a38e950a963244647861b0c8619249c2821d1cea396c4a28e8b087e110c74188b91c5911fe0238e6700923a1c6488c8f27ce08cc014820d27d211fc88e813ea7d3012474380471cce4f9c119802926ba3a2c8898e5b0c8619249c28e75128a3a541d5857c928b192432189450cd23a0c460844b05b638b29aec16126b94f9e0238e672226396c0248e87010a02049f38e8b08de0e24015813ea7cf011c73382531cea095474a8081091a19a434388c105b638b42a4c10b0255014e029805702ba058472a8e8b0a9212729f2c0491d0e014c02b845908de126474551b784aa46da4a2c6690a3e25129f1c75f0f2122e616d851f117111fe23b847f0c5d4476041808122394f861298232a7bf042c0ad813ea7bb151c2a5867e8a93011c73380491d0e324464784e909d63a2474983a726b211ec893838b005600b42a38549027e020403d822f083e170c2f982a127994f6e0ad815f1c5a0b6c73a53d9840a086a9a0c42326814f5e167827506154f560b1812aa7a7154c94f854ca01b14d412d90e69f8f059c8914dff9bfe3f1c13f900ca7a3106407a83fa86cb170c20a836507f14f3e0779296a79b17b42f485aea797013402581dca79317e419f8686a78f43f4043857b0d0d4f1624f850ca2a7454c3ea53c384b2088a9e0c5d90ad217c29dfc45307de11429dec6610f694eee32a842322a949c69389248a7734ac435753b788464eb29dac32b2767191c35145fba3ce17e62fd85930bf14ec62e184170be11f4628987d0a75f18fc35153ad8d26450491247e58ca212443f25293a52619aa9d5c15f02814ea603d813aa1e71b4c87953a782224a029d2c647219549463219250a1b3192486c53a38b82451a255c5650bb217c20fac1f5095614329d0c25b04454e7e1d88372a73b48949cdd1790fda1a629ccc26b05f14e5e1b8861ca72b15548eb46a58c8e1a929c9c569071519de33b86710c5d4e4614c8226a71f057c33d8675022f04fc08ac117022a18ba9c6c09501da02d23b6c0110012100406183790ddf1db4377538b845a178415743ff820a04921fbc5930b420fe21f9c3ff0b320fda1f0c3f307c216ba9c4c2cf04ea0c4237cc7450df14e1e1c8834d02464da41ae42298a7208a29c2c15f04a60bc29c1c03301ca1b1a9c0c029004a06229bfc19702454df63ad83630a3a088a9bdc1070316048a3c7c06500c6017c3c78496a6cb0ec42e19364a6f316fc2be53778eda1c1a853c4eb214d1b8e1ae87550dc54dd604084bea6e701ec25f5371825e003c11340b3812202cc99f536f87560e2a9b6c6130c4211429b5c5930b420fea9b4c7550df50fae0b584be87b70f6c1f585aea6cf091401b8045029646e221fc433087e18ba9b2c52706e54d8e08c862ea6c30414091535f849e08ba9aec46f027d4d6e33e82f0a69f041c0c8812281674d3c059535988f60e129abc097016d4d560518182a6a7080c11553518116030c058934f96ee1b9a9a6c6610d754d2e04580c4a693025407680cea3a342d487b91d0a68f1ef43a687f923a14d1635890d505f14d0e12b821ea30b01048c253418ca2124422e452190f614827bfc0dd01b63dfa99fc09101854cf607480df1c91406e1cf839920351e86380812e8ac71b443d085629a0b0e946824ac18b6616ec560533b86524ce62dd8698a66f03d405d533582ba0502999c0ef01a54cc637986fea65f025c0c1532d81da02ea995c5d50d61))) (q (q (ReplayFast.packedGroup 6 0x54be33085e309b61b0276cc041007e14d2703ce071f2a065c76c552d8a26173c1e087bc9833155c60c552b813202e2a94c40907a5126e1d1849aaa4f163430682f8aa4b196c2a65523877a1ef2948c5b90bae4a42a90c5d70f79154e02780510aa5547e11387250e0554761df83d2aa3749941595405811a03840c69404a17b00ac01690bcaa33144c2e787bcaa2f173c3df5515898e163c17e53f38b1e0bfa7c5d1a121ee4fca7a6c7530e093b3e05685bd051502de07b80b69bfb3b3c6fe81971f153b060ce8f8a86a30d441e34df38782131a1f8cec11e9a06446f943df87be0fc42d75513813202daa88c0f70175458e2d083f49ea7009c8b14ec9813248f26fccec91ea606446fc550fa292131aa86c0f92471542e93282acaa13013402581daa38f0abc8e382b6aa0f009c0675505859e53dc1894533a01a02141d8821b0a65403629a900d0435540e13f8fd08b230efc2c887bd23aa1e6c3ec516da2ba108c8b65501812e02e2a7fc55505ca19b209ec10b027946a626a91a88a4716cc31c8522a9fb05d48b054fb8b821ed430990caa9f316d4288821904ce0c8c3df8729219d482e90587c0a9ef00940148182a4fb0efc93e54f5877e53c2180c5d504da0cc43de874d0f3644041804de7815a0c8c6f352b1a5621ac2553c41b154d53ce0fc8344a7330b3418b9398a3070efc8c1539389f64e4a3f0c39b0fc150960a794248f1b054c3c6544d872251328a2c3bf22891fce01f87f2a7c70e549f154e582b25392a69c3a329a543960da90e498970424625549f81be527aa59c64d2965510e048944281670364059476d81be1db2979c10b25e553a62ef94f2824f054409351fb809a47ea090c1510241511606f9444a87b0e74a1e454384aa150a147c14d051d53660e19432a84703c4a11537f829e4dfa9a8c0d926a108a6120822883eb135c0fa548382c253a2a40c3ab29b1516e0b5945aa8a30984a41544987625122a13c2552901501e283945086cb0f0c1b247d18b9e1f42255c5bf09554d661d39358a69703649a54f7f81be3dfa99ec0eb26791f1e32987c68f87051c3e146b98cc21ae239ac0dd057a501c39a540f81e2509a029c04300a503b6076940e8693165c1a45137874a44daa79c65f27a550be0a9942e86df15cc1b754f182ee1312a77d179098953b68f082fea9d715fc2c19344a3db09748f653e3829a0d3422d836127c61262a74c471027d539e07c80ba88970e9c1c54437886e112c31754e58cd20ba2a71c085010608bc014813ea9c301140a686d2a9bf190429954dd81e20344a13922e855709cc155922ea9b7132c27154d98a8e0e1aa6bc0f329ab073c93254d3849a53460ac86d2a99f00e43ae86d3000e0d72897c0f724711df60789296881f1df420746dd8dba44ba093c2db024d533607c83e926ad4e4e2339393097d532e0d58db6a1f7097c87d40a3814a028c2d74973852a25caa64c02d043d4d7e102935ea98f03cc20f54858b8616ba8fdc15d23f51f86a42835c85470a8c07887e0879f0ef41e744cf8c7e133aa62c6190c421a0aa61c3a7070d4396a20810921c94dce37286fd0186002409742b580fe4dca156c2b50b460ab252bca5514ae136c60f4a5589b2135452a54c1a2be190c1a7862f059e00baa5fc15d23e952f60779264a9770b148f254b986320beaa5bc0f5247152d62e1825f0bde46141fa54b38c664ee2a58c5d90a9952be31086190cfd50560829414a6c3051c9b054ad88f604f224dd1b90f22126a9b1c5bf0a65046e08d9362a957022ca5550d98b8e4362a55c0d9016152a61018226a94f00e41cc91b8a80b501405854a589d607baa51c3a9010d51160489444a8ab063401980e90cf70524a2a41118cea19ec08854a181de5162a4fc1b9288952760e381fea93707449a45499874e0e12a4bc1c926911e36091878d093152568dc872103d9505e07c9416a92703cc0675491811a51baa47c133291b4ddc1be50e5a1ca04baa45c16b0efd150e2a185dd0461522629b8232a90f008c05a5485a7c6125aa41c16d26b552062a38232a8ff224c0f7547d832251b2a01d40303d551ee07a80b6a8f344cc0f5547788021042a3ac0f5016951ce1f2841ea8e34f84157546f81ca0f34058546d811a02c2625c1490352312c098546b84c2021aa34c14b049a519e097946585d250ae3a28704a82b051ca159414a62306fc98854638116036406154618ae216fc2f9545f87520e12a2ec113027d4d76085935ca8b70ecc28384bea8b3005c00f8086a8af005400e8086a8730734a1c46f98df2049aa2ac045035246eaa29c115286151461d980fd083d513e095864302215136024834d2531512e130857ca6f7053c9bd40998132026c2d7543988d650e2a24c52d06e5511e14c80c0a7b3093c9ec54458802030aa21c1b5052a0302a20c1b5267d506e01a941aa87f00d40a9839f283550f61a6853906f550ee26686a4a87305849885437884e122a3bfc03b01ea021a208c39901be0f34045877f08210a8e15182a90b5d50d60e69310851f116c0984121820e0b6c0904287850e160c1474cb183da32c424b543389f207fa295c52b043950c60b0846b027908ae393822aa64f00dc0a6804507464c9aa17c1230f1a125aa16c4270946190c229542ba662048aa14c41f0b860ff2a13c09f05460342a12c1ed2266) (ReplayFast.packedGroup 6 0x5852170c2cd0c7a09ac10c82890e7e0b826a1c00926fd1ea60898d428a7b193c31a85570f5214f2a05d40b1a51594e1da961893fb28044fb855713f959462cd85a30be5593e070814f032e07aa8f7c3b323dd588eb1187f4ac9b3f74816827f1c453dc67b88de504fe3e02b25c1c3215559267d790a509d64282b23c03d007600fc75c8ded032e3dc2b22c8450646230ab21c32506524faab20c0d103a558fe251867eac7b15e42bd80869bab02b46ea563b86ee425ab1cd0a321321004749563789da1e94b1ad16b237d492e70c8f6103223bb23eed24b0fb958ce2e995e8ac630f048b655258ad25492b17c02b070958b602680510915528e02894a2947b2bf419a8a3c8e8309243a054b9859a52e2b15c15f2869349e28d82371a4d565e32a9596ab97572cab750bfa34242fab14c32b2875589e2dd83290d29589613390ce880f0f048df9253080d588e8b58560ac43033494b92eeac3f06ac73e561da66a0d1a6f9c4231be5586e1d38388a2fb0cb48be453f8cae14fa967c177259d45fe32386a0a21314442d9917f24250f5e88482fe87a30f5c2c083d0ac33145c28a857caa5354a48d656178b725472ab7c31f0b7609ac3a787ed02ee1a5430182fea36b1444135956ea27b09841784275859e09d418951019e3a06bc73c453f8b9e14fa87ac5b9253943763078607066243d489e471986661ac214fc5db2369079e0bc83c12c021d343cd910121b906f61978179078206f40f3874d0f36585a0f3c1e7017e175c1e0832f04da1ccc3bd960d053a0a7c971823d081a4ff20dec179078206f438c916b21a6585e263860f227946ce32891b2a7a717649e9561587560e1ab06c5112c1905ce0b982fe8a4316cc2909158ac2717c42f980ff083d584680e851f1f7d52f60e094bc999f333c20952b9a3424ae2b07d30715fd58362db90b0ac170cd451f5609866a2592b03c5d30baa2c12b02c31d1535580e32a89e4ac0309b4a9053478ba60ef49a355ff8ee61c4aafec6cb09e157ee2f585aea6070ddc98155f989b21af2afbc4b30c861a0a298c6410bb6196429851db87520e228c1c267230514c62df857128c2486429885f123b61a02931c17524c551ae1da946aabeb0efc8b651458b7a02b48a255f38caa468485a95f18d5e161c8de55ef8bb6474aaf6c3c10ba645b2af5c65d09524862af4c64d0d5d579e2aa9308abcb18fcaa252178c9219742519216a6d74dac21c83f6a3d3109c8f4420b84a2082c150822ea6e31c043919370abc7022c06055e1828204ec32e8114abbf058c89155dd85a20c4aaedc6f702491dc605685bd0ee157662558c4eabaf1e6c3b99318abab008cae9c07b0255184692484230c2157462e1931b0c56478c8d15537aa6e1f8aae7c52310f64562ae6c74f2b9745e4a7a47cf8b861f3aae4c105283555562db9554a3471a3c8d14ec1832e3b02a82c2752a09539612694e4a93f0244a4f544381ba510a3b6c3930ed954c62df9530ab8f1954ac553098b6e4c22a60c05129811ebe2db930904321ebaae2c5c30be5570e2b291d6ab83053ca0d55bfaa7a03c40ed55bd86320c745444ee79dce3eb2addc3b5298d56e62df85650a9b198c2ec85f30be215341648383083d56de1d9841e8bbf197c2ef47cf882e17da2c6c7990f3e1f3c8ea858d05fd52d62e185f1296a17daadac1612a7956ce1058236ab63178c8e955afa2d646f276cc5c51db156b603d841ea5ef135497b42f984da0be2ad5c34f06e556a61d982b5083d569e18d8974aa631764a9855a58b7216cc4e552b38c92475c1b88555256611323efc14d0fbd1996332862ea97305dca5c55238b72548a9d8c5a107f94c2e98590cea2c7170c20b83b7075e458c9d8553faa7e562aad1d565222556860268137154d567e1ac8454ab3b0f04a78559ba26e121aaccc2c50fe1565e8ea87fd0e9e45e421186b10b0e131aac3c4172b0d565624184850c26198cac9d13708a5564624f850aab1f17043bb558da8a21fc2ac5c5d30d61560e2ea95828a9f198c2f0854eab1301f403d82f0ab0f170c8d65585832a3792ac1c5d31631129e20b85f883eb135c0fa850d094e479aac0c56b0cc617641c1854ca9e70b14a7954eb8b560aca981c0bf26054ac60ba8f66a3f353ac958858923f155962ec9564aaff0974895557d82d207faabdc04d0096074aabcc07d01924a1aabbc7772aeb0ab412a9286aae7057c09f55658b7e5592ab8c3b5083d162e3f487e30f9e46842c5516584aa08d28aed13f22ca4572ab7c5b70db155b60518188aa831abc3fb95410fe9025e04b947aaad70c6418e8a82a35b0b148d65569859a19349a2c3310baa09b49a25567814606023d5d0f70f5555962b285f2aa430f04a905563912604d2ab0c5bb2abf1754a59555d8b7e439aaadc5bb296555660719274aaaf174c35747c78aae1f1aa8bc5132a2d55562ab9308aaa70cc499555518fda4bb28e7d1cf0d2d553e13682fea8470944a1145338a663b64043554d81de033aaa5d05f20ca19a48185549a9ce551ea8885f6aa8b1704350554384f216ba09ec15b027955063e7916b0b1554fe8b29224aa7b076c0eb809d01a1468e2ee91a2aa770eac24155398c32122aa9bc5130782545aa9acfaf1de2065c710445782ee115aa99c3070b5d54c62b285f494af069c52b4dcd833a37322efc5df0a99)) (q (ReplayFast.packedGroup 6 0x4f94b2d837318b60f24019808b01b202c49a886df0db6069c37280c505220dfcb0a8ce3052a17bc672437f8dea1d5c0218cf7072e34e46788441192e4d8465a837f19ce054412686d286ff35b467b839706ea5a041bf8459275534e61cb80430c52185c24694d308a2339c6a58ce1048e53849798cb49957304c2048cab1ade33cc1ba85150a32275c69c855507620b64b4cc52113b934e628b89d90b3a1654b40965f0be932ae6b796991ade304c1ba859d0812187c6558d390872536c0e184f90d76138aa6dc61f0c521204988943f9172274a69cc5150b3a16942ca851907f60dcc1d885f09957169405e84091ade20ac0208595244e536c65583fb297d32ae6b780bd1056010491394db0c3e18a430b862b0c4a48ac4be810301be010c21c8cab18de362c0ae85150a36071cb5484f925ba03ec10f8d3904fe3432655c15d12fa145428d8cab038e5aa427c92dd01f6087cb2b4cab92fa14544eb851b195650fc11c8215043e343aa6dc3750c3e18a4220810b090e274c2238d8908b6331aa5fc6290a2a146430b8373075e114266dc46b09bd336612a82b0982735bca5f8c1319b233cc28a851907de0dcc03f80ba99b3316c906844719e5304ea5f8d6f2d4636542238d6f1b2a32cc6098cd90b3a187c66d84f92d39336e655819118e1336665984390c3e18a428a85190902121c0e384f9233e0dcca6d8cd78c3e167435d4cb38a2e44da609cd6f1b2a4f9466c843919b602f4020861f0c5218ac31285150a32185c66b8401088e5aac1b996ad090e48ac6098cb2ad5b132c6b7859d0872010430f8629009a489cb56848102721aeca6d56ad99ba071c26f56ab9ade010430f86290c56189430b807100fe020c9158cdd2d5313e4a4e56a78b3a16542f856a5848a015ab4dc5150a32020c040807b02d65a6c1b956a39ade5a6607a96991b295a8622d8cccad3f187c2ce969d8d7613727d3c0f5008216742ca83b12cce35ec0b18fa703fd5a6e314861706da11440b1945902555a661f780baad2f16742ca8ad90bed596e28a8519075a596aa5fd4bf1b355a3e6c084011ae9148631c8520a623057498854bfad1e35bc3148617297e4f942288cf32d2b13ec0e180fd2d2305ac0ff54bfad1e35bc28b8cf9226e070ca5f81c30c3e18a428a85190c2e5a441b99695090e114427c84dead2b16942ca843909fa05ac1fd969381ea07fa6bdc0fb0c3e185c12f8ad91af601b40ff833f2bed5a46314861700fe020c1d794d908a1599e31485150a32185c1d89666ad1f35bc2238d94ad1b06fc0ff568b8c3e18a40268051090d5a2619d965cad0f0a5c39a47258296089c17487250e855a1630f862909c61374b3ec1d1090d59de07c83e9017544ae025912aac37145c28c961aaceb03bc0ff566984a20a948c45653811a038c057560184fe25d2aaac2610cfa594a6b8c0952479089e11f82269ad716742ca965f1ad531e6b3481a9035631e25e1c59d0b4e012c02782b685c314545e182e1153a16dcb43967d0572165430b90cb062a0cacb3b8b3d17264c241358d7085c30b8459e472bac021faa170d689160259f45e78a9d04ce59d418a82b90a2e2f2428a8bc305c2187c30b821905121cac3b185232aaa1554b425689858a59f2b43c517179214545e182e10c3e185c2aa85572d0b1a045e6567d8a2e146cb3e823713fa2c02b3ec59d0b4e16541578d6b9ad617cab3bc51517862a7410c8b3caceb185c2ca90cb179e358454e9673864a2cf28f8d673009e16742d391f12ce718acb3e5669996a06d463e51f3938605d4524512b807a146c28c809d021a00ba88ec17902ee25c26b5c5170a362fee12a823295a72b4c193831917f52b4e501831b138523ae2ce9676919323244c342e1ace616742ca85f304ba23ac0b682f10c562b4c2d3830b0572185c2ca90cb2ce60b942ce85150be20b2403483b323ce25344af887f2cd20b8260cc59d0be52b4eb3991f293fb34acb3a8d6a91d718acb3991f30b4e16542ce85f3061617c407f82c70c2e1a8c30f867f0c52145428b912b08a6447447584151b3e2b4c4fe8c19015a2324632512bace616542ce85f10be603fc16386290c2e0eb49f2845111d723ac895568389ae4bcab40d68119d94f9628a851927c95a06671853919ed59feb3f8d9e9adb145c28d93e09a1335b428f8d08acff34ac29c8d78acfb59e498d567b9b3e35bc28f8d12acf305f40bf915ea8034a042659400a81b32bca068cdeacef169c1575675852634fab39c51517864fc459e8d1304322a72481c2610c3e185c6bd9664919323245fd83291385232618f831d14051eae98487ab27310b8646482e1120559c607b966fa8ae02d2b36c3b715b148369068c95832e063464a4ad984be5862569c5150a2e2b645694c198a2a145c60c8c149a0f342c62e83cd1a0d59ae2d285150b2a146416c83fb06e547ce2ce859523e559a6192831f1699599e9df8372accb16742ca85f69aab31946aa83cd1ab1598e14a8ce298f732cc63d81af19a1598612a8230a41b483464b5141a282589a88ec59d0c52165430b954907d24472b2fc5170a360b1c1628230acbb187c30b86829a93346429c8d48acb70f941b94d1f99f6147c68f4c199832306a56ccadd0aae2b62b2cc4cb06e5595e6898d3f04fe31d2b2acd131aa20b6c657561584aa46229bfc5170a32) (q (ReplayFast.packedGroup 6 0x18c21c8d948fa72ddc3798cac8d5303849bd931d192514861c991b885b30e5c8dc406380c635bc28a85191b2a4f945e183b106e6111c1e483ef194e097c16c8c6d0fa632a40cb8c6e85b335bc6ca93e517860ec428a806303be4f9c28c82d90d5215542904ca79ade36549f296648a4327ac29089ee98db31b40cb8ca69967069c9464cad9a8602c2655c6cf16ee324a651c1a72755326e07894d499270634a364c138316041ca0d4bc39ade36549f296a6931709848c247d3ac32199c3e948c58356511245dc1a906fd220e0ab81491989216e02480471a4121560aa8d4c8e8f08e48c489088e133634a0f8d7686ff04243ef4127863a2cba031c06319f235bc384837f191e049c6cd47398d761382384cd950ddb13e46cd46a98a2a14641d8965886ff110421c94bf0d520dfc2838c8b1a7207246c946a98b4a16549e8421f8a3614640258095043d0dfe21c8441297e01042d285950a3614641fd8c8f009602549a4821f805e18a431581c503820472093c1c901de187c28b913701a64414b4240c58096479a031cd6f1826031409385171ade44dc30f859d0b4a18a428a85950a32018cb47821f0882058c223837f06e60fec07a86a9293a121cb4e46a986fe087c22384410a2e44dcb4785950b4a145428c837307f616742f881f91f4d0dfe1d896a6843f145c89b968f0c52185c10f845109f20dfc66b84e286ff18ac28b91372d1e070c314861f038e02f402086250c2e0dfc40d922a86ff087cb3396a6849f360c2008d76843f10e42d285950a2a14641d7837307f603d40b5859d103652d2031cd6f00c618a49f2861708a2093c1d680fd0a0e145428c83732cb61bb403786290c2e1144283861f0b3a1ed45e182e10e72087c19e95c52c324fc4251969f18e234f4687837f04fe215210fcbc300de169c31585150b2a146c30b86a90616232c10f8cfd0e111ce62ce85952aaa0cfc2f947099106216c46288bb0b6e0c7c3a346f599fa2052376c6290c2e11440b580bd0082187c3158625010e48ac11c91e71a72069c0e1837f18e234f436dc08b0e69093e1d680fd0a0e05acb2d93e52d1a013428a851906e60f2405e8041244e093c63894ab0db61b9438486ed027234e2376c0d90116093c05e804d244e040c0b584bf25ea0b840a081a72bc633746b4833102f50dfe05e859d0b4e145c1598d3d052a349a127c1c719b5018e6b7965b0a2e44dc05e804102c6018c026810b19b2489a031cd6f0882145428c83ad06e60f24b2d8517226e187c314848700c61b7ca55824f18e1018e6b784410a2e44dc1d6965b00820dfc03146c1acfe24ba031cd7518e2018c6c5437f8882145c89b86290c3e121c127c4ff0f6a1372031c0d9006634c40b180fd008602f42ce85a7072a018ca708757197a352c8928cb71972080c12785ef04c20ac465d808704fe0a5442a424f99721c8c6658229052a0a6464d406382c603f428a851b0472021c0278063043e2422031c06304720e5428a85170afa199cb508498824f145c89b80410c3e18a428a851919da10046778cf5075a4f94b2d837318b60f2401980d929561b7c37a8d31024e11046788395049e32d4243845b29c205344f1823909321574333961919ed093e05e804d0216489c0e692f2824f187c2ce86290c2e325c228936109f632d4235969c818b304c6b780c5024e32cc67641279ade145428c8127075a4f9407e965b06e60f246598c6b26a2069c37641279ade145c89b851513ae14546b796a70762010430f85171056049c2be890323fe35bc1d8882b0aaa1dfcb359698824f02f42ce85a704be095469a8d2105620a544c540c5982635bc655837f018a361428a8519075a0dcc1e4873929564d4436f86db0dea1b949a5824f0d82324c64d8d331946351464c81271a05324e30f859d066a1aec17046c18e72145428c83ad06e60f24a5586db0dca4d2c9a881a701fa4f9430f859d19260cd417086c109fe34e2649c24f1926351464dc33f1a65324e22087390a2a14641d68373079252ac9a881a70dbe036401983750082324c8fd8d1c9927010c11c87571ac9093e39c85150a320eb41b983c929561b6c372934b05221b7c37a9351034e2ddc06c8033008602f428b851b052a324ca05823104a6093c11c8d4f1a221d5c0938d8d088232b2649c0fd27ca0dd43148617072e092c3678c93023e11442838d389927596c02085170a36345c649804d244e042c11b8c9a9927324c2208d1d875a4fe407e93e51a7213fca1f4d17828a03f49f291f51926110469c84ff29b5324e28b851b1936324c11882530296327266cd31101fa187c3148441090213fcb464c61828e5722062c0c501b2037466c965b0bde318266cc5150a320ec41b980bd19b1031628a851907620dcc1e480bd018a069c9a8873919b331b41f7969b10561dfc12f825519b234dc14a8d228e73596c63a40c58a3214541d88373017a345c68e80c5011633649f280fd0ddb105c69c40c5817a347468b85150a320ec41b983c9018a1bb4373873916ee02c466c965b18c20af46b5823d18bd34e6b4d81fe99b3145428c83b106e616742d38c6d07de20acb4d898b19b21dfa68ec3b1008235ea68bc3b100820a44b0a8d171a460a546bd8d369a2f17bc69c82912c2a345c14b8d1c9a730a5414c85ef1a651d5e1ca94d086ff145428c8cef075a) (ReplayFast.packedGroup 6 0x322c453463598e60f3c13491752b9620a200dc4250c36006c03a807718e20bc4acc442586b623942128cc504d2246c6394425803610941348cc50c6a31cc8ba92bf122518d62aa801b084a0f3c1ad826912660b1421185f9081245144224425807a0104213849f08a50f3e639835b10f209a48ba886886b74e8c00d426980362334047c4cb241d006e457801b1199016e022926c803721c42da8cc50c6a31cc3268511115e005400d83bf00b6023c24683c7122e174cb1991750ff21fdc49c85dd0b821ef43d6868b04ca19ac2d785570a2e24d2047cc73122e00f402083bf0ba645d48b6893919b624a202dc3bf10e216d4662851118e60a440188cc718be12342488493092a248c2e9840b2c661fe43fa87fb0ee61dec3de916b0d9643c41e78403080a023c92384c521da0634070835b0092532c21286e90dce1b143698b7704d2016a491c03d0082248c4898cdb8c8e361a62fc015115e006c1e38c7310e23314663803b002e336449188691052336c0c480ad18be23ca66dc5c1007e010403b807923465864b3d4cd9a18a436cb194ccb9c06147c7064cc798e645d44674945928a431a662c8af121621c44208877015a00ec01f88bf18a708646f6487190e232dc4a14871996e21c248dc64d007a010431992e50fd21f8c3d691a10cd612342298421248d21c6457890510e200ec00b80151236251c32386a310720cac05688fb0312317a48dd2e50fc642d46399633123522be45785550b861dda4abcc5322e5247e9278957007e436448f8942915f31cc927803f21b222bc4a18957123f4a9448f48af807e43649278cc518a622bc8b9891a915f00fc86c8c530c661a4cae787e3216a58cc4348219115d33164a38879124658cc3fc8c772612230a65bc03f0082192429ac5bf0a6931ce63988e8995314446a94c8b8432379a641c7b500ea00f402080790c26320a639cc73191618843da4c8b9916442c03a803d008201e422993bd097d322e30987b49913108c9ce4c73807a0104882925f0c26188463984f508a5320e3108661097e114a640c5b924f931fe0da8f0498e700f402086130c421152638c271002e00540c1831298df186c2294c699e82392c77f46d58daa130a631c0ad18bf05dc6ec4c5d9b7e3ab40c68ea098af055476348ff91f62f0c47f4c538b6616ec43847e58c661f923dfc5110f7e1ca41444849815a21225e1c6451db12f061d295aa912705f4168931a8ed700cc021940885770a5415d4685874249d2245c07d01024fec05a422b81be529a10fc1a90292500a030c89303d5017e309805f0f6a270a02fc05f0c8626fa02fc649137a191c4e085b3132a26dc2e994b3064a25e2007c05f001e4e34a7383e900c2003c02f94e707d2035c05a801d18ba00ec03183590c52185c22683b302d6479a062c3e909a5018669d80dd1915017e007805f00c60d642d2859507ea4cb46bf80df1915017e0308c5d001e00ec06b806306b2167431485950c2e114c0b5850303fe087c02f82c70be20edcb38406198ba003c06b948727a9017e6448c8301be34da007cc7518a6031400780e301b2320c27d8ce501ae01740b181ff039234f202ec06306b218a430b8452801f1a1463a80d909f6003cb34833f18f9003e342848b0bde0314475961b09f60174030805f00c62f0419f8cf119c65a04676834d08b60df4a47876b001e08aa5e0c68509f60cfc65a468589160314b2f861f0bde185c34288eb2c3632649fb85150a2e2f045e28bb3196e1c22475c61f0c522f0c243448b98ae31d2062cc7501ca36146298c7501c6036406b83b318ba05ac0628c83009632b424582d700ee00549fa88eb01a1122e0b5861f0c520fac2458bbf839207fa16bc59d0b2a58f42f940c598ba31d406c8cad067e2efc2f7965f05ae03146468c870a72320216bd65f0a2a00fc01e8c5f196e352445b833d05ad317e01e803f271e228a5dfc5ef0766145c5df88db018b05ac1d980c4977f018c28a8517191a23745df88db0a3e2d1c12b8c7e98bb13ec67c4c5398ea13ec6298c570a0e14046794c5781ca3612629cc7501ca187c3148c53090e32b46c24c5398ea13ec6298c5718be317465a8505198d317e67885051b11317627480e301b213ec02e806100c6317463e8ce519da17bcb34834d08b65a041be87650f16125a62ec5051b29315e63a80e509f633bc6bf84f91b01314e28b851907192f0e1d393f89673058c0ff47a982c650ca27dc06101ae018c07080db178632a4a098c530bde59a46398c5f195a31ac1a685390f52315c6658c59021206a459c84fb06fa4ddc9ff44fb995a31ac03183590b4a116c6388c6f09f60ecc21e9428967332a407087a918ae0184a0980db18a62f0cb348c5f0bde31cc6568c6b0a72332c62c81a9198a018c1a6804b01ae145c62a8c6908b631bc1d991ed1932318c62e82db1671332ea6b8c7098d352343e147a981c232a45e194130bde31cc06d8c532cd2317c6568c6b0a72331402587a918d1331603185150a2e00fc4a0851f18b931a60708ca918b22f0c64c8ca901c22f0c06d8c532cd2317c62e8063282617bc639851f195a31ac29c85150a2e31a40d68a6303a231c265dc2f5134932a606d8ca9191d32de03183591a1214e468f4cad8a2e1464a614ca99ae22f0a653c34d06f131b6a8f812e9787039c69f40639ade))))) (q (q (q (ReplayFast.packedGroup 6 0x548af48fb802a4492479c015223100be00a802e810f005404348ef8d1e0612474caa115760c844be48e59c0209fc7e448df95fa0cc45c748db814a0f1a46bc6292b3e018a469c01507664762467d243037606cc78348cd829604ba290c0490a4120b60b5882c8fa703843e9421f8212087a3abc0490ead1c9611f87248457010c11548c782ba5272461c15d2d5122fe2ea90dc8e33174c38c48b78722329a457c23b295122ae06d94ca90e3109c43848a7808a3cf2451c1c1279d1ebe31e87ae913f0ed49c9403d80725132006c015076e097c5a34005879a533c36f80b1000a003401e489d821a470a290c0e90a4122661e6880291230c34187861b0b36432a447cfb1210206cc749488b8642473a440cf3b1d1e06bc7d7487d9e7606d47474879835638e243bc17925b64732228c4270946114215dc23d25060aea43ac6130c32121a438c051009a128c32e848690d3055c0aa866e90cf3cb42008f3290cb06cc0d88e3a90bf3a4c88b8f3c90b30ec41b8857c8f97492492987ca90a7044c9d492968f8311ac970420b82be04ec0a0847d022901a62e188710f82145c1a49207278201a41059127279921262b691fc908b0254a3d4841802a43f241cd22101a6033c20f809f0bba5212418c01528d520b68cf84be905300cc65543798dd61d9c061800d06f120960a882db05cd207e1a6839106c120661cc803901d205543674813825e3d3419b480f884e197468a46b786ee4d0229dc53b0d6e100a228c64308a1200e0708c928fff00d40198db88f7f0ba4a1581348e770a5c14a8ff48d4f39ac73182931cf519ee32e86432c7d189e76881971c011846013802b03110d6e07980d0811f0e6c1ae403f831a00fa03cc14d026101de00a80ff21f647b434040758b7e15c4a6f4073802a013431340698b86176420a856b0be10106a888344807f00cc070867a807b00e41e683992531006e39687eb0d3100662d683f8802b00fc00a80690b86164c020861d114600f400d807500e6006403b8079045e1f0491a889f12b621f44a6891112aa099c2e8885e807f237c451803f190600fc31b801525ee023c1ad88e511a649c4466435b802a0d6cb22887886b70c941ad403f807a23a200ac015276500ee8078df5050a3efa018c2cd0c21005600a87b70d4d005e16984310c5d005618a86a723ba01d4039803b002e005403b8079249e062401893eb114e216463188aa8063005c35391dd002a06249278031007e1a4400d888b11fe23bc43283bf29f2175c479403f97860b3439d803f037a241201fc73b059a00fc0bb81bd10ce08647a4473b803609b41358852837b05dcae682fe80631a9c92791dd27462f0c00d8031101e20e43ff88411062209440f85110c7a0b34308882d0d7206f441446118ca218420dec1bd10051a9e01e86a7249e2442353c03d118e2f0c4a5803b007e21f410c88491bd9115e2db87be87970cc4136845685373afc6f881971ef90a0e0c88f4e84d30b6c6fb403d90321a9c13488c3007a086465b8946807b09a440c884500ea01cc01e803b007e3ae46f6964703223d247ed94d91fb909a614d86a704d2206401d83cb050609fc700832b1146086447f83311c1d0a0e353829b079609a4133803b007e37b47e4828306561cec45383311fa91cee01f8fc906562f0c13485d510d220e440f881306620b348e888090c7e192c39d4869865600ec01f8ded007a3ae400b8015032206247a4481384d2207cab48840879700ec01f923685370a6c18a93b310320a6cb2286a685370a6c1e54809859a4d121e5c81911c90a6e9d982690baa1a9c1338bc310320cac1e588b711fe0cc49cc82cd0e9a4d14399864d0ca60a6c4a1880912810f2e13485d50d4e099c195803b007e01042db887710ea204c10c87bf1bda0f2c7eb481384d2099c2ea8813114e21a476748778036006400a86a704d2175413385c1065609e43458877102643ac45348778b6e00ec01f804104321efc7df8d1307764f341fc487584d2099c2ea88ab11de0a24434c33123a21ca2353c8190d4e4ecc43c46a7903221e42e0831504d2175442c832b10ca0cc413682cd219a4d143a6864d0ca61ccc43b920b10e909a600d8881103222745e1889904d2086442942698036206444e8853003600ec01f82690d4e223c6f3880e84d3006c03a8073002e005401f807700f20cac445826927d1217e19285b90a22086442f90c721ae1fac39688690f79217e3b187e921ad206665b88190036217c8ba889090bf217c46b807500e601dc03c964304ce175440c807500e601dc03c921322121fac63b88af015a0f2c86393ea915f484c3f5872d1032099c2dc828d0432228a434c3cb0519206640c8869196e255a438c5d92a49206640c8871064a16ec00d88af1216557c44748afa1ae1f8c85a891f2c66233a438c5bb003601d4039807700f2220445f85d52c8652ca40cc69100d2170c46643cf8c7249c200dc3cf0036010430e88d6901308943e046e7808a3182362c65b0c6b15a433f43cf879e31cc020801b007a50b4469915911ca493c4668819077e108c8b685cd11b6170442f93c108124512212c18d0316371a1e7c01b008200f4a1687e3216a31cc469923b119d0d6e193880884d306240bb8f488037006c1ad88e48037109432483cf06b609a401d803f00360cb431a805f11f6) (ReplayFast.packedGroup 6 0x2a2c59787af171522a62a68555275e0cac5c687b10cb22e4c8c787f918ee2e2c5979309151522961ca927490c34ebc19585550a9a2e343d884a3114a463c3fc8c770f7221843e88aa317d24c245a148a5a75e0cac33887b5172521865508b4126122f7a3d8c7b70f622182450c33114d91ec692793a3275e0c542e0854d114a1ec41358331114219ec3bb8af515e22b84454898891430cc4135857111422bec57c8af11312144c2e685b70b2122a616684bc8f6322949d7832b0a9a2e342e68513249e170459789a517060efc2de87750cf622a45c3826725351dd62de80ad0aaa15c45c5930929f21ec457787752a5122a69d7832b0a9a2e3492793a30b8219ec3bb8b09160e2c0c3e58b04914b1edc9d7832b172609ac92787b7275e0c542a68b9f136a2f242de85130b22173c5d648a18af2177416291ad298e55d2430ca9d11424ebc1958a8b066229b421185dd10c12286927854d11420cc454b8a79151a29b432982cd248e563c3cc857119522a52450d24f275e0cac2a68b8d153e194c2e69167248d21862a6833106662a44504886114da19ec88882c50af255e4420473fa1a645ac0bb94f10986163c39f489b882e49ca44bc7fb0d9643b2445c1f303ee253225dc1fd03f6222c4a684bb0a0e17ea445c1fd03f6248c4a6841b2791222620e841b10821a1c2f78346910b09b419882fc90e713c4442869890df18bc226835900c521a61918aaa90c70b440be830c86cf0d9c25b845290bb471c04e82b690af16e49cd9248909f03840c6821e907b00cc07191b8906f03bca6a474982ee0b3418c94f10e924fca411c0e90cde19ac43492ca8b0b161c2c292a6903b26f418f89f48dc751bc1e686e2830f4aac0c3468584961a12005c23d26e21ba40608009001631b240bc1c70279201e0d881349003108c654477184ce1b620c3d30f030d1dbe1d394c68d6b119c26e41878ff61ad40c385d31755061e2e0818722fd1ace0bb86b28dab05dc870456f8cb615bc3f745fd9c160a147e84187830e18242fe46b38ff61d3c86846098ff6463c3a793af062a0cac2a68b8d0ee243422a6d3af0b821b520c3c5fd0ff64c5c8c7874f0f6213a42e088070c8e13443518315065620040c3876f102e2fac35986090a99205e53a817705f91dbe5948b8d219a2de20c3c6a306560c542e0918f05220b143bb8555030e559440b8b8d0ee20bee30782fa830f1a8c1958801062a061c3b7860f02ee0bea0c3c6a3062a0cac3b7880102ee061a40bc5c1165213448d68c1713f210248a28ad48d67570cadc45fd8ff61fb48ce86b30d6a17f42bf86931755201e3fd93129003260c4cf9399137d1dc65c68177133a4e644c0476f97ea2d249848aa88dab196c2b49207067248c2304cb49155215549848bf4830f1b5417e8609030d1cbe0bb888a8e2b1a2c2ec91948e2317042fb45c98c8e114a292c54522250f4605687730e5a4c2c1e844bda49205dca7644a783ee07cc04343c38b7a1cb43b980ad21f10d5e1e1835685c704ac014821a85bf00b4482835680370b7c18a801b11c621ec17185bb10b90b8e25384bd1142205c31d8033006e00e401a929d0fd61fa43b9873d05c6183c304931922aa2004298890e897b4e5c253c033006e00d44378837116a435c31d87eb0fd21fb4396873d0e2a0a3417181a304ce225c0b882cb2635006e29282df062a238c42e801b0b1209ac1338889221624043299156803716ec019803700350b7e19592510c7e1a2c18a803900c600cc01b8035094e23b440e88a510c60efc3b885bd0e7a4c643b791a1237a23dc32e8427222218bc17282cb05bd129e0198039006a12f425388a910ae05dc2de81a32bfe4c6225ec033006e00e44118807077e16f4135828d0e5e0f52253c033006a129c38881770345129e1668037006a1cf42e482e286df19042b884a706de244425e8afc8e2718ec9384525907a149443983231179149601980350a4a160c2c08713171a05dc0d1870d234243dc881473f8c1e0bfa389c52510e6213c4a785b721fe24fa2e4c6030c0200cc01a817703463e2c38645258a4a180401980390b92241c1df83d524ce1dba2e4c631109e253c2e484d10e2624fc31e88bc8e2700cc01c803506e23844771900d004a00a4ae980b48a4b213c4a78033006e00e401a873f03461c4c63b87730a4a4c6449f890709a20dc47088ee31ebe448c03d92388e7f05c40bb8b8d109e253c0198037006a0cac186830f059622f4439826505c61cfc146484f806600dc01a891d10e616ec41e8329154e1a543f587ed0e5a1c54146826711364edc8b981a3125a254c0ba952f109d2a9e31d88bc90f716cc909887b154d2bf61778686954f00dc01c86390a49006e00d828c91fb06dc0a588cd285644820bdc109036e05ea3bcc0e3047a23f4b294403846a08dc042802d070d0b5e32b83770b9e0f0421187790805005600a82d692b700548f74957802a47c24aac0152cf1240e00a8902929b0054b1e494b802a528a298c0150a6117ee00a85fa928f0054ae84943802a56820fac01503e9250600a8aa6927300548fd4935802a47b2499c015298124a600a90fa924700549e3491f802a4b12216c01508590b0e00a82c2923700549154917802a34b23ddc0150f751f6e00a87da922700548f14911802a479a485c01522d1241600a919091ff)) (q (ReplayFast.packedGroup 6 0x46fa444c8972c6521de1df88768fb7222420d841d0fb621041638346956f05a407e8830955f109c2508452954f0434997495b8096256a103c20704350dfe1cf837e9543054c0ab81591d550dee200949f0dde0dea296c52d2992512254fc04526e6030c00086c6949303bc0e495070709272e1f294e6933b03e41d694729303055c65849758a5a08724b9c4ed104613ba3a7c1ab18fd083e317820f0b5d1d2613582cd02ee0bfc3a791790e91254e0bb82ff23c244fa4a7cea31e82065c6e842d3804a0b4a208c411151508361068232928b196426f86bc825b04b44a481a9035e390249fc18b1de524b688e8a4892475314229491d8ca619545d8490f89d63d82486c191031a3aba483c1f302dd241607880869203038c07380dd1bc207246d648f782f205d44dd48ed9f0e4114275904291c7387c7b281911ddd12f613584bc917b128c213865d0a92513c45ad37f090d09e607780f1068d083e107827905a7008c16948a9809e095404348a19de6062c7d8473f8e7e1fd48e446b382ee0c64a7786b290c3088c9d082ed0d0d200621191448ffb082411047b1823618bc95a81888f5703c41a245fd9dba414c705819d0bf91d0e0e083448bfb3b748298fd10bfa1d0a3bad18d1db91d2e85390a28e870b744ba4285850a147c54a473d820a51a2338c65d23d118fe6ff923720591826505817512f1164618e85908af71974a9d867e8a9b2b8419a8a268823228454e42fd807200dc0198dea84d32ef45c4833115ed006e0bb915c802f15349d783150f62182417e9251002e10443db8b3104d22abc559918f082249449d783150f62182417e8017166209a44bd801b0fe910463db857b08220bf42da85110c121ec49d78315167a09ac9a38b328af7104453c45638e7e1fd22acc377156d10469d783150f62182417e801704d225dc3d88609077e52e40bb92e684d30b343d593990aaa1d343a5868718ee1cf417289448037434ca5c40178ac64ebc2e095e524a20cac31f868b0eea0cf40b594070bee167400b95e1003502ce122873080371a2c31f854d275e1704af2832b0f62182417e92510ac61dd419e850302d64cdca0385f70b3a005c0ff80d701de006c28e93a10af215542ac8439087a199c0c280b304d23f4481c8edd20d61d0c83a40b389460e2a00dc5f70b3a46b43db86710a3a4e842bd85550ab210e421e866700361394a29818508b2119c11a8269016610443fe8eb68823041c0828ef4816710443fe80b3202241a48198ff120ce3c7c1218151008e0e4c93640b3816609143a181511fe641bc7908047072249b23fece511b823afc13f8a7e816740146fb827f01651d0e1cc824502a20bac3a194a704564d9c0248e3688233ed47e08eb71f963f3c7848047047e05441cc926c84d31eac1348fcb1f9e37a47e694771cad09a6486841104d23702208c0b305b6394476b84111c4902ce81a90371e2a3d447388401079a06d405940178ce2222c010801f002d1dd62b186710af215349d785c12bca1ec417e92510ab218fc1a382c505921dd43fe95092a7a3c0c48847fdabca1edc27a8bf68f5f05840e94775abca1edc3ba84f509c51dd692893af0a9a1704af287b105fa15641a395110ac617bc28e93a1087210f47e890391f323b74705906b20ea0b6c0cb83cd132d158e2e095e524a2158c17e851d058e088c2a693af2a220cf43d88559087210f47ea87af10c222a466581971325158e2a693af0b8257943d882fd24a215642fc9407068d156628e8439087a199c00d82ed28a20cec19c82230eee17e496f94e70a021dd406b80f30ac61ff443088a90ab2200428f90111c06065cb0048019c1a405c13f880091533e6c28f8f8e90c33b7c28f8ed28ab3086410b8047029e200428f90111c064ff40cb85591301200670690171cfe065c4b947fd808e3f4c7b78eb71f763f2c72b839d0496053c14a9274830f05dc0c3477fa8ae51640c447518efe0074a3a46d5ab8e463c5d843c38b02131217ec2fd0c121ec440093af0ea215c43db86d5062a49a41ac807504261d341e1817724a22e7c90b9597172d0bf6304886104da20043db87b1275e0c542a6817705fa47543fe8a9d231e2a5a430c7510b8215c43bb8a6c900325dc30487b110024e644c948018a9a1edc4da91d50ffa1ec48c789ae8ea31d4440087b713ed20063db8a950c121ec436a874f22f21d44af294f509a230523a8c54d0f62182454a88010daa1d3c8bc8751249e53d460747518ea21b522c8c26b0b7a1642400c26b13e2266c28985cd249e4e644e5874d0b7a2b423d7c7af0a3e24323d7cedf05b640ea3bad5b70bf1158e7da8f771ff23fc475d8e5d048e147c1ce814f0086158a304c6090ae21edc03a93d924d24ebc195854d171a1ec49d1867b1a0a137483f8ff70a7241ca304d3af06561edc5c987750c124ebc195854d171a173432985c10eee1ec4927867b231e1fdc3fa916b0f5e2f5459f880117a11ebe1df84c108462a8c5f48b43137253e458346098f6e1ec49d7832b0c1e493c5c183bf172645ec3044775a75e0cac2a68b8d0f6215543d7860f0eea442c5c9924f231e1fe43fa8c7722d6218426083bf17aa4c2459f4861a48e2a7a3bad3af06562a2c9d7832b0a9a2e342e08b2f134a2bbc92785d117060efc3ba47af8aaa4ebc19583150c7e2184454868305ca) (ReplayFast.packedGroup 6 0x39760ed9509022600ba72bd24f017539360e9846b03b1392e30995389b9b3bcc6e6904c9c9318441c344038a8e100a723c46908e2076a71fc68f260138e6347830512aa18ba6f7c2951bdd373616d8fdc91fb041c16d88fc9a2b039468a4bcd9e7a3bcc749902d2006051c6e6473d9e7a3bcc826873d215d237e46f8bcc8b27164c2cd82ae9c6f387c7b2818d1f5938d696183129a1344bc6844d65865a09d46b24731806a1cc2714c863025536c67148db103223902719c025016938c6961830e9c5f49147d84e159f5e38840c68f6687fb0ff42d682111215341606f80eb1cdd10fe2ce843f087634126f1c0e301ca409235ece150d79189e3138f8c884b48242128de31d513896afc8e15a172188c9864d03848a08fc7dc4cdd99ba340a6e3c19b0332371a3a7c74f1ed138467b38ef103223882706c01709a5381612e8bc29c0744047c64207840e16ba6ffcf13036240626d4c0e501d6037c6d44dfd832e37d26fbcf811caa3c1c0058f7a9be305fc6f6c2cf005d37ae89783469b0336047c94de99f5238640cb8eec9a77477c69d4de1831606647ab4c7b828e054478b4a299462281c18f8a2898e3378481748e591ca31c248dc6170c5618a448d4c7998f231ea63ed66318f933760738cdc9bcf06440c98e009baf3a9c0ce8dd69bc7065c6ec4de19fce14e48104d058b264ec267ecd0519f937768128ffd20863cd46e18e889bb73ee475e8feb1e1a374616d82e69b9b03740054dc381ba35ea43ec87d1ecd36fe7d79061031e3d9a6ddcdbb1e8e3c1c0db8f9c9b7736ec7ae81b11df536ee0d692a29b7301c403684be9b5b12fc0b683469b4b06ac7404d8d849246ea6c5d611205d3236189832c9793096c95649499f523bb40c58f6090f336247c0412d991a04b443c894890432f247d7473b9de23ebc0c58f668d4f1cec353882120253626762818b1e9d35c66b8843b086210e4641862e9ae3235c6b84d83a5860f826c0ce05032e3b5a6bdc14b001500662cd80189aeb0f140534d6982a200f2676cd69019d32962ca85a507e92ca64858b2905bd2fde9eb886317ed327613b802e90430a647f0480d904220325d8c6510c9e2ec264ac04519d932360968ef697933d0c752818d1b852f0e0b682f0849f093c64647c58f8a2f0c5e48dcd1d3d316618c8327172131560429374964b018c6528c9d02aa00f258ad20d18b6325462a818b18b11cee39d86a685af2c5458e82d7164934266ba8d091d6535d66fe819b0332370a684cec11bc531b66848c6c87170ea41c54d71887e0fca6a6c18b1a9935be0b392789ad3009404f8e949acb0b440174d5394160c6c5094d4d99e644cc9bd4d4982c25172609c14f1825351602480470086397a676c04919d931b66368e9702963aaa696c035006e00cc6dd4d0f9a5a09141268fd891af185c46b4b97972e343a6a1c3871a7b146485e4d33808a34ca682c0e71a0934ee2f1928699fb33f46824d09829e342269cc1492ac607aa67ec0eb19f934de04e94929a6b00dc28f839d236d34ce02380431c6534b67e182472091349e0278251010d233e4678e811f3a06bc7934c15982a121a690c26f0435347e07280d91d11315e5508c569a3b06dca0e4c6d82a2053c0a38efc98d331b46344d179a8234fc3174d158dee1b84a3e49058096241244ccf4f1bea226480e4b9f809e021a113c203044d2e5e5cb8b9f036606c47174d039a06392406c8dda9a23344468a80e501be369268acde101b23932688c0e101d2036c6d64b4796922d1a687cf471caa06d47834d0982aa052474c4d059efe4cf47344d0381c2036c6d44cc7876e12fa2b3c3b1069e2f042b3838685d7092417546f9829e331a175c1510df20baa680c273245e0ac267ec0dd1c9933de1f2944899eb01441d2808699e7053c0f54ced808638da66ec0dd01c6369266dc1050265332e0af945c998f054c0a38f00998b05240ab8e9a85b3012416c48198de6206265bc47b028532c63bb82c500a9001e0a7937b18261bdc003875f06b932ae0a7818b26f606a4a3c4ca9897e1164653c7c326624d82649c0392531322e22d892e8c7f18fc20846e387320d343714c838b2a16941fc46ef8802511437788b68163039436386d30dca1b7ca31840b016131fe02380431c8d31ce6398c7f049608f47f44c7f98e63f7c120900898e708fc12682491fc931c67f5823d201531b6120824d1ee931a67bc823f1f09318e0f58d01018131869b4881e98bf544405a85c7013131764a583b7255d30560e6848085cf051ca0e942b05cd303e43181c317ef4bbc0174bf5946e0cd457847c59786066c3e24be98cc6121a5efd2fd2bd12f5605693189793064c0ca8db89787377462e4b9f9dea3d040d78e3e972f2e5c0dc81ad036e38c25cbcc69035606a471a400b852a002a3a7cb970e9e06a471d4b979e8a1d3c7294011852e002a004d205001200443714b93a14238841e69090971f39bc200902096f336d42008e14969338b42008ee891cb09141248fbe800b0e64002403b807648dc4724b479d9a38b47548e9d02964392141c2831be92cfe2489636967b1614aa04b2986d200ba582c5bb04ce0f042eb8b050f7a1e6c3f592250c024be2582c60b0bfe4eb257ed14d25f12bee269906095f304fc0e942df85be00ba197c965065e2622410c821063e211a44bc423250a))) (q (q (ReplayFast.packedGroup 6 0x7dc05982ed12960cfc33e8675096e23ec4208551009624dc1568c711cce2252059c16b034e21b42cc945b01fa0ecc47c8e81038205f40bf80b3057f235448840b3a6223afc0b5950d22460ecc07e945b081205ac246940700d2229c46a838b010e2534594823904020b5c05990151cfa3c9481c907320fe382c7ac829502960e5c0198ff7057e4f64a8140b3914e199c39293d9016638ec14b8f10816702cc14b8fbd200e374476140b39a5a39cc7488e6d1c563a146d98e59072e038c05947258b4238ec7398e6d1cca0a4c3924e81a79624444a69651264648ca47cc59928b6005c43692f511f20cf41628e8091f31664a2d8fa92622070443692f5034e23e4a034fab9c1e40640718d7a91f3170c03493811dc608dc13488f89f531664a2d83b310da4bd407e816b279624444a694072b8a17747d448f99cfa40e480a8f251b863fda2d0c29705323f8a2ccc86d0d7e07dc0b58599198e23544a6459983ee168443688f902fa05fc0b585f90b320cf416393d712963eac1f58db91f693eae0b588d51f553ed61d782de91f305ac9e588f91116331a47cc16b0bf216642fd833d17ee23e418645a19f6a0fac4368edf067a418c9d987a08b3316642d085f09d1b1cd47464fb590da3ed40e08fb711aa222a7dbc0170bf232c419e8e809f6b07dc436816b279625347d5c4b70bf53ea613490809f37188c9194f918c9a43a27c2c65521d13a063d0826920a523e63168f9090db05ac0e18f851f36516c1d980170f6e0d0416285ef122221b4919893b106a188c3258329061a23e26bdd0191e4e3a0481e8d7b1ff53e6e7c281c302d63e6c66384dd263e53ec14f87a115f53e9e8328ed120623c74908824d05cd3e6e3db84dc9f1f01548d648f9927a225487488f89f17360c05d4f859f0a13727c3d295115248ca7c2c33d0f6e3b7c1f54f7f86ee225a7b1c1ab26a1213e7d5884f1ec53df666286f91d613dee11f82491fcd320e03183591905247e48f8312814f09dc0534f798c2e18ac314886e9eef096410d4f75a34a58827b2cf651eb606dc71d490f921e3d1a70ccde509d638623a5c74b1f6115d62ba8573010d3dbe04680911b690a8e91085ed0bd20a8a7b2c1b91eb5354e04881b92d0d17d62cc85a10be928a66a98a289eb739f47ad81b51e493ce67b28f39036e41ea7b0d389061e09dc5944f5f876222a27acc0e301ba36aa33cc679035a587a33ccf5b0366390a339c6790ce618ba05bc0b7004a44e279bcf471caa06e47ce4f058bd23c12427cf37109e38726a9cd53062e0c945234b719cfa3c940d78f98953f2a7c5b889ee953f2a7c193832915053d467a88acd063a2fc27a8c321064e2d1261dc65118752dc64cc832512fd2a7e56689ef06462dc23d0ca9f0f420c949014a9f96e22d1418f8a828f432b3418b8bf080074dcc54f86c70dd2000c3d04f4d81f2539c96183da843f03a410f4f058bda3c127a5c9c113420c5c4c24f43866626927a0cfaf033638820cccfaf03323bc25a6c9892c1226d2569cad3169a0c845c04f3398b22cba75fc27129750ac62dd8ebe845b08b41584a7b865229ea336c6370cd9265618f832513293cb631992fa8cdb19348a9866c9e4319545d74f1f8b664ee2786c94d0cfd106620c8415010d3c2604195ac9e0b03e4a894f03a2de4eea780ce5303763c1277ec5990b4217da76ec5a70c5625541894edb9eb63b740c88e0a9c6f24fc21e8e369d7b3da471181911de5382676d8f5903223822606cc0d015a2b3a6f7c24b048608f47db4da79bde0a4c14b8da69bdf37bc6d54e2d9c5a0a5475e4ef785b609fc53e4ef58b8e403264ec11d04ea32741894eed8b3a1654b4b85f09dd30ccc9cc90d5262d20e607988389dcb2f04a9891369dc71774abb4edf876e0ecc2fc4d7780c60e741c88d769da7170c7694805803e0074025804d03062c5463c880481870e4420080c28fcf0ccc3f34ed99d1a06ac7b24ed787ee17c2769c3f70bed1cae90985b30e553b1e8b791710d2d3b062dd8ec08db70a5c36d4ec184ce54da75fc5b315293aee99b8e208b07160c94e4b7996f23ec21e3c2d3078d3ae62698e14878b0f1406842a9855242da75bc4a1094a515a49fc93f24112de677981971c452d265a4819716f13ace733902c9d5b0b6c7df4e67a1be0a4c14b8e669ad3402c8128ec5204240746828d689d57402c78982e71d890dee1c9837a9d4f3b8470781911eb90a0e1418ec49d4b3a9475381b7037238f2753ce4503763bea752ce811e4e06d47ae45a98b2e16a41fc493f927e3da2751c34d07220df2750c393237537f66fe8ec480172d1c0c58efb1c8a002c7a54e9fa71a48e40ee4e838f860de438140c380a61b4c88686c70dd21d9406188b71d053a7638e964e9c27384c0cb8ee49d3705240f54e99821201840984e95a5e654d2744cfdd05b63bca73fc113265d389683e8f3b03763a3a002c0e5000937c60be8df098af13647124901829e315a214c0eb12010d9e2148366900f05244034e7b821e4a02412c24510491f4e0cb87d29ce308ec9a943ff828e0ffa66dc14719b533160a78cc48a5b096c29647158a2e1c52429c1cb10a50aee02382ba80ef0ecc03b453b8b9e14ea414c0e110511a16075868492671a3c4994e6b9bb209fc7a44e699c4609fc7ee4aef866a0ccc5774e639c7e061272fd5892471) (ReplayFast.packedGroup 6 0x2f3c0bb8213184e2c841e088bf07960c7456342138caa084c1f091790ff6554c57f4213963223a4874407587ae01d410982f917da2f945fc91bf0c6645e43f6962715550be617c8bdb160e2c1455142f9ac0e4afcb188be084270c84109817705f22c8c6148c430bae0f04319860f187e131c948869b1815131e30586050c1a131a34dc633082e12ac62085130d3616ec56442f9975a46fc8bc956f14ae2b72109c3211d8e084c6128b130c6609b4198872e84270c8432a92bf21d22c5a03ac3d705f22e1c17c8b85237e1e6c8bc87730e5a1fb403a8213161618e4b138a8a8427223430e836f14de0d6458185bb17a901d679988cb24262e2c03a836f1516084cb128b8285f30be45db8bad07c245e4ab78a9c85f307e432184b30d8a226c48e82f915ea0c8487442f9959a0be41f091790fda2b8487a8af0959b2bcc1908f84959719548748b0c957f58cc8a693208c07021c488884885f30c8432a83312b8e20243fa90d305f2549c30192911661295e1908a5707c12a968df8ba6953f46fc5d44a839d8e308a52bd1790fda4c82474c31d11d127b6211817708ba46fa4f0d23b0fea45ac1f0472bac6a1fd2307c5110e5515fe196834287af26b4059c0b307ae47745c480b307ae477c3db8bb9176255ac2bf8c37183e144c2e7860e8d2f1ed430f86130d7e176c3468777235a0b141da95791dc61f2420f81c90b5e0f8c1a3826f1dea512a307d24f157e164460243d797762a7c05989ed13c219645dc863307ae1a5c3f191a10d7e183c52b8ebf039e4c924f6c0b313c219645dc86330d2e1f8c8d089ed07862f9a4f6d1a1078646fc5ee49e18f6a02ca4eac6492ab90f5e8ef80b285f743dc8d0817705f654521e1c17707860f5a4a7c423129e489249bc5c7126d183e8df8ba287af1a543f191a102ee1314261858f0c1e0f5a059c0b31359254e3118682898f163426340b381662ef24a7d1792aa1251e1e09149237d228613885dd058a486c4a348918c763202442c32b112115c62b880751eee1a1a059c0b3276a2a7c4428c391d8e307a442c0b3110a228413885dd1d7e0b14157938d09ba4f64b2648a19142221249bc3710f39228654f95f30fc64ce459385d522da0f046154885959a2afc15a8a828f3b1924806440f81be103c99f42b58c764eea059c0b3056a2fcc5f384230c8e1704aa286a309a22a945a2831517a622842de80ad228a0efc3cd84090ee61cb48d683d516120d642ea826729f2433c5f782130a690ad615a8bb9110a55ac5d7857f966e05dc211845d227d1566211858d227d14fe0bb89530b12457222ec2cd0c6e16321f0c1771be50ad600b80b2827f44e49b140f18c3e3de2059cf5101e22fcc09f82b5058a03c45f88b450c7617745f98be70caa02cc1f09461171a2fbc2e68f1e856b03c45848bf317ce19545f88b4504d24cac3fa86c925d903c65dd80f117790a7e112853e827f24dc5dc40f1827e177416280f128c22ee43198baf056a1172078c0f1053e2ebc22ec3210d2a1f8c85a923b17450f862b4865b25110f7e08f81a2856b16ec2bf801b157d0a7e2d9857f003630d209fc3211e4209a409f82cd166d04fe9a291f90c762b9a078c63b0c722dba059c0f1177202cc4f08651027e12348ef89ed1efe2752059c13f053e4774078829f0c8e5514268843d07be0ad405980bb08490f7e078829f027e02cc9c086110c8e551426885c10bb61a343da8ccb0c3e0b1446d80a32a850a7e09f80f10166156414f85db0f6a332c311879d06250a7e09f80f11772176c2ac868d056a36e462a80b3091a1afc3da91df1996192c30f879d058a295c22e809b07be05849ef8cc711a6208414f84d287bf3d4416281d329ba05dc2e18bf117a618cc938409b817602d47a683e107be170c04d83f488bb253c22e8bf08ab305c409f80f11772123456586bf039e477c5d88ebf0ab2295e52b8c39163a2afc61b86331d82589a2acc45d18563dfc624445d884618cc261879922f21e1c3f6845d2c4e1562565c13f02e203c45dc80b3091a477c6658bb1058a253c5f38aa517ba2fc45848b8d084616ec1e085d704ce144ca87494f97762ebc21184c30f3245e43c3956f08ba15662ac8aca827f26b4059813f129d369e9279510929f253c9c684dd03b11e762cd940f0f5e1e7261dc63325264c82442c64d18751e766dc8c55198e234c2f8413f8f3a4ecc09f479d81e202cc09f93b519960b141348bbd01e22ee432680b3027e05c49da86472a8a134466582c5062a1e742ea86b10fea45ac8698885114104fe07882b5247202cc7e3953519960b1421c84d30b86137409f95bf07ee058466385f099973b7c6d6494f89ba38da2c2c58522b924de5dd92bf175d247e91c886c81e31edc078490d8d1e35ba47cced11f1a062c7ab400b801637da46ad2151f0122865f3924917a51e76584879d163903c626e80f0912b253c4868ddf03163702436c8a11ed11c966fe8f80833306648304599887a4182161c43d215504fea8483b301fe0b14ada891081e3166405995090e4a075c0ec8161027e03c401182c301a11c962cc80b31a9219d616295be858712e425b82c28b3302cc2cc867d068d1666059859902da0bb433a895b0bf119d60ec8ccb03b51666059834685af38b40cb8da6816705ac05982d728b6331c19f85f88aa318b448f42d782d6)) (q (ReplayFast.packedGroup 6 0xf0c5c242f98aaa0dd42ef8b8c856b032497687e90fc646843d682b50f6e44fc0b882750f6a477c3258ba9154a124417c89370aae2e9215ac63b24ae2e52034c607056a0bfc5ad8b6d0ba62dac4358a81157e455c5b4865300d22d9a303c2b505fe2d6c5b68b6b22ea2d4217fc2b505fe2d8caf68b8085ff0ad406482ff0c0e3c0c15a82ff0192181c544887f0b763222303c3c916ca22b445886550c0e2d843198491257a13b427788230fae4aec3ea460780d229fc9668b5e8b170ca453f42ff856a0bfc7818b5905fe0324544887f14ae4ce217fcb4f14fe0ca442b42b585fe0ad45da458787822f7a15ac2b505fe161c2c592ed0fc642d43038ba08b174bb43f191a117da56746144587a5da1f8c85a8bb70b0e162c303c5d30c0d162e8e48915184a308c76e864d0d5e17542e18b13234609c444982c52716242a2c3cbb7064e3b1c5db92ed0fc642d48e487eb0e5a1dcc1938c2517fa308c32685b90d5e2ad42c585890b0e02b416290cf07a608642049531184124861628869865a0d0217fca7b05fe0ad4af680c90caa30bc49289210c6e124443483c908464ae44b94869819213a46008abb12be02b426e84d31c3d0bfe31d93bb14e50ad615a8bb5056a21a417f42b585fe2a0c15a95ed155518f631e8558955714fc5f142ff95062b4c53d8c4517da30a4166817705fe567254fd3ed17c92a0e54f8aab176a2a7c5558869819213a426e80c9064e4bb43f190b523922a0c2748868955757b415a8baa953f032453d8c4518520f0497687eb0fc61dcc8d084c502e22b2458291c1164622846054a7b979e29ce97687e3234246fc5d64a578fd61dcc8e0486980d2465a14fc38b053d1f7618c855889874ed44348add09862aaa359c64d0e911ab62ea8267230d06f61918c0b17da0b3413581bc8b1b310c5f58c07077e1d2435986ad0b190b5632a842325721f543d184910c6e0b52337c5c10922563c8d6855508121f748d94585a34e2df216ac4ef0cde063c16a858492e71e8c3ea897293db0c8453d49e18ab22aac0568bd88ab30b342ac48b398362dfc5fc8add116621a6ade88688e930c8c3a4445d82ee1172261c42302ee194422e84c292bf540499b8a5690d721ac4f6495798b258145a549279c46066c0ce8fb127aa3bca468d003209a3a4c6e18f3c91670b3425e488d84d629ca43fcacb2ce60c9c54445839d5a402a17fd10722f20bfc3f685828c0f0d54357440f8802103a2ffc0c9065601d229ac0b92baa02ea1eac3d7019258a403a4389805a0e221aac65511190a7e1aa838c81930f5caf780c8819756241a340c980ea0f5c06485ff0a6a30cc62285dd0782108c4af889304e2561c1628ebf15be307415780cb248e02b42de91450f360a7c2048773189e17e477e83d52716151c1ac82de8a6b032403a85ff07ae181c5638b6b0bba09c44ab9587058a3afc60482af271a032c05693d918a614d461e4607884657b4162958716c62aec6009247228a1e6c2048c77235a17e42df8555261230b22ffc0c907ae17fc6228b2d186646fc3cd83c10846257c56f82672c1a31343038acd1839181e2de91452a5a1024aec45ff819217fc5da460584ce0f0430286070c1642ecac5460587824894a9f879b0c0a42c22ffc0c92b0658c45d5458f8b7e17da144c23b23ed032603a828907ae17fc5d680c916da2b2486b87eb18ee1dccac382c5181602b4b0b8409235a17e42df8555261230fa064d1bf22f21fb4064858f2b0e21fa2c7ca890b1e2dfa43fd0d721ea2aca2ffc5ff2bda3b1c435c32706522a02064c1f9019117fe1eb8289174217fc99d92ed14fd17fe3f191a12492561c5ca458f8c66589a2c5cb13156a2784ab08c24859717fca87428987ae0a241658b6d18522c8c564836f8b76435c13387eb0fc642fca9042cb85962bb45b28a89078246fc2dd879b22f21fb457342cb864e18ec16591bf24e245e43f690d7156621fc56642cb924e2af456690d70fc646849248c02851301d41eb828917421f645728b0515010a2657095ed257e0a2455c8b6121ae1f8c8d08a9e85132ccc459865508460c9c43590d70fd61f8c2c5872d23420b2c89f84c111a205c41b78313174a168c3e782b90b1e0a22435c86b159922ce31d88b315992b86af68ae095cf589c2ff90b095c3108c5ca924722f21fb487a8b328a6b19242df853506a2468a566c4cb03f2105c44d9163096a17ec488958c819309c416285dd2b323afc90d82ef01921f6c4a685f8853f173c14f4acb97020c8c56f4a6f96c60c8c55d4a57817202ec9c6802300f62be24f6cb6b06462b1a4f0cc2706522ad24a3c5e1056523a63198b7f0c7631423ecc3271d8d1ca61358ecf0e52468487b87d8898f0efc2c8831d098d0c062de8300919754d47e38e14917f56fc1a3455982ee1562397c3190e5d14fe16683190a7d01d61eb93a300e91636302864d180e164456243e1859a2a5421183e10c7a1632446c64d17650c060bb83bf098e0c02397c65113d919ae3358b0e898f17fc263469b8ca2300c4f68b588cd72784565426f9f1a38040c68f56845b09bc116460f9c4241840ce8ef0822f4f7c08b83cb8c42114a17cc6330cd50adeafa8bd680eb0f5caf783d705f201d214fc3770a26108c9128407128e1e6c05e82650f720a7c15b42f9865a53ca109c5b3296501d603a8b9100ea) (q (ReplayFast.packedGroup 6 0x2bcc57f8ec716011ca60e381c906820c5400d81f92222077c22c81a7023e4f5422482ff0206446c325873f1f561ca442b87df1c7a3c4c6a98efa8e7f0bf41a08315034e06967d584f10f4a1c3c0d2819f0e7e409c6a98e8a8e7f215c459873f02b2354c73a48b39a6622cc733955891673c4c7378fe70532204a15bc68f084e168c2ce85d90626186c3118487056e564a458ce671ad1160e75585831d890bee13482fa8603493c5cc8b89177a2bdc1808a92915b17dc2fc85d922c9225e2a48424911b212411b486b834e1f2e79d9001209640ac6e18e8e85f72ee43e587e3216a0bec98b8bf290af0e541cd908888bb11e4239845c801733f463688790016252229ad24f0a69130e21384c29047375c0c981951b89200632193be86ff33546608d5f06fe356a3fec5472cc111562138454894b129448347bf8cd21efa13bc30f04ee469406881dc87e338241f88db10492354cb43808b1ba515d62ba91d68fcb4b0c8f247dd8cd251a237cc64d0df11f562a4843d27aa4a2c24147d18cc62fea3e5cbb926422eea335c66b226e3d822a9c6632b02154c2b684a68c2b0c341878623003210e4acd409980ba114c30a80988f7305640a6849511be3c5239fc159029a3c3a397c16522791c36975870c8e571a3ca994729977230ec5dd42e7996a325c67388c105cd065e0318b25007a065c63545f58b8617d41fc463d998a18f230ccf6b1ee608ec7b64001806a00cc0008dc11b465a1c6de45df992a191427585df0c320e4c1d090928c331b1c3c086fd080241c44038f2a885f052c3df411d885e0b4408e44858c26186424246f98ca62f12369d67d09011ace23691308c7b1be47be814d1d2d17fe31e85ff21360e748454521a94e14841cf90868d3734c43698497008e010c730463d873e18f2322c901154219121e2d137078a0fe403f83528d2f319c6758197194119be4ab8c5913d919ae00c83f90616244c311862d2c590f161e283f8863b104418e8323165d19167c1815102aa3ac22efcdaf0bbe393a31ec3990742423a303c395073642122ffc39b07464232257c4af095a021a2efc1971c4d0c6618c83231515173e64f8ce88b8f01bc03682f08b6f029c01742098ffa082477a458d91e6121a2b1c25322751566275837e8a7f128c213865d182a05fc49944c38a9210f424244bd873e015a22ec3ab1a850f869eb938087ab50b489b880e8577037415d42ff88920ada16ac0f71b0506467668f55032237ea146c28d1ead0ade0b19278840f4e8412d85c7040d0ad60b1944e851b379c76841bd843216dc146406989ba418a00dc069056a01a40de84e90b82006c00b91df0f6a53ec30983152a8a1a5c8ee924f166a2e8415b8bd115462c1c20585bd015a175c8c142b7859a05dcace879f23aa4b3caa7888c837b006c0348017276a493c0de8b690b1a2b120dec5c1274a0c5492793b5037a2d6c6148bdb0d662ad20dec1bd16da2d0c2b19632837b13a426e82b70812539c71182d5037a2b2216ac3c10ba658cc5ef87fb031a57f215bd1ad09d21374851840b17a2302c7c8866a830f061c4a493372495061e0e195011bd1006e03483d50036061c15b8423002e493c5ab82d5150d0ade034818707aa006c92782ff08162cc20c3c069002e0f54274801b056e47748ef83e10f6a1704a7d8613062a551434b924f08ba2f5c0c38aa888bb29d48df91e1259d0f861ea82b700d2006c8ee924f05fe102c3978b8285ff0f5459f801a856f01a49da806907aa006c2e0801709d24e949278315097a0bfc22e88b30ba6195426182b70816108c0bb914507c1130e5eb863d1821117692784bd0a2e170434585d92a564e9418a84e909ba005c24886510c6e117466c840b13c2386cad48e16897b17049d28315249e005c25e88b30986102c3e5880115a9130e60b873f17ad12f600b849108ba33640c384c288bb17049d28315249e117434d8bd888bb1cacb1942ff8bb217042b284ab0c8a584c1d690e685ab102c8a241878816200200dc069003647748ef924f030e2d045af8b4f14fe108c289831d0e5216448a282b90b961024388418780d2006c92791dd002e061c32886370fba2e120c3cbe117fe2ae416683190979006e034801707aa108c16a8b6516c2195424892b90f4613b420493b51682061c00d83310b962b8c162871085ab0f54211806905fe194431b8491276a117495c82d50f461f542ac84ed09de23c447a88230cde581cafa445d8ca2108c5f28a9f0632117217fc01718624ed429f8be0856b17fca1d83d680d301a415a82ff16b62dac8ef8b670f6e2da43da86230b9e21ac99045cf8fd61f8c8d08561244a56740b885cf16850bfe15a806901920bfc5b191df16f6195c1bb91bf112e1e6c24684910f722df432187d10cb24ada17fc2b500d2032417f91df237e1e648bc87870f5a1fb43db8b3b0d6e18cc8ac925923662d549ca8b7485ff032415a806923be2d7c3db8b610c6649645a782ff0b0346cc3f287d70b0256ba17fc5550aae475c5ae42b5856a2ed403482b517424bb43f587e323421584912959d02e2477c3da862305fe2e1c2e7c5cf0c160f0413a831304ca545ca9185bb158224dc55642ff971a4c945618b05163d0ad603482b505fe03243db91bf0f321e1c8ef8bcb0d6e2f1a17fc94f056b2eac03483270c764bb43f191a1056a) (ReplayFast.packedGroup 6 0xc140bf817d0d1e37ac00d912300da23fc0f785c303ea11e488d84370c92112491f83fc83df0004891814500363f1c0e18deb039e073426b8459034e134c7848d112c923ebc0f7871b0dfa41f44038f3a83eb006c00081cd1f8e448c0a2806d023e070c1a18347065a0c1c182817f02fa0c546f581cf02e211640d383c90b862ca4108923f0a3a475c1b885ef1a220fe41dd81f50e1a067c0d181ef00661c6c38e871f0e421bf43ad8d31041201946678363092e422a104cd330d36148430381351e6107d600081c3068e0d0c1968305060e448c036817d02fe2ca4108923f06e2170c6f581cd1f8e475c2f783f90776073c6888145023e0c540b888ed003611640d3870d033e068c01980c3047e3ffc2758ffc818723b469980c3026a1c14381874503ea0ba2061cf2f1e5238f40618f3483eb46e424985212139028625191ca800710eca9a400180020b141648003271a028419e81f30392071413b81f527660bea0fac12b00460342050c0010006012c163801b0142135c0fa894303ad0286001938d084a006c35c8001058a0b24001938d0412005c442924f0b820b1c22c85490c8e503c06886a1004a008c0508eb7088e04ac38a900d01063c242be85ff109e098c13488df121e38640c68fb284c73e747938f5d20ee13ac45d4209803600040018343271a0cb475c804b1dba1a3c9c682c50b865374a0785d90bd24dac18983c50c4618b436940a78cde09ba001c00105920b1400d80a703e6082400080a7067a4ecc00080032a22029c0f981f9067a098c71484d30c1d098e0fc866f15f5000e927801b0002029c13181f3067a0b1c00182e305f6218c2e1801b05fe01340e384190cd50bfe13a913921b2006c88885c306060bfc1464303861a18b418785ad0c2a0fea17fc5ef0832208c47088d90aae237217dc66f05190b8e001801b0002029c13181f3067a0b2416282c70d7238c4a3a96710cde0b8c0e385c3084e0f5475b836d0132179c82b954b11bd0b8e0538003000251d40129139067a0b24718866f03e60b1cb38801b0b86069c2138eb706da02642f38fa68007006c00080a703e607e419e82c9058a0b1c35c81a70a9204ac1718e2903ba444400f802328b219bc17d8419247a0e3c250836d190616a41f982ff08f234cc700905f20ba40c473c8f1d20b6340c68f87b90802000a16fc04d128607d215ec1370413443cac08d26814f00040539511112e074a0d2d3b309a5029e927957b00020b1c00d81d3026e1064164808703b211ec2a481391c9a0d0c19682751dba242c05383650b6d029e34785c31d92179c1dc83ef0e75026e8d688ac8003006c1a3809b03f207dc00081c503e6072405380c5a71a3af2053c5c10256493c32380230d4210f4241876f235a0342000c09b0002191caa24001818a006c1a3809b068207e40fb81f30d3a109c00080a7032222a47af8aae832317e4adb841f075a1722053cd6b0b821a2c0f993d504120bfc01487d12b1d00061a380c503f207dc0d29571034a006c1a3809b04c60d0434e80c5266e221434582df003611640d3805303220a0c75e80a724963dec21481c708ba0af40008b470e6e31ec38092750f860e4c79742df868e026c1a0869d0b824f542238029201a0884472801b068e026c9ea802906821a742e080c5088e4034110854903ba1c442ce868b05fe11e421e9337110a1ae422c81a705fa0ab47d58ddd082236a415b8e671cd60af46a987371d0e3a2c3ab8e74856f4084737901d0dde3d3a0d2c01b068e026c1a080c503f207dc2139337062a221400b81f303be1ae40d385f9081256dc20f8085074e0eb42e4811f0a924f54171810305fa31cc1568fab04d2237c20881a5245a05dc73540c5a49e026a053ce670505026e1a3809b0392029c855409b86820d1c0fb80c51ad6026c1a381f3018a0b7c05381a7056d0b7e1a0812b05be043c2cd8c8c85bf04ac104889312410ade1f88df881371f9419692c30d1e09d404d85d9046d08260958029111a08ba062c0a7018a08240ee854911c503ae2cd8950818b006c1a38341014e07e40fb81f3034e08249e581dd02720cb434782751c6a3b7499b92c328ea242c04d85c3018a022407585e507ea461411c86a71d1a40a2075c0eb0bf1098e2ec855325e108261a380a7038e21aa075c2630831031630d8bc9041226742fc40a780360d1c0fc81f703e6134c2e18869014e4f2c06280eb082a180c3ea8ebc81d7170c2fb83f70b4617649b59137225a0c4a062c869014e4f2c76e827500360d1c0fc81f709a624dc1a0831511421a3c2e183c922221ae474f938d018a0fbc71a94751f1615242fc88ad0c36009c2e585d9155e15f41c382392c7222c458c8a711636556c58b40a790d209d400d834703f2134c49b822106820c5445091110d72069c0e481c7056e3b7c21e84690d6a10e408e93d3046e03ac76983d9014e0b7c037857d18e61cfa075c34703f2006c0fb84d310d2228413a82b708d21ae435a93d3046e07240e38937044210f40f984391dbe0f240d380c528ea59bc04482390b06377445880eb0e6a2d1c6bd8e3d1cb6391447e8e74856f0d1c0e3886904ea006c0fc84d3126e08841a0831511421a3c17985c322221ae40d382b70bee17cc20480c511d60f8c20a83d90aaa154c94f857d0b5e08e418187290e7f3a9c6ed85830526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15249408023014e224cac49640814f00040b292810046029c09b80c10a92074c70a869f2b121cbc3bb80d0826f0bc412e8344814f030419680a68183006c060813700020cec17180c301ea51d400e81692cee128475b82610bf5030609b9337249e000409b9475004a3ddc07a833b1c620cfc99b808905c619bc06183c9271a069cb3b83ef1cf2415c768900f20be3f2482e9059052e037c0608153073e090ca6786e8826f04dc00b801b026e0b8c15f41ef82da0bc403e8e56826f000409b924f2b1202ea09bc2e3271a006c00081ef2b1202ec0e98e4d08ea04da0f7c2e3065a07ba171c01b000211640d385492502059429a848b004651d405a80f905e2128c33d88bd0d1e0cb4337922906fd0b7e0be853f28590b4e21388008023037400842bd90e20af42b78840857f135c212873b084e190c25193bf09a50af632e8427285a128cacd42b7884e184c331936d08a6134c1b6837107c6512c2fc42639c263e7a0c7c18f2b0a3d1a0c7c18f03363762104c0e9294d07d6a6681e8832737840c98f4683d307a431341ef8cde23e20f4cdc71bca067475a419f831e3aa20cbc3710c92114a0c4d3371c2104de71a861b277d030e7788f670326418204bc2b72049008663e8ce48003006c00080c30042013409b8549037e0d1c1a182c7058a0b244888197012e062423b846f041106260008021037e0d0c00d86b9018637ac1a382c7058a0b2402681371222065c04b832b0b820e3c15e81cb0a9204e49c08611031244e40fa8d450036493c75b864503d1025e00d82bd037e072c2a48137065a05fc1828307012e23cc67a83811cba08444ea923e832f0b1c16f4097884e128460a861326da2abc1b684d28043030c00d8021012e0b1c164819703e60cf435184851296392a0cbc0c30cea025a055c05103ee07cc47984a7074e17e204bc02100361fc4061834703ee00041a0832b0382577c0d38427249e098c0f7819104aa2f32010c0010036065c7e3802100a20ea404b84a51221025e0008347032e008400d846d08c60d043f880510752129c0558097047207040d384d320563a3c71086db20f902ae02883a9094e170c424838706a6392401385190e561a3c1828e3928ea10fa010c0ab003600040cb8fc7094a128424f82c7120a030ca1b8e47067a198c8cb801b0002065c7e384a5094224440109139058e0b24a2c9111126e15f4000912f032e3f1c06181a7124e3e9a055c0c30fe2465c0cb801b068e1fc405580010382030ca1b86630b863b8c7e381a7179a4d7c6e68b36815700041a381c10036030c1a0819703e63b7ca1b86630b863b8c1e4831503ee077c7e38171034e0afc112804f26be08d445488ad0aea08e4ae284090b9632542c190ab0e7a123421c84f30f4a1b243879321033e068463d80e305a60b8c055827f2d0e396a171ca950a7a2b5a169d0831faa34d483642bf9f8e069c5e642779cce40647f382991cdd065e06180010036065c131c4272b29065eaef8675068d030e000801b039a070c1a38343058e0b240cb832b01863f1c0f7c4a509421dfa061c00103860d1c00d819705920b1c0e684d70d72030c48381f503de11cc104ccf50b9107d61a1832b062a0d1c162830083df00040e681cf03860d1c162801b058e0b241a181970656030c483877f2b024e0411b8d33071e01c463681ef227218442e08deb0d7207a600d84270c8e172429993db11da45440f48411015a386470e40c383de00040e1834700360d0c0cb832b270244e400b85c10d160c5416282c71bd6073c0e684d70d7211640d39123021a191c04181451e1206243508d111dda028c1698447045e446c2f382fd060223b468180c31f3a3ecc46f41efa49e065a0f4cd111a5a37a4681878116924a820cbc00103860d1c16482c5058e0d0c0e6801b09ae11640d3832d032e35ac9af910f045e198cac085d9005a349c0a281ef09a6236c39585eb2962119c0f441ef8002070c1a381970592006c162910f2b02349c0e684a50002070c1a18347065a006c1628197221e198c02784271c7211249af90d9222207347e38be908fe0b24ac08d27028a11640d381e99a1e3cec82590a50f7e42b20cbc01b0002070c6f584d703de065c2699534832f07bc00081c306860d1c196830702fe05f4347831505920b1c6f581cf039a006c26b86b903d2065c0fa8e470946098c5dc827711fe082213bc93b12322afc49e41f5803600040e681c31bd60d1c16382c903d2135c4838427182a184c229836d057d07a62e1805108ce241c67a88f308323b5a0cbc1ef0002070c1a18347065a0c146f581cf039a006c0fa8e4704c617bc17181e9079231b400d8343065a1a3c1a391d7247e09dc484819685c700040e18347003637ac1a1832d03de073c72382630bde0c140e68c6900360d0c196868f068e069c8eb923f05ce09de0018fa284c70c143478d7083eb07bc00081c306860d1c196830700361a3c1638deb039a09dc0fa82630036073413b83c90386073c22c842717d23054309845306e2216491f8d2d11da07a46f48d030bbd09de32e94c5090d07d60f78001039a070c1a18347065a0c1c34782c71bd6006c0fa826391d608269e683d92a6907d60e187ff039a31b40e78d3308b2069c6888fa1084e2fa460a861308a6216463491b91e0e1c0c09a41ef8002070c1a18347065a) (ReplayFast.packedGroup 6 0x32642fb4003800601d430f859d09461ce2001c61f0c2e000c34143cb8c3e18a445a40038796187c30b868300ba447c001965c81e3116c37740038b4e18ac0018387002e3232001c62501e201740b2861f0c2e19fc1ea806306b216743148595000648f4b3243d587d203e4a08883087970f2c03f806b01fa240c90f43cb80ea187c30b8683000255f21e2c15902ae339a03ac0751b350ee6678814d19690e060238045197101d603a84f5070101d630f86170d060ee40b2912300e90eee691823b1a150ee603183590c521a2203ac5a700ea18ac18940758c3e185c03a8d9509ee13d4341805d2cca03dca00437f848608f467d407586fe01d41c38595228e0cb21c3cc9f0b9e316c0ca8cd080eb061427484d700e90e0631284b301e10dfe30f86290c56189430b84f909fa21ba16ac0f705aa02ea1b6cedf097d01be038806f2c310da6671800f00c600e466186d10e4e5a04738436586ca339c0a58cb486cb05240aa8cbc86c707340c2435395ba02b460d431d80aa3b8a187c5db032d0c0e2f395fa8603176c2c742ff8b7e170c9b293db0bf10bf6105834685f70434a9a42e7864628c2171cf37036606b4722400b972e002a16fd3370176544406542d9954e0662169cdeb251e233a15fce5f1bd50af663a8cf9031a337a15bc44924f109e6ac48278851b16fc80640a5814a060a137ca6f064e162a131c3270652281a108c3e707b21caa0cfc5f904c2176c8ef81ef032d00a62bb8028832723e40c9819f1d6907be04181db810a0bc20ecca23140a2894aad8a2083173e74770818b1eb90756772820b090d035606a95d501a507061f48cc8832f17e49bc85f683230e441cd8d72831f3bdc7ed41878bee17e42ec857c82fb38943e5416d909a21ec428415382ee291208ec18f04dd040626f93bd09c5031e43e87ca8037000400d800109c5026e9a684de8133184c1e5401ba77a137a001c02325020262000c01b0006026c06381f700020bb4338867b101e0eac03940c7823a000404d81010676031c0a988632502183a0a9c001013619bc080833b20c10406080811d8002026c19d93b28203000404d816905e20474080413997ee05fc017411d813607e426980c700020cec9eb893710c6098419f85f907c6000412c826101360cfc19d80030076249c82c8a951f92147c83241018002026c0b482f104b2094c13080c7010a0cfc19d801b0d72000c337803b20ae10442a782ad0faa070414640c7818e000c85540c78136031c9279336818f026c0fc800102d20bc4130833f09a60fa42fc409b823a026c46580c701360404000411d818e026c21e800100062de4080c01703dd031e063801b0946026a063c0010136006c702849f0202152408e80c703961092063c11d0136031c4658101068a026c00d84650272520c026843b026f38e4196411d80020404ac485490006247a080c09b020204dc46541018202012c04d843d023a02743a1809b0036000421d84a102da562417888fb04b20cb4347817d12aa0c1418384d304221acc5944137a71a040208ec00310d9040600181da81a32b6c54388911561026e00080030136034488f8b7881a3026c21280030a92075a04dd38d0036026c00080c7247254041699588818f000c0ec40a799fa31fc7578f931f2a18640a984bc8137000c0008549223e4e340ea40299f423ad472a8f0725423a0c7d240038036026c0148001223e0b7c06380290136006c0e18001223e171c21380a708d22f0c12e8345000638e2053c0290002031c0e1911f2a6a031c01481cf0386000400d911f039a026c06880a70672109c31e85c712aa135c269819727860404222811d07ce0f6475f872b0bb2179496f8d331a5a337439282631cce37bc93a839d073642a208ec01b000200a488f809b018e171c0e680d1014e0ce426b84d302021114769410189ae109c4aa82b71c7d034621390ff0c8e493c2e490c91782188c24340a7800200a40e180a7018f00a404d801b0002447c91c82df2b11026e00d809b0cba00a40e18001223e005c196866f068a44bc6848697285a10e4222842700ba1ec2060c24105b1026e00d809b0942118401481c30002447c26b85c72b12514449a8345065a493c0c8409b80025624060832d0b82006c26d84d70052070c0e78e5f0672447c9c08f77084e172492780d11dca3e3c04d91510e4a399c0c3841115e62d247b840c1800200a40e18e5f014f447c0f44029803600a425180c10036000401480a70d1e047426b81370d1e1974177801706760ce4abd8821162a50b4269867b07c63bac1b4898b0202031c6b241378036000401480a70d1e047432e80c10f8a05a40e3830d05da07dc30d862d0b1a19fa08ec165117a19ea053c0a70052030400d8001002e0cb43e281c703ee0af2053c01b005200040b2867b117a1a2c196866f1ac500a6060801b000200a409b85c7110a11ac2348edd014e047426b84db0d6a0afc19d8424857f3d8426980c2814f110c48640298036000405381c7067600a409b9389061a171c607861b0c4618b49748486826f00a400080a700360cec19f81c902d2030426d82f104a60ab4146831d1d4d00a60538001067605a40608e2900024a040148f7700360cec19f81c902d2136c1788253055a4ecc337905700761042053c0c1014e1092068c427249e55c40c840a78002)) (q (ReplayFast.packedGroup 6 0x360258051000601bc28a8517108620ec41f800f105500262668003000a01bc028804f009a187c3148517001258b4006850111721b02007c557049d0036002804b00a20024314861f2c5a13a4286843d0996323ca08968f100a0324415400989ee000c00280711dd900166cd8021001a0024002967719320a12004c00d067a0034004801b000a003c19c843d1932000c03183590a2a4fdcb3d89f2801f003464c8009003600140318039004232b400a8d7700da017419c82c5065635ac3a3818506c6069c007836523760baa02ec005004232b46bb800d002a59dc64c80090036018c01c861f0c4a0ce416382c51ad61d1c02e88d3028a0584007891b05d6048492a406d8012187c314861707fa04dc0804021ad4e00160068009000659b456c8005233e335c1e54005801a000c2ca8617000a432c56c83ab0bde59b41fa80090b4e18ac9f3805d00420c443d08d591aae334c0368387042d01b6a88938d0792321447b840e800b003400185ef0a2a59b4004806306b2006c19e8c9927ce27ac0028da709a225fc4e48d0704322662002c00d0012000c19e966d003617bc28a93e700ba0ce41e289eb062a155415c8063004227bc2d992130fd631dc396852312fe0854036828b000a3612036c51513d616cc0018bb90b12099c13594b3131a26ec99282e0801b01d4004851b0a2a4fbc2ce8595003617dcb3b800c804300243c18368801b595c4bb4009801213dc6cd40098042133437680090a1a104402e400980da0024006805d2cca326400182852d2e020c891400d8772003c036800907ea13a403183590a2a146c1c3966500ee597c1c096a727de00342148d47048a341a03bc3870b4e18ac18884e9082a352c142800f09d2000c03183590a2a5a5c1d58d6b198600344bb84291a0e085440e406d8b3a16542659548801b003411d81f10e421da420983ba801b018c01c806721e61e142098cee80130fd4274850d00120174b328c9906720f14036912b1a2200340ad943508b211ec00a80630072363c68996a51aa1003630f859d0d76326400186290b2a597c2f88eed0756121c27380c9001901b600496650672597c64c83c5057a00360318d8518ea0a240024009899616742ca95468007000c004861f0c2e01b41f840038322018c1ac8ca5001a01dc00183d5106a20ac413840b1afd06460048077001a10f4001851500da0642004c009001a013c001859d0b4e0cf490d89fd1021064676a86f480ef185c30f868300db0034036801f0012000c19d8d4b102a04ac0c8400d801a00241fb816b06fe09fc30f861700ee0d021fbd65d06ff002400680fd06fe0ecc420437f801205a400680fd1062487a006c3f70012187c30b837f07f2003434043f984fe0dfc1a043f78c2e187c1bf86828797071c1e584dc86ff002419f966486d3320c269427f8012199c30f86290c56185c1bf816b09460fdc07e836904fe235c19e8f8727be003c6668d511a2e27f40a5874084ff0da41bf83f7076600240b580fd010e187c30b833d0d02096c13f43f78c3e185c1fb83690d010fde1bf8009001a59921eac00909fa364a13fc43d04fd0dfeb44800886d30cec00442eb9aee0bac1b2836919c10bae175824d04823462175cd4f047e34a2142c0630a2a35846cf8c75050a344a0c8cd61195e0b7468940758b2a3062004cd95001210f430f8617032201d41ea8191068d04860d391ba80eb01d409082eb06fe005c03183590b4a165489783f909a50dfe259800885d7064413f80758b3a165403a41218006064400482eb0a2e146425191db002a018c67c8d851a2632bc66f8d51048a206409042eb832209fe00186670c3e18a431586171a2e32bc6a8965505d5064628b85190012128c8ed867d1a96000c03183590a2a35b4b3f967b13e1008627a8d9a80130024b2e401587ee59a442d400980ba05948918d9500ba05940048d6d1a56011c6a5861f0c2e19fc2f78d3f06fe000c1fd843f04fe10dc2ca90cb0b4e18ac18880630072203400a854901e632b41dc8c79032246ec0109274887f005c1fec5a70c56323213fc0630072357466983fd18ca33fc6978d1b073609fc023877887f7505c01192808013017488f8008842f018c1ac85a50b2a0fe44e487a11aa900269f3806306b216942ca83fb07f20fd402e8d4b0012000c28a8549133227244f58833001e0ee4683821708510fee02e800927ce000c30b861f07f6059441a8f0c886f13ec67280e318b50026b2e800905de1024001861f0a2e185c33f855504c2105c4a0883f2d1620bc41588270cae0ddc1de853a8323064403140098c2e187c00486828853018c01c86cf21e62ddc6778cd12922316a20acce919a632fc0d4806306b233a46aa8c65280a334a208d68327bd08ee670823b19c50a26689823b1a55002600483f509d2352c33380630072145c28d8549001e0ee49f08381082233c4670828919c51046001866700c600e40f890f30e3e34c49008d0d047634921fecce902ae35721fdc59d0b2a03dc2fb400989d200242ce859507f644bc2fb43fb8cce13a467c8063281a363a1dcc88307710f161e2885519e10fde0248043190d0fd60318399073635f2004c0631b1e0e6c001866700c6363c6c28caf001231d21f8c6810bde0d021f3c00103fd0f660b5800124990f562f786808007366c000800280eb) (ReplayFast.packedGroup 6 0xc44146836506d2114c06a8161149a292c4a78a2a82c3000c09e8b971ea6043401780a30b621a543f191a1051104e600185db0d1a0b5405d807f00fa0c3a041c26f023e143426c92f701060614190830123be0b7c157813902c20684162819e82c3175c0b0819085bf4bdc28684d905bd0c062ed85bf060249ac2b9954905920ce4abf87c48643047c13780830afd0abe1948320832316e41fa86330d2a1fac1b387e282c309b41338a0a8107143426c85db25ee1aec8ef95050c26188c3108311051a114c09e80830be2166c3e68313062a05c408681610b72136409c8191077a4b4a041c4d901aa4bdc09e85db0d76188c8ef85b90e5e0d0c1a38315058e15f4041912306262e5c1328139032206843f587e30bae0d9a137c7b7023d068650d83cf143904e626c8a55079e296208fc50d023e04e41bf84d704de280c4e789ff12de27743268179034227020bcc1792c461c620d0c96f130a16f41ef89910bba068413882c51d7e0ee48e185f9055e0434089847f10ea361a137c26f07860c7a0f3c9cd12da276c4df898f13f216e428981e687870e1c1e186330d261f8c85a9633135109be1c389b504de45cc4e2426f9362193431990c324ba1f8c85a86af0baa4584137898887bf174c19a860486ff047c09c837f139e0efc4f38423098245e43fd8a0313fe58cc4ee43d5abce17e21bfc11f02720b8617089b10c660dfcb1987f50d92497417543c392da26fc3f38982870f16ec2dc897a863f25c450089d11386261c0bc8633063e32021bfc9d324b22712170c2e114010bde4c18325133d09fe4e6924913c904e6321834902721974a16822d222104e609c86430d8a187413f8a03139e27d44fd89e71382108c1df85cd098245e48da898484ff04e413f82cb932a569c4bc427f8c3a569432186c504fe08ec3f191a1216a0b2c4d39249077e13144e989e313720bdca8b413980060d2432181390cba50b49d39110827326cc30e84e706460c5402ec863068a0d0c09c82c9250201744204323ab4a190c362827f0d321f8c85a91c913c657b44ec42cb8daa463c4ec427f93a227dc1e789e88477484c34a863b1335062e4e889f713d2261c31c967324e1047e274811f2302032209cd3d70271047e13f8387023e062c11d82cb05cf0b9c50942cb865228348ba8a0e84770dfc535418b831628fc11d864d0c662afc8618a0f1496458492385bb077e0f0c0b8860b0d5a290c0d08a18847728445278a5b0b76174c11d91ad0b7e299428886390b223204522826f82e2068211dc5d3144228f4302418b94be29ac5348a530c660f042dc869519021fac3f18171047646840c5860b034228948588a1483430b1413883d4823f068408f821917961934137831502ea15848bc87fb260e0d141628a7706462baa10cc287064e16120d1cc01163205d41df92fd260d047e10c8bcb0c9a2e741ef81750ac21e7c8bc87170ff64c1c57f82c5235a164c2fc83470b7e11fc54d80ad0346047c1658d8687bf2aec0ba83bf015a13143cf91790e2e47543fd81a30f2e4c1c08f8be31632361c16285dd04e20abc32485f9068e11fc165d38510e9086610c82878c9a18cc86194fc84332e6c0ba8891167507862dc8ab9162e05d41df85d504ce0b2c64041a190fe0f7c1dd8c33183a2b7c4ac895d077a16f41428175015a1e6c3cf8c770ee61cb438b83d30346068408f81e11b0e19245c08c4d04324c24b068685050d0eee31983f70b720eea1fbcab322820a121efcadd18a2306c1428175190202b43cf86310e2e0f7c6c343218642282a17ec003265a544417e8b9687eb299452783cf14c10f562fc8551068e0f5418943f1a332233a1eac72f18dd0f2e5fa88910a990f16529887f11d232021dcd4f707710eee34a87e323420a121dcc5bf0f390e1e1a4827f0cba57dc321822d28590e06940810f06190dfe1948a1486d30ca41938a7c86cf0ef42dc95232a2e1444531427f89ce14320b0c27f02c10d9631d863916a50c4616282710bf20abca828bfa85d7274495f89c685c318cc4e8925713d10b2e30082ca85bf061403b42bd89aa27148df89c68517477c4fc428982ea44fc2b084c5077e2ff2142c1750ac213141df8c02849f4bcc127407784fe01da13cd199119e09e4932427f827a093e467889d1b7508ee0ba892c845b000c9d3421789b2143210aca0313a227a44648713134507c627480c883234a749098a2e8317491c529416182c2470c4674161884a4cb45cb4137aa221092090c64d2c0502c605886791e8a06e472940b18cf23e6203bc42503164cb4171407585be1092038c61b12a501be0b88f6480db12ec3ed406b831a3d8a006c08300190016256800480c71784116405d8c860d9a010c0430161005606d8c62801f34246df400d810a3172004c64312450016242857a80073654001861f0c520014038800900c6140c1f5962d0036206a004c00500d6002402e8021001e134400a95b70019003e002800900ba00540074021800a0024010805c80c70014b45800300de0144027804d0a2e363c666967f191635e202ec00300de0144026861f0c52145428b962d1b7222e4498892b125e155c6cc4021802a001400185150a2e211c421883b107e003c31991590c9e155c2469292802b002400d400fad16000c0378051009a145428b882f108620ec41f85570e11))) (q (q (ReplayFast.packedGroup 6 0x85e1238fc8842b12cc0fa42118bee10241e8420f8a26174436c41f5899a002a0a9c17502a501b60fa81928017002c27b86bf00da26cc265806d136a0e1c03bd173135101b6265800100da01dc00584f7030a3da40ba8177148d000e00182108417000c16a420780060c0a0f7c003056d079e001820e83c3000c10341d980061caa0eac0030569045e00181168347000c93c41a180060a8a0cfc0031e09064600195668317000c731417f800635ba0bcc00318bd05b60018d0082c3000cab641438006082a09fc003107104e60018ec88147000c051413780060aaa08fc00329b9046e001811a8223000c088411580064f32068c0030229032e00186768193000c1ed40b98006446a053c0030b5d01d6001862e80db01dc0058001014e01b452884f72cee46ac509406d8016107427b806d00ea02e433184c32cee2de205cc6f9034609c416285dd2a0a51c41a3407586aa068c75f926500e9029e03b8c1d001613dc2048a6b02ea107461985610f361dec9718b2d1d7e59dc56f92651ba901de26580768107000c347922280ef0004005806d00ee020c0538a2b0fb2292a053d1751471020e2048175050e2e6c2dc83bf098a1e6c8bc87730fda0f4c87a91ae80ef102403b8a530b720efc51990f50fd61dcc1e980ad142901de0ba88e900ee300c2b091790fda589c559407791d205d443f8c8080bb0d341be400b899601740418077001626cc4d589a724b226c203bc7b700bb002c02e8077014e143426b80b9078627fc4e089dd12de19340bc40b9863e280a053c07700160b844d9407780ee02e428684d70692029a05cc00b136601dc005844500ba0854362891d22fa264c4d289890636202202ec0770016017428689b3088a10d405c89b509ae06441c38989169a175479689830c0a276a05cc0c90172273c4f383bf0846491c3cd917918ee0d644c289a10b7a431c4fa836b095605844fd89891656144c3b840b98192048405c863301961f5c3fa86af0baa262416285f929fe0d1a05cc9cd13ca267c17b871280bb143406880b9001609d44d984d700ba15c418a832281a3143403b868f014d02e605c850c819f19344d840cb8d9245ac13f92e505d502e603b8445086a002c05c84d7039e033c75f8989000605c434780cb06d612ac6f886648197032c2ea89b3070e1e52067c00302fe0d44347805d060a0c1c06783390ce617e2067c0030d0e0c0c3f840cb8316280a05ccf5329ee05c403b8445086a111c00584e90172139c065811f02c226245a6824f226e121c32580d11ea605841279137169a262415f8d1111b605c406789b504ca4d5407585d50d62040c15c87f90e6626a47288a85053a509208fc0030d1e047a068c5f922724d8c4da85d50d621fd48b586c9026e0e1c06841378ac22772068c23b1e5a0bda067c0030d1e4d9418185f70b9626d435887f522d615844d440c993d2280c4e89259140102e603b8445086a0322014c59b0b4617c2005c00b042e002c014808389aa143203ac0b11c5e050c0a0802300f6033a014c50d010601dc00592a9088e477c03a9199019609e409c8de91a2200a45a48a3881071edc005404182ee131a013c2e70002098a005c50d004e01dc02080d1004e020c03b8447086a11142738191049e44dc2128137265a02e405d85f9004601ecac491650276002a068c68f010601dc053c435088a0752020c447065a01043e24027800654040418f5329ee06144778077088a10d42238171004e13a40b080c909ce116412788db24f644dc68880d103d208dc18a8e631a8a11f431e80a7273e0dcc110816d03de04fc1e58a3e827f381c6c08f3f22b612f2053c003060e0c542df872b0b96076409f80030aaa14b4181834705ca029c51e866d0a99029e696829b05ae029a09fc13f0bf103461e28a6a819323bc0ea408389d2135c06440278a1a01dc06881a7030a111c21a8445033e0d6404180270b2e167c0f340278342009c0b041a1834e0bf40f040838342020a0f3d1ad2a9207865778894833f069c1a480d5033d009e01380b90849034603b8435088a03440f0819f03ce069c0c88219049f5604255866306e62f0401693d284331be40d1c1750346588cb0741e786b2020e60e80830b7a2b7a0f0c077088a10d434781a703ab035427340d180ee067c0d38435088a1a3c06a81e7032208640ba80d08323000c34785dd06220b1433181d5068d0346143819101a216ec1ef81e117fd079e1ac81a190fe0eec60d8353050a16e4aeb419f834e139a0c8cae911222c420b0c2c505fe46b208fc20b08fa38fc1a140cb9936032c9324083983a2b7c14283bf01050356001865d222219ec1058567090d020e056914280ef047c286807701aa1364041896e81ab01dc08f850d09b24bdc06a896b12ce49248bc87ed0a1a13644b090d712c5035603b811f0a1a035415e91790fda25ec86b899681ab01dc08f87b723be4bdc06a81610a1a13640c881e682c349644d540d58a1a13640b085b9077e03520b0c5db0621035628684d925ee1ed4a8286130c420a34229813d01aa2e5c0b8911f098a0d0c8bc83150fda08ea03bc077023e058428684d9147d058608f80838a1a13642ed86bb0c261884127845280ef020c08f850d09b24bdc0b0818500ee28da0c8c2c5033e47aa0b0c50d09b2176c97b868d0d76477ca8286130c42) (ReplayFast.packedGroup 6 0x212489b901d073a0e6c8179027113e40b2010c04300fa02140d381ad01da39bc165841f1f0205540b8823900fa40940a780bb1f0237d446a802085ef3c4c23d902c859703b4737805305063c4c08482cb266e37d2165c04305960bdc81242cb81b200cc02182831e26052c11c81a70595053e1cc814e81db00f40218239034e06b4996876f1bea40940198de301da3e041418f13008a052c08482cb919a1c0ca5391b9029f40741cf902b0872409a076c03d035a1dbc812932d1bea08e481681d11e260b2ca2a403d834e408401e80ed1e9e053c7c0804305063c4c08483010e061bac17f8df520562114b3b8e6f288a409217fd02b01da3d3c01980432042053c7c082831e2604241808703029600f403e8085035a0bfc20f8de285ff012411c91b9072a0bfa180c2831e26069c466414f81da408402480430472069c0aa814f1bea485401980e106023a848124301834e021403e82390086408401e80ed029e37d490a83011cde06b4a63430182aa0c0c180902486070e4c0104301835a107a17fc391204e10e480e414f807a01f405d40eda05603b401e902100fa4d5c0a782291f01053e6fa8f13034e03840a7845b204e10f47628dfd2829053e78981a7000234e2076c28300860b949208f80807b40ac8108049008608e40d3814f1bea00cc01e8f8105063c4c0a580ed204a378c1c991b904521c0c7a78109119903b6021803d1f020a0c789814b029e37d41e4902107c6407407680d9038239ba114c1c3205900f60a78df507924084021823902aa0384114902507c600f480e4229a04201240d3839310524e0c7a786e50452518c16fc31b1cdd08a618d8b8e829f0f24810804307d20fbc812901d0452053c7c04229a042010c1418f13029603b40e08d0484072e3c0e0c1c92059053e0aa80e901db08e401e4043810201f4042900b11f609641308fe71f7e40bc10183011f02010c18181c1204a0c84810814f079240ac1f7901d1b160d341af87610eb21c9c3b28229287a0a440768b8e829f4094130830304b23efc03e8085010223ec7f3902b047201f49ab8f4f05be055c0a782fe85bf03a401b80470d8e1b9446282de8643402c1308043060609647df803700fa021404088fb1fce011c1808f810382409407482390642069c00091ba864305240ab814f1e26409c9ae8ec48383010c04281ad038240aa181d02f035a0e841ce9025133a4072021d00b06023e046fa82591f7e01f4042808111f63f9c1018239034e40641818e6f00863c4c188c1d12059010e0d3823900fa021404088fb04c209647df8fe704060c047c08df520320c0c73780e1205e05241889027264e1c0c021831f9e9e0c6e0e7902c862305246fa80e104c240bc03e8085010223ec7f3825904720c447628dfd05b607aa188cfbf006e011c220901d073a46e43818043223e3d3a181c0e11fce022ca2386e90e464e42180c2591f7e020419d9115201e00044c982dd1d8a447c7a78e2919750bde17a902f05ee00040d382831e2640ac180941502064f5476243019e261f74a0a82ffa04e10f476242f7810206b492642f5810206b492682831e260bd408481051e9e577c76242f5834e0a0c7898081010a03f44548fe704b63efc0a5812f0e0a1c9c3a288af104a0a44762812b0046406414c835b1cdd0a0e0d68283204a03f417a4283835a0a0c17ac8c720590a0e17a901905c23d3c0ae807f01de03d40fb82f71cde0a0c0dc896885fb0964648864105e10bde5c7902d295a11ecb1742f5a5e6071c81642e7876a22a20d6d02b05ee06b4789804d091a0b9c0fa42e1822606fc96841ada05606b481284f7205906b617a9027073e0bf473782e11f0206b481584e903ea0144810845b0eda1f7a17ac2f520550bf6170902b00960bd40fa42f7a04e0bd627a902c85d7021411c83850696324a173c4f920590b8681684f920550b7e9968e6e85b71c74379936085af0e7481741ad835a37fa16ad38d1be90b2e1cf83930732409c810901d08ce4aa20d6d241035a32ca15fc107285d06b60898f4f035a406215ed38d1cdd0ade082936705b6576a15ac26111e50abe7399041080240fa155c8671c750a8e0fe81fb010d0a762f7850e81ab57ac32e84a903e20d2432195f7084e0a745e080d5101d0a76321865d095208b46c340d589ae03520f8c7b7082e132c2598509099e0a7443884e703e2206a14ec4b30976226a0bdc2f502f5010e084812e8043022c02180e100660084a4a41b383660a5c00a429b8bc244da146c01b1ed109fe337827e851712d42588910851303446d0426d83ea142a005c4f909ea002a0c5c18b0cb21974270420f89c242aa0b9c2cd04d605ca0f3c65d0c86109c03a40318062477c4d7403180624e8c4d640318a6e4774274924f04da26240f389a5041e00c44d5420f802e27344c185bd041d00c62898993134e18dc01841e7a3ba198421381e684db1704162958f235a56ec18e420f802e083c97f924912da1ae44f2420f877e005c1369179041e0a2a10fd1790d961e2489f84ef09da087c22f42858c162b420f3c5db0d1a191c92785c100ea34f41e381e6824304844f48651140109fe1658f4a84f3037c200837884df06147b48265a23a47ca131c4f503e9093e129950a847707d428084b5096224442fd9451068d088676f830e843326d44d283311311)) (q (ReplayFast.packedGroup 6 0x741454263803a098a136c01d04d90a8e00e82a280170074005423b803a08ea0fac01d03e9085600e821485b7007455b42d7803a15d216ac01d095d0b2e00e84a6857b00743014289803a1542141c01d2afd08a600e8f0c844f007420c4209803a3272101c01d1115079e00e88d283bb0074a4541d9803a20c20e7c01d1299070600e8530835b00744a04191803a24a20c5c01d2309060e00e842c8303007448b4167803a1eea017c01d005d021e00e808681470074420406d8146060a026c06d0331012e0dd8ef8803f13f428190aa803b059c00f801d009601340c18ea5109502ce0598a3a82cf000440d414f829e407a0adc5d30b0d046608c8ded0301053e73684012045042e3758db6820313e413140ed9f3a36947ae40bd81de2ce205dc79b0ff2438a05ac1d90321025e144847125c1025600d86be802306ec008408198c2048a028c2db19e5001e00381ad020240b2009d4c50025013e2a0936e8027190c0c54007809e39bc18f804f1cde025481280131f02025c6fa80e100a22ddc003902701023c4c0a481a7035a04240c6880307921dbc810806180c20a3a04ac09700a22ddc003902701023c4c0098f81034e02547a788990ab2116422d92a92041025602782de80a3013c7378051012a1c74003902700263e040408f130292069c8159417204a03a4a5240518e3a004c7c0804f1cde37d4070805106362352028c0131f0202047898149034e07aa003c0131f02001c81280811e26069c0a480b50e3a03a402840b5a05610f4379804f1cde004c7c0902d039e3d3c9bd8ec4812f013c15e400780263e040408f13009e39bc00381a712b6059c762941d0dfa1c6cb2782d48103013c1888e6e809f020422c804f1e9e40b40e68f1300263e0400080db034e34e2040d02d2032000405e8007035a137469d898923be0a6411a8fe680bb116474c404f80ba013c0b880bd0026350480c81d305323f9c040810b1cf655cc0f393848103004c1a3405d82e2004c7c080db034e3b1443c805d00d71bcc38e8cf280bb3b14009937b1f01014600081ea809f004c7c088ab0dca1c6c06d81a70002013c6798ec4809f00040098f8111561b9438d80db00263e040d3804f1d363c4a027c0131f02069c0ad93df009e402c0aa81ea809f004c7c08007034e0bc425181eb02ae409a009d02d039239bc80c80131fce0ab414c802180022622009c01308b20a0c789902d03863d3c08481c91cde011400381a7009e008402e802d0402018c1028fbf071a00dc810845b204e0144253405d809e001c25380210522004c1418f13205a070c7a781c91cde011400381a7071e0174813845b20420e9c1d583a5204a40bc80e8d05007236dc37494d329c2402c12385631f7e3484159405da05a072400381c31e9e39bc80c83b3075e0ea4812901d20420d34a44837a80a302441d983af204a4074a22834d24dd0086010902702d6013c8169019039239bc0e18f4f000e08d429b81f7094e252c1d983af2042409480e834d06f5008681681c31e9e0724737809105063c4c0849019000e069c02887030e162334805822f004a07dc19d900f016a00840bd4051802611641418f1308b6408401e902f205a0724003805d074e4094682805080bb013c253403d87561ff42a38388802740b40e18f4f039239bc04882831e26042480c81a7007a409c03c87030dd6004c8128d05288a511c6db90211fce0a44201902d03863d3c0d382831e26042401e902700f21c0c37581c91cde004c8128d0520320244a238fe71b6e0a448178051a64e4d7c7df4013834e0a0c789902d03863d3c084803d204e01e43818767039239bc0488045000e01441c783b5075a0e9c80e902100720d3402e80130a6e31c4100823280a340b407e81a705063c4c0e18f4f021200f4813814d20320724737800703e6129c5cf8fe7055a0a64408804382ee204a01ed02d038640640e48e6f000e069c0b5804300a203f401e4051834e40b40e181c90086001c0358051094d01ae81681c9204a34141418f13038639bc0d39021012e080c1c98e8308823b12021c3b3075e0ea404b403d973e021c7f382ad0532221a010c1951be9001e02182e5068e001c1148f4e800f001c7c082831e2604240d6808107ae00840358171007902060038f8105063c4c08480bb004240b201ed38d03b900860d382831e26010c0a5845902621c14393803d05ca08e4040807d010a07242338e6f20320084916825b11523efc7f38299044d02ee0038f8105063c4c08481ad008608e40d380bb204e40b40108491003626aa05dc0071f020a0c7898109035a010c11c8085034e0fac33380219e26052ca33400780d6008400383e92055001e0768e6f01b6014c021815500d600840b8803d047206b4812800707ae11640a7902b1b120fbc05d843d0381001e81283c9047213ac815902707de40741cc843d000e3b120e0c791204e406c24b414f88b2036c62582f681db4e3403540bb87d20fbc8128209203901ae01083c902e2010c0d38df500d63e0446a81550dba200a035c1c11bea008401e80430472069c737806b1f020a0c789814b021202ec3b58703119902ee05d902507320e7c80e90272552119c81640bb817640741f1902a81770bd416b406b9cde014c6fa8021079200f402182390102069c0aa806b280a20a420690250b86) (q (ReplayFast.packedGroup 6 0x418c0158f1d1f1a05246b1810d113a39e4045801102aa415c0d9900f01fe17bc033905b074e02e43e4841f0b8617a408a830902c100460158f1d029200ac78e806920ae0f848ef844b20b6019c2f78bfb000e00447f74155a0c603e400d410781f2418c0158107113a26b47018143800228ea083c0f9023a26b207cd06304c64182071d2a920b102de07083551c0100ae0159062811b379c7ab4057acee379a024c50320c100ae02b81c70f82015c0e3802b0092380406c80e501c639e482e900f055213fc04d84e2805700ac700804980ae03e4830402b816e40c482f81590286041c7ab805702ba071c024905b08f60554a5688170056040c768935920ba0a941e6905906a202bca0d4049816e40c482f8159072a00cc024808d23721bdc0a18f5700ae071c9a792f31da102360a18f57011a041c05b903100ae0574124824d015e403c8328073032241720a1c2e100ad02de02b81c71ac6050c30d80b7020e044c1b193550615041e02b81c725e63b447ab80c31bce03e607a88c2816f02dc73c8057038e259482b81b905c23d5a05bc05701de230c83040738dc6416202bcf8d0326015c05b810720be48a41a1962b1eae415c65180f91946055c73c80910366403c12e80ff00e60054148829929c63fba083c10703a21f02083d4391eae3e3473c81ab28723d5c7c681e920c2353421e8ed081f307444b240b7816e03e40d387c081f302dca1c8f5701f23b440838f8d03d2064ca1240f980ae4f7a05bc193052902be818824502bd015e7c681e903261164235847b20be416c0ab8049072a15247688035016e03e470080af0f1e015a0afc3531f9102be82f839500923e340ab922902be3e3482f922920623b440ab8007015e092441e94d70dee4d3c7ab415fa0623b4401a905f0bde4194aa5824d262903e605b90310a923b4401a846b20be11ec82d839500923e340ab845903d2064c07c92292936418473c94cd1eae041c0d58d8d201e17bcaa5878c81f33b4482f83951f1a1164a1789810206041c0d3932f1ead02de0c5819f016e39fc7ab40b7816e1524768846b20be11ec82d839508b2064c15f40b78316057c2a48ed108d6417c23d905b072a01247c681e9032648a407c906103b20fa4a6690651eae041c05b80070496570205bc15f01f207648328ed1016e0c047e4419f831611ac82f847b20b60e547c6815708b207a40c98d63034e07340e88f5720ae39e44c09061012248a41f481b3033e403a0c5c15f0a923b44235905f08f6416c1ca80491f1a055c22c81e903260d3c0d381cd03a23d5c82b8e791ede260408381b32452403c0c5819120b241940408c130abe1e321a7c46b03263e341a79229251e3d5c4b281ab251a39e40119492869f064c2358295a0c207d44d641eba45259dc83041e981c2036c700949b1cf1064e2a4819303d2073473f4155873e046c9ac905c815f39e47c69031000e07ac0d381ab1c06418c7ab80af1fde0a54089943120be00cc02982491f1a05540738cb7114a416a057c1132862417c7c68007011602a4019824901ce32dc82d87570dbe02bc01d95a3043907ae04580a9000e055407381eb002a1c74148829516ee3fbc057935f0075019e0a6845b20b241941cb8033008a0d3c807835b103e4f8c3ac87550eca3a8c29b85390aba3fbc1ac806686b70114832905908b605341a7900f091a0e5c019835b0eca1e2c24c954b0abe1b1c070833f1f190d6e1a7900f072e00cc75185370a72155c2ad8fef262a0d66a1180d91cf10d3e1cb803301c6092c36786c7262a1d6c3b2881f0aae3a8a0a2c1450296021c8188259069d0d5607480db20c24174a0c8e7886a740c411f824d1fde25d4832435180924aa482d434f84a63fbc0428167000e4b74000905705262624156938d007625da106c52927dd046e1ca839b20b60d3c82c40d1a0ca1494102852b04aa358c081811b01a23d5c78e842b00ea0834a2894270a6e1fcc82f905b035e05a40d48f8c854b34549a7425f84ee26220f6c3e5266d078e0d3813e835f0a3c9bb845b1d45066e24b81ed08b202ca0c5c25d075a03fc039407b84be062a038c5032d21004e1a98f9d06a24bcc1a980131476066c0d78071021a04ac03d94d5265e36aa0cdcaa71b9101c65b8938d1c15004e1a992f306a2199c51d89ad0336004c038843d1f3a00cc0f18b7120f2447c81c835906aa092411f90151fee0a943be4359873e34dc83a4355808a239a038d07b00270d4497983531476004c08691c31101004e0869355030a10f4009830b223e01c2009c43d223e004a0cdc9ad1dfe066c78c8f23223e10f40098f2486a7577c1a841a38c46068a1a8c9ad003628ec4d6835106a60d5405892dd233e05743a88eda86ab28ec1a889ad271a225496e919f02ba528496843539eb64e3476d4351a5e638bc59c80ef1eb50cd657b833517790cc600d89ac865300646ba43238cb615a491943218c660c848d98555063e19442488693043f087c3f643218c661f5c8b586c9099246f218fc5b90b6627448eb89f6863714140fa4311a0c60676779819d1c4509ee13d951c8607128c33d91110d8a050c22e84868603091c60940eb81d60b6cb2842ff89b209b217bc4d509110bd64e7803113a10b7e189830d067a03aa116c6330b0104663219111045a114200ec01d0231040600e81008517) (ReplayFast.packedGroup 6 0x3c7401f8ed1020a0144a12403980563c7401f8ed1020a00e427480491f1a02dc02c94250072012401f81990202418a02cc0491f1a014601580e11e3901260248039a0c6016482e802b1e3a00fc7688147006a0114064803900a205ac45181c32d2639e406f906129b20614a7b92dd01f64ed400384d308720f2482c8399045e3fbc11e82bb0d9e4df401d4051807203240158051034e49ec701405180b2417401f80510c4e4e3473c80690002137a028c05920ba3e3407480508073016482e802b1e3a00fc7688f5700723e340748caa80733d5c01f8ed102d600e40738de701ea0f9a073c02b1e3a00fca0a8ed0807300ac01c8f1c819300ac78e80c902d6039c0d380f71eae06d4b3a8e7881ef039c064816b20c200ac78e94d920ae03bc0dd8e7881cf032407380f70386259207bc02b1e3a00fc7688105028e039c09186f10dca03240b5829100b241747ab80f11cf203bc5df40f181be36da073c0c9007e3b440738f570186379c07a800100e1039e064816b00b241740e181ff01de039c0348e788193016482e802b1e3a00fc7688105028e3e340748cab1eae032473c8e0300d2018400080e7830a4b5c27040c980563c7401f8ed11f1a03a4082814701920184070c1b120ad032601f80c1a71a189a035c01b283501a60158f1d007e3b44082814708b2119c098905b0e060e4c13c40598766016402b8f5700563c7401f8ed100d63e340b580fd03fe069c654806920ad01ae02c8f5720c259dc700803f1da21aa41e481a480d3199c1d980fd02d6021c051823900563c7401f8ed1028e40c4a328d1c80af3d5c01f8ed100ae030a02cc03f00d601a407e805908b200fc768802b1e3a5a440d38ca6817302e4700406980b211640158f1d007e3b44082814700d204c437e871b1f1a02e4b278e008173533483040698056380ca6b906280b300fc0358059017201a483140b98766005c1f5406b87b20132034d4d700563c7401f8ed1020a051c7c68e03016e018202cd06329ae00acb4a8f8d1c060164830405180563c7401f80511da10186035812280b300fc76894cd09a638041e487d31d3900fe00880611ead00460158f1d002200e60db9056802300ac78e8109002201a482e80fd007200fc28383b3028a04ba01fc01100d2417407e803f02c600ac78e905f051e418c82d84ff074e112c20f85c3057900e638287450072417c008806920ba03f40b183b3010e08e40158f1d0a0e051401f945b0cce028c174903080730044034905d01fa00e473c80b920c100e60158f1d02120044034905d012200e402c80d901ba380480780c103da4162060c06920ba00440b1819120ca1c143a286ff00563c740608fef0192416c1d3816729ca40c2064c539035d0306008806920ba03f40b1802b1e3a01146b18d2704a20e9c82d834d035e1b0c29b820104620a9c15080c929cd00e6048802b1e3a053438186eb0dfe0424008806920ba03f40b180451b6e0a44070900f032241949938fc904ae021c1d683a720b2416c01c834d035e030436185371fde080411840e180563c740a686eb002201a482e80fd02c60114a218fef05ce41941d1824b28421dac82c89cb1c0101a601f80611eae01a406b801101f6001c0778e7901ea3804019859920be0e7c070807f0802416c1c2802d00563c740da807d01ce36dca218291045e3fba073c01100d203d4700803f00c23d5c06b80fb000e03bc73c80330b32417c1cf80e10802416c9549059079a01fc1c2834b0dd21d7404740e180563c740da810928821ba438094e1051e092c11e905b01a341948948fee80d31664008906100d2038205cc0d120c501a682f839f00563c740228069029a02e470093830dfa01847ab8109036a04ba05cc06920c2417c0158f1d029a01847ab8109088e41649c68e79036a08ac381812e80d3418482f80611eae00440b1802b1e3a08e4223905900d24194479905b017203868318e7901a307243d440b9836a03c2045c21720c90186aef8010807f0044aef803e80bb1414926403fa0c6004402e803f20b6418423c801102c6358c0f7403f9eae00fc82c834d00563c74084859920be0e6c0a684590022018403c87df035e1bfc38187070eb61d9c3c9808f06c222dc24c83c90aae102c832905d01fa55c2030c01100563c740d381b5167203bc73c405d89f24182008c0110b32417a008c01120b200fe2239060802312347c680b7002200ac78e8149073600fc80780f700ba0184818816501160ad40ec905b2452116c1a688bb0fc23d5c1e4935681174194034c24704823f249ec8fee80c3004407b8d63049a091411f90651f923fbc102913502f2087201fcf8d01ce0174124803f20610176246801101f207ac0158f1d1f1a052402294210f221c841cd819b034e4d24701403f8496090c11e8fc91fde0344940401180563c747c681491c020384830843d088e417c82c839b020e48a40088f57023a04240d4805d00d200fc030905a807f001c225803f049608f483285471fdd00fe015803f1e3901a602e9061087a041c914905f088e41641cd8f8d1c02038407c802b1e3a052402280ff00d2116c82d83a70bde0e14141841f20ca0d2c81883c9049a324a034c05d002204744d5405d9c0200447ab8f8d00563c740d4811d01c2052402e4011a0c210f40839229088e417c2248e0101f2))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c0588965088e24fa03dc2c9058e00a42f7807a8103011c01582c9058e00a401f8e0c80f701443434079805602aa013c001004d01ce30d81a280d70c5c0b940678202134a006c07f00190196280831a80b7016c1a040618052016e0158342808f0b24163804700a312dc25c8086808f00ac01486870bde59242f585e705920b1c01f803706920b1409c89ad07ae02cc19a80131f2d00fe0c081f5053a1a1a014c2c9014615e40238029067200fc18586230fdd00fe19c803e808f0b24051857905de0ce401b8349058e0b1400b802b035a079c2f685e9075a047c02386430fde045c04c911f03a62e5c2728a2920c5011e3f780990c46447c1864037858e0b2400b865d05aa444419c80a305de15e411494af0c3600dc1d38875003a09fc1868c15251d00de32e82c9058e0b5488882ef0452186c16280a32b02443c2bc83392432218406a8459002e00ac014830b006e09fc91440378cce09a43d0904f1f1241447e28fed20aa055c0748037048e011c24d403f802e0112015c051067a00ac02d803f0cdd01662a68061064e582a01fc05901f600fc59c833d0056013400d819c80c32bfc193854c80b74ed419e802b0632049c53c405980020146028833d005625dc4d983251325015e0e3908080930b8402440518c8e0cf4351403f807e577c19e81fb0256043c186943b04fe00aa01fc03f067a013ea1d8044807f0b1c15184b1067a0b140fd81f901f64f5c01f807b089e040496c821b009a17f41888b4c807f0cfc930833d27ae0b1c15184b103f6086c0d68029061600fc8bb404da96e38c2024c30d05a24b42022c27f0039010e19789a4807f04048268dcf1d122cea008d38d1ece004483e403d82ee1822008ce111c2a38840ca801102c603bc000854902563cec0118103067606dc066904b0522052c0214039876e22a201ac0ef02c604ac01182d12636033200ec01d005602dc7c6402b803a358c0158e7901be036406e905d1c02403c83085e9041500ae9c6801d1c02039482e8d6320c6072427f919f027d007601e84e900563c7401f8ed1020a051c028803920be00ac78e801d08b6416c22c804920ba0e7c01f8ed1028e00d40228d630dee46e40269031056e08fc124824d1f923fbc8079065040a151c3fe804f041a42cc15080a6809b00ac78e8045007e3b4401a81470072417c024905d073e1bdc8dc801d08b6416c22c803d24520cfc003824b047a034200ec03920be007473c802b1e3a00fc768810500ae0134378405780563c7401f8ed1028e041401e84e900a3418c00d8122809b1bf402880788093418c00e802b1e3a00fc7688105028e01247c68e03009a0182024c03d09d2012482d83a70072417c0158f1d007e3b440828147008a358c07e841f0792015c22c848f25520e14225912720b20d2c2ec82eb19260d74043875502d21bec8188125049a48440f0906480af012482d83a7007a13a407e841f0792007473c802b1e3a00fc7688105028e015c6538123036a1bdc7ab86e1295602e202bc03d09d203f40158f1d007e3b440828147008a016402b806b038655f48188249049a403c2f790648093007401e84e90072417c0158f1d007e3b440828147008a0e5422d906300d6016c07e804920b2006c01c905f00563c7422d8395007e3b4408281470f1a4e1c04083c90abe55c4832405b807e3b440158f1d1c060134653401d803a418a024c3ad00cd007601e84e90072417c01f8ed100563c746b1801d071e0e7c247905d00b2078c653401d807a00e4024905b00ca417491481c900b6027445181851ea6007493f405b9eae03bc01c905f00563c7422d803f1da255349999349011238046f3807300b61b9c033c239015e05a4043405b852200ac78e803f1da204140a38035008a0ec48328685201e0cfc057805a80cb00e482f802b1e3a116c2748d6329ae3d5c03281c9269204fc70083ad076a019a032c03f1da200ac78e8f8d009a0232024c03d007200fc768802b1e3a0124032808b1f1a48a4a6b8f57011b06a4653408b807a01242748d6301de525c0e488372a9a487470093331eae027c04583a7027d022e0158f1d007e3b440828147008a358c82e9061011a0a6c05383ed1782149c297808b283502360158f1d007e3b440a39059079a0a92032c04909d200e482f802b1e3a00fc7688105028e1164954905902461bdc370875f00ca4174914949703925534700808928dd019607983a72932107c1a583c9011d012601c8065011a48a201ec03f007a418c02480c1011b00fc7689497106e0232032d4d700ad01260158e791e3a014401f8049007a11648318065016604040618069a96e183a032c03f0056380c0cc82630165012601e80590072417c0158f1d007e3b440a3849700921e2a02cc03920be00ac78e803f1da204140a3839f07360e8c08d905d20b2419402682db02661bfc379805924220ffa02cd44919ee0f8c307403d807a00ac78e803f1da204140a381230de2012637e8cda807b00e482f802b1e3a00fc7688105028e011422c845b20b6048c37b803d2842038a01ec02b1e3a00fc7688105028e048c37d87930072417c22d905b20c611646b18065093a01247c6941500b240c4aa58249047e0eac8078fef224e00f4150820680b30164832824b067e403a02cc02b1e3a0eac5248e7900a306ec82b40498056) (ReplayFast.packedGroup 6 0x4c02e8031007a0f249da8bf30c8e000451d85c1001e2dccade8acf181a00dc035826b0082311c3a685cb042101769da800109d206140188265051900c602e80950061017601e803100271334009404d82ea0a3201ec03d00624e8c04a403da49e4e8c34882f5003600049da826e802f005c4d893b5002e4e8c00d8001016500ee7d893371c4500362ee805c800b00f402d80010076001401e801d0056001c35c802103e607dc0d380c3009a23ec13e800d038601b4a3a808927b23f547858e5b1e9205ec14b80dd02161c2a036d3d9246d0036003828101863a7c6da92371c1e0a5c1028989001a4f8201dc005007a1ae40f981db039207dc00081f3010e0964010802b1d3e00ec026c987009a260a002c03d004207dc03681c900b60014051406d8cba00f400e81f9005607cc0fb805b05da000405482d5018601b403c801700ad01e66cb8fdb03aa0b74778403d8676444401e40578032134a02ad07d052e3a3a01ec057059600f40e48001005607cc0fb80c300aa560411a4057807a072400086b903ee07cc015808503f226b418a81df0186089445485f90812107c2e195c51092172c92782d700f2015c4ed89dd0426275a03cca03063e21ca02bcec713fe27d44fd963322961f1a01ec1f703e600ac0fc802106760004050803d00ae120c046808500f102360fb81f3005607e401080010676028401e805712ee3a7c043800708b2069c79e904d1cd2027c12d8dce80af0cac35c81a70b823b7c32386a1003210f402b82190117107c8d640579e4e32a4770403d8676008405080010d7211640d38f3d210241340a589b5026a1c143a989b3034e0cb44bb82f3007a0cda02ac2ad011a32c2010c1c5005601541568057038e022c010405580aa06fc0e3833b00ae071401581a7000e3a4c7b4904d052e02441248734811b0b9c7c740638b3e53aa02ac1c7011a01540468057037e071c01581f700c608bc129805a80c74d7c71982750c7d015696092df00b500364a385ab00aa178403186630706017400681830901023602d81c5037e00ac0f991a5055a094c004801705e1022e2d08e65052639b2026c04d00560cec00e89930d46170407590ef00be0c5c4bb404d811a00ac4d681df0676001c00e80c900fa08e412c89930c6e09fc045804d246e34b440589850c9a4af427784f1092612548e240c98cce46c2046c6ab009f07f40fc8965009e2d34068833b0056469406480a50119013e19d801d009e4f5c4c9808b1dc20b747bb8fd4809f0cec02740d19e8626d2064d50b2349030e156825e8183073c2fc40b985c603b205bd2f30e7502d605a8001167602e40c28153016e13347b340b7800202dc59d40b9a76a02da05acb3b0002006c05a80b794ce0c9c7638a5a816b4ed4059c18502a63da2057d2f325a900a60b4802881571fa43fb90c0815300044c940a78056001a04fc249085d0176139816d026e0aca02cc277142d00a604f94b7013e577c19d800100ba00a404f95df0676029a014c02900561afc2fc826101d6479404f95df06760164178405d80ba183a02cc017003a000402c40a78036040430740598eea016443f4029813e0cec01488a2813f027c077833b014e0074000827f00923a94013409f813e029c19d800104fe009c0248f751d49029e19d8001002e0bc4a1d92dc813f0cec00e4029800200ac01480a5013e023415640a580fa093a04fc001005603bc052950b013e0bc2052c2f1002e0234004409f802e46940044099845e44ec8a7408d80564f5c117823304e24694a5e89468117447c1c0406d843a081417e911327ba462a007c00f011a0a2c00d400f858e00ac046801b0116143c0d680010bda105ca7385e900da00ac0078821067223bc0b78113014a02d2036c02b011a006c045850f08360b241418343058e00ac046801b0116143c0d68129274600042f4841729ce17b4196868f00da3852046d0ab01170264046802b01162de204cc02b011644bc436808d811a0004015843d03ea28ec045874b0056022c04c96771c463da40c68fb08133026400088ee813300ac21e81f5011a050c015808b087a1d2c2f685e9021a0004036408f8efa223a046c08d034e0b14045877d0056223a046c02b011602c40d382c5216d022e080801a80f7000403d844f010313f4855407b889e01ec0b5802b000e4b748cf924d105a077422a83f31726183c324833b0446412c778818f1c4101ee22884b3128a083a03bc15124e9006601f89b50032264c3db89771362435c26589ad008a01863288491043d011e319822d276e15548eb82b0808b4ef44d5403f803225dc2dd8076807b17544d8863315fa57a200cc4d11365004e1e4801303be00f400981df1c2a1a940008018807b540429a873a806f09ac03586cd0379004e0098037015a00047b393b5007900de7d795df002602a4014832b0c1d00a6000818480330cac0c2401387923aec7d74009865a0112001c7b70006005c1968060800702042e1804700520b1c01582c50692002403080130bd217bc1138003023e1ebc34340138012000401582c9058e00a401f89ad006e1374028874a801301ec01b802b05920b1c014803f09c2011c1628009087a1d2c51d833500250026164802b058e00a401f8037008e020427082c501a601ec02d801906920144004868707ba081a00cd2c30032)) (q (ReplayFast.packedGroup 6 0x286c50f83771431011e94795dd251900be31682d106ae00ba018c3f101710076023866100b20074172805b060e018403184d9006207e46a488be80c71afc00e82e5008e016c02c806300560c1c030927b0cc2466432f81012a0a08dc0be406380b20074172805b060e018493d86612332233c0314061808e197c2f18060803b0164023865f003a178c1388061ab6201cca828074803b011caf786230cc2466493d8061119e00ac00e830b067640f473a81bb1e2d0076023927b0cbe168cad983072172030c0809355021a0072030d27b0cbe018c0309505046d018e023865912ca018c007834680c7447cac49239047654d202cc0470cbe1984311868d2636315c18986bd00da166c2d195b30202012c4b280611c2a04e402c406180560162025c0b9266a3a92023c071008e02540334047808e018c32c86bf0036264c4d8806121ad007600e80690095009e013896480fb000400a90aa80f3435c4bb406380c61984548406d80de49ec18940638cbe188c03685e304e24c6c03195ef29ee01cc03ac23310b901ce03e82c12a35018e03680630662497a038c3310d7d01b6330806d15ea2cd41b78ba080c713a435f801b0cc226aa01cc423244a1e643c3822d26821adc17c4029805201fc0b1803903fa12fa01cc43d088600e46cb817e807300a4259843d03ee19641074029888200e4281850700c62e4c1f9802b09fa00a40b18edf0bf2021c12d964d12f5018e014803903f2259409e84fd154e4d2400b4039807200ac0b1806300e6516c03840738d1a01ca031cb39005200ac03c80750d1e367421e81c900c608646b34079805204844d6848d03be26ac27787a50f4645ac85a95f100ae0c8450040758072058c039c05b022204aa01cc02906762ce4161843d0392070c01580c30072001c747907d215a3d9c825824d1aa501c6060836c8053000403880812d21004604481631b2e3d9c00890a500a63a3c99b8e210066036403980750052412c0ac807900fa03f407d90a1000e0e7c12491b90d8e1c0c37285491e7621f40638109051e03c484b82910a9608d203cc0111d1e388406c80330056022c010807881170044852904b02b2014c00380c704923d7c85683a30cd247dc274801b215502260c4873a80f34bcc708404f8052013a037c271258d004e0099053202a01bc7054013802601e478d806f1e2101e60dd8e6d1cee01be14080368027372c0dd8db28013004c00440278026009a036c013176901ae0098a3e80cf004c4d9405d8026270202bc0131405013600984d28033004c00c8066807305ac01c403fa4aa4ccc287403d802204b2005c0130016135c01f803d009a0b84a5e8e24809b013474a9535113a233a026d34905a5012e18a82d91e8100f600984d7007e05c426a804b14d6297401e815b14cd012e26a84d70f4e012c8b091790fda4bb451680d52c6602d2025ca5f078213148bc87ed2676285201fc013009600fc0058f3b009a004c22c804b001600fc79d8f670212004474784e91f5e036c9ff814928fd01367b3810908b213a427f84fd214242941cf87de8097004c01f800b002221f201fc01300164ac4009800b09ae02dc27f815d08f604ec85080232a9a425c7478401147100f6009800b0cba365c08c4037807e25dc01e8037141100f602395ef152500de01e81a702ea012c536803725822a5c0268a91227e1e6c3bd9303151d013602382f7152500de00981a7009629b40ba80471526002c26a8a8f006e2a4405f85d71c82101ca7b837506ee53a454b404b802600f40238a93264a464c8d491df1ea6002c5488a97071a58ec547403d802609fc0238a931536176c97b803d001e474c54886330f9e282454685b924c5011e01f93bd008d00fe54e803f14122a3c0098a9b00962a641438976807f004c54e8a9b009a2a442138057153218cc32680ab0f5a2a3c8b9917505622a349598001007d015e54e8a8f0097004c54d917322ea012c158404d80262a7454d93bb0c7629e2023c01315222a6c0268a8d151e011c01e404d80262a6c92c9257153218e40e08a9480974e5c5464041800a4b72009d3a3002500f63db8a98801b068492a800d292500b62fc83ab0a8e0954a408197005a150a01dc261044100de93d8010806307e417f401780de3d6c0258e42802b015c009c013000200c2009c031276a06140268013249e28da009c017002600dc9da8a270c9a28d400a8749141100de01b8877002500de00a93b517120f2400d81e5151602b401d4031a49e269c00ac647002a43fc00a85c5002e004c32689930c6e0efc01b803112ca21dc4bc85bd0d5a2624ac782c5235a15940038409171a17348e487f90ee609ec56840318026005c3268031132618dc01b83bf002a17141e489770b7a1ab44c4958f058a17742b985652af2022a01bc60b0c1a2cf2018d25b002b005c009864d276a00542e089932a8a1a8c0328315235a26240188809137900c62ea864d0b6a00c44be89b7077e00da018c5b50baa0ef4018880912f100c628882670dae115c3b182b907a900564d48013002e19349da89ad132618dc01e85b50a22174c1de96330816336444487f9092a1dec3de8405012625dc0188267002900f64de8a9513ae0b3405d85bd04d6174c1428b3c806f09ac288864d230d00c600980170d4625dc1958ee91349004e01889b5007a) (ReplayFast.packedGroup 5 0x15c003c01d001100160038005003e00ac020816b094649340ff92dd01de009405380290036259400c8e2480533e3c01490811d263cf40dd88d0805317e411a802d0a8a50da012c00708d611bc0b58005003e49340ff80ef008203d406b80a700a6388c82690812146426474992f3006609241c9829700ee3bca009c1b71e79001e0098007003e05ac0ff80ef25ba00ac00484df2a0a02641568042800f004c014801f008200bc7cd80152c9600240158025263607244c48055000d00be1018029803e0142009c0010026007c26f40138026007c41692e1008200a4333802f06460e2a017ca3902d6007c0ff80ef249a010402e82af05563644124805f020a519a009c029002610c4219807a802700a40b5801f249a07fc077882d25c20184a2f805d114e199c06b80410026411c124909f1dde42541c98730802700ac02c801f105a4b840b581ff01de00a492680f500c2517c0178439009a018c964801280c700ac34780cb0be900be00f88e3087201341948209059e00ba030c01f02d607fc07a80291ea63af202cc18500b1017e0a581471d9501760158f111cda053c51c81bb2029016e8408e9303763cf202cc01f02d607fc07a80291d79010e759898880830104006804e808305ac02180fd0766021c176804307660fac07e816b0082021a025d3431d49010e0b58043260a012c2fc4043800a01440fb804280a30fac0158ede809709840b5935a808b3b1c51c404385da014201fc09d233500ee76c8fac8073017401c89ad136e00ec4e19175007e2e0a01dc03b0073010c4e1805d007226fc02c80450c72012a02cc05d0b66012e0e089bc808b26dc0228043138600e44df86590d1a017c02e93ad276e10844d5830325e9011601c89bf136e010c4e1805d03824bd44de84db0b6618e49db89aa807326dc02189c300ba00e40224043809626fc32680428097010c02f864b0caa194c4d58b8d094618d2021c05d136e174c35787f50d9245bc97c8978807f07c44df864d136e555c3fc83c12b0e26244bc805d0b76099cb069519137a570c5c6403b801a26b2012c1f900f9007600e87b48023003404d90b8801b004492f95b123be1a34162803f063a00ec27f800d292647ac2c9802527c100fe00895b10bc6477c03f808519da34ea01dc0110bc648d48ef85f7061e17e412a8592802357bc97b87b50022012c3d9927b266636ea008c6bf020241f43da86130d7e040497b91df053e004400e87b7007e0d1c96f803b04ee016484b403f801e010a008c7b50c261afc27e801d0c42040422685db005625940c287cf002100ee01f9255007617e2025d2f7034e012c00e818480b3))) (q (q (ReplayFast.packedGroup 4 0xb6015801d09ce0012015c001002d009e00b801d004d00362fc800d17f500860108042804b005c000938d1cfe008e0008011003a009c01f401780ce264c01180171d8e26a200bc009003a26d2009c05b0021003e0d380b7007900362b6856b010d001600992f3000a03147b4802d002100168408005001a00540098f690022005c007802c802f004400b803880273da400880132101003e00782710085005e1998264802b3674002826d0022005401d8011002a00943a74015802e005400280652b21005e00a93c500090056004806f265200da002d0ab002a005c00292f3002202c49c68424800b005c00480490012005c96e919f1272001419d8045010600ac30d82de80570a248cf92dd127200ac97980af08a601341f68371030d005e0088f39006e004400b80bd271a3af400a4045a66a007a021c2e12bba4b42020c011119e4e3417d91c2807f219478040379c5e075c008403380060d12017c88f002100b684081b91d25009e271800b09cd00460088027148100462ed8010804f009c022806a8053097405240258876025a011c325006d007e001834680334eacb0e400f804203bc96880230199001e0e5803e8007001c1628003001e264c4c485d5019e1abc3fa86c900f2019a003c2c5001e001c00c898713122c144ef4019801e) (ReplayFast.packedGroup 3 0x2e0068003002e0404000800b002200c400788530081003600b800b03f2004427c81fb0006050400688a31c4900360fd81f9002e002c0a080110006012c27c8011002e3a9401a8e108007000c00c80170056003413880210036004ca5e80048033003400c801d0056138a00cc02b002209c400f804724ed0036015800d0032001401182150051008e00c800d005600140118007006d008e00c800d00560014012801700464bcc7734019802e002c006802b003200e4016400d8056009c0fe81fb00560014a7b950b2156019400640138056004a014c02b04da0d1c0148bc2807304040158041002d00de01592770021)) (q (ReplayFast.packedGroup 2 0x7a002c005000f000400d8016800b000c01580050022228c02d802b05c20012000c02b000200340058003000e58840fe87aa800f00bc00e804e80030034005833b002e00040088005111e004419d800724ed00360058017000200140088003001a228c02d800b002e0004002800305c20036008808f068d) (q (ReplayFast.packedGroup 1 0x4202001c003000241f2001c10121020006001800d005600440028001060a01b4003800b10bd0006000802b002e001400d8014801b0014019400ba51e) (ReplayFast.packedGroup 0 0x12000c00080170036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29649 : (runProg 6 (evenMask 217) (s29649,get4 s29649 0) p29649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h64 h78 h86 h90 h91 h95 h96 h103 h106 h109 h120 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s29649 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3926,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z811,(R Z4902 u78 78),Z811,Z811⟩,⟨Z1984,(R Z5661 u103 103),Z1984,Z1984⟩,⟨(R u57 Z2917 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4190 u90 90),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z5079 u86 86) u90 90),Z1090,Z1090⟩,⟨Z2236,Z6050,Z2236,Z2236⟩,⟨(R Z3100 u128 128),(R (R (R Z7008 u64 64) u95 95) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z384,Z4417,Z384,Z384⟩,⟨(R Z1473 u61 61),(R (R Z5221 u27 27) u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2491,Z6364,Z2491,Z2491⟩,⟨Z3425,Z7197,Z3425,Z3425⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4763 u78 78) u86 86),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1793,(R Z5417 u90 90),Z1793,Z1793⟩,⟨(R u53 Z2724 53),(R Z6662 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R (R Z7433 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3996 u78 78),(R (R Z7672 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4934,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2083,(R Z5719 u103 103),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4253 u27 27) u90 90) u91 91),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1156,(R (R Z5104 u86 86) u103 103),Z1156,Z1156⟩,⟨(R u106 Z2270 106),Z6132,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3205 u128 128),Z7058,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z461,(R Z4545 u103 103),Z461,Z461⟩,⟨Z1510,Z5283,Z1510,Z1510⟩,⟨Z2581,Z6422,Z2581,Z2581⟩,⟨Z3472,(R Z7259 u95 95),Z3472,Z3472⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4797 u78 78) u90 90),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u4 Z1837 4),(R (R (R Z5455 u27 27) u91 91) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,Z7468,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4038 u78 78),(R Z7720 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4965 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2177 106),Z5810,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2974 121),(R Z6928 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z302,(R Z4303 u90 90),Z302,Z302⟩,⟨(R u96 Z1213 96),(R Z5159 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6196,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3263 u95 95),(R Z7114 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z544 u91 91),Z4674,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5329 u90 90) u103 103),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2645,(R (R Z6492 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3583,(R Z7298 u95 95),Z3583,Z3583⟩⟩,⟨⟨Z733,(R Z4824 u78 78),Z733,Z733⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z5496 u27 27) u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6739 u95 95),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3803,(R Z7513 u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4132 u27 27) u86 86) u91 91),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),Z5026,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2216,Z5982,Z2216,Z2216⟩,⟨(R u121 Z3037 121),Z6966,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4360 u27 27) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,(R (R (R Z5193 u27 27) u90 90) u91 91),Z1310,Z1310⟩,⟨(R Z2450 u109 109),Z6294,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3376,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4733 u78 78) u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1736 u42 42),(R (R Z5370 u90 90) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2690,(R (R Z6566 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3639,(R (R Z7387 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨Z759,(R Z4869 u78 78),Z759,Z759⟩,⟨Z1959,(R Z5539 u103 103),Z1959,Z1959⟩,⟨(R u117 Z2845 117),Z6787,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3868,(R Z7574 u46 46),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3978 u78 78) u86 86),Z7641,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4906 u27 27) u86 86) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,Z5678,Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R (R Z6852 u46 46) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z175,Z4197,(R (R Z7802 u64 64) u128 128),Z175⟩,⟨Z1098,(R (R Z5087 u86 86) u90 90),Z1098,Z1098⟩,⟨Z2240,Z6078,Z2240,Z2240⟩,⟨(R Z3104 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4494,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,Z5228,Z1490,Z1490⟩,⟨(R Z2501 u128 128),Z6374,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3441,(R Z7206 u95 95),Z3441,Z3441⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4769 u27 27) u78 78) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1815,(R (R Z5424 u27 27) u91 91),Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z6674 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3722,(R Z7444 u95 95),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4006 u78 78) u103 103),(R (R Z7682 u46 46) u47 47),(R u65 Z31 65)⟩,⟨Z940,(R Z4938 u90 90),Z940,Z940⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5724 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2942 121),(R Z6897 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z228,(R Z4265 u90 90),(R (R Z7848 u64 64) u128 128),Z228⟩,⟨Z1165,(R Z5112 u86 86),Z1165,Z1165⟩,⟨Z2274,Z6150,Z2274,Z2274⟩,⟨Z3209,(R (R Z7067 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u106 Z470 106),Z4594,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1520,Z5304,Z1520,Z1520⟩,⟨Z2599,Z6442,Z2599,Z2599⟩,⟨Z3527,(R (R Z7271 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z706,(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103),Z706,Z706⟩,⟨(R u68 Z1853 68),(R (R (R Z5461 u27 27) u91 91) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z6719,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3763,(R (R Z7478 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4046 u78 78),(R Z7728 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z4978,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2181 106),Z5845,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6934,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z315,(R Z4312 u90 90),Z315,Z315⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5164 u86 86),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z6222 u47 47),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3331,(R Z7124 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z551 4),Z4688,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5337 u90 90),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3591,(R (R Z7319 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z740,(R Z4842 u78 78),Z740,Z740⟩,⟨Z1924,(R (R Z5502 u27 27) u91 91),Z1924,Z1924⟩,⟨(R u117 Z2787 117),(R Z6755 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3809,(R (R Z7530 u64 64) u128 128),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4146 u86 86) u103 103),(R Z7770 u95 95),(R u68 Z159 68)⟩,⟨(R u53 Z1030 53),Z5055,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2221,(R Z5994 u95 95),Z2221,Z2221⟩,⟨Z3072,Z6976,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4366 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5205 u90 90),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2454,Z6310,Z2454,Z2454⟩,⟨Z3385,(R (R Z7157 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4740 u78 78) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1743 106),(R Z5387 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2697 120),(R (R Z6590 u47 47) u95 95),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3647,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨Z773,(R Z4875 u78 78),Z773,Z773⟩,⟨Z1965,Z5553,Z1965,Z1965⟩,⟨(R u120 Z2895 120),(R Z6797 u95 95),(R u120 Z2895 120),(R u120 Z2895 120)⟩,⟨Z3876,Z7586,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3984 u78 78),(R Z7652 u95 95),(R u1 Z16 1)⟩,⟨Z859,(R Z4918 u86 86),Z859,Z859⟩,⟨(R Z2053 u56 56),Z5695,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6859 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4210 u103 103),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1129,(R (R (R Z5093 u27 27) u86 86) u91 91),Z1129,Z1129⟩,⟨Z2248,(R (R Z6100 u64 64) u128 128),Z2248,Z2248⟩,⟨Z3158,(R Z7034 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z422 65),Z4510,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,Z5255,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6394,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3454,(R Z7235 u47 47),Z3454,Z3454⟩⟩,⟨⟨Z657,(R Z4782 u78 78),Z657,Z657⟩,⟨(R u4 Z1822 4),(R (R Z5429 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6688 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3729,(R Z7454 u95 95),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,(R Z4022 u78 78),(R (R Z7696 u64 64) u128 128),Z35⟩,⟨Z966,(R Z4950 u90 90),Z966,Z966⟩,⟨(R u106 Z2163 106),(R Z5751 u103 103),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2946,Z6902,Z2946,Z2946⟩⟩,⟨⟨Z250,(R (R Z4271 u90 90) u103 103),Z250,Z250⟩,⟨Z1178,(R Z5135 u86 86),Z1178,Z1178⟩,⟨(R u106 Z2279 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7077,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4612,Z515,Z515⟩,⟨Z1568,(R (R (R Z5315 u27 27) u90 90) u91 91),Z1568,Z1568⟩,⟨Z2607,Z6456,Z2607,Z2607⟩,⟨Z3534,Z7278,Z3534,Z3534⟩⟩,⟨⟨Z711,(R (R (R Z4810 u27 27) u78 78) u91 91),Z711,Z711⟩,⟨(R u68 Z1860 68),(R (R Z5476 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z6727 u46 46),Z2753,Z2753⟩,⟨Z3782,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4113,(R Z7736 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z5000,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2185 106),Z5872,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3002 57),(R Z6942 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4328 u27 27) u91 91) u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1280 121),(R Z5181 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2391 106),Z6234,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3352,(R (R Z7136 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z560 4),Z4702,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1692 65),(R Z5354 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R (R Z6530 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3596,(R Z7344 u95 95),Z3596,Z3596⟩⟩,⟨⟨Z749,(R Z4848 u78 78),Z749,Z749⟩,⟨(R Z1946 u46 46),Z5523,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2819 53),(R Z6770 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3840,(R (R Z7536 u47 47) u95 95),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4166 u86 86),(R Z7777 u95 95),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z5062 u86 86) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2225,(R Z6018 u47 47),Z2225,Z2225⟩,⟨Z3086,(R Z6983 u95 95),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z366 68),(R Z4377 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5210 u27 27) u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6330,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3412,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4750 u78 78),Z599,Z599⟩,⟨(R u106 Z1755 106),(R Z5401 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 Z2703 120),(R (R Z6628 u64 64) u128 128),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3674,(R (R Z7410 u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨(R Z784 u32 32),(R Z4889 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1969,Z5570,Z1969,Z1969⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6820 u95 95),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,⟨Z3880,(R Z7597 u95 95),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u65 Z22 65)⟩,⟨Z882,(R Z4926 u103 103),Z882,Z882⟩,⟨(R u120 Z2072 120),Z5701,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2933 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4230,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1146,(R (R (R Z5099 u27 27) u86 86) u91 91),Z1146,Z1146⟩,⟨(R Z2266 u42 42),Z6114,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7042,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4528 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1506,(R Z5266 u103 103),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6406,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3462,(R Z7248 u95 95),Z3462,Z3462⟩⟩,⟨⟨Z664,(R (R Z4792 u78 78) u90 90),Z664,Z664⟩,⟨(R u4 Z1831 4),(R (R Z5447 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R Z6702 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3737,(R (R Z7458 u47 47) u95 95),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4026 u78 78),(R (R Z7702 u47 47) u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R (R Z4955 u27 27) u91 91) u103 103),Z970,Z970⟩,⟨(R u106 Z2173 106),Z5800,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2951 57),(R Z6913 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4291 u90 90),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1182,(R (R Z5145 u86 86) u103 103),Z1182,Z1182⟩,⟨(R u106 Z2284 106),Z6182,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3258 u128 128),(R (R Z7094 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z532,Z4666,Z532,Z532⟩,⟨(R u96 Z1643 96),(R (R (R Z5322 u27 27) u90 90) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2623,Z6474,Z2623,Z2623⟩,⟨Z3550,(R (R Z7287 u46 46) u47 47),Z3550,Z3550⟩⟩,⟨⟨Z719,(R Z4817 u78 78),Z719,Z719⟩,⟨Z1865,(R (R Z5491 u27 27) u91 91),Z1865,Z1865⟩,⟨(R u53 Z2761 53),Z6733,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3789,(R (R Z7500 u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4126 u86 86) u90 90),(R (R Z7747 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u68 Z1010 68),(R Z5006 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u121 Z3026 121),(R Z6956 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4348 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,(R Z5186 u86 86),Z1300,Z1300⟩,⟨Z2437,Z6270,Z2437,Z2437⟩,⟨Z3359,(R Z7140 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z566 4),Z4729,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1712,(R Z5362 u90 90),Z1712,Z1712⟩,⟨Z2669,Z6546,Z2669,Z2669⟩,⟨Z3632,(R (R Z7366 u46 46) u95 95),Z3632,Z3632⟩⟩,⟨⟨(R Z755 u95 95),(R (R Z4854 u78 78) u103 103),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1952,Z5531,Z1952,Z1952⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6778 u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3860,(R Z7562 u46 46),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4182 u86 86),(R (R Z7788 u47 47) u95 95),(R u68 Z167 68)⟩,⟨(R Z1070 u86 86),(R (R (R (R Z5073 u27 27) u86 86) u90 90) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2232,Z6034,Z2232,Z2232⟩,⟨Z3093,(R (R Z7000 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z373 68),Z4396,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1469 u61 61),(R (R Z5216 u27 27) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2484,(R (R Z6346 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3418,(R Z7185 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u45 Z615 45),(R (R Z4754 u78 78) u86 86),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1787,(R Z5409 u90 90),Z1787,Z1787⟩,⟨(R u120 Z2709 120),(R (R Z6650 u64 64) u128 128),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3683,Z7421,Z3683,Z3683⟩⟩,⟨⟨(R u96 Z794 96),(R Z4895 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1973,Z5585,Z1973,Z1973⟩,⟨(R (R u120 Z2910 120) u128 128),(R Z6835 u46 46),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩,⟨Z3884,(R Z7603 u95 95),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u78 78),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4903 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1998 u47 47),(R Z5662 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2918 57),(R Z6848 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4192 u90 90),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u68 Z172 68)⟩,⟨Z1092,(R (R Z5081 u86 86) u90 90),Z1092,Z1092⟩,⟨Z2237,Z6054,Z2237,Z2237⟩,⟨(R Z3101 u128 128),(R (R Z7015 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z387,Z4420,Z387,Z387⟩,⟨Z1478,Z5223,Z1478,Z1478⟩,⟨Z2493,(R Z6366 u95 95),Z2493,Z2493⟩,⟨Z3427,(R Z7198 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4765 u78 78) u86 86),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1799,(R (R Z5419 u27 27) u91 91),Z1799,Z1799⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3692,Z7439,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4001 u78 78),(R Z7675 u47 47),(R u65 Z28 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4935,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5720 u103 103),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2938 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4254 u27 27) u90 90) u91 91),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1158,(R Z5106 u86 86),Z1158,Z1158⟩,⟨(R u106 Z2271 106),(R Z6134 u95 95),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3206 u128 128),(R Z7059 u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4546 u103 103),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1517,Z5284,Z1517,Z1517⟩,⟨Z2582,Z6426,Z2582,Z2582⟩,⟨Z3501,(R (R Z7261 u46 46) u95 95),Z3501,Z3501⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4798 u78 78) u90 90),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1838 4),(R (R (R Z5457 u27 27) u91 91) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6713,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3758,Z7469,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4040 u78 78),(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R Z4968 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2178 106),Z5815,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6929 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z303,(R Z4306 u90 90),Z303,Z303⟩,⟨(R u96 Z1216 96),(R Z5160 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6206,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3319,(R Z7115 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R Z545 u91 91),Z4682,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5331 u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2646,Z6494,Z2646,Z2646⟩,⟨Z3585,(R Z7303 u46 46),Z3585,Z3585⟩⟩,⟨⟨Z735,(R Z4825 u78 78),Z735,Z735⟩,⟨(R u117 Z1903 117),(R (R Z5498 u27 27) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6744 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3805,(R Z7518 u46 46),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4133 u86 86),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1018,Z5042,Z1018,Z1018⟩,⟨Z2217,Z5986,Z2217,Z2217⟩,⟨(R u121 Z3039 121),(R Z6967 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4361 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,(R (R Z5197 u90 90) u103 103),Z1313,Z1313⟩,⟨(R (R Z2451 u103 103) u109 109),Z6298,(R (R Z2451 u103 103) u109 109),(R (R Z2451 u103 103) u109 109)⟩,⟨Z3380,(R Z7148 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4735 u78 78) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1738 u42 42),(R (R Z5371 u90 90) u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2692 u56 56),(R (R Z6568 u64 64) u128 128),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3641,(R (R Z7391 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨Z760,(R Z4871 u78 78),Z760,Z760⟩,⟨Z1961,(R Z5540 u103 103),Z1961,Z1961⟩,⟨(R u117 Z2847 117),(R Z6789 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3873,(R Z7575 u47 47),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3979 u78 78) u86 86),(R (R Z7642 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4907 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2032,Z5679,Z2032,Z2032⟩,⟨(R u57 Z2926 57),(R (R Z6853 u47 47) u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4198,Z7803,(R u1 Z176 1)⟩,⟨Z1100,(R (R (R Z5088 u27 27) u86 86) u91 91),Z1100,Z1100⟩,⟨Z2241,(R Z6086 u46 46),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7030 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4502,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u95 95),Z5229,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2503 u128 128),Z6378,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3446,(R (R Z7214 u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨Z653,(R (R Z4773 u78 78) u103 103),Z653,Z653⟩,⟨(R Z1816 u103 103),(R (R Z5425 u27 27) u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2731 53),(R Z6678 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3725,(R Z7449 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4008 u78 78) u103 103),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R Z4940 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5736 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2943 121),(R Z6898 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z236,(R Z4266 u90 90),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z236⟩,⟨Z1174,(R Z5114 u86 86),Z1174,Z1174⟩,⟨Z2275,(R Z6158 u47 47),Z2275,Z2275⟩,⟨Z3211,Z7071,Z3211,Z3211⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4600,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1530 96),Z5305,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2601,(R (R Z6446 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3530,Z7273,Z3530,Z3530⟩⟩,⟨⟨Z707,(R (R (R Z4804 u27 27) u78 78) u91 91),Z707,Z707⟩,⟨(R u68 Z1854 68),(R (R (R Z5462 u27 27) u91 91) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),(R Z6722 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3775,(R (R Z7482 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4064 u27 27) u91 91),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R Z4991 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2182 106),Z5855,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2999,(R Z6937 u95 95),Z2999,Z2999⟩⟩,⟨⟨Z321,(R (R Z4316 u27 27) u91 91),Z321,Z321⟩,⟨Z1235,(R Z5173 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2385 106),Z6226,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3337,(R Z7125 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z554 4),Z4690,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1659,(R Z5338 u90 90),Z1659,Z1659⟩,⟨Z2659,Z6510,Z2659,Z2659⟩,⟨Z3593,(R (R Z7331 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z742,(R Z4843 u78 78),Z742,Z742⟩,⟨Z1931,(R (R Z5506 u27 27) u91 91),Z1931,Z1931⟩,⟨Z2806,(R Z6761 u47 47),Z2806,Z2806⟩,⟨Z3823,(R Z7531 u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4148 u86 86) u103 103),(R (R Z7773 u47 47) u95 95),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z5056,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨(R Z3073 u64 64),(R Z6978 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4368 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1420 u32 32),(R Z5206 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2472,Z6312,Z2472,Z2472⟩,⟨Z3386,(R Z7160 u47 47),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z590 68),(R Z4742 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u106 Z1746 106),(R Z5388 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2698 120),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3649,Z7398,Z3649,Z3649⟩⟩,⟨⟨(R Z779 u32 32),(R Z4883 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1966,Z5556,Z1966,Z1966⟩,⟨(R u120 Z2898 120),Z6798,(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨Z3877,(R (R Z7587 u64 64) u128 128),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3986 u78 78) u90 90),(R (R Z7656 u46 46) u95 95),(R u1 Z18 1)⟩,⟨Z864,(R Z4919 u86 86),Z864,Z864⟩,⟨(R Z2056 u56 56),Z5696,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2930 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z187 1),Z4220,Z7825,(R u1 Z187 1)⟩,⟨Z1134,(R (R (R Z5095 u27 27) u86 86) u91 91),Z1134,Z1134⟩,⟨Z2259,Z6102,Z2259,Z2259⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4518 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u95 95),(R Z5259 u103 103),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6398 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3455,(R (R Z7237 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z658,(R (R (R (R Z4784 u27 27) u78 78) u90 90) u91 91),Z658,Z658⟩,⟨(R u4 Z1825 4),(R (R Z5430 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3732,(R Z7455 u95 95),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4023 u78 78),(R Z7697 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),(R Z4951 u90 90),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z2164 106),(R Z5752 u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2947 57),Z6904,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z251,(R (R Z4272 u90 90) u103 103),Z251,Z251⟩,⟨(R Z1179 u95 95),(R Z5137 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2280 106),Z6170,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7078 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4614,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1569,(R (R (R (R Z5316 u27 27) u90 90) u91 91) u103 103),Z1569,Z1569⟩,⟨Z2608,(R Z6458 u95 95),Z2608,Z2608⟩,⟨Z3540,(R Z7280 u47 47),Z3540,Z3540⟩⟩,⟨⟨Z713,(R (R (R Z4811 u27 27) u78 78) u91 91),Z713,Z713⟩,⟨(R u68 Z1862 68),(R (R Z5478 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6728 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3784,(R (R Z7488 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4122 u86 86),(R (R Z7738 u47 47) u95 95),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),Z5001,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2186 106),Z5954,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3010 57),(R Z6943 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4334 u27 27) u91 91),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5182 u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6254,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3353,(R Z7137 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z561 4),Z4705,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1698 65),(R Z5357 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z6532 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3611,(R Z7349 u46 46),Z3611,Z3611⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4850 u78 78) u103 103),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R Z1948 u46 46),Z5525,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),(R Z6775 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3854,(R Z7537 u95 95),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4169 u86 86),(R (R Z7779 u47 47) u95 95),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R Z5064 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2226,Z6022,Z2226,Z2226⟩,⟨Z3087,(R Z6989 u47 47),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z367 68),(R Z4378 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,(R (R (R Z5211 u27 27) u91 91) u103 103),Z1447,Z1447⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6334 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3413,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z602,(R (R Z4751 u78 78) u86 86),Z602,Z602⟩,⟨Z1761,(R Z5402 u90 90),Z1761,Z1761⟩,⟨(R u120 Z2704 120),Z6634,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3675,Z7411,Z3675,Z3675⟩⟩,⟨⟨(R u96 Z790 96),(R Z4891 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1970,Z5571,Z1970,Z1970⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z6825 u46 46),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩,⟨Z3881,(R Z7599 u95 95),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3992 u27 27) u78 78) u91 91),Z7662,(R u65 Z23 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4928,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u120 Z2073 120),Z5706,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2934 121),(R Z6875 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4233,Z7835,(R u65 Z208 65)⟩,⟨Z1151,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1151,Z1151⟩,⟨Z2267,Z6118,Z2267,Z2267⟩,⟨(R (R Z3183 u46 46) u61 61),Z7048,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4530 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1507,(R Z5267 u103 103),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6410,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,(R Z7254 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z666,(R (R Z4793 u78 78) u90 90),Z666,Z666⟩,⟨(R u4 Z1833 4),(R (R Z5451 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3738,(R Z7459 u95 95),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4028 u78 78),(R Z7703 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4959 u27 27) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2174 106),Z5801,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2953 57),(R Z6914 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4292 u90 90),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1203 u32 32),(R (R Z5146 u86 86) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2285,Z6186,Z2285,Z2285⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7098 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z540 u91 91),Z4668,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1644 96),(R (R (R Z5324 u27 27) u90 90) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2634,(R Z6478 u46 46),Z2634,Z2634⟩,⟨Z3563,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z722,(R Z4819 u78 78),Z722,Z722⟩,⟨Z1871,(R (R Z5492 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z6734,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3797,(R Z7503 u95 95),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4128 u86 86) u90 90),(R (R Z7753 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u68 Z1012 68),(R Z5009 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2198,Z5970,Z2198,Z2198⟩,⟨(R u121 Z3027 121),(R (R Z6958 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4350 u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5190 u86 86),Z1302,Z1302⟩,⟨Z2446,Z6274,Z2446,Z2446⟩,⟨Z3372,(R (R Z7141 u46 46) u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z574 68),Z4730,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1718,(R (R Z5364 u90 90) u103 103),Z1718,Z1718⟩,⟨Z2670,Z6548,Z2670,Z2670⟩,⟨Z3633,(R (R Z7367 u47 47) u95 95),Z3633,Z3633⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z4856 u78 78) u103 103),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1954,(R Z5533 u103 103),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6781,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3861,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4184 u86 86),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z168 68)⟩,⟨Z1079,(R (R Z5074 u86 86) u90 90),Z1079,Z1079⟩,⟨Z2233,Z6038,Z2233,Z2233⟩,⟨Z3094,(R (R Z7005 u46 46) u95 95),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z377 68),Z4398,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1470 u61 61),(R (R Z5217 u27 27) u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2485,Z6350,Z2485,Z2485⟩,⟨Z3420,(R (R Z7187 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z620,(R (R Z4756 u78 78) u86 86),Z620,Z620⟩,⟨Z1788,(R Z5410 u90 90),Z1788,Z1788⟩,⟨(R u120 Z2710 120),(R (R Z6652 u64 64) u128 128),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3684,(R (R Z7422 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R u96 Z803 96),(R Z4896 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1974,Z5586,Z1974,Z1974⟩,⟨(R (R u120 Z2911 120) u128 128),(R (R Z6838 u64 64) u128 128),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩,⟨Z3885,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3976 u78 78),(R Z7634 u95 95),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R Z4904 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2001 u47 47),Z5673,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2920 57),(R Z6850 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4194 u27 27) u91 91),Z7797,(R u68 Z173 68)⟩,⟨Z1093,(R (R Z5082 u86 86) u90 90),Z1093,Z1093⟩,⟨Z2238,Z6062,Z2238,Z2238⟩,⟨Z3102,(R Z7019 u47 47),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z389 1),Z4490,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1479,(R Z5224 u103 103),Z1479,Z1479⟩,⟨Z2495,(R Z6368 u95 95),Z2495,Z2495⟩,⟨Z3428,(R Z7199 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4766 u78 78) u86 86),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1813 u103 103),(R (R (R Z5420 u27 27) u91 91) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2726 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3696,Z7442,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4002 u78 78),(R (R Z7677 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z917,Z4936,Z917,Z917⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5722 u103 103),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2939 121),(R Z6892 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4257 u90 90),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1161,(R Z5108 u86 86),Z1161,Z1161⟩,⟨(R u106 Z2272 106),Z6142,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3207 u128 128),(R Z7064 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4547 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1518,Z5293,Z1518,Z1518⟩,⟨Z2585,Z6430,Z2585,Z2585⟩,⟨Z3503,(R (R Z7262 u47 47) u95 95),Z3503,Z3503⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u68 Z1848 68),(R (R (R Z5458 u27 27) u91 91) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),Z6716,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3759,(R (R Z7473 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4042 u78 78),(R (R Z7726 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z4976,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2179 106),Z5816,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2977 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z304,(R Z4308 u90 90),Z304,Z304⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5162 u86 86),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6214,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3321,(R (R Z7117 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z546,Z4683,Z546,Z546⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5333 u90 90),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2648,(R Z6498 u95 95),Z2648,Z2648⟩,⟨Z3586,(R Z7304 u47 47),Z3586,Z3586⟩⟩,⟨⟨Z736,(R (R Z4838 u78 78) u103 103),Z736,Z736⟩,⟨(R u117 Z1907 117),(R (R Z5500 u27 27) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),Z6746,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3806,(R Z7522 u95 95),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4134 u86 86),(R (R Z7768 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1023,Z5044,Z1023,Z1023⟩,⟨Z2219,Z5990,Z2219,Z2219⟩,⟨(R Z3050 u91 91),(R Z6968 u47 47),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4362 u27 27) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,(R Z5199 u90 90),Z1394,Z1394⟩,⟨(R Z2452 u103 103),Z6302,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3382,(R (R Z7151 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1739,(R (R Z5372 u90 90) u103 103),Z1739,Z1739⟩,⟨(R u120 Z2693 120),(R Z6582 u95 95),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3642,(R (R Z7392 u46 46) u47 47),Z3642,Z3642⟩⟩,⟨⟨Z762,(R Z4873 u78 78),Z762,Z762⟩,⟨Z1963,(R Z5541 u103 103),Z1963,Z1963⟩,⟨(R u120 Z2891 120),(R (R Z6792 u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨Z3874,Z7576,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3980 u78 78) u86 86),(R Z7649 u47 47),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z4909 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2035,Z5692,Z2035,Z2035⟩,⟨(R u57 Z2927 57),(R Z6854 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4200,Z7806,(R u1 Z180 1)⟩,⟨Z1101,(R (R (R Z5090 u27 27) u86 86) u91 91),Z1101,Z1101⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7031 u46 46) u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u95 95),(R Z5247 u103 103),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2505 u128 128),Z6382,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3451,(R (R Z7226 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z654,(R Z4777 u78 78),Z654,Z654⟩,⟨(R Z1817 u103 103),(R (R Z5426 u27 27) u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2732 53),Z6682,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3726,(R (R Z7452 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4014 u78 78),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z956,(R (R Z4941 u90 90) u103 103),Z956,Z956⟩,⟨(R u121 Z2123 121),(R Z5741 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z248,(R (R Z4269 u90 90) u103 103),(R (R (R Z7851 u46 46) u64 64) u128 128),Z248⟩,⟨(R Z1176 u95 95),(R Z5129 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2276,Z6162,Z2276,Z2276⟩,⟨Z3229,Z7072,Z3229,Z3229⟩⟩,⟨⟨Z493,Z4601,Z493,Z493⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5312,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2602,(R (R Z6448 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3531,(R Z7275 u47 47),Z3531,Z3531⟩⟩,⟨⟨Z708,(R (R (R Z4806 u27 27) u78 78) u91 91),Z708,Z708⟩,⟨(R u68 Z1857 68),(R (R (R Z5463 u27 27) u91 91) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),Z6725,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3778,(R (R Z7483 u46 46) u47 47),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4097,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z4993,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2183 106),Z5862,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3000 57),Z6940,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z328,(R (R Z4322 u27 27) u91 91),Z328,Z328⟩,⟨(R u57 Z1242 57),(R Z5176 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2386 106),(R (R Z6230 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3341,(R (R Z7127 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z555 4),Z4692,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),(R Z5339 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z6514,Z2660,Z2660⟩,⟨Z3594,(R Z7339 u46 46),Z3594,Z3594⟩⟩,⟨⟨Z744,(R Z4846 u78 78),Z744,Z744⟩,⟨Z1937,(R (R Z5507 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z6764,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3830,(R Z7532 u95 95),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4164 u86 86),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5058 u27 27) u86 86) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨(R Z3074 u64 64),(R Z6979 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4373,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1438 96),(R Z5207 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6322,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3388,(R (R Z7162 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z592 68),(R Z4748 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 Z1749 106),(R Z5389 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2699 120),Z6602,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3651,Z7399,Z3651,Z3651⟩⟩,⟨⟨Z780,(R Z4884 u78 78),Z780,Z780⟩,⟨Z1967,Z5558,Z1967,Z1967⟩,⟨(R u120 Z2901 120),(R (R Z6805 u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩,⟨Z3878,(R Z7588 u95 95),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3988 u78 78) u90 90),(R (R Z7657 u47 47) u95 95),(R u65 Z20 65)⟩,⟨Z877,(R Z4920 u86 86),Z877,Z877⟩,⟨(R u120 Z2068 120),Z5697,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2931 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4228,(R (R Z7827 u46 46) u47 47),(R u65 Z202 65)⟩,⟨Z1135,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1135,Z1135⟩,⟨Z2261,Z6106,Z2261,Z2261⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4520 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,(R Z5261 u103 103),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6400 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3456,(R Z7239 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z660,(R (R Z4785 u78 78) u90 90),Z660,Z660⟩,⟨(R u4 Z1827 4),(R (R (R Z5443 u27 27) u91 91) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3733,(R Z7456 u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4024 u78 78),(R Z7698 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4952 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z2167 106),Z5796,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2948 57),(R Z6908 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4289 u90 90),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1180 u95 95),(R (R Z5139 u86 86) u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2281 106),Z6174,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7081 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u27 27),Z4654,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1573,(R (R (R Z5318 u27 27) u90 90) u91 91),Z1573,Z1573⟩,⟨Z2611,Z6466,Z2611,Z2611⟩,⟨Z3545,(R (R Z7282 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z716,(R (R (R Z4812 u27 27) u78 78) u91 91),Z716,Z716⟩,⟨(R u68 Z1863 68),(R (R Z5479 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3786,(R Z7492 u95 95),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4124 u86 86),(R Z7739 u95 95),(R u4 Z146 4)⟩,⟨(R u68 Z1006 68),(R Z5003 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2187 106),Z5958,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3011 57),(R (R Z6945 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4344 u27 27) u91 91),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1289,(R Z5184 u86 86),Z1289,Z1289⟩,⟨Z2433,Z6256,Z2433,Z2433⟩,⟨Z3355,(R Z7138 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z563 4),Z4706,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1700 65),(R Z5358 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6538,Z2666,Z2666⟩,⟨Z3613,(R (R Z7352 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z753,(R (R Z4852 u78 78) u103 103),Z753,Z753⟩,⟨(R Z1949 u46 46),Z5526,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),(R Z6776 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3858,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4170 u86 86),(R (R Z7784 u47 47) u95 95),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z5070 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2228,(R (R Z6026 u64 64) u128 128),Z2228,Z2228⟩,⟨Z3088,(R (R Z6991 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z371 68),(R Z4379 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1450,(R (R Z5213 u27 27) u91 91),Z1450,Z1450⟩,⟨Z2481,(R Z6338 u47 47),Z2481,Z2481⟩,⟨Z3415,(R Z7179 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u45 Z603 45),(R (R (R Z4752 u78 78) u86 86) u90 90),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1765,(R Z5403 u90 90),Z1765,Z1765⟩,⟨(R u120 Z2705 120),(R Z6642 u47 47),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3677,Z7412,Z3677,Z3677⟩⟩,⟨⟨Z791,(R Z4892 u78 78),Z791,Z791⟩,⟨Z1971,Z5574,Z1971,Z1971⟩,⟨(R u120 Z2908 120),(R (R Z6828 u64 64) u128 128),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3882,(R (R Z7601 u46 46) u95 95),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3993 u78 78),(R (R Z7666 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z913 u86 86),Z4931,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u120 Z2076 120),Z5707,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2935 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4246,(R (R Z7836 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1153,(R (R (R Z5101 u27 27) u86 86) u91 91),Z1153,Z1153⟩,⟨(R Z2268 u42 42),Z6126,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3203,(R (R Z7052 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z436,(R Z4533 u103 103),Z436,Z436⟩,⟨Z1508,Z5278,Z1508,Z1508⟩,⟨Z2560,(R Z6414 u95 95),Z2560,Z2560⟩,⟨Z3470,(R (R Z7256 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z669,(R (R Z4794 u78 78) u90 90),Z669,Z669⟩,⟨(R u4 Z1834 4),(R (R Z5452 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3739,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4029 u78 78),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4963 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2175 106),Z5805,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2955 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z281,(R Z4293 u90 90),Z281,Z281⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5147 u86 86) u103 103),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2287,Z6190,Z2287,Z2287⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7106 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z541,Z4672,Z541,Z541⟩,⟨(R u96 Z1646 96),(R (R (R Z5326 u27 27) u90 90) u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2635,(R Z6482 u47 47),Z2635,Z2635⟩,⟨Z3566,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R Z729 u47 47),(R Z4820 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u53 Z1874 53),(R (R Z5493 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6736,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3799,(R Z7509 u47 47),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4129 u27 27) u86 86) u91 91),(R (R Z7758 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R Z5010 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2210 u47 47),Z5974,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3028 121),(R Z6962 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4352 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,(R Z5191 u86 86),Z1305,Z1305⟩,⟨(R (R Z2448 u103 103) u109 109),(R Z6282 u47 47),(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,⟨Z3373,(R (R Z7142 u47 47) u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z577 68),Z4731,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1734 u42 42),(R (R Z5367 u90 90) u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,Z6550,Z2675,Z2675⟩,⟨Z3635,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R Z757 u95 95),(R (R Z4857 u78 78) u103 103),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1955,(R Z5535 u103 103),Z1955,Z1955⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6783,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3863,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4186 u86 86),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u68 Z169 68)⟩,⟨Z1087,(R (R Z5076 u86 86) u90 90),Z1087,Z1087⟩,⟨Z2234,Z6042,Z2234,Z2234⟩,⟨Z3098,(R (R Z7006 u47 47) u95 95),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z378 68),Z4400,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1471 u61 61),(R (R Z5219 u27 27) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2487,Z6358,Z2487,Z2487⟩,⟨Z3422,Z7191,Z3422,Z3422⟩⟩,⟨⟨Z637,(R (R (R Z4757 u78 78) u86 86) u103 103),Z637,Z637⟩,⟨Z1789,(R Z5415 u90 90),Z1789,Z1789⟩,⟨Z2716,Z6654,Z2716,Z2716⟩,⟨Z3689,(R Z7425 u95 95),Z3689,Z3689⟩⟩,⟨⟨(R u96 Z804 96),(R Z4897 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1975,(R Z5654 u103 103),Z1975,Z1975⟩,⟨(R u57 Z2914 57),(R Z6844 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3886,(R (R Z7622 u64 64) u128 128),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3977 u78 78) u86 86),(R Z7640 u47 47),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R Z4905 u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2003 u47 47),Z5677,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2921 57),(R Z6851 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4196 u27 27) u91 91),Z7798,(R u68 Z174 68)⟩,⟨Z1097,(R (R Z5085 u86 86) u90 90),Z1097,Z1097⟩,⟨Z2239,Z6074,Z2239,Z2239⟩,⟨(R Z3103 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4493,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,Z5226,Z1481,Z1481⟩,⟨Z2498,Z6370,Z2498,Z2498⟩,⟨Z3430,(R (R Z7201 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4767 u78 78) u86 86),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1814 u103 103),(R (R Z5422 u27 27) u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2728 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,(R (R Z7443 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4004 u78 78),(R (R Z7681 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),(R (R (R Z4937 u27 27) u90 90) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5723 u103 103),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2940 121),Z6896,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z225,(R Z4258 u90 90),(R (R (R Z7847 u47 47) u64 64) u128 128),Z225⟩,⟨Z1162,(R Z5109 u86 86),Z1162,Z1162⟩,⟨Z2273,Z6146,Z2273,Z2273⟩,⟨(R Z3208 u128 128),Z7066,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4552 u103 103),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1519,Z5296,Z1519,Z1519⟩,⟨Z2598,(R Z6438 u47 47),Z2598,Z2598⟩,⟨Z3505,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R (R Z4801 u27 27) u78 78) u91 91),Z705,Z705⟩,⟨(R u68 Z1851 68),(R (R (R Z5459 u27 27) u91 91) u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z6718,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3762,Z7474,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4044 u78 78),(R (R Z7727 u46 46) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z4977,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2180 106),Z5842,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6933,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z309,(R Z4310 u90 90),Z309,Z309⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z5163 u86 86),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z6218 u46 46),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3323,Z7123,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z548 4),Z4686,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5334 u90 90),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,⟨Z3589,(R (R Z7306 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z738,(R Z4840 u78 78),Z738,Z738⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5501 u27 27) u91 91),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u117 Z2785 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3808,(R Z7528 u47 47),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4142 u86 86),(R Z7769 u95 95),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),Z5054,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2220,Z5992,Z2220,Z2220⟩,⟨Z3052,(R (R Z6970 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4364 u27 27) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5201 u90 90),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2453 u103 103) u109 109),Z6306,(R (R Z2453 u103 103) u109 109),(R (R Z2453 u103 103) u109 109)⟩,⟨Z3384,(R Z7155 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z587 68),(R Z4739 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 Z1740 106),(R Z5385 u90 90),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2694,(R (R Z6588 u46 46) u95 95),Z2694,Z2694⟩,⟨Z3645,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨Z765,(R Z4874 u78 78),Z765,Z765⟩,⟨Z1964,Z5552,Z1964,Z1964⟩,⟨(R u120 Z2892 120),Z6796,(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨Z3875,(R (R Z7577 u64 64) u128 128),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3982 u78 78),(R (R Z7651 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4910 u86 86) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2052,Z5693,Z2052,Z2052⟩,⟨(R u57 Z2928 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4206,Z7810,(R u1 Z181 1)⟩,⟨Z1102,(R (R (R (R Z5091 u27 27) u86 86) u91 91) u103 103),Z1102,Z1102⟩,⟨Z2247,(R (R Z6098 u64 64) u128 128),Z2247,Z2247⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4509,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u95 95),Z5249,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2506 u128 128),(R Z6390 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3452,Z7227,Z3452,Z3452⟩⟩,⟨⟨Z655,(R Z4781 u78 78),Z655,Z655⟩,⟨Z1818,(R (R Z5428 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u53 Z2735 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3727,(R Z7453 u95 95),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4016 u78 78),(R (R Z7687 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),(R Z4946 u90 90),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2125 121),(R Z5750 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),Z6901,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z249,(R (R Z4270 u90 90) u103 103),(R (R (R Z7852 u47 47) u64 64) u128 128),Z249⟩,⟨(R Z1177 u95 95),(R Z5133 u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2278,(R (R Z6166 u64 64) u128 128),Z2278,Z2278⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7073 u95 95),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4604,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1567,(R (R (R Z5313 u27 27) u90 90) u91 91),Z1567,Z1567⟩,⟨Z2605,Z6454,Z2605,Z2605⟩,⟨Z3533,(R (R Z7277 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z710,(R (R (R Z4808 u27 27) u78 78) u91 91),Z710,Z710⟩,⟨(R u68 Z1859 68),(R (R Z5474 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),Z6726,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3780,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4101,(R Z7735 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4999,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2184 106),Z5868,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3001 57),Z6941,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z329 u103 103),(R (R (R Z4326 u27 27) u91 91) u103 103),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u121 Z1279 121),(R Z5177 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2388,(R (R Z6232 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3351,(R Z7133 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z557 4),Z4701,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1689 65),(R (R Z5352 u90 90) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6526,Z2661,Z2661⟩,⟨Z3595,(R (R Z7342 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z746,(R Z4847 u78 78),Z746,Z746⟩,⟨(R Z1945 u46 46),(R (R Z5508 u27 27) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),Z6769,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3837,(R Z7533 u95 95),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4165 u86 86),(R Z7776 u95 95),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R Z5059 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4374,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1439 96),(R (R Z5208 u27 27) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6326,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3390,(R (R Z7167 u46 46) u47 47),Z3390,Z3390⟩⟩,⟨⟨Z595,(R Z4749 u78 78),Z595,Z595⟩,⟨Z1750,(R Z5397 u90 90),Z1750,Z1750⟩,⟨Z2700,(R (R Z6626 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3671,(R Z7402 u95 95),Z3671,Z3671⟩⟩,⟨⟨(R Z783 u32 32),(R Z4887 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1968,Z5566,Z1968,Z1968⟩,⟨(R u120 Z2904 120),(R Z6809 u95 95),(R u120 Z2904 120),(R u120 Z2904 120)⟩,⟨Z3879,(R (R Z7596 u64 64) u128 128),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3989 u27 27) u78 78) u91 91),(R Z7658 u95 95),(R u65 Z21 65)⟩,⟨Z879,(R (R Z4922 u27 27) u91 91),Z879,Z879⟩,⟨(R u120 Z2070 120),Z5699,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2932 121),(R Z6871 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4229,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1137,(R (R (R Z5097 u27 27) u86 86) u91 91),Z1137,Z1137⟩,⟨(R Z2264 u42 42),Z6110,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z7038,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4526 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1505,(R Z5265 u103 103),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3458,(R (R Z7247 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z663,(R (R Z4787 u78 78) u90 90),Z663,Z663⟩,⟨(R u4 Z1828 4),(R (R Z5445 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3735,(R (R Z7457 u46 46) u95 95),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4025 u78 78),(R Z7699 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4954 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 Z2171 106),Z5797,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2950 57),Z6910,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4290 u90 90),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1181 u95 95),(R (R Z5141 u86 86) u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2282 106),Z6178,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7086 u95 95),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z526,Z4656,Z526,Z526⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R (R Z5320 u27 27) u90 90) u91 91),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2613,Z6470,Z2613,Z2613⟩,⟨Z3547,(R (R Z7286 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z717,(R (R Z4815 u78 78) u103 103),Z717,Z717⟩,⟨(R u68 Z1864 68),(R (R Z5480 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z6732,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3787,Z7499,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4125 u86 86) u90 90),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u4 Z147 4)⟩,⟨(R u68 Z1008 68),(R Z5005 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2188 106),Z5962,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3013 57),(R Z6950 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z334,(R (R Z4346 u27 27) u91 91),Z334,Z334⟩,⟨Z1299,(R Z5185 u86 86),Z1299,Z1299⟩,⟨Z2434,Z6266,Z2434,Z2434⟩,⟨Z3357,(R Z7139 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z564 4),Z4722,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1706,(R Z5360 u90 90),Z1706,Z1706⟩,⟨Z2668,Z6542,Z2668,Z2668⟩,⟨Z3620,(R (R Z7361 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4853 u78 78) u103 103),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1950 u46 46),Z5529,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2822 53),Z6777,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3859,(R (R Z7545 u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4178 u86 86),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R Z5071 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2230,(R (R Z6028 u64 64) u128 128),Z2230,Z2230⟩,⟨Z3092,(R Z6998 u47 47),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z372 68),Z4385,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1461,(R (R Z5215 u27 27) u91 91),Z1461,Z1461⟩,⟨Z2482,Z6342,Z2482,Z2482⟩,⟨Z3417,(R Z7184 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u45 Z609 45),(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1782,(R Z5406 u90 90),Z1782,Z1782⟩,⟨Z2706,Z6646,Z2706,Z2706⟩,⟨Z3682,(R Z7414 u95 95),Z3682,Z3682⟩⟩,⟨⟨(R u96 Z792 96),(R Z4893 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1972,Z5575,Z1972,Z1972⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z6830 u95 95),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩,⟨Z3883,(R (R Z7602 u47 47) u95 95),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3994 u78 78),(R Z7670 u47 47),(R u65 Z25 65)⟩,⟨(R Z914 u90 90),Z4932,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2078 u103 103),(R Z5718 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2936 121),(R (R Z6878 u46 46) u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4250,(R (R Z7837 u46 46) u47 47),(R u65 Z213 65)⟩,⟨Z1155,(R Z5103 u86 86),Z1155,Z1155⟩,⟨(R u106 Z2269 106),Z6130,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3204,Z7053,Z3204,Z3204⟩⟩,⟨⟨Z440,(R Z4542 u103 103),Z440,Z440⟩,⟨Z1509,Z5280,Z1509,Z1509⟩,⟨Z2576,Z6418,Z2576,Z2576⟩,⟨Z3471,(R Z7257 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4796 u78 78) u90 90),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u4 Z1836 4),(R (R Z5453 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3741,(R (R Z7467 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4032 u78 78),(R Z7715 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4964 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2176 106),Z5806,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2973 121),(R Z6923 u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z301,(R Z4302 u90 90),Z301,Z301⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5158 u86 86),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2293,Z6194,Z2293,Z2293⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7109 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4673,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1649 96),(R Z5328 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2639,(R (R Z6490 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3568,Z7297,Z3568,Z3568⟩⟩,⟨⟨Z732,(R Z4823 u78 78),Z732,Z732⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5494 u27 27) u91 91),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6738,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3801,(R (R Z7511 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4130 u27 27) u86 86) u91 91),(R (R Z7762 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z5011 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2212 u47 47),Z5978,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3036 121),Z6964,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4358 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1309,(R Z5192 u86 86),Z1309,Z1309⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R Z6290 u64 64) u128 128),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3375,(R Z7143 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z580 68),Z4732,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1735,(R (R Z5368 u90 90) u103 103),Z1735,Z1735⟩,⟨Z2681,Z6552,Z2681,Z2681⟩,⟨Z3637,(R Z7373 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z758,(R (R Z4858 u78 78) u103 103),Z758,Z758⟩,⟨Z1957,(R Z5536 u103 103),Z1957,Z1957⟩,⟨(R u117 Z2843 117),(R Z6784 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3866,Z7567,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4188 u86 86),(R (R Z7794 u47 47) u95 95),(R u68 Z170 68)⟩,⟨Z1088,(R (R (R Z5077 u86 86) u90 90) u103 103),Z1088,Z1088⟩,⟨Z2235,Z6046,Z2235,Z2235⟩,⟨(R Z3099 u128 128),(R Z7007 u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4414,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1472 u61 61),(R (R Z5220 u27 27) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2489,Z6362,Z2489,Z2489⟩,⟨Z3424,(R Z7193 u95 95),Z3424,Z3424⟩⟩,⟨⟨Z639,(R (R Z4761 u78 78) u86 86),Z639,Z639⟩,⟨Z1790,(R Z5416 u90 90),Z1790,Z1790⟩,⟨(R u53 Z2721 53),(R Z6658 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3690,Z7428,Z3690,Z3690⟩⟩,⟨⟨(R Z806 u78 78),(R Z4901 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1976,(R Z5660 u103 103),Z1976,Z1976⟩,⟨(R u57 Z2916 57),(R Z6845 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z3895 u78 78),(R (R Z7626 u64 64) u128 128),(R Z3895 u78 78),(R Z3895 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29649 ok29649)
