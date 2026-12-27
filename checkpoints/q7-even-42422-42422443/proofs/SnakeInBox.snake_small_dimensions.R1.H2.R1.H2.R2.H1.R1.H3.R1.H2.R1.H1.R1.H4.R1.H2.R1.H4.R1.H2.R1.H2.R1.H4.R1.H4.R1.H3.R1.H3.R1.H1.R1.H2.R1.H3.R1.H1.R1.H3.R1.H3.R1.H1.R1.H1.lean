import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34178 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 666610814203101198) (lf 90117)) (node (lf 6641602578041397330052) (lf 138546787418140) (lf 1044942876695887908) (lf 6641602578041397330052)) (node (lf 121509793849485) (lf 9371864822732938641460) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 1144040757646000230) (lf 974947) (lf 974947))) (node (node (lf 1646745) (lf 8926298158) (lf 1044917586854330388) (lf 1646745)) (node (lf 26941189316623) (lf 954849988058923038) (lf 120960238354492) (lf 26941189316623)) (node (lf 119311307415701) (lf 1144030862041055286) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 15234203674) (lf 2072701) (lf 2072701))) (node (node (lf 1812127763) (lf 117656804851798) (lf 936831191234068502) (lf 1812127763)) (node (lf 11511308765289616048152) (lf 1144008871808253996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 745503) (lf 9371981919621785370682) (lf 745503) (lf 745503)) (node (lf 3178789) (lf 101161714024504) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025429) (lf 102258474139676) (lf 972881979022753818) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 112155421147182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056429) (lf 1135039055815114830) (lf 2056429) (lf 2056429)) (node (lf 3490133) (lf 6051198665889813790732) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204359) (lf 131950455947292) (lf 828740400520052750) (lf 1204359)) (node (lf 1384489) (lf 9371720695450234617886) (lf 990896382766727206) (lf 1384489)) (node (lf 5436465167) (lf 9298122882434240004148) (lf 5436465167) (lf 5436465167)) (node (lf 2056419) (lf 137998105018380) (lf 2056419) (lf 2056419))) (node (node (lf 81000833945388945089052676) (lf 98964972961844) (lf 7969714097152671875092) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 8043744273325080887326) (lf 990906280519008326) (lf 16174686353)) (node (lf 119311441748119) (lf 1080990361923141686) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089201) (lf 137999447195680) (lf 2089201) (lf 2089201))) (node (node (lf 954846693886673028) (lf 138547391594616) (lf 7674593214670058078230) (lf 954846693886673028)) (node (lf 33539064504349) (lf 1135001672419491884) (lf 33539064504349) (lf 33539064504349)) (node (lf 729169) (lf 954875277900152908) (lf 729169) (lf 729169)) (node (lf 3457327) (lf 114355853721660) (lf 3457327) (lf 3457327))) (node (node (lf 2214846479) (lf 981886979388424220) (lf 7010510433512864399392) (lf 2214846479)) (node (lf 98531217821735768226848774) (lf 116556286296110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194637) (lf 1080980466318475348) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 76969840689164) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1351813) (lf 86870479110174) (lf 7674593210272011567118) (lf 1351813)) (node (lf 15637881001) (lf 8855247890182446678046) (lf 990896383437815856) (lf 15637881001)) (node (lf 1080978823225868432) (lf 1144013269855305780) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564533) (lf 124804502077460) (lf 7852564533) (lf 7852564533))) (node (node (lf 81605370723237347941498886) (lf 963872583899070522) (lf 7010555462912068419604) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 1080950780041494558) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901717) (lf 963872580610670650) (lf 8120901717) (lf 8120901717)) (node (lf 3227913) (lf 90166597746724) (lf 3227913) (lf 3227913))) (node (node (lf 963857191877664902) (lf 1144001175226662940) (lf 990896381692985366) (lf 963857191877664902)) (node (lf 69823216705567) (lf 9298239971626505338924) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 9372026965513663807564) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 1022431477776384068) (lf 3309881) (lf 3309881))) (node (node (lf 855771900802154638) (lf 117653516173340) (lf 936836688792485920) (lf 855771900802154638)) (node (lf 14027399367) (lf 8053882926) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 117655798054998) (lf 7584211023) (lf 7584211023)) (node (lf 3441009) (lf 7969732107153134878732) (lf 3441009) (lf 3441009)))) (node (node (node (lf 335897) (lf 981879285692973100) (lf 7231979438893234110478) (lf 335897)) (node (lf 33538124849165) (lf 7527109338470707314718) (lf 1044939579503132728) (lf 33538124849165)) (node (lf 1744981) (lf 1135019264605519926) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1130491477466808342) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288604689) (lf 131950321729614) (lf 7969849205141493235732) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 8043591158634331406380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 137453719216338) (lf 8855401027962940342330) (lf 137453719216338) (lf 137453719216338)) (node (lf 3195157) (lf 124809335062566) (lf 3195157) (lf 3195157))) (node (node (lf 14563877015) (lf 117653515911196) (lf 855775192826560538) (lf 14563877015)) (node (lf 1515697) (lf 119852807667758) (lf 1515697) (lf 1515697)) (node (lf 128108541313192) (lf 1144031961552699470) (lf 128108541313192) (lf 128108541313192)) (node (lf 3293509) (lf 127558584238160) (lf 3293509) (lf 3293509))) (node (node (lf 12013838499) (lf 981902372551442460) (lf 792723698397610020) (lf 12013838499)) (node (lf 13758980235) (lf 98962757828660) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510795824) (lf 9298239996915272777818) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3506553) (lf 972854491232043020) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548871) (lf 9060073500) (lf 990873291411587086) (lf 548871)) (node (lf 810742502202318980) (lf 1135039055815114780) (lf 7674638259462424887334) (lf 810742502202318980)) (node (lf 130306155323533) (lf 1035926877187457076) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 9372081028500401651824) (lf 811059) (lf 811059))) (node (node (lf 1006739467) (lf 138547391594542) (lf 81367887200276) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1035914782559551518) (lf 15571058748) (lf 91277957943850287122169894)) (node (lf 9003002018649834406084) (lf 1135024762163740726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436586065690684) (lf 124807857881114) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013723795) (lf 126452763508836) (lf 6125039690877872898070) (lf 12013723795)) (node (lf 34638710399003) (lf 8855274919476792344620) (lf 34638710399003) (lf 34638710399003)) (node (lf 1040463) (lf 1135009369001230394) (lf 1040463) (lf 1040463)) (node (lf 3162407) (lf 1022424879901212728) (lf 3162407) (lf 3162407))) (node (node (lf 33537319477261) (lf 117653515976732) (lf 120959567183898) (lf 33537319477261)) (node (lf 117111747289283) (lf 116553870327854) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056431) (lf 1144052852273938510) (lf 2056431) (lf 2056431)) (node (lf 3440987) (lf 7969660049559096819724) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 138547525812252) (lf 127552878493710) (lf 1335435)) (node (lf 3288670245) (lf 86866653462558) (lf 828759092486406192) (lf 3288670245)) (node (lf 5436465229) (lf 981883682867068980) (lf 5436465229) (lf 5436465229)) (node (lf 1859763) (lf 124809334849548) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835723) (lf 102263507337270) (lf 738671706776043540) (lf 112711552835723)) (node (lf 3959857203) (lf 9298122870339612098590) (lf 127558114476112) (lf 3959857203)) (node (lf 118211661586583) (lf 1135039055815114806) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 1022425977802244128) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1144052852877934716) (lf 7674638250666331865110) (lf 1237015)) (node (lf 68723570860061) (lf 9371900847131911159852) (lf 68723570860061) (lf 68723570860061)) (node (lf 193519952724000) (lf 9298113888429124780108) (lf 193519952724000) (lf 193519952724000)) (node (lf 3244337) (lf 124809065988156) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 1135009369000722460) (lf 792721499374354464) (lf 2080595991)) (node (lf 963880284776317062) (lf 1080981565829988398) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693613) (lf 9298194957620464107604) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 127552744275980) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 86870479274014) (lf 792711603769704462) (lf 319495)) (node (lf 3959791659) (lf 837756396002263070) (lf 7969930285327948841008) (lf 3959791659)) (node (lf 1728595) (lf 954865381221548086) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 1022418280415428628) (lf 16443416757) (lf 16443416757))) (node (node (lf 711647915559436422) (lf 102263507845178) (lf 828743699323617300) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 1144001175227400222) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441764505) (lf 1080966172667134010) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178765) (lf 936838890701586468) (lf 3178765) (lf 3178765))) (node (node (lf 2214797335) (lf 918828887084204060) (lf 127558114000918) (lf 2214797335)) (node (lf 69823216607263) (lf 9372080991117006307372) (lf 69823216607263) (lf 69823216607263)) (node (lf 135805324288199) (lf 981901273039798350) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473723) (lf 138003474841668) (lf 3473723) (lf 3473723))) (node (node (lf 855771900802154638) (lf 131948912164892) (lf 7674701306558673305632) (lf 855771900802154638)) (node (lf 14564270277) (lf 1135033558256893998) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 9298194958719975735382) (lf 7449927727) (lf 7449927727)) (node (lf 3359091) (lf 6789194529629104635916) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1187975) (lf 1135001673023848492) (lf 1044939576684560398) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 837756398820868126) (lf 127558114279480) (lf 90673421238057828838834188)) (node (lf 48933972254741) (lf 119852807864374) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583224) (lf 1022424877619511318) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10805715087) (lf 138547391594574) (lf 1044942875622146068) (lf 10805715087)) (node (lf 34638441930791) (lf 9297969755648862617644) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733455565) (lf 8855419042361449857082) (lf 121510733455565) (lf 121510733455565)) (node (lf 3326229) (lf 124806381404208) (lf 3326229) (lf 3326229))) (node (node (lf 12416458905) (lf 8053440540) (lf 96761050169370) (lf 12416458905)) (node (lf 4765294659) (lf 138546787041326) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 119854821228622) (lf 893027) (lf 893027)) (node (lf 3227975) (lf 15571116252) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 117655797940252) (lf 1044931881579446308) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 1135006070465806388) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194289) (lf 9372081016405773746266) (lf 16175194289) (lf 16175194289)) (node (lf 3391869) (lf 7969849200743446724620) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 9060139036) (lf 6124994650483552600078) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1144052852273938460) (lf 7674674288259443916838) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 1144013269854961716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056437) (lf 124803965206540) (lf 2056437) (lf 2056437))) (node (node (lf 11476770955) (lf 837768495663366196) (lf 120956211380244) (lf 11476770955)) (node (lf 62125695688749) (lf 1144001175227056158) (lf 1044949475510583358) (lf 62125695688749)) (node (lf 9003002017000365523092) (lf 119854821228598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1139548161054703836) (lf 16846127130) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 46732801187861) (lf 139646903238756) (lf 7010483406417541988374) (lf 46732801187861)) (node (lf 94905178115550791936065562) (lf 918828887218683948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523571287) (lf 963882476215320652) (lf 8523571287) (lf 8523571287)) (node (lf 3309863) (lf 127558584041528) (lf 3309863) (lf 3309863))) (node (node (lf 18144022454295) (lf 131948911968284) (lf 127557308121114) (lf 18144022454295)) (node (lf 954873085387358340) (lf 126450682937390) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859755) (lf 9298122900026426048596) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 5903633720499123699724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 810734803271188510) (lf 7010483402019495477262) (lf 1597603)) (node (lf 11879653543) (lf 86868129857566) (lf 855780690384879664) (lf 11879653543)) (node (lf 7583965261) (lf 98964100382772) (lf 7583965261) (lf 7583965261)) (node (lf 8389599349) (lf 1022418280012775438) (lf 8389599349) (lf 8389599349))) (node (node (lf 7527046280383705464964) (lf 8926462006) (lf 990882087907393556) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 9371927861033094037534) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 1144052852273938486) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326211) (lf 1130517866417356832) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279848181766) (lf 86866653331484) (lf 990893083158052886) (lf 84023517546408279848181766)) (node (lf 68723570745373) (lf 8855419034664868462636) (lf 68723570745373) (lf 68723570745373)) (node (lf 811075) (lf 963882478497087564) (lf 811075) (lf 811075)) (node (lf 3424565) (lf 16846127164) (lf 3424565) (lf 3424565))) (node (node (lf 34636696838159) (lf 963882476215304220) (lf 828750296393383968) (lf 34636696838159)) (node (lf 1646665) (lf 119853479051310) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 9372026969911710318676) (lf 16175177933) (lf 16175177933)) (node (lf 3359083) (lf 7674566187574735667212) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 1144001175831429150) (lf 828740400788733966) (lf 1368199)) (node (lf 11611234443) (lf 963857187447685150) (lf 127558114213936) (lf 11611234443)) (node (lf 14698586323) (lf 102262634922038) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 1022424877485293588) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 112159112331340) (lf 1044936278552281108) (lf 1187857)) (node (lf 101716973740181) (lf 94566053429292) (lf 101716973740181) (lf 101716973740181)) (node (lf 977398781112287384) (lf 7896161328929044070458) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293453) (lf 1022418281623388198) (lf 3293453) (lf 3293453))) (node (node (lf 3825410069) (lf 1080958476085461020) (lf 855771894291628058) (lf 3825410069)) (node (lf 140200551866527) (lf 963869282075574318) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 116556286296142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277117) (lf 1022435875957178438) (lf 3277117) (lf 3277117))) (node (node (lf 2214830097) (lf 963886874261880860) (lf 1044942876427452448) (lf 2214830097)) (node (lf 15638143177) (lf 138546787581998) (lf 15638143177) (lf 15638143177)) (node (lf 16175194343) (lf 1135024762164019286) (lf 16175194343) (lf 16175194343)) (node (lf 3506547) (lf 7969786150348663422988) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1187973) (lf 8925921326) (lf 990906276760911886) (lf 1187973)) (node (lf 130303739076749) (lf 9371783745845017919518) (lf 972881979022753852) (lf 130303739076749)) (node (lf 121510599237843) (lf 8053702710) (lf 121510599237843) (lf 121510599237843)) (node (lf 1024123) (lf 120956346195990) (lf 1024123) (lf 1024123))) (node (node (lf 11879456909) (lf 981901273039798277) (lf 1044949472692011028) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 94563234922540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510666338508) (lf 1035930175722520634) (lf 121510666338508) (lf 121510666338508)) (node (lf 3277079) (lf 1022425978875985968) (lf 3277079) (lf 3277079))) (node (node (lf 50029859676187) (lf 837768490630152220) (lf 101159096746010) (lf 50029859676187)) (node (lf 13624729795) (lf 954865381221548078) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 131948912345166) (lf 909387) (lf 909387)) (node (lf 3440973) (lf 6493893502061884063756) (lf 3440973) (lf 3440973))) (node (node (lf 88253503491431971867082756) (lf 1035947767908483100) (lf 990893084097576996) (lf 88253503491431971867082756)) (node (lf 12248998395249496195084) (lf 7896044232040197341236) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175145169) (lf 131949449314404) (lf 16175145169) (lf 16175145169)) (node (lf 3506557) (lf 990906276626694156) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 119855827861532) (lf 1044917586451677198) (lf 1204357)) (node (lf 1035920284480454790) (lf 774706002561171486) (lf 936839987327369254) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 9371900851529957670964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 1022413881831981068) (lf 2056439) (lf 2056439))) (node (node (lf 909820592747806859) (lf 981883683739484212) (lf 6789122476433113088020) (lf 909820592747806859)) (node (lf 11879686313) (lf 8855392005370522796062) (lf 7674737355146901635140) (lf 11879686313)) (node (lf 5973401671) (lf 131948912345142) (lf 5973401671) (lf 5973401671)) (node (lf 17114783935) (lf 1130500274231050272) (lf 17114783935) (lf 17114783935))) (node (node (lf 83418980840616371656237060) (lf 131950456012912) (lf 1044923084546768918) (lf 83418980840616371656237060)) (node (lf 137451705688234) (lf 954857684640317484) (lf 137451705688234) (lf 137451705688234)) (node (lf 8523571231) (lf 1135019264605536332) (lf 8523571231) (lf 8523571231)) (node (lf 3457325) (lf 124807723647036) (lf 3457325) (lf 3457325))) (node (node (lf 18144022421519) (lf 918836583665713180) (lf 1044925284241145888) (lf 18144022421519)) (node (lf 56630687948871) (lf 139646433083438) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023323630321834) (lf 981901275053113428) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 7674521151578461880332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 837756401169678366) (lf 738668408241160206) (lf 303109)) (node (lf 12416524453) (lf 1144001175226794014) (lf 972874282441343024) (lf 12416524453)) (node (lf 132505178579145) (lf 9371981916323250487348) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566565) (lf 1022424877082640398) (lf 8389566565) (lf 8389566565))) (node (node (lf 43432789811215) (lf 139646432886791) (lf 7674593213570546450452) (lf 43432789811215)) (node (lf 1482805) (lf 1134993975838277662) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 918836586618650682) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 138003474546720) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 1035914782559158300) (lf 972859988790181910) (lf 118208171532435)) (node (lf 34638576148511) (lf 94566053871660) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859747) (lf 9371927886321861476428) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 1130517868430622782) (lf 3473719) (lf 3473719))) (node (node (lf 88521357582479) (lf 112158239719452) (lf 1044936279357587488) (lf 88521357582479)) (node (lf 5436416069) (lf 1135026961187029038) (lf 5436416069) (lf 5436416069)) (node (lf 15906480301) (lf 981902374564741206) (lf 15906480301) (lf 15906480301)) (node (lf 3539307) (lf 6789140486433576091660) (lf 3539307) (lf 3539307)))) (node (node (node (lf 204807) (lf 837764097616855084) (lf 936826793187835918) (lf 204807)) (node (lf 1417261) (lf 1080950779504148510) (lf 120958627577912) (lf 1417261)) (node (lf 14430134467) (lf 954875276826345526) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 124809334915092) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957263) (lf 1144026464598868044) (lf 120956211658772) (lf 5435957263)) (node (lf 134702591025301) (lf 7527082324569524437036) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107521051) (lf 954865383637680186) (lf 6107521051) (lf 6107521051)) (node (lf 3260687) (lf 1022424878693253158) (lf 3260687) (lf 3260687))) (node (node (lf 5973155865) (lf 98959536537628) (lf 127554086502426) (lf 5973155865)) (node (lf 1564857) (lf 102258474139694) (lf 1564857) (lf 1564857)) (node (lf 132506789404841) (lf 1035945568885194830) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178821) (lf 1022435876628267088) (lf 3178821) (lf 3178821))) (node (node (lf 88521290481808) (lf 1080980466318344220) (lf 1044949473497317408) (lf 88521290481808)) (node (lf 6107537483) (lf 918833285130797108) (lf 6107537483) (lf 6107537483)) (node (lf 1974385) (lf 119854821310554) (lf 1974385) (lf 1974385)) (node (lf 3408249) (lf 7674674273965792755724) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253521) (lf 112159112134702) (lf 6789077440436839301140) (lf 1253521)) (node (lf 1062946280693907596) (lf 8855355976573503766558) (lf 972885277557686332) (lf 1062946280693907596)) (node (lf 121510599237829) (lf 981901273039798326) (lf 121510599237829) (lf 121510599237829)) (node (lf 2072827) (lf 124805307432986) (lf 2072827) (lf 2072827))) (node (node (lf 14027202705) (lf 116557159006292) (lf 747680004065935382) (lf 14027202705)) (node (lf 66524279136309) (lf 94564711317548) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297895628) (lf 1144016568390025274) (lf 138553297895628) (lf 138553297895628)) (node (lf 3490077) (lf 1022435874480783408) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 1080962874132037660) (lf 118753161871386) (lf 18143888236565)) (node (lf 46734412161093) (lf 1080966172666970158) (lf 46734412161093) (lf 46734412161093)) (node (lf 614443) (lf 1080990361923141710) (lf 614443) (lf 614443)) (node (lf 3260753) (lf 7674485122781442850828) (lf 3260753) (lf 3260753))) (node (node (lf 95119098552483) (lf 1144034160575987740) (lf 972867685371576356) (lf 95119098552483)) (node (lf 121510062301387) (lf 9371783757939645825076) (lf 121510062301387) (lf 121510062301387)) (node (lf 8892402629997261095088) (lf 139646433427556) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3408255) (lf 6051198666989325418510) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 86870478536732) (lf 7010429358823966933006) (lf 90119)) (node (lf 774711505958748292) (lf 139646433263644) (lf 990906278237306916) (lf 774711505958748292)) (node (lf 121510062301381) (lf 963869282075787316) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 9372081023002843512934) (lf 974931) (lf 974931))) (node (node (lf 1646761) (lf 9060515886) (lf 720657306387431444) (lf 1646761)) (node (lf 34637904994319) (lf 963857187447881758) (lf 127557308121148) (lf 34637904994319)) (node (lf 134704738771093) (lf 1035945568885194806) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436586065756268) (lf 16844816410) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10134659219) (lf 1135024762902249558) (lf 120956345597974) (lf 10134659219)) (node (lf 12416622761) (lf 7527109346167288709164) (lf 12416622761) (lf 12416622761)) (node (lf 712783) (lf 1080966173204283450) (lf 712783) (lf 712783)) (node (lf 3195173) (lf 124806918275128) (lf 3195173) (lf 3195173))) (node (node (lf 33537051025421) (lf 112155286749212) (lf 120959030247450) (lf 33537051025421)) (node (lf 97926681115941660810297348) (lf 954875276826345518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941707) (lf 1144046255204073550) (lf 1941707) (lf 1941707)) (node (lf 3277145) (lf 666609714691473420) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335431) (lf 8926461980) (lf 78069352316942) (lf 1335431)) (node (lf 2751782949) (lf 810734797835321374) (lf 1044939578295173158) (lf 2751782949)) (node (lf 43435743043599) (lf 9371909858729212428340) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056403) (lf 1022424876948422668) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 1135006071070359604) (lf 990879888884105236) (lf 81000834017446539126980612)) (node (lf 1080961228892078224) (lf 8486466131094915432478) (lf 1044949476047454278) (lf 1080961228892078224)) (node (lf 135804250415303) (lf 126451891093558) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072817) (lf 1130507970812559392) (lf 2072817) (lf 2072817))) (node (node (lf 7822230218758660702340) (lf 138547525812344) (lf 990883187553255446) (lf 7822230218758660702340)) (node (lf 68723570860085) (lf 1144008871808450604) (lf 68723570860085) (lf 68723570860085)) (node (lf 729121) (lf 8486457149184428113996) (lf 729121) (lf 729121)) (node (lf 3522863) (lf 124808529051708) (lf 3522863) (lf 3522863))) (node (node (lf 4228128799) (lf 102261292744732) (lf 7969741125347505913888) (lf 4228128799)) (node (lf 118210990497987) (lf 1135023662652096558) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584194605) (lf 116556286427220) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 936825693675929612) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1613957) (lf 1035914784774340638) (lf 7969741115451901263886) (lf 1613957)) (node (lf 8560118009301034123428) (lf 810734802398773278) (lf 7969876242132420296752) (lf 8560118009301034123428)) (node (lf 131955422757008) (lf 9372080995515052818484) (lf 131955422757008) (lf 131955422757008)) (node (lf 7852433461) (lf 1022405086275698708) (lf 7852433461) (lf 7852433461))) (node (node (lf 81605370723245044590043142) (lf 981886982274367546) (lf 7674638249566820237332) (lf 81605370723245044590043142)) (node (lf 64325255864341) (lf 9298239963929923944478) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901657) (lf 981886979388588090) (lf 8120901657) (lf 8120901657)) (node (lf 3260681) (lf 124805576097828) (lf 3260681) (lf 3260681))) (node (node (lf 963857191810515078) (lf 810742494416699420) (lf 1044939577221431318) (lf 963857191810515078)) (node (lf 34638307647519) (lf 9372026947921477763116) (lf 34638307647519) (lf 34638307647519)) (node (lf 13208400242012121219142) (lf 1144026463994839116) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359035) (lf 1130517868833275972) (lf 3359035) (lf 3359035))) (node (node (lf 87971601760398) (lf 119852807864348) (lf 972865486348320800) (lf 87971601760398)) (node (lf 14564270279) (lf 138546787418158) (lf 14564270279) (lf 14564270279)) (node (lf 7584210991) (lf 1135024762163855446) (lf 7584210991) (lf 7584210991)) (node (lf 3457393) (lf 747674507984289804) (lf 3457393) (lf 3457393)))) (node (node (node (lf 598041) (lf 94566926286892) (lf 7305766415188206534670) (lf 598041)) (node (lf 90673421238059478307651620) (lf 837756397344473118) (lf 7969930289725995352120) (lf 90673421238059478307651620)) (node (lf 48933972369477) (lf 1144026463994478646) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783959) (lf 1022408384944848918) (lf 17114783959) (lf 17114783959))) (node (node (lf 5436088337) (lf 131950455947342) (lf 990896381558767636) (lf 5436088337)) (node (lf 1098977826827436180) (lf 8486313016404165951532) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 137453719216330) (lf 963872582892437562) (lf 137453719216330) (lf 137453719216330)) (node (lf 3227925) (lf 127558583894054) (lf 3227925) (lf 3227925))) (node (node (lf 10805780629) (lf 119852807602204) (lf 120957419438106) (lf 10805780629)) (node (lf 1515681) (lf 6711328814) (lf 1515681) (lf 1515681)) (node (lf 1080992019110232232) (lf 119853479051342) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342661) (lf 120960775381080) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 117654455762972) (lf 7674638258362913259556) (lf 11476983971)) (node (lf 14698504387) (lf 1035926877187260468) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792527724592) (lf 9372026973210245202010) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 3187075) (lf 120955674787852) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 98964972404764) (lf 1044916486940033038) (lf 155659)) (node (lf 1368103) (lf 1144046255204073500) (lf 990888686185218086) (lf 1368103)) (node (lf 121509793800333) (lf 1080962874132250676) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 1144052852273938552) (lf 679987) (lf 679987))) (node (node (lf 1812045835) (lf 139646903238702) (lf 855765297221812244) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 1080950779504345118) (lf 7674737351848366751806) (lf 91277957943850287122169870)) (node (lf 8117540287063797563540) (lf 1144031961552699446) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347516) (lf 138002668584986) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161207443) (lf 131950321729636) (lf 6493974572352735019030) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 837764096744439852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 647199) (lf 1144016568390189114) (lf 647199) (lf 647199)) (node (lf 3211559) (lf 1022435875017654328) (lf 3211559) (lf 3211559))) (node (node (lf 33537050976269) (lf 119852807667740) (lf 127556636950554) (lf 33537050976269)) (node (lf 117111747322053) (lf 117653516173358) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958091) (lf 963886875201421396) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 990873291277369356) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597579) (lf 139647037456412) (lf 6493974567954688507918) (lf 1597579)) (node (lf 3825541157) (lf 954849988058660894) (lf 7674674293757002055728) (lf 3825541157)) (node (lf 62127843434573) (lf 9298140896832749518900) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 127558583681036) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 8926117942) (lf 7010501419716539875348) (lf 112711552868493)) (node (lf 3959873587) (lf 9371909846634584522782) (lf 127558114541656) (lf 3959873587)) (node (lf 135804116066455) (lf 1144046255204073526) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 1130512368859136032) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 86864505847836) (lf 828744798835245078) (lf 84022336846697872777953286)) (node (lf 33538661785629) (lf 8043744281021662281772) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859683) (lf 9371900864724097204300) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 138003205521468) (lf 3309873) (lf 3309873))) (node (node (lf 34636696870927) (lf 1144016568389681180) (lf 7674638256163890004000) (lf 34636696870927)) (node (lf 1035937878814244998) (lf 117655797940270) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501005) (lf 9371981933915436531796) (lf 8389501005) (lf 8389501005)) (node (lf 3424615) (lf 6493974566855176880140) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 1134993976442454046) (lf 7305703364793423233038) (lf 581639)) (node (lf 3959808043) (lf 918821190502891550) (lf 990906279042613296) (lf 3959808043)) (node (lf 5839167571) (lf 981886979388424246) (lf 5839167571) (lf 5839167571)) (node (lf 138554908508340) (lf 81370504724500) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 79174434898054) (lf 1135009369605242938) (lf 7010591491709087449108) (lf 79174434898054)) (node (lf 93091568025198314593337364) (lf 9372080983420424912926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374647496) (lf 102262635085882) (lf 119311374647496) (lf 119311374647496)) (node (lf 3195149) (lf 124809335046180) (lf 3195149) (lf 3195149))) (node (node (lf 3825410071) (lf 94563234840604) (lf 792721498568917018) (lf 3825410071)) (node (lf 12819325087) (lf 98959670804526) (lf 12819325087) (lf 12819325087)) (node (lf 135805324288167) (lf 116554944118862) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506491) (lf 127558584139844) (lf 3506491) (lf 3506491))) (node (node (lf 104464276177038) (lf 8053702684) (lf 7969849211738563002400) (lf 104464276177038)) (node (lf 15638012101) (lf 1144040757645852718) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1080981566367072342) (lf 8523735119) (lf 8523735119)) (node (lf 3391859) (lf 792710504258076684) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1253511) (lf 1144008872278605868) (lf 7305793436785970806798) (lf 1253511)) (node (lf 97318390292621) (lf 8855274911780210950174) (lf 882809985133166652) (lf 97318390292621)) (node (lf 12544308436063486623812) (lf 6711525430) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466033208) (lf 1022425977131155478) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11879456911) (lf 138547525812302) (lf 7674737328758622568468) (lf 11879456911)) (node (lf 34638441930775) (lf 9371756731943835041836) (lf 34638441930775) (lf 34638441930775)) (node (lf 139103053766869) (lf 981886981401952314) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162391) (lf 138000520937520) (lf 3162391) (lf 3162391))) (node (node (lf 14563942553) (lf 138546786975772) (lf 855780690384781338) (lf 14563942553)) (node (lf 5570601027) (lf 139646432886830) (lf 5570601027) (lf 5570601027)) (node (lf 893003) (lf 1135026961187029070) (lf 893003) (lf 893003)) (node (lf 3260743) (lf 5903597691702104670220) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 1135024762163740700) (lf 828752495416639524) (lf 1351717)) (node (lf 42336231399437) (lf 1144013269854765108) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177961) (lf 126451891093604) (lf 16175177961) (lf 16175177961)) (node (lf 3416479) (lf 990896381021896716) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 102263507337244) (lf 6789077437138304417806) (lf 548899)) (node (lf 88859811084653856798556166) (lf 6641602572536254922782) (lf 990893084231794726) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 7896161325630509187124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 1022405085738827788) (lf 2007267) (lf 2007267))) (node (node (lf 13624254603) (lf 918833288956182580) (lf 127553281146900) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 7896161313535881281566) (lf 990910678028714046) (lf 11215841098488869093392)) (node (lf 9003002018649834291348) (lf 1135026961187029046) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089087) (lf 15571116058) (lf 2089087) (lf 2089087))) (node (node (lf 83417800140907063963435012) (lf 139647037456484) (lf 7674566193072293806102) (lf 83417800140907063963435012)) (node (lf 94905178124557991190806554) (lf 918828890037256236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107619359) (lf 112156897558604) (lf 6107619359) (lf 6107619359)) (node (lf 3375405) (lf 104460248924220) (lf 3375405) (lf 3375405))) (node (node (lf 18144022454287) (lf 8053506076) (lf 120960775290906) (lf 18144022454287)) (node (lf 954875284410613892) (lf 131948912164910) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056395) (lf 9371909876321398472788) (lf 2056395) (lf 2056395)) (node (lf 3408225) (lf 6124994649384040972300) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 810734803405406238) (lf 7674566188674247294990) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1035914782559289374) (lf 882802288551755824) (lf 12416524455)) (node (lf 7583965257) (lf 1135006070466183220) (lf 7583965257) (lf 7583965257)) (node (lf 8121131109) (lf 78071969841166) (lf 8121131109) (lf 8121131109))) (node (node (lf 918828891447050372) (lf 138547391594550) (lf 1044925283435839508) (lf 918828891447050372)) (node (lf 12550824099) (lf 1035914782559731742) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 918836583800078394) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 1022435873407041568) (lf 3416479) (lf 3416479))) (node (node (lf 87421443301523) (lf 963857187447488540) (lf 855766396733718550) (lf 87421443301523)) (node (lf 11658900734476825231388) (lf 9298140892434703007788) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 811043) (lf 9298122895628379537484) (lf 811043) (lf 811043)) (node (lf 3473717) (lf 15570067516) (lf 3473717) (lf 3473717))) (node (node (lf 2080563215) (lf 981896874993221660) (lf 7674674284960909033504) (lf 2080563215)) (node (lf 4899528773) (lf 1035947767908483118) (lf 4899528773) (lf 4899528773)) (node (lf 16175177901) (lf 1144030862041350228) (lf 16175177901) (lf 16175177901)) (node (lf 3391851) (lf 7969714092754625363980) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 94566925844524) (lf 1044936278149627918) (lf 1630343)) (node (lf 12550758563) (lf 981871586225602590) (lf 855785088431390776) (lf 12550758563)) (node (lf 14295916739) (lf 1135009369000722486) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 936830092997951508) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 1080976069681348684) (lf 855765297222090772) (lf 1140973581)) (node (lf 99517816152213) (lf 1144008871808188460) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311374549144) (lf 8043735281518988918842) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162383) (lf 91266109374502) (lf 3162383) (lf 3162383))) (node (node (lf 5972893717) (lf 94566053412892) (lf 936836688792256538) (lf 5972893717)) (node (lf 139650796044446) (lf 981883680853491758) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076843046387410583718) (lf 1135023662652096590) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309885) (lf 124809335324742) (lf 3309885) (lf 3309885))) (node (node (lf 10625473221738958618640) (lf 981901273039798300) (lf 1044943975939096608) (lf 10625473221738958618640)) (node (lf 8560262142083443769540) (lf 139646433427502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114734831) (lf 1144031961552978006) (lf 17114734831) (lf 17114734831)) (node (lf 3539315) (lf 990888684440387596) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1253509) (lf 3624255495) (lf 1044949472289357838) (lf 1253509)) (node (lf 792728653582860428) (lf 918821190637289502) (lf 120959030247484) (lf 792728653582860428)) (node (lf 119311307530437) (lf 138546787237942) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040507) (lf 124809334931478) (lf 1040507) (lf 1040507))) (node (node (lf 14026940557) (lf 981901273039798279) (lf 990910675210141716) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 954857684640120876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553297944788) (lf 1080966172667314234) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293463) (lf 936845486160740400) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 98961281417244) (lf 120958627545114) (lf 50031738724379)) (node (lf 14161600707) (lf 981886979388424238) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 8053882958) (lf 909355) (lf 909355)) (node (lf 3457357) (lf 639588116927201292) (lf 3457357) (lf 3457357))) (node (node (lf 88255274378863047984037892) (lf 1080983764853276700) (lf 1044936279626022948) (lf 88255274378863047984037892)) (node (lf 12249124497688531386380) (lf 8043618184630142189620) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175145137) (lf 1135039055815114852) (lf 16175145137) (lf 16175145137)) (node (lf 3539325) (lf 1044949472155140108) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 8926298140) (lf 720654007852548110) (lf 1335429)) (node (lf 1035920284480454790) (lf 774706004037566494) (lf 972868784883204134) (lf 1035920284480454790)) (node (lf 8707854109071898083468) (lf 8043744285419708792884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 1022418279878557708) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 98964972798004) (lf 720657308266528788) (lf 1155085)) (node (lf 11879686289) (lf 954849990474891294) (lf 1044943978355015748) (lf 11879686289)) (node (lf 5973401623) (lf 8053882934) (lf 5973401623) (lf 5973401623)) (node (lf 17114718399) (lf 1022418281220735008) (lf 17114718399) (lf 17114718399))) (node (node (lf 117110136283283) (lf 1135039056419192944) (lf 1044925283570057238) (lf 117110136283283)) (node (lf 137451504287914) (lf 94564711514156) (lf 137451504287914) (lf 137451504287914)) (node (lf 8523538511) (lf 1144026463994495052) (lf 8523538511) (lf 8523538511)) (node (lf 3522861) (lf 138001863180348) (lf 3522861) (lf 3522861))) (node (node (lf 34636831121431) (lf 102259816349724) (lf 6494001599448057430048) (lf 34636831121431)) (node (lf 98530627489893313900199942) (lf 981901273039798318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 9298140914424935563348) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 990874390789013516) (lf 3375461) (lf 3375461)))) (node (node (node (lf 565253) (lf 86870478929950) (lf 7674584203072756809742) (lf 565253)) (node (lf 15637749925) (lf 810734797969588254) (lf 120958090706992) (lf 15637749925)) (node (lf 132505178579089) (lf 1080962874669400116) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566549) (lf 1022431474152505358) (lf 8389566549) (lf 8389566549))) (node (node (lf 43433863667727) (lf 918836587491065914) (lf 990883187419037716) (lf 43433863667727)) (node (lf 31339638579221) (lf 1144001175227236382) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401685) (lf 9298077849736501100602) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 127558583844896) (lf 3383707) (lf 3383707))) (node (node (lf 711652314142883974) (lf 1080950779503951900) (lf 120956345876502) (lf 711652314142883974)) (node (lf 69823216705591) (lf 1135001672419672108) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134604257418382426180) (lf 1144026463994675276) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522871) (lf 138003474792510) (lf 3522871) (lf 3522871))) (node (node (lf 105014166282391) (lf 1135019264605519900) (lf 855771894291857440) (lf 105014166282391)) (node (lf 5973286981) (lf 1144034160575987758) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 9298140915524447191126) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 738667308729532428) (lf 3285391) (lf 3285391)))) (node (node (node (lf 204817) (lf 918828890909671468) (lf 972855590743670798) (lf 204817)) (node (lf 33538393350181) (lf 86869472100382) (lf 127555697344568) (lf 33538393350181)) (node (lf 14430134419) (lf 963882476215304246) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 138003474448404) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731789) (lf 117656804573262) (lf 127553281425428) (lf 2214731789)) (node (lf 828761849185206420) (lf 810742496161595436) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12765696388194831515674) (lf 9298113878533520130106) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 1022425978204897318) (lf 3293455) (lf 3293455))) (node (node (lf 10268893333) (lf 3624255516) (lf 90163980304410) (lf 10268893333)) (node (lf 1564849) (lf 112155286749230) (lf 1564849) (lf 1564849)) (node (lf 131957033582792) (lf 1080981565829988430) (lf 131957033582792) (lf 131957033582792)) (node (lf 3195205) (lf 1130522267685158992) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 116556286296092) (lf 990910676015448096) (lf 2617548835)) (node (lf 6107553867) (lf 98961281433652) (lf 6107553867) (lf 6107553867)) (node (lf 62129722499121) (lf 1144034160576069722) (lf 62129722499121) (lf 62129722499121)) (node (lf 3424633) (lf 990893082486964236) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384593) (lf 8926117934) (lf 675621311992741908) (lf 1384593)) (node (lf 1062944631225090188) (lf 918821193455861790) (lf 127556502716476) (lf 1062944631225090188)) (node (lf 134705007239381) (lf 116554944118838) (lf 134705007239381) (lf 134705007239381)) (node (lf 2089211) (lf 137999446966298) (lf 2089211) (lf 2089211))) (node (node (lf 1204243) (lf 1144030862511161428) (lf 792716001010728982) (lf 1204243)) (node (lf 66524279136297) (lf 1035922479140749356) (lf 66524279136297) (lf 66524279136297)) (node (lf 745559) (lf 8855473085556978401338) (lf 745559) (lf 745559)) (node (lf 3178785) (lf 124809335144496) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 98964099989532) (lf 14764441626) (lf 18143888236557)) (node (lf 55531042054213) (lf 102262634922030) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133264657432618) (lf 126451891093582) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375445) (lf 990869992742436876) (lf 3375445) (lf 3375445))) (node (node (lf 99517145063587) (lf 126450683117596) (lf 120957285400612) (lf 99517145063587)) (node (lf 114912724082829) (lf 918833285265195060) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 1144052852273938532) (lf 974965) (lf 974965)) (node (lf 3441023) (lf 6124985643284297842702) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155655) (lf 94566925828124) (lf 7231790287708884205582) (lf 155655)) (node (lf 810740302977712260) (lf 1135033558256893980) (lf 127558114115620) (lf 810740302977712260)) (node (lf 114912724033677) (lf 981883680853704756) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 1135039055815180400) (lf 974899) (lf 974899))) (node (node (lf 7379454317793767374980) (lf 131950321729582) (lf 792714901499101204) (lf 7379454317793767374980)) (node (lf 34637770743823) (lf 981871586225799198) (lf 120960775290940) (lf 34637770743823)) (node (lf 121510330671253) (lf 1080981565829988406) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347516) (lf 138001460477978) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013707411) (lf 1144031962157006934) (lf 127553415364630) (lf 12013707411)) (node (lf 101716906541208) (lf 837764093925867564) (lf 101716906541208) (lf 101716906541208)) (node (lf 1040471) (lf 9298239979323086733370) (lf 1040471) (lf 1040471)) (node (lf 3260709) (lf 1022421581366280248) (lf 3260709) (lf 3260709))) (node (node (lf 18143888187405) (lf 5234933788) (lf 127556100014106) (lf 18143888187405)) (node (lf 112713432342723) (lf 1080976068271767598) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941675) (lf 138546787582030) (lf 1941675) (lf 1941675)) (node (lf 3359067) (lf 7231790286609372577804) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 9060679708) (lf 855761998686928910) (lf 1597575)) (node (lf 3288670247) (lf 86865042849822) (lf 990906278371524646) (lf 3288670247)) (node (lf 5302181903) (lf 8486484157588052852788) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 1022431474018287628) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017453136398098436) (lf 1144013270325116980) (lf 1044923084412551188) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 8855401012569777553438) (lf 990910679236673616) (lf 1466419)) (node (lf 119311441649815) (lf 1135033558256894006) (lf 119311441649815) (lf 119311441649815)) (node (lf 17047716080) (lf 1022424878290599968) (lf 17047716080) (lf 17047716080))) (node (node (lf 954862087049461892) (lf 139646903238776) (lf 1044926383081701398) (lf 954862087049461892)) (node (lf 33539064438813) (lf 8043735273822407524396) (lf 33539064438813) (lf 33539064438813)) (node (lf 663585) (lf 8855392030659290234956) (lf 663585) (lf 663585)) (node (lf 3178801) (lf 138002668585020) (lf 3178801) (lf 3178801))) (node (node (lf 17044242358287) (lf 1080966172666970140) (lf 1044926383752790048) (lf 17044242358287)) (node (lf 127008023060679) (lf 1144030862041055278) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 1135023662652227668) (lf 8389501029) (lf 8389501029)) (node (lf 3539301) (lf 972854491231764492) (lf 3539301) (lf 3539301)))) (node (node (node (lf 122887) (lf 1080950780913909790) (lf 990883187016384526) (lf 122887)) (node (lf 1400875) (lf 9297969747952281223198) (lf 1044942877501194288) (lf 1400875)) (node (lf 131955422724240) (lf 918836583665713206) (lf 131955422724240) (lf 131955422724240)) (node (lf 16980549845) (lf 1130491477332590612) (lf 16980549845) (lf 16980549845))) (node (node (lf 81605370723245044522893318) (lf 102263507681338) (lf 990888684977258516) (lf 81605370723245044522893318)) (node (lf 33538661720085) (lf 9372026940224896368670) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048106303450790821912) (lf 102261292908602) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293449) (lf 1022424878559035428) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 94561624227868) (lf 990906277297782806) (lf 1253401)) (node (lf 69823216672815) (lf 1135001672419835948) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012121219110) (lf 9372081008709192351820) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391803) (lf 1022435875822960708) (lf 3391803) (lf 3391803))) (node (node (lf 104464343359638) (lf 6711525404) (lf 120957016965152) (lf 104464343359638)) (node (lf 15638012103) (lf 139646433263662) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 1144031961552814166) (lf 8523735143) (lf 8523735143)) (node (lf 3482023) (lf 7010510422517748121612) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598057) (lf 1080958477495304236) (lf 7674701296663068655630) (lf 598057)) (node (lf 90673421184014633310388236) (lf 7896044219945569435678) (lf 990906279579484216) (lf 90673421184014633310388236)) (node (lf 48933972369429) (lf 116553870327862) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 82470016352278) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436219409) (lf 8926462030) (lf 1044939577087213588) (lf 5436219409)) (node (lf 1098979476296204436) (lf 8855247897879028072492) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1126020867820241098) (lf 9298122885732774887482) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277077) (lf 1022418282294476848) (lf 3277077) (lf 3277077))) (node (node (lf 12416393365) (lf 126450682675228) (lf 127554489204762) (lf 12416393365)) (node (lf 1450145) (lf 131948911968302) (lf 1450145) (lf 1450145)) (node (lf 131957033337000) (lf 1035947767908483150) (lf 131957033337000) (lf 131957033337000)) (node (lf 3162439) (lf 124809335472216) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 1035945568885194780) (lf 7969786163542802956324) (lf 12013854883)) (node (lf 14698504331) (lf 1080962874132054068) (lf 14698504331) (lf 14698504331)) (node (lf 16175194345) (lf 1135026961187274842) (lf 16175194345) (lf 16175194345)) (node (lf 3219847) (lf 127552744554508) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 98959536390151) (lf 675618011176157198) (lf 286731)) (node (lf 56628540153895) (lf 138546787581980) (lf 1044931881713664038) (lf 56628540153895)) (node (lf 130305886822541) (lf 98964100202548) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 16845135932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812062219) (lf 139646432821255) (lf 882786895388688404) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 86869472296990) (lf 7969930293024530235454) (lf 91277957943849737030778894)) (node (lf 9003002018649834406036) (lf 1035947767908483126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549853) (lf 124809065988122) (lf 16980549853) (lf 16980549853))) (node (node (lf 945853788350218387) (lf 8926462052) (lf 6789122477532624715798) (lf 945853788350218387)) (node (lf 94905178124558541550665754) (lf 9297996777246626889772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1040415) (lf 9372080998813587701818) (lf 1040415) (lf 1040415)) (node (lf 3227943) (lf 124809335210040) (lf 3227943) (lf 3227943))) (node (node (lf 10478020867438799912972) (lf 6711328796) (lf 972891874627551258) (lf 10478020867438799912972)) (node (lf 7822338331541218279556) (lf 119852807864366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958059) (lf 8855401042256591503444) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 1044916486805815308) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 774706006386376734) (lf 6789122473134578204686) (lf 1335443)) (node (lf 3825606697) (lf 963857187447619614) (lf 990893084902883376) (lf 3825606697)) (node (lf 7583965263) (lf 9371927873127721943092) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056518695862450) (lf 1022408384407977998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774698310208405636) (lf 8926298166) (lf 7231862348601457147924) (lf 774698310208405636)) (node (lf 12550840499) (lf 8855419026968287068190) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068102) (lf 138546787582006) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260675) (lf 936836690067718176) (lf 3260675) (lf 3260675))) (node (node (lf 84023517438318590189256710) (lf 86865042718748) (lf 7010591492808599076886) (lf 84023517438318590189256710)) (node (lf 68723570810925) (lf 963864886311043116) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 8486466156383682871372) (lf 827491) (lf 827491)) (node (lf 3375413) (lf 14764761148) (lf 3375413) (lf 3375413))) (node (node (lf 2080595983) (lf 112155421147164) (lf 7969786161343779700768) (lf 2080595983)) (node (lf 8486466154191170060422) (lf 1135024762163740718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 1080980466855444564) (lf 8389500973) (lf 8389500973)) (node (lf 3457383) (lf 6789122472035066576908) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1171591) (lf 1134993976576671774) (lf 7674638246268285353998) (lf 1171591)) (node (lf 11611234467) (lf 86866653528094) (lf 1044949474571059248) (lf 11611234467)) (node (lf 6107603027) (lf 102261292744758) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 124804502355988) (lf 2023543) (lf 2023543))) (node (node (lf 86871083442310) (lf 1135009369739460666) (lf 7674674278363839266836) (lf 86871083442310)) (node (lf 93091568025196665124454420) (lf 94561624244268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 977398781112287384) (lf 1135009369000886330) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244301) (lf 127558583877668) (lf 3244301) (lf 3244301))) (node (node (lf 5972893719) (lf 963864884028997660) (lf 828750296124751898) (lf 5972893719)) (node (lf 17114325179) (lf 837768490630152238) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 1035944469373550670) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 1022431477910601798) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 138546787237916) (lf 990896382364074016) (lf 1318945)) (node (lf 14564335817) (lf 131949449314350) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 9298239994716249522262) (lf 8523735087) (lf 8523735087)) (node (lf 3424627) (lf 7010555458514021908492) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1384583) (lf 1144008872412823596) (lf 7674728318260832927758) (lf 1384583)) (node (lf 95119232770189) (lf 837756400163045406) (lf 891817184522125372) (lf 95119232770189)) (node (lf 12544308436063486623764) (lf 126450682937398) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466033208) (lf 1130517865746268182) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14026940559) (lf 139646903238734) (lf 1044943975133790228) (lf 14026940559)) (node (lf 31339772698647) (lf 837764092583657516) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103053766861) (lf 9298140900131284402234) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211543) (lf 1022421580829409328) (lf 3211543) (lf 3211543))) (node (node (lf 14564139161) (lf 139646432821276) (lf 936845484885409818) (lf 14564139161)) (node (lf 13356277955) (lf 918836583665713198) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 1144034160575987790) (lf 892971) (lf 892971)) (node (lf 3342663) (lf 6051171644292049518604) (lf 3342663) (lf 3342663))) (node (node (lf 55528894308389) (lf 1144031961552699420) (lf 7010591500505180471332) (lf 55528894308389)) (node (lf 44535388872717) (lf 7527109350565335220276) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177937) (lf 1135033558256894052) (lf 16175177937) (lf 16175177937)) (node (lf 3441021) (lf 1044939576550342668) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641554972) (lf 7010438366023221690382) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 774706000950558750) (lf 1044936279760240678) (lf 88859811120682653817520134)) (node (lf 8707800064226900869260) (lf 8043735278220454035508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 1022407284762116108) (lf 2007251) (lf 2007251))) (node (node (lf 11476787339) (lf 98964972617780) (lf 6051252713483388846100) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 8043735266125826129950) (lf 1044953873557159998) (lf 11216124826914795094032)) (node (lf 1761367) (lf 1144034160575987766) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 1022408385615937568) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83418980732527781374738436) (lf 1135033558861054054) (lf 7969714098252183502870) (lf 83418980732527781374738436)) (node (lf 1126004372998078634) (lf 9298077842039919706156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523571279) (lf 1080976068271784012) (lf 8523571279) (lf 8523571279)) (node (lf 3391789) (lf 124807320944700) (lf 3391789) (lf 3391789))) (node (node (lf 34636831121435) (lf 138546787041308) (lf 6789140497428692369440) (lf 34636831121435)) (node (lf 954875284611965060) (lf 8053702702) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2056363) (lf 981901273710936148) (lf 2056363) (lf 2056363)) (node (lf 3473761) (lf 675616913946230796) (lf 3473761) (lf 3473761)))) (node (node (node (lf 106501) (lf 86870344515614) (lf 990879888481452046) (lf 106501)) (node (lf 15637749927) (lf 86869472034846) (lf 891809487940714544) (lf 15637749927)) (node (lf 7583965201) (lf 1144013269855141940) (lf 7583965201) (lf 7583965201)) (node (lf 8121131093) (lf 124804099702798) (lf 8121131093) (lf 8121131093))) (node (node (lf 918828891648401540) (lf 138547525812278) (lf 6494001592850987663380) (lf 918828891648401540)) (node (lf 12550824083) (lf 1080950779504525342) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 7896125300132025040954) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3449251) (lf 1130522264463933472) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879251) (lf 981871586225405980) (lf 891795194289553430) (lf 118207768879251)) (node (lf 1564735) (lf 9371927868729675431980) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 9371909871923351961676) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 15571116092) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 112156897542172) (lf 7969822190140798730272) (lf 4228112407)) (node (lf 5436416071) (lf 1080983764853276718) (lf 5436416071) (lf 5436416071)) (node (lf 16980484301) (lf 9372081013107238862932) (lf 16980484301) (lf 16980484301)) (node (lf 3457387) (lf 990879888347234316) (lf 3457387) (lf 3457387)))) (node (node (node (lf 57349) (lf 810742499852582956) (lf 855761998687207438) (lf 57349)) (node (lf 12550758539) (lf 86868129923102) (lf 936849882932019256) (lf 12550758539)) (node (lf 14295916691) (lf 1144016568389681206) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 1130517865612050452) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731791) (lf 112159112495180) (lf 936830091722719252) (lf 2214731791)) (node (lf 101716973625493) (lf 810742494550982700) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311240331416) (lf 954865382295502906) (lf 119311240331416) (lf 119311240331416)) (node (lf 3211535) (lf 124805710315558) (lf 3211535) (lf 3211535))) (node (node (lf 3825475609) (lf 1135001672419213340) (lf 972865486348091418) (lf 3825475609)) (node (lf 12819308721) (lf 1135006070465789998) (lf 12819308721) (lf 12819308721)) (node (lf 9076870067985174806694) (lf 1144030862041055310) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 127558584156230) (lf 3350935) (lf 3350935))) (node (node (lf 10805829785) (lf 116554944118812) (lf 7969930276531855818784) (lf 10805829785)) (node (lf 1663051) (lf 1144052852273938478) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 9372081014206750490710) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 1044931879968833548) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384581) (lf 102263507337262) (lf 990910674807488526) (lf 1384581)) (node (lf 1062946280693907620) (lf 7822338308443889827870) (lf 127556100014140) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 139646433083446) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 138003474464790) (lf 1007707) (lf 1007707))) (node (node (lf 11879587985) (lf 116557158842452) (lf 127558113984532) (lf 11879587985)) (node (lf 1515577) (lf 963864884029079596) (lf 1515577) (lf 1515577)) (node (lf 138553297944780) (lf 102262635266106) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326231) (lf 1022431476434206768) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 981883680853491740) (lf 104457765879834) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 102261292744750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811083) (lf 138546787418190) (lf 811083) (lf 811083)) (node (lf 3490125) (lf 7010402336126691033100) (lf 3490125) (lf 3490125))) (node (node (lf 88255274414891845003001860) (lf 119854821228572) (lf 855774093315112996) (lf 88255274414891845003001860)) (node (lf 12249124496039062568972) (lf 8855274923874838855732) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789224625) (lf 1144046255204073572) (lf 132506789224625) (lf 132506789224625)) (node (lf 3359103) (lf 990910674673270796) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 126452897726492) (lf 747675606019424270) (lf 1597573)) (node (lf 126455112851590) (lf 774706005379743774) (lf 120957419618342) (lf 126455112851590)) (node (lf 5436465223) (lf 8855401024664405458996) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 76972458213388) (lf 2023635) (lf 2023635))) (node (node (lf 42334217805837) (lf 1035926879268028468) (lf 7010483405318030360596) (lf 42334217805837)) (node (lf 16174686381) (lf 9298113863140357341214) (lf 1044949475913236548) (lf 16174686381)) (node (lf 48934106488855) (lf 138546787418166) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443678910) (lf 87967574491168) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117110136316053) (lf 1144046255673950320) (lf 747680005542428694) (lf 117110136316053)) (node (lf 1126004372998078634) (lf 1080958476085739564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5839118367) (lf 7896161338824648720460) (lf 5839118367) (lf 5839118367)) (node (lf 3359023) (lf 108858295500860) (lf 3359023) (lf 3359023))) (node (node (lf 2214846487) (lf 954865381221548060) (lf 6789149504627947126816) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 116554944118830) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194661) (lf 9371927890719907987540) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 720652908340920332) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1155205) (lf 963857190736281630) (lf 1044925283033186318) (lf 1155205)) (node (lf 12416589993) (lf 6862999530218191224862) (lf 127555160473648) (lf 12416589993)) (node (lf 131955422757064) (lf 9298239976024551850036) (lf 131955422757064) (lf 131955422757064)) (node (lf 8389566517) (lf 124809334865934) (lf 8389566517) (lf 8389566517))) (node (node (lf 81604190059559036492267526) (lf 102263507501114) (lf 6789194534027151147028) (lf 81604190059559036492267526)) (node (lf 33538930286629) (lf 1035914783767707678) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426882133) (lf 9371864826031473524794) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 1022408385884373028) (lf 3178761) (lf 3178761))) (node (node (lf 7895918115861830975622) (lf 86869471903772) (lf 127553415643158) (lf 7895918115861830975622)) (node (lf 34638576082975) (lf 1144008871808630828) (lf 34638576082975) (lf 34638576082975)) (node (lf 13134604257418382426148) (lf 9371981929517390020684) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227961) (lf 127558584090686) (lf 3227961) (lf 3227961))) (node (node (lf 105014166282383) (lf 1144026463994478620) (lf 882793492458733600) (lf 105014166282383)) (node (lf 5973352521) (lf 126450683117614) (lf 5973352521) (lf 5973352521)) (node (lf 7584211047) (lf 9371927891819419615318) (lf 7584211047) (lf 7584211047)) (node (lf 3375473) (lf 7231862344203410636812) (lf 3375473) (lf 3375473)))) (node (node (node (lf 335889) (lf 94566926106668) (lf 120955809005582) (lf 335889)) (node (lf 26941055082509) (lf 1134993975837900830) (lf 7674701319752812838968) (lf 26941055082509)) (node (lf 14698569923) (lf 1080976068271767606) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 127558583746580) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473613) (lf 8926298190) (lf 7231979442191768993812) (lf 3288473613)) (node (lf 1098979476296319140) (lf 7822230229749414133804) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510733439179) (lf 9371900854828492554298) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326223) (lf 1022431475763118118) (lf 3326223) (lf 3326223))) (node (node (lf 10805780631) (lf 102258474074140) (lf 792724797103849498) (lf 10805780631)) (node (lf 1564833) (lf 5234933806) (lf 1564833) (lf 1564833)) (node (lf 131957033582760) (lf 117655797940302) (lf 131957033582760) (lf 131957033582760)) (node (lf 3227973) (lf 124809335406672) (lf 3227973) (lf 3227973))) (node (node (lf 11208532131) (lf 1135023662652096540) (lf 127558114082848) (lf 11208532131)) (node (lf 13758980291) (lf 963869282075590708) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792662171728) (lf 9298194960918998990938) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3449251) (lf 855760899175579660) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646737) (lf 116557158711342) (lf 7010438369321756573716) (lf 1646737)) (node (lf 1062946280693858444) (lf 9298077834343338311710) (lf 972886377069330492) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 1080980466318344246) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056411) (lf 124806918242330) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 981902375571374166) (lf 82467398828054) (lf 1543675923)) (node (lf 66524279136281) (lf 1080958476085542956) (lf 66524279136281) (lf 66524279136281)) (node (lf 745551) (lf 1035930176930496570) (lf 745551) (lf 745551)) (node (lf 3211553) (lf 138003474677808) (lf 3211553) (lf 3211553))) (node (node (lf 33537319477275) (lf 1135006070465789980) (lf 15569747994) (lf 33537319477275)) (node (lf 55531042086981) (lf 1135009369000722478) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958125) (lf 1135033558256894030) (lf 1958125) (lf 1958125)) (node (lf 3391829) (lf 666609712409772044) (lf 3391829) (lf 3391829))) (node (node (lf 99517413499043) (lf 131948912345116) (lf 127554355167268) (lf 99517413499043)) (node (lf 121509793849541) (lf 7822338320538517733428) (lf 121509793849541) (lf 121509793849541)) (node (lf 958563) (lf 9372026979807314968678) (lf 958563) (lf 958563)) (node (lf 3473791) (lf 6493920524759159963662) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286727) (lf 8925855772) (lf 7674512145478718750734) (lf 286727)) (node (lf 810742502000967812) (lf 1144040757645852700) (lf 792724797909237798) (lf 810742502000967812)) (node (lf 121510062301325) (lf 98962758025268) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 1144046255204139120) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 8926461998) (lf 828743699054936084) (lf 1138699)) (node (lf 34637770711055) (lf 86868130119710) (lf 127557845057596) (lf 34637770711055)) (node (lf 134705007206549) (lf 117655797940278) (lf 134705007206549) (lf 134705007206549)) (node (lf 1711436586065756220) (lf 124807723647002) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14161191059) (lf 119855693889626) (lf 6051252714582900473878) (lf 14161191059)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 712735) (lf 9372026955618059157562) (lf 712735) (lf 712735)) (node (lf 3309861) (lf 882806688678707256) (lf 3309861) (lf 3309861))) (node (node (lf 33537319477269) (lf 116553870131228) (lf 120959432949786) (lf 33537319477269)) (node (lf 117111478853827) (lf 1144026463994478638) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958115) (lf 139646433427534) (lf 1958115) (lf 1958115)) (node (lf 3391835) (lf 7674512144379207122956) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 138547391594524) (lf 120955808727054) (lf 1204363)) (node (lf 3825541159) (lf 837756396002197534) (lf 1044949473899970598) (lf 3825541159)) (node (lf 1712209) (lf 8855419039062914973748) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 1022435872064864268) (lf 1859795) (lf 1859795))) (node (node (lf 95117487743115) (lf 1144013270459334708) (lf 6493992585651732906004) (lf 95117487743115)) (node (lf 3691421747) (lf 963857189729648670) (lf 1044953874765119568) (lf 3691421747)) (node (lf 135804250415255) (lf 1144040757645852726) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 1130511269347491872) (lf 3162371) (lf 3162371))) (node (node (lf 954862087250813060) (lf 1144052852743716988) (lf 792716001816215574) (lf 954862087250813060)) (node (lf 68723570860077) (lf 954857685714108460) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973352481) (lf 954875279242330188) (lf 5973352481) (lf 5973352481)) (node (lf 3211569) (lf 118753900298300) (lf 3211569) (lf 3211569))) (node (node (lf 34636696870935) (lf 102262634922012) (lf 6789194540624220913696) (lf 34636696870935)) (node (lf 127008023044291) (lf 981902372551442478) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 1144030862041186388) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 120955674509324) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 1080950781048127518) (lf 1044926382544830478) (lf 188423)) (node (lf 3154485291) (lf 9371756724247253647390) (lf 7674737344151785357360) (lf 3154485291)) (node (lf 1080978823225868432) (lf 102259816349750) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16980549813) (lf 1022407285298987028) (lf 16980549813) (lf 16980549813))) (node (node (lf 711647915559436422) (lf 1080966174076698682) (lf 1044931880505704468) (lf 711647915559436422)) (node (lf 64324987297813) (lf 1134993975838441502) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441764553) (lf 1035930175722340410) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326217) (lf 936838889090973732) (lf 3326217) (lf 3326217))) (node (node (lf 1677910037) (lf 837764092583575580) (lf 1044949472826228758) (lf 1677910037)) (node (lf 69823216672799) (lf 1144008871808794668) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563297027211302) (lf 963886874261880910) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 124809335308356) (lf 3440955) (lf 3440955))) (node (node (lf 104464343359630) (lf 126450682937372) (lf 127554086731808) (lf 104464343359630)) (node (lf 14027399365) (lf 1080990361923141678) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 8855473100950141190230) (lf 7449927759) (lf 7449927759)) (node (lf 3539313) (lf 7674593209172499939340) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79791760605869320014184452) (lf 94566926450732) (lf 990896381156114446) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 8043618172535514284062) (lf 1044949475107930168) (lf 90673421238059478307651596)) (node (lf 46734814781461) (lf 117653516173366) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 124804636573718) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731956877) (lf 9060679758) (lf 7674728321559367811092) (lf 9731956877)) (node (lf 31339772796967) (lf 810742498980167724) (lf 31339772796967) (lf 31339772796967)) (node (lf 137453652033738) (lf 9371909862027747311674) (lf 137453652033738) (lf 137453652033738)) (node (lf 3293461) (lf 96763667513392) (lf 3293461) (lf 3293461))) (node (node (lf 14563877013) (lf 131948911902748) (lf 828759092217905178) (lf 14563877013)) (node (lf 104465954111648) (lf 8053506094) (lf 104465954111648) (lf 104465954111648)) (node (lf 909421) (lf 1080983764853276750) (lf 909421) (lf 909421)) (node (lf 3211591) (lf 127558584303704) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 1080981565829988380) (lf 990888686051000356) (lf 12013887651)) (node (lf 1679437) (lf 98964100005940) (lf 1679437) (lf 1679437)) (node (lf 16175194321) (lf 1144034160576233562) (lf 16175194321) (lf 16175194321)) (node (lf 3375485) (lf 7674701295563557027852) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 98965106622492) (lf 5903633721598635327502) (lf 548875)) (node (lf 56628540203047) (lf 139646433427484) (lf 828753594928267302) (lf 56628540203047)) (node (lf 130306960629901) (lf 1135006070466002996) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023669) (lf 1022398488668962828) (lf 2023669) (lf 2023669))) (node (node (lf 9597722763) (lf 98964972421172) (lf 936830091722440724) (lf 9597722763)) (node (lf 1450033) (lf 1134993975838097438) (lf 990906279982137406) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1080983764853276726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980484317) (lf 15235514394) (lf 16980484317) (lf 16980484317))) (node (node (lf 1220629) (lf 138547391594596) (lf 720658407778156566) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 9371783753541599313964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6107619407) (lf 954875276826361932) (lf 6107619407) (lf 6107619407)) (node (lf 3260711) (lf 138003474743352) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 126450682740764) (lf 120960238354458) (lf 1302559)) (node (lf 918844288368394372) (lf 6711525422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859787) (lf 963886876543598676) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 675616911664529420) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 86870478667806) (lf 720654009731645454) (lf 1597587)) (node (lf 11342766245) (lf 981871586225537054) (lf 1044936280431329328) (lf 11342766245)) (node (lf 5436465169) (lf 1035926877187637300) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 1022413881966198798) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 131950321729590) (lf 7674584206371291693076) (lf 918813498284261508)) (node (lf 12148170915) (lf 9298140884738121613342) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 139646433427510) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293443) (lf 1022431475360464928) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546404981246148614) (lf 837756396002066460) (lf 7674674279463350894614) (lf 84023517546404981246148614)) (node (lf 68723570810909) (lf 9371909854331165917228) (lf 68723570810909) (lf 68723570810909)) (node (lf 843875) (lf 8855401037858544992332) (lf 843875) (lf 843875)) (node (lf 3391797) (lf 15235514428) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 954875276826345500) (lf 1044931881311010848) (lf 4228112411)) (node (lf 1035945575462789254) (lf 1144031961552699438) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315497005) (lf 9298239993616737894484) (lf 7315497005) (lf 7315497005)) (node (lf 3539303) (lf 720652910220017676) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1237127) (lf 1144001175697211422) (lf 990888684574605326) (lf 1237127)) (node (lf 12550774955) (lf 954849988058726430) (lf 990910677089189936) (lf 12550774955)) (node (lf 14430150867) (lf 1080966172666970166) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 137998641889300) (lf 8523817079) (lf 8523817079))) (node (node (lf 86871016292486) (lf 981896874993221639) (lf 990893083023835156) (lf 86871016292486)) (node (lf 101716973740197) (lf 837764092583591980) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374647448) (lf 1144016568389845050) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260685) (lf 1022413883576811558) (lf 3260685) (lf 3260685))) (node (node (lf 2214797333) (lf 981879282806915100) (lf 87964957016090) (lf 2214797333)) (node (lf 17114325151) (lf 98961281417262) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394310) (lf 1080980466318344270) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195197) (lf 1130517868967493702) (lf 3195197) (lf 3195197))) (node (node (lf 2214846493) (lf 139646433083420) (lf 1044939577892519968) (lf 2214846493)) (node (lf 15638077641) (lf 1144046255204073518) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 9372026971011221946454) (lf 7449731119) (lf 7449731119)) (node (lf 3473779) (lf 7674638245168773726220) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1646727) (lf 98964972404782) (lf 990900779202691086) (lf 1646727)) (node (lf 97318390243469) (lf 9297996769550045495326) (lf 936853181466918972) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 131948912164918) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693419988130136120) (lf 1022435872735952918) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 10805715085) (lf 139647037456462) (lf 990906277163565076) (lf 10805715085)) (node (lf 34638307581975) (lf 918828887084285996) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103053717709) (lf 9371927876426256826426) (lf 139103053717709) (lf 139103053717709)) (node (lf 3227927) (lf 1022424879364341808) (lf 3227927) (lf 3227927))) (node (node (lf 32437673631771) (lf 98959670804508) (lf 120958090608666) (lf 32437673631771)) (node (lf 14161584323) (lf 102259816349742) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 126450683117646) (lf 909411) (lf 909411)) (node (lf 3391821) (lf 6124958620587021942796) (lf 3391821) (lf 3391821))) (node (node (lf 55528894341157) (lf 119853479051292) (lf 7674674287159932289060) (lf 55528894341157)) (node (lf 12249124497688531386436) (lf 837768491972378676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177905) (lf 1144040757645852772) (lf 16175177905) (lf 16175177905)) (node (lf 3473789) (lf 1044942875085275148) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 9060335644) (lf 990874390923231246) (lf 1138821)) (node (lf 92370185240710) (lf 6862963501421172195358) (lf 855775192826740774) (lf 92370185240710)) (node (lf 8707854109071898132620) (lf 954862083760619572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 1022408384273760268) (lf 2007219) (lf 2007219))) (node (node (lf 13624270987) (lf 954862085975212084) (lf 6493974571253223391252) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 954849989132714014) (lf 127558114328638) (lf 11216124826914660876304)) (node (lf 48934106587207) (lf 126450683117622) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783983) (lf 1022413883174158368) (lf 17114783983) (lf 17114783983))) (node (node (lf 83418980840614172431630340) (lf 131950321795184) (lf 990879889018322966) (lf 83418980840614172431630340)) (node (lf 137451705688242) (lf 9371864818334892130348) (lf 137451705688242) (lf 137451705688242)) (node (lf 6107553823) (lf 112158239735884) (lf 6107553823) (lf 6107553823)) (node (lf 3440941) (lf 107758783856700) (lf 3440941) (lf 3440941))) (node (node (lf 2214846491) (lf 139646432886812) (lf 738678303845810208) (lf 2214846491)) (node (lf 1630279) (lf 138546787237934) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 8855419056655101018196) (lf 1663147) (lf 1663147)) (node (lf 3490145) (lf 7010438364923710062604) (lf 3490145) (lf 3490145)))) (node (node (node (lf 172037) (lf 86870478733342) (lf 1044923084009897998) (lf 172037)) (node (lf 11879653541) (lf 1134993975837835294) (lf 936845484885508144) (lf 11879653541)) (node (lf 101553901283135817486237712) (lf 9298194940028278063156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121131061) (lf 1022421578547707918) (lf 8121131061) (lf 8121131061))) (node (node (lf 1171471) (lf 139646903238710) (lf 7010510426915794632724) (lf 1171471)) (node (lf 837768498751226002) (lf 86869472477214) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108003719927611542) (lf 8855355991966666555450) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 124809335013408) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 86868129726492) (lf 936831191234347030) (lf 118208171548823)) (node (lf 34638576148527) (lf 1080958476085919788) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 981896877006602316) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 1022424880303865918) (lf 3424567) (lf 3424567))) (node (node (lf 4228112399) (lf 1080976068271767580) (lf 990893083829141536) (lf 4228112399)) (node (lf 5973286983) (lf 119854821228590) (lf 5973286983) (lf 5973286983)) (node (lf 16980484269) (lf 8855419057754612645974) (lf 16980484269) (lf 16980484269)) (node (lf 3506539) (lf 1044923083875680268) (lf 3506539) (lf 3506539)))) (node (node (node (lf 139271) (lf 94566925910060) (lf 882783596854083598) (lf 139271)) (node (lf 837764100167843978) (lf 1035914782559354910) (lf 972878680487854136) (lf 837764100167843978)) (node (lf 14698602707) (lf 112155421147190) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 120956211978260) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 1144026464464650316) (lf 972858889278554132) (lf 3288473615)) (node (lf 134702591025317) (lf 6862999537914772619308) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 8855392020763685584954) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 1022421580158320678) (lf 3244303) (lf 3244303))) (node (node (lf 5972959257) (lf 1144008871808172060) (lf 120957016735770) (lf 5972959257)) (node (lf 12819308705) (lf 1144013269854748718) (lf 12819308705) (lf 12819308705)) (node (lf 132506789404873) (lf 981902372551442510) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 972891875365814352) (lf 3547567) (lf 3547567))) (node (node (lf 10805829777) (lf 1035944469373550620) (lf 990906277968871456) (lf 10805829777)) (node (lf 5302231115) (lf 837768490630168628) (lf 5302231115) (lf 5302231115)) (node (lf 139654084813030) (lf 1080983764853358682) (lf 139654084813030) (lf 139654084813030)) (node (lf 3375481) (lf 828739301277106188) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646725) (lf 102258474074119) (lf 5903633724897170210836) (lf 1646725)) (node (lf 8707655931444491223180) (lf 7896125284738862252062) (lf 936856480001851452) (lf 8707655931444491223180)) (node (lf 121510330785941) (lf 963886874261880886) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007675) (lf 127558583762966) (lf 1007675) (lf 1007675))) (node (node (lf 14027071633) (lf 116557293060180) (lf 720658405899059222) (lf 14027071633)) (node (lf 31339772813337) (lf 981879282806997036) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135028616763703500) (lf 1135009369001066554) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3244315) (lf 936845487771353136) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 98962757812252) (lf 114354578489370) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1035930175722176558) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 139646433263694) (lf 811051) (lf 811051)) (node (lf 3211601) (lf 7305550241306580729868) (lf 3211601) (lf 3211601))) (node (node (lf 88255274414894044026257412) (lf 1135026961187029020) (lf 936838887815741476) (lf 88255274414894044026257412)) (node (lf 12249124497688531337228) (lf 9297996781644673400884) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16174948529) (lf 138546787582052) (lf 16174948529) (lf 16174948529)) (node (lf 3383707) (lf 127558113918988) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 131950321729564) (lf 792711602964217870) (lf 1138823)) (node (lf 126455045701766) (lf 9297933719155262193694) (lf 7674701309857208188966) (lf 126455045701766)) (node (lf 44535523106831) (lf 963869284357554228) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023603) (lf 124803965485068) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 1080962875541815348) (lf 7674566191972782178324) (lf 80999653353768227677749252)) (node (lf 16174686377) (lf 9371900839435329765406) (lf 1044953873959813188) (lf 16174686377)) (node (lf 5839052823) (lf 139646433263670) (lf 5839052823) (lf 5839052823)) (node (lf 2089213) (lf 124805307662368) (lf 2089213) (lf 2089213))) (node (node (lf 810731505810817156) (lf 1144046255808168048) (lf 7305658333195195957270) (lf 810731505810817156)) (node (lf 33539064504365) (lf 94566053691436) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523472927) (lf 8043735291414593568844) (lf 8523472927) (lf 8523472927)) (node (lf 3440943) (lf 138001997414460) (lf 3440943) (lf 3440943))) (node (node (lf 34636831121423) (lf 963872580610506780) (lf 747685503100567584) (lf 34636831121423)) (node (lf 98531217821732469624815622) (lf 1080980466318344238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 1035944469373681748) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 828739301008424972) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1220741) (lf 981871589245796382) (lf 747675607495917582) (lf 1220741)) (node (lf 15637815465) (lf 810734799580200990) (lf 7674701315354766327856) (lf 15637815465)) (node (lf 114912656949392) (lf 9372026952319524274228) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564565) (lf 127558583697422) (lf 7852564565) (lf 7852564565))) (node (node (lf 81605370651179753903570950) (lf 954865384510095418) (lf 792714902304587796) (lf 81605370651179753903570950)) (node (lf 33538930286613) (lf 9298194927933650157598) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901719) (lf 954865381221711930) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 1022418281489170468) (lf 3211529) (lf 3211529))) (node (node (lf 963853893275631750) (lf 1134993975837704220) (lf 7674701301061115166742) (lf 963853893275631750)) (node (lf 69823216705583) (lf 9371981911925203976236) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 1080976068808933452) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277113) (lf 1022425980218163268) (lf 3277113) (lf 3277113))) (node (node (lf 105014031999119) (lf 116553870327836) (lf 891800691847692320) (lf 105014031999119)) (node (lf 13490512069) (lf 131948912345134) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 1080981565830103126) (lf 8523751535) (lf 8523751535)) (node (lf 3408241) (lf 7674584201973245181964) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598033) (lf 954857687928700972) (lf 127552878772238) (lf 598033)) (node (lf 33538393350157) (lf 1144001175226859550) (lf 990896383974686776) (lf 33538393350157)) (node (lf 14698569875) (lf 112158239719478) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 124804636295190) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 126452897726542) (lf 7674701299961603538964) (lf 5435957261)) (node (lf 1098979476296319124) (lf 7896017206044386557996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020867820241098) (lf 8043744288718243676218) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178773) (lf 1022435873809694758) (lf 3178773) (lf 3178773))) (node (node (lf 12416393367) (lf 5234868252) (lf 91263491948570) (lf 12416393367)) (node (lf 12416589985) (lf 116553870131246) (lf 12416589985) (lf 12416589985)) (node (lf 1080992019110232232) (lf 1135024762163740750) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3260741) (lf 138003474939984) (lf 3260741) (lf 3260741))) (node (node (lf 11476967587) (lf 1144030862041055260) (lf 6789194542823244169252) (lf 11476967587)) (node (lf 14698520779) (lf 981883680853508148) (lf 14698520779) (lf 14698520779)) (node (lf 1657386792662171696) (lf 1080983765390327898) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3473785) (lf 936825693676208140) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1384601) (lf 119855693643822) (lf 7674521155976508391444) (lf 1384601)) (node (lf 34637904994343) (lf 9371864810638310735902) (lf 972891874627551292) (lf 34637904994343)) (node (lf 134704738771141) (lf 1135023662652096566) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056379) (lf 6644269082) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 1080981567373705302) (lf 855766396733440022) (lf 1812111379)) (node (lf 11511025036863824265240) (lf 1135001672419295276) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1040475) (lf 9298194943326812946490) (lf 1040475) (lf 1040475)) (node (lf 3277089) (lf 127558583975984) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 1144013269854748700) (lf 936853181466918938) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 1144016568389681198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941731) (lf 131949449314382) (lf 1941731) (lf 1941731)) (node (lf 3424597) (lf 5903624713299868942348) (lf 3424597) (lf 3424597))) (node (node (lf 99517413531813) (lf 8053882908) (lf 7674701308757696561188) (lf 99517413531813)) (node (lf 112713566560397) (lf 8855355988668131672116) (lf 112713566560397) (lf 112713566560397)) (node (lf 958515) (lf 1135033558257041510) (lf 958515) (lf 958515)) (node (lf 3506559) (lf 6789068429939049660430) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p34178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104103438f80860e3a1c6c04307190e4e02183928723010c1c8439580860e5218ac67f06290c5e33f8316863319fc18c431b8cfe0c6a961c67125851a4633c8690a79f01349e752af8cfa4aba011c041004508660288218a60f010c98346a78d4e0052063c0c7012a4f7604b8598a7b718b408693d4a7b3164412a82530c5a4f5e22c845b00654f562c8858f01324d0a9e9d20724520bb489353d18b8a15129e7c0ed27954f361b883aaa797025c06442638b5207bc13153c98a5a14bc6f653c78a1214146af53c5889e123a9e1c50909fe35aa9e0c3c307920dd2011c06d004608129dfd157222e069481a52e38ce24b8a9ded2b30f354eee19f8337116d4ee629785c90cba4ee2991c63904961fa619f93228f2714a43c987e8a773083c2a253b7853a09f2991c5cd0e8719c499146bb8d761d0a9dac71f05114ece31c85a50d0b19c434253b1853a093c13b47198f8a1c629d7c17f1cf11a1e3388686a57b092c95e53238d0a1a5699186949f5f4eb47d7817f229d4eb60bc81851f414b8e9718742a7570adc31653a98cee092c19b830aa74f0b243d0c7a10f8a1cca38bc79f0fba1c5a9d2c7210e911c763fb871ca74707bc76153a184463b8a9cad39500cd4e7e2e88550a73b1f143d0539b8b8a150a360c7d50d82019a9ccc79f0fba1fb2375c7e30dd51f2e3f587cb0c191b863f286e0a72f2bac1918b0ea72b4e1435f539381fa04b29c7c67b271e4e4627d84fd09fe35829c7c67d0cf64e366ab8dbd0a0635b26abc5050a12355a98dc16102751b2e98d86caa7170d145be537f98a64dfc65847378fba1cda3e6c7dd0f9a1832397c7eb0e5d1b4e3f186d2a7131eb43a45387866e32c23bbc777270b1f94365538382d603d4042538186764dfe19f8b68a6fb03dc042477b8ef611b29bdc911122602129bcc0ed01094dde0b6808489270a8414f80848917122c30a8492a6e319f427184e10b164dc299cc2b505664d223d8c57b0bba4ce43d8537581f20212970c67702e64b823a6c7570e991eb63e287aca65b15ec9968748a65719dc19d932a8feb19dc155833906151a563fa87430ce61a54302830aa6e74b6c3f353718c3a1a723c9c7eb0f254dbe07580c8a6db0e642a1536b8b5e027496c5369866249ca9b3c3cb01094abe1ef845109d21392956c67f255a0c6c957936585660ad49a546ff8dfe1b0e3618066a55b19fc2cb825304aa4ab239ec7d50e791d063c88740a6c715342b046bb8d761c4a3dac7b50af51ace35987e8a6c310ac2f0535f8c2e18ac24647858fee1e1296bc67f07ca4b5c9aec67f04aa0c6a965c07d010207623cbc67f25951ade35b8796a6b71a4c35244cf8c8a1232265c4cb0102133a9acc45308aa00ca9abc67f06a21a7218ec67f063912d633f92b6895f12d430e84aea6ab17343398659068a1a52341c6730d061c8c9a9c6730cae171434a5351847e15822a3c52f0a8d086629a853904314d3e35d87b10af51a2e345934d8af61f9c3fb87b08f1b1adc3c647878fd61e1a9a5c3e507c600ca9a4c3e107ba00ca9a3c5b704e94d163d587faa68714dc29c8032863b0d2c18e53418fde1dce3e28772a67f177c99ec7e90fd61efa99dd2b30f794ce63fb87bca66f16e497f53358b7e4cce3398694a663079410f532f85221782391d3230fe91ae635c87228e3f1c7c3d5c7dd0f551ece3d9857aa65b1f143da532b85560c2a994c24b05560c4a993c59f264b19c434144df88a2137a991c7f70fcd1c863e28720842f014410b46c38f761b0a990c36d07550b96020822f03ba081216dc2db0c2e0b9298fc0510462085a98ec6e126371f9437e531988ae138298bc0db03a54c5608381050c594c4e1568314a623187c31584aca37346bc11691b8a61f00fc0b28084a5ef15341e292f6a61b0774101530b85b608ec2b0530985be19241c8530180a64c02983c537071d4c168e883b923b14c0e8e983b323a14c061b883a8a5ff19fc1278598a5fb05b41e892faa5ef014497b52fb80a208cc04252f9845a0bfa974c3df0b310006114800d0002096c0f892e905254bde10d803107594bd61e08444a5e717c422352f180a60f1404252ef8a6a19ec330862ca5db02b405785b904e94bae1e785f10ac502b601e80aca5d31c9c381c7e50e054b9e117805103ba086a972c051046208723b2c7e30ec94b8e35d87e70d154b86188860b09b51ad60f7832b0d694b7e1e78084a57f4afc34587e70d761d0c3e4830b0aee183295fc5690ada183418587cd0fba1d1a3dbc34b25a51ad61be863f013a14b429f879f0d6a1c5c3b892bf0af20fd23bac7750af61adc3db52dd88ae19f427383e307554b6e3fb8742a5734ae46fe44438ce60aac32c831325821a5221ec43d00fa110a96cc42907ae0fca96bc62b09cd2b4656884e6a5ab49ac7ee83ed24dd4b4e33f824f06314afe2d792bea5a316dc13c52bb8a5a19042d492baa59f0ab417152cd813607ac13d52cb862e0c6430b85850d214b2633e83df09c94b1e33c85b507be1a4430a84e4a58b05d418952c38c7a16b41968684a5831fe43a2c7eb0e894afe04e8268a57b0aa418552bb83de14fa95cc5091af14ade22b84e6a56b15ec3fc87b38fd61eca959c7f70fe94ac63228690a55f1394315831aa55b1394568c45d08be00ca26fc4eb09bd1576125824915a1156e2ad80830ab9) (ReplayFast.packedGroup 6 0x35c06a91aaa96b023405f54b381c603648155243877a0ee492154b1806e00ec01c90aca00b00dc01d9004a95f4fe434354ada7ae12c29a2c65726a64d143e154ab8c3e18ac25854a98f221feaa53c1db03e152961378202a94739741628ecca9431a3432283910821527e021803d0829527619885ad0d11526e0b393dea9330ad418d549789760444225846ca92b03bc05a549382ba0502a48c0e90199523e37086eca91b0694818548b82220b2aa44c4291a5d521e3188686a90b0cc431d93ec8a7f169c29f54838d9e1b92a40c0bb20c936b625f84bb1b591dde3bb80a2a8ff091c145547d999210a465b547b8c9218b2a3cc079024151de0f5853ca8eb0f442b2547383de190429e547186461f22a37c63b0d0d51b632887cc8fa70cf412587d2a8d715b4342546983de0b22a33c5a50b5a2cda29fc37d0a7d2ffe5ff842918154f6615693d926255196332862ca8c716b499254618b9a2f1aa02c63d2809517e0ad813aa8bb0ab418d545ba68a4ee2a2cc6650aa1515e1568316a8ab095418c5453865e18f434354518f2219aa145c0bb0b9e0a2aa27c6c50fcd1bfe37f81d2a89b1b0436b544b810601fc26a544986da123aa23c63127a151162cb8278a88705840a0544181de105261ed441187a0c846825441865e0ca45fa543f84660872a1ec07b00fe0762a1dc35b062950e603c8446a86f05bc1865435855a0b7aa19c6630d3950c61ad869ca85f057409d542d8dc21af252cca590a1631baa15c07909a950a61a6941ea84f093c18a5425855a18b2a11c5a50c724c92a10c095019d507e1279312a83b094c12a9358a8370244056541983fa09d2a0bc7f90d664c92a0ac4b90ccd1c8e3918684a8270db41d4541182de4edaa07c5d50cc20f0c1e8854ea81b175433085550a9e08d42b2540b889e1222a04c13b004e033aa03c235042d50161978684a80718ec9e8540186fe1d5403353ff8fb64ff633393fb8ef21f5a9fcc6b30fb11a2e1eb868aa7ef057c09d53f582da13529f9c2410abd4fc631986688e571cac35f53ef8d7e1cac14a52dd8b4e4b729f6c5ad0d094fae35486d4a7d31bac35853e788d61e043d153d18b564c929dbc24b06521a149d8d373061d4eb607680cca73703dc0ec468b8ce2092c194868aa72713bc1c8536d847e157a994c29b05320212986c5ad0d054c2631a84c10ccd4bb635f872b052d4b8622b84e4a5bb0df429d52c5897e199a95fc0eb01994af625e866695a3010c98447f78ce24afa063c04d018d1fae1ec92e08fcb19f456847e380824c323eec03d25d91f6e32d936c8fab014c96e47d38cee4b12221c33b08851f4629793d08f9f061c9d647c98cee4af23e2c04727251f0e297939a8f7716cc9db47a78b664ec23cec3372651049e01e8126861f19dc187453b8a5a14ea089c0370225150e297854283ef00e40fb41f3807207ca0fac03903e907c601c81f0870300ec1c0437f80760dfa1c1c03b0705028e01a80a2813f00d404f40a1806a0282052c035014904be023812e825b011c0964131808e04c2095c0470255045e01b8116817b011405e40c1808a030205fc045017d031602280c48187011406142138092084a10ac049042908460248210823300dc08c4115806e04521cec04b07390e7e025839e8737012c1cd43a180960e8238ac7eb0e291dbe3f5876e8efb1fac3be47998fd61e72362c7f70d891de63fb87a68d5b1eec356475f8f761d7a387c7bb0e1d1c163dd87048d9f1eec36746d98f761b623b5c7bb0ef11da63dd876a8d571f54355475d8faa1d72386c7d50e191bbe3ea86ee8dc71f5437147578faa1da239dc7570e751cd63ab87348e371d5c38d47818f321e0237cc7990df11ed63e287b48f3f1f143e147918fba1f6a398c7dd0e611dfe3ee877e8ec71f743cf47558eaa1d8a3b6c7550ed91d4e3c887528e571e4439547118f221c42383c7910e0d1aa63f286a88eb71f943ad474f8fca1d3a353c7e30d4d1c263f187088c1b1f4c30647b98fa21832363c7cf0c191b163e4860c8af71ee42bd40678d8e019a35fc6c500cd1af635f80668d631af403340158d620052356c6ad00291abe35780148d571aac00a46a98d5200521fac37d0b4e18fc1fa809b04f607ac29f53e58b7a15162978544861719dc18543138cee0c4a186c67706190c4633b83108d1319c434444db8cea136a29ec52d0a7914fe296853e8d6b16bc35a53cd80a64f329e5c04d27954f0629b93c0a637013c98d536f809a4dba9cfc535273d4cc60289330a7c708bc10b52b18cf24ac2990c05326414d1e1279346a56f19f495b53198cfa4c62989c67f26254f86117930ca5ef08d497b52eb84824baa10dc0510435087e028821e875b014c1d643ab80a60eaa1d4c05307510ebe02983ae8d3b19ec34e421d80a20872101c0410405138e33e84e289c319f427044e78cfa139a272c67d09c9137e33e84dea58f13b496340b3807a02ca057c03d015d07a629c81e886eb14dc1ba4125807e0492090c03f0241047e01f811e8197013406540cf809a033a2aac5350aa904f6027813c827f013c09f4143809e050a0a0c04f0281033602680cc8193013406440b1807a02c205ac03d0169048e01f81228277013c09d53df807e049a2a9c5350aa5154629a85508a9f14d42a7420180820802104c041041108160208204840f)) (q (ReplayFast.packedGroup 6 0x61472655f7830e58a23a9d5f305aa0ae411c95f70a6a14e412c821b0d023aecb128f611dc63974024814f006e038c7aa9623076a1d4c35f562d803e01a405755f78b6e184c34895f72c5958c616a95f2ac133d842938f66abef014c2c885350a6e0f041d6951704f609e4020823901f257dcb048084ac5f01240228e2cac5b14d429b83ab07865882b15c08f019558a60c48e0eac4f56042ef56259dfe089477156239e6a061c1995621ac3e3acc2908eaeac3f14942918f58ac3b05b41e184d4ac371bc409656199d4a05e474355518b3a5542b0bc9db1b3205cc66c561582c64f7aaf4c15b2bd1584e36980bcabe714e4af95611804e02bab07c14902595836057960b804e047ab04c15f2c0f186c31385350a6e0eac25956059eba149c7b256038af2136ab00c5392bff08ec102480f8a6e11e41c8480b9016203c0424807900e202404255fd88060f1c1c754db879a536aafdc16527bd57e61e380f3080a111aa8bc0f32a2d57de0b68085047a08e413b55f581e610faaf9c239040957c623e949aabdf0f3c2fa95ed81f21112af5c5bf0c9e4cca66fc50519bd4d8e1e293628f071afc3a092f8898b0edc1b48469073e13143b48782a9e30584a7855e98206047aaf3c161094a0f0c2685363846a4d8aaf2c36d0721578e25484ab0c5957863708112abbf08cc10d55dd8206056c09f55db83ba0802aecc0f10159575e143920685670acc1298314abab058c08f515b8aaa501c2a74b81886210b45c050a9a2b63eec0bf90a8aba716e413d55d18c6614eaa20c0f72881573e2d8843b01de105aae6c5f706cd572e284850d14515726027804d0395571e9b295c2ab8b570418d55c3ab820c529b2c62b26c957062cb825304aa1f92adfc6592665196e32d9575aaea25b2adec5350cca51eaad4c48f08161232a3dc44f28f5566e3eb866a8fb714bc3ed465b8cb61a844b353ff82ba04f232dd59b2b52258c22b89610c3a55d44b6834d2ac621dc4b2896912be196c9ff559bab36258cad4d5a92b7713ec4b055b98ca612fcadbd3252b6b4fe433355b38f2256c62a18667072e12e425655a9ab5225942de895f2aea25b4ab1869f12d6167c216959eab5355d44b686632b5156be0168216ab5b56042ee53ff897e4ffaad5c6612b530d3443b53ff8b8214bc9ff55a782be0502ad2c7790fcd566eacd84e72b47165c18d55a18fde1e7c2ee559f8bba567699e9324ab37201c4049365a6ca139aaccc4570959565e25a85970629565627792b0ab2713ac95848018e9a2004999559187be4adaac7d5610a795636366809eab17558433355898cce4fec2a155878e5e1f62ac2d3330ae60c2a232c7310f221f3416584650cd5560e33495818f221f02389d34f0e251b1e3da86c685770aec362557f84760822abec2a70d89558eab195750d3e25b2abdc5bf2af3168421885dcaaef09241855563aac625aaabac50912bd55462df864f2aa24cca14dc27504f60a6c057557387be0f8c1c7557187120dd2ab7c61f05b955b62cf8688aad755643fe5569855a4b3c16e81650241559e3cc87bea987530c3fd55658a7a558433455638c6225a2ab0c7990fb151de9ce9476aabf4acc99947c78e361f1aaaec27d04f207f41288032aab70ca434455598f3e177a9ded3bd0a79555e31e83230d0955565b8955386762d7a9ecc67f27b1554699d85dcaa9f18ec992473ba772083c3d7873b05e552b60168027026a52b2aa6d3152a65552e06a819303a5552609f954782160424316554587361b763b686dc8eaf036405086cd0eae107c1cd554388fa54caaa0c4692a7f03f408b441b8afa162c20a44138836160c209553d881e10042cc553b8566094c18d553985fe54de3a086e6aa6b0ecc1b481152a220dfaa99c163024154c60c794d6aa5f036c01a814f02321b9436786c300060282a96c15f04660c12a95c18f019154a601a80df0d61128e2a484a30759549e06d8035008e03f435e86e12a4154962c28597082d548e0b480e926cd54860c28114aa3f03fc0bc8114aa030f442b041ed83da0e0a37ac76d0de92236234836906fd21de2ea869c90e7223443b833b10e51c06a808700aa3b158ca8dc07f09a5546607c8446aa2f101c22355158256004410855138afa162c20b55118eaa1ba2a87c16b09a52e9e5d384fb0a062e325d3cba709fa2e2aa86c08300f6111299fc59f267d542e2c1859704e954262db84098c8e1a421fdc3fb08121662a83c15301fa1274097447f88e611fc3165505880610faa81c2b1060954063848212a9ff101421f54fd81fa0452a7dc1e1040953e625284d2a9ef0b4c08f54f589461342368c06300be01940f887070dce1b44a79c1130016027aa76c06300be003400894eca9e3129409f54ef8a921582a76c09f29060452a75c0ff02fe0452a74c2ed03b60852a73c089017e0284a72d3850da9538e03c843ea9c3044ca47812ca9bf17c422254dd88fa0482a6dc4450def01e42694177820205dc09686ef0ded536623f8390a9af023c07380c8a9ab180430494d3a6664b06960830aa9a3024407980aea99f08dc102533fa67e4c92a66c2390405532e0cc8149296a040436b86ef025953260ed8215298f15042b0536780864d9aa62c4570961530e3c88668a98349fc29291c2a97f159c99954bd8d8a1f5aa5dc5211e4952e6080812aa96f) (q (ReplayFast.packedGroup 6 0x5840ae9239235211a40bc953507ce5aa23bbd23d044200b411392070436153491a802f045647847748eeb0a96551c17286492ce648cc1b482b90a82040c85f806500c203ec3bb923908d2045c36f876509320e7a3bbc02f0456478491e8ee91dd608840168227240e086c2a5954705ca1924b39923302061f8c12c854d246a42fc8b483d109a21ddcaf096b182f246a2af0c221092a578491496afad5e0c12af0c103217e0194030822101f600b4113822b240e478491e821b0a9a150491a836905ca0e7c15c95e10ecd4c76089931d03a51dde0108019010a1594b3380e901ee17647e59049246e107c3bb56af82be48f4b5782b9020642fc8b4810b044203ec01080191dd23bacb5f920704464784167866502825ac4b5a808503ae46a2b5fc2212b5d5af607480c8ad7703bc05656afa47a0ae408190bf00ca018411080fb004e5abc2b056b981924122b5bc36323515ad6030805d02f2044c37086fd2d67065c0e956b180ca018407d80272d5f01f41e283cf07a20f2c91a9237247248cc23481170dca1d7c44683e707da5ab60578fcaad57042c01682cf0409083611086eb0eca03ec016849d025e0e842a0820d0436481ab54c527246e48f42f8843cad4f064c8b456a586da0efc1c656a387921332b50c08b01415a7e1da839aad3b0904042569b8e821bcab4cc3c307515a5ea6b9048ad2b023c07380aead27127c1cd569184764bc2b47c103027d214622884e0909f21444278084ad1b0f34269568b844e088c91482d523c15a2600c802101095a1e0f082b6803f005c00f8084ad0b4c5409042cf85ae0b3c316553782a20afc97c953702315a0e1e680f7087d5a062058479071959fe025836928014bce1e792f2acfb0b3c102567b84821582091c12305a20b643165679833a583aa8fc14f2a3d59de04880930b3159d621081a1017d59ce1e58390abb708bcaed5671883e02fa3a7c0370e9d59be01b8153077a1d3ab36c1b929ad028e04483ed014524d649889350a2a2502b35c0e7015959a622784b6accf00f407780848eef0ee406c83ed01121ddc21b5665879a111ab31c3b306d20e6c1bf96618eb61d9ab2fc6310d0959761d8807d0eb222341f380aeacb71274096565981fe0b040895351844e4d42b2bc6bf0e820bfab2ac07d00f60e440188204aca700ac06554dd82ce5372b28c445087e593e2d88418ac9b02540655413877e504a96fc0f925bd592e01d83bb0d8559261e38403090a0e327bec08d01791f3e3e78f7d02fa3e0a3ccc53d0f321ea27b3c5231ecd591e06a94caa99f1644a6756459c8e3afc78182c51c9138ee06a8e3aaa630ec4a8b8e76a99f09ec9838278a74311f4b205393857e0544089535185d20bfa73bcf4b07723d823c1d3a11d991d4e16294a68ea317cc2ad474f8d860cce3728114853316dc2c882590d021d4c3c1963b26a20a6413a94cf1e22055479a8eff1d2603843a88e7727260ccc3a786fd2a96074ca988e3eac87023c064539385720afcaf48e5c8ea3055429a81010322074c37d86eb02560bb49738ee2853358ec3c194cf0ea658ec78882990ea14d46b1d87830ea616dc2c8827b04f208dc9a893931d0205ec70f563d808200f413d54cf9e6a4e4e0be8e92a6a33c443a8d63b0f061d4c12c86810c52164418d85391e6a3a4c3a882051d9a0af44b8835b06123cf23a8cf350c5214e430982b905ba0ccca5287511c561b3c782c0db1d87022c04f47838a6a3b0c3c193511e0a1e0a983c539299d1e0e2db86130d221e0c7618f590c521d4c16f859104ea58041728ebb06ba21ca7acc16708fa1352761c5b70c261a443c187530b2218a429c807d0102020c7618f5904f209d40578205004e537416f4f5987a23c12761c78307a2020c2db86130ea6164431485391d860b7c10282751e0b0d9475d4ec38b6e184c348878309de132c1e1861b0c4e590425b4e7da7260e3a3c1c5b70c261a443a987831cfa1a8c1b2963e9cfb164431485390a6e184c13c82750816588c98382df010608123c1c7530b6e184c31385910a6a14e4351869f0ab63b0c1b2835d04f209d407787832b2a123c0578163004e047c0ff821b10e73c443148591062a3cd477f8f3d1dc63a4c13f82e92c891e0e3148591062a16dc13a82790a6a156c3a986130d2214e473e82df040a0b9404182212a2e1e0c78885350ab6397429a855b057e3cd23c1c5350ab63d9cb1485350ab63c4429a855b02b23d2c77f8f3d1dc63d841dd827f10e60ba43c14e7d8b6e164413c80ef007a09d43a986130d2214d429c963d2c82058cb0a953305720084013821b010a02bc1d884071cee1644b128629062a3d64b218f031dca3b447828e7d04fe0bbcb22c30916b1590e0a680472c4a3d2c77f8ee32c863d823c1c0e50f053d660238f0b1eb23d1476f8ef90296590e072803b05da1e0a761c5350d463b0ab20c15b02060482b1fc5351d87156c75d4e479d86393415e8e469d870afc1608ec2ac7b01fc0ff93de9e473c8c2938f288ea71d4cb1dc5352c731a8c2ad5637880e02bab1ad635030e05f472056359c9a05e4740475386c61a8c3a9563381b6038c71254f38d821af436686e129e51d4e2db85910ea60d8413a5623890a102c1c947538b6e184c34887532c46101c21e5629806e00ec72856238b220d8413c475386c21d4aafbd5f71c3e) (ReplayFast.packedGroup 6 0x478485f923b07a20834893816109a908360a383d1006e03ec32591a901b6083408982c127ea48a2106c04707a2018407d802f0dbe1b9437586c3041a540c91a83b3076a48cc91b84030719083632591a909a21254b3c410ba17e042c106854d0deb3f2c0bf91688c9705ac26a454d804e008407780af04fa48e423496c3246509f61e881ec821742fc085820c826705e48b4410ba17e042c05c91e1026645a2139c2730b0a09f2099c133224e051c0308027004205fc7e5923b2cce03bc05680af080e5ad40b5816904b20f9c91b9233247248a492182c12a821b94382875f03e2004c1bf4133804245a40bc817f23523f2c0ae9666821701f41d883c5079e0f441e59235246e48e491981530266449c085820dad6245a2099c3d12472054c1e59233078a48d41b483cf246e0ec403e80fb004e127410687650dd65a7cb2d841f0de9042e01b8061004e45a40bf8fcb2cda02bc82483e7261502e685f803700c2009c01080b9224e45a43bb810b235205742a6864b026605fc7e5923b2cce03bcb3680af080e5ad41e2904907ce48dc919923526170364b3f464b82ba00bc2309673246611a42a59238826742fc05c91270a9a0b5c08591a902ba1ddc03080fb004e008400c81330e9e48cc068808525e20f3c91a92372a6a037c1f396ac8a9b3ba4775815302a248e491496ab0743129cb6042d7805a1532099c0b9224e042c8d4815d0eee42fc03080fb00423ba477582d726ce48d4068804b0e9d042e3bb80b9224e45a408590bf00c200b40178179026648cc1e59673071e192c230820507ce0ae4324952f2b523f2a099d0bf0172449c8b48179029e1ddc03080fb00420064016930b074248dc1e7808502c204cc91c84690a9a1d3c06d80d52d2e3f2a2a6c04b009248d42a69206874302e489380e30a4e48e40b083d107414c2e85f877700fa01e406895af246e0e842939238874342fc05c912722d205e40a7877700c203ec1d084610e9e134c02584a524690e8605c91271dd23bac3bb8109217e00dc030802d2bce134491a8495094e012cb5586b1040a4c2c20e87650a820e82ad7c0d100f201f48b48179029e018407d80ed209201143a7846108d2135491c47778172449c0178ee91dd60ec43bb923505ae48cc1dd92392a4312941d443798112061402f93850dc202841bc9520aa0f05ac07b9688aa0705ac8d4816d25ef03ec094819d2cf204ac24a92f727a553be03c830495a301e4b3380f71f960fb491b40b9817248d4094802d040a0ac456882df0c2a0432568c02d040a0f140178ee91dd615842a482cf08b60ea216bc3c5004e008400c802d005e59cc9ac820505621924a77862c817342fc0a38047006e018407d802700420064016802f0eee0b5c91c80b924660f2cb39838f08c24d6410282b90c92045c24695a90dca100c7e586c305b3037c91b40b9828e00dc016836905b21274023806101f6009c36f86e50eca1bac361839b2cb6034405c86f5831e5ae216bc7770dea42fc0a38047006e01840168ee91dd60f44325923306d2540c3588765040a2b4415882d7261615041cf84950995540e0948021003200b4068808502da085c9e94777876e0ecc91c864b24651bd685f8147006e1ddc91c864b2466127c37a54c7880e48ea37ac36907a2011c03080fb0042006409786f50de2150436180d1010a05ac8d480e32d8d1bd609786f5073d0b5e15883d1004e008400c802d2d520b5c2b093d728c92b4615883d11dd6192416f961d2d81192e1e8802d005e59cc10282b10c962b423bbc14701f600b401795070dda1b843bb92332ce6118410282b9022d1ddea8386ed0dc2051c16cd54105720812106c147008e018401383cf079648dc91995292cba3f2a030c0612452088411395af240d07b60b5966680c348f40108019005a009c16c935904423ba477581ed217e018491a83c50a9a481c11191e1040a53bc16741ed82365b3a030c02d0eee449c110806105725b3491c820d2466081418291e10102531c0f6420d84420f2cb669239060a01e40b491a90a4e48dc91d85f10806111a030c2d908c21ddc893806500c2088407d81170dbe1baca8192330c9648e4106850b2cb5192e1e58eeb02da192cb60561dab7a1582a81c2d90eee449c1108eeb2d9248e40b696c107a2192eb6685612a0656f216cc2d9217e48f432582b92c3a48d43bb9127005e59cc91996c9247205b42a5c3d109a90b6691e864b056208840168ee91dd6041c16c968b0c5a481c2a5821aad931274030954108d21b7c37287650ebe5b22b61c40b2475192e91e864b2c3a48d411096cd2d8648e2b67c16506095b0e3bb9127044200b40178ee91dd608148f08223240e086c2a0854b262a42fc0f696c2ad9b05b418241ed86d2019424e839f0ece1b843ad81ec8c97088491e83050102192c3518564acc30e7cb3083828a9b153410d56b7892a0ea2b0ed6b72c3a148c91c56cb8a4e48dc1e083a8ad930194110836907360e7c1bf854108525b1e2b083cf246d07b603280612a8211a40f656c582fe5a82b61d67324655b060b696bf87a2134ab5ac17f1f9603bcb57c40b015d5aa60b695e187a213423bbc2210eee48a40af96ae8fc703bc0574777820642fc8b48061044203ec016802f1dd23bac113822b240e478491e821b0a9a152c91a954705ca1924b3992330eee)))) (q (q (ReplayFast.packedGroup 6 0x414083916909460e349fa812d0de21bac05c9529261648ca9fac01900f6009ca9152f784da16621c6c0d92092037c7e5801900f658aa16bc01900f60e3406f80d905ad1d7e20e969e871b011c00c807b004e4fd437686f10dc2018405c9233003203ec017923d047609048f09229058259cc230811682ef0b04a538259015900868b48021246e05dc06d838d1f951d5e0ed82108e130fec057438d803201ec04194c7087d05de0109237008e052407d81912c1e1bc437686e10032020c030802f02ee48cc01d86c3076648d491e83ab0ab254320bbd23b0032020c01784032c920e3485f84612a3d0086023814901f60644b0786f100421bb49c280190106018401780e30a4e48e491d80b924665a0423c8fcb2a060e3205cc03b07721b0a010c01900f60184013802f02f205ec85f8fcb2476041408392f7015e48cc203803b246e038c25186c28033018407d802f0172040c8b49127008e1d7c8d4819102921d5c91b8021209203543849239003203cc7e5803502ee48d424f960f0de21b0c1d9952b246505de3af91a9017245a43ab92370e1248e400c80f31f9605ecaa080212092040c893802f2d6e023406a81490322532c27e81768e1355043af91a90042412406a8757246e02e40819127029245a40c8804700c203ec017952f246a48ecb2492332c961bc4384552f8ebe46a4010904901aa02e40819127029245a40c8804700c203ecb2d86f12c9654bc91955418ebe46a4010904901aa1d5c91b80b90206449c0a491690322011c03080fb07820f341e39235247248ccb2d964b0de100863ab923701da00847e594c72d29008605c8757246e006491c952f2466040c893875f235205248b48191008e018407d802f01b6592c378812d2cb61254b6592348033008400c8167079a0212a97c757246e02e4017952bac9248ea3abc7572479541e1e1808495a30234b384757805e02e4082810709461d7c8d480e30206449c0a491690322011c03080fb15a21ac43758757025a48d424a965b2472059cb5f4ad1817200b4017803b007248cc8f09673023608123abc3c501f602e48b48103224e1d7c8d4802f029206443ab44a387620ed491e92351dd23bac1dc83bd2466128c91c475f8172041c0828021005e3ba477581632a0e48dc56896892cce3f2c3af83b9077a0ed491e9233247248d4251d4d9094618b23afd1690206449c0749049034a022c01a80d1008e01843af92352ce21b5c91d86c1029a3d6491c475fa2d2040c89381a5006a011c03080fb005e549c91c814d0ebd549e7ac923a95a32b4491c83d124792b46a838ad0aa47063c0d296b8aa0f02e40b18021003203dc04283cf247902e605c923caa070f9cb5054c9835659c2a26c49924694fd63e2818f03665ae29e9c405015d4c2e7e592f7ad5e48ea568c521246d22360c781d88eef3f2ca6380ae8ebf1ac43abc6eb0e135adc09643a181da032a16cc42529690b5e3bb8fca841b03ccb1b410b81da032205cd0bf0042083405c814f02a646a413e92388173083416b810b0172478485f803700c203ec010801905b248e41e8827d23520e8404284d301a2039c0798495209248dcb5387090f8a449c2529169246a02341da944d2ce11c2637686e1022a153623084d487430f4403080fb005a05840b692290582044c36f8709042e481c9e994c885b3083416b810b217e018407d8019005e0b6408a86df0dca1c243af83a10a9a0f9cb6192330776592c446837f246a004c1e292f126c615849038541042a1d5c8d480d50eef58ac824475782ba05a49e9454da17e042c16b820d005e0b64b0883a180c203ec06880f32cde48da16cc46108d248cc91d83cb08160e32106d0bf02160b5c7e5820d0742153491c815305b203ec08a860f00c200bc3ab8ad10eee1d3c1db9243875248d23bbd6892472054c06d80d3235241240ae8777248648d216cc06101f60ec41e782d90e9d2b467e5820d021642fc1d0854d2472185c30a87572d1204d4086475781f6054c08a86e505ae018401780d12cde592c91b92330aca10ec1c7454d85ae018407d8021003200bc1e894d9246615348938147022a1b7c3758757010a134c06884950e9e0ee491b95072cf246a23abc14700c205aca8191a9246a0ecca93454d87a20b5c03080fb004200640b0808501a215343a783b329f248d22a6d169011600641e8802102c20214031814f02a246a4914950715a203a4b60923720921254252923506d21d5a1d0d0bf1dd23bac2a6814702a60544893923924520e84aa3454d9f96083408590bf01f6008400c802f022a153406880db01be034c8d4923720920f3ca8380852472057492192350a921dda921d1270dbe1bac07d80272a56596a3bbc021003200bca5683a88a9b3f2c106810b01f642fc16b8061005e1d3c1d8854d07ce490c1dd8776a48742fc0858fcb041a15341f382d701f601843a783b1022a1b7c375802f2472490c919838d08f248ea921c3b101f600bc7748eeb07660ee491a92370946541caa391a9224e4bdcb3c84952d811dde1c792328a9b03ec08a86e50d9e028404591688a9315241d5420d85ae042c05c91e1217e00dc03080fb004200bc230820d2472054c234923324760f2c1c683e7080648dc06f83bd0d861af4372938502260284160808924524124a91852723510836230810b0172) (ReplayFast.packedGroup 6 0x10401e8272adbb05bc0ba89f687d30fa42f052e98b624ba2b6dc665273d099e04e85af04cd02c607880b0adb343048b5817f1f995b5e86c8fe3030a4712b6ad14b0352442ab69c5af0f69404e809910d036640b2809c19d0342404ab68c18122995b3e127945ca6c317049b056cb841e1faaae0d5c126ca0c6ab64c3150b1a165c34e861d09cd1036862916f02fe3f4a1ffc3ff081a1662ab2c59d2ac93e360c381891f195b1e1ec84daad8759dc05756c1aace177ab5cc0f101695ade2be858b08215ad62e185dea2d33f2c0bd9168ad63433c8b9817f1fb50e9e02983a700655abe2c584e68ef31de43de413d82c204f2b56c44d09b55aae07c9512ad534c4498d84b68fd719442de854527f619a23c5c675089a1f2a2bdc3d90af61ed43a6878b0fd551de319859d2ad657ac14787fd28ee09d239cc3c50ac90bc612582ab041e0bc414487210e7155be307956ea8330934a0c56a7819e025418d569f820604f2ad3d5a70282056c16f56978b4a18e429e44e387be138a9a5c62b05624d2c273569389c2138c22f83e500655a2e22e83e309c95a060fe81e88feb1a149b987f4acff16cc1278274a987530caf553b5841e4ed49dc567d84821592ab5c5bf0b3a55acaf556758c8259aa692c5a70b3a3492389c291048e1c4c1335583ab06177a14dc029049a0a6ab38c09d06563eea3ccc59d0f324ee2a54c3452cd652a4af5471b865a091c14892c304c61c6c3f947238e464ccaaabd55726e651c2b37c2a9063e55dab35c2f92cbb195433452b58ce64ad2a93c59f2a4d0de60a78378acb70eccb3f412382ca048aa50c5b52941200632c8800a9930364a644cdf89fe337a262c153098952b603994acaa970554aa5545f8206517aa80c2412a0154761e8951c8e77197439d54d58ade5352a95c2ab2a5554a62ea9528ab7f16fcadf544d82a25132985c04f261559660a8965895a30364568564b81b259d2b1bc14d2cb5028e06c80a28ea7088c3a954e781a6539aa7ac3d129e958ae32893f0aa430584a90561d847653f2b09c16b2d190b661f082d8abcf08e4b3e54a78446529aae8c59d2ba1533e2bf94ce9e0b05ec78247db8b8e1f6aa52c237294952de06c94b6a9670394a5954678b3e519a3e8c6570fa11f160a387c48f87195c3e1479d8cee1e72093c163024d579606b82950e4b584c392495d8cb62572ae1c08f2cd556be1df95e4ab2b039cb15480f8792203a43bc66110ed55062da9594aa5f0f049e65321877e4c829f0c04127c1200619d8801265554ae124833b061554a6330915aa56b14bc95a9352aa4f505cadf53d385624f4a2b6c74d0fe61a1a2b3c5670ada534a9bbc23d26ed548e11b8200aa43129c09f550381e602d2a7ec3cb0ac1154e3328552a9f3020c040821729db00b409f53dd81d6032cb2693dca9b30f2c1ca54cb82b21b02a63c5b30bf10dfe01d875d0d8200241bf46d1a9da1b42a26c2c1023150962be858d04e94b7e11f92dea7eb100c23c96a4a7c703dc22353d3855e00ca9bec1dd27c54cf6076843e87df16ac1ec83eea61705749be52438cfe509291ac3d707dd48ce99e85e0a40f14dc29a86270c3612b4893c3c107552aae5558a910a1e2ac228ec51d1ac2145c6de451d8a3a144c6b646f780fa1bda775d3130c8e161434840c5818a104235fc5370721128e2ce853a88870d942fc438d8c56570a16cc0a90133094404c42d78222435a0bbc24b088503162dc80ad082500861dc8369083a5a4a00cc14729f9004e00c808300fe004c24a92430026513400984950945004e00c8013246a48f401092390a4248dc2f8950c80c300bca9040218042449c00c807f010653e2009c021224e006403f8083005e3ba47758013076e0ecc91c923329b2134c2539546802700640099207046a48f2009c04b003201ec01380132092032416b8021224e040c85f9169003201fc041806101f604e40dc91a902f248ec062874f08c2148c2669238818b46a400c807b004e038c06d93f5246d004e010912722d202341c6818f05b203548d481bb246210941438177018a004caa242d9831e0084893916900960b5c08190bf006e018436086d705b10e362128021224e012c16b8103217e00dc030817700260e6c3b286b101aa46a4a1e801882ef012c16b8021224e040c85f803722d2006403d8061004e4c2c1cd8369247a48cc11d824123c248a41c686c30d7e1b94383965902ee05fc7e5438d803201ec01380d901a60e32985c021224e45a4046804b05ae040c85f8037003201ec03080fb004e1d9c3b286a90d620da406c80d324660e3691b93d31f950b5e0109127020642fc00c815105ae48a2010c0210032020c24a807f071a490e269923889470064017808307510e3601084950032020c017849d2485041e044930a8043128c1c69239029a00848d4801901f6041c096818f2879041e3798711020e00848d48129003201fc03d8061298e41240ec81bd24620bac91e8235047617c490391e103b608542a0855aa98f02dc00c807b00fe07643bbc35d03950e361c69229029600848d4801900fe01ec04180fb03b2063c09691690dda1b8426a84610eee549c85f4777820e006403d802729d61dda9fad6371f954c2e06980a0820f48dc083814b094748a41c6c01905af090491e4107808e006403d806101f6009c01782d7217e)) (q (ReplayFast.packedGroup 6 0x57ac3ff86b70ff21d143fd87910ffa1dcc96e8d21180e305a96ec6330ccd2ff619d95eb29aa1fec3c8865505562ff4b3a8321182f1dec5ce4bfd97fa5e7c60b4d25a58e2e3c3518da1171e1a8c69286330a5a19541558677173e173412597390ffa1fec3da87cd07aa345622484e6980f168421897b70a5215e4bd14b8f980e191ca698d15171e4b72bdbc4310a5206241f94b8f867657ac3ff86b70ff21d14155976f0982344c5c785091389344e21684311a252e3e294850902fa1e745c752dd86760aacbb786550ef64ae62848b8e9a2b301c351864729a6130431a833b0caa0aac33b85091a2a35c4b7d844b25ba1a4c9a992b897f710c45fd4c078d46142460357b58a12272295cd2b911c2356c4719798a9ab27644ea979f135d301e19d82ab180e535419089c92ede2712603cc0b2ede301abd9c3c909215ec608e8084af5f0ddc24857ad8c66169c29e4ae5af5a2b941908950af5b0c7c1928978af574c8425957a9a642123abd3c6550c6215ca380c1db0e0207d2bcfc4312aa15b1e0b996c6ac0718d41559602af371734bcf457385560cec2b386850ae65e6abd2cfd7236205ec8b84b5586422d52a77c07b29dd5e8e0be8312af4319941d284acaea34adc2c185972a1609e40fe96952ea14b7631a87fd273a4b72bcfc5cb172d155e2ab86650ba20e942a756fb8a5a0df4b7d5717ab2a070a012c01d004a5c5a0bbc5cd02ed5e7628f8d6aa8ff0a44a3f53b186525d7c0b793b0af37159c391532b889a15ba2b9c7e70ae64b6c99557998cfa4d2ca32578f821e0b6abbac6352f1d519629a9464addb0c9413356e58ff21acca11560385f2044419082ca82eb0aac33a81752dca5bb4b01555f8212050a971d2e3061515bebba85690ade557c992558b8c6a0df4ac5570d8b3e19c431a9325289e1fbc3f6939d0f225c32a4fc5b1293d5b9e31a96e6af2f15f4a898419078e1112bcac58d0d395ab618c83170b1a5d022bac5750f0a5ab2bc9c07905451e1e3c3844d09b615d43c543e98b420a441f48264af2310e41c28410a89f14b4a279422af1f0be4153832f29155e360b481d8af1702ec82a5369868a4da2b9cc3452e755b2e17c96caae130f54273546588ae5192a6ac2f906760aac32786772e725354b84552b864a54aabb7d76f2bd55e2612488008e5b04dc0ea81c48d8b0444362872caf0f19543d587910a8a0ba4334577f8fde1fb43d687912efd5e16aa38142af07167c9929781ab4a4ee2bbfd70305d21512a35c7450d6651ac1855767a56e4c641ef84f8ab370ca4bb3975eaafb55f4acd577d865a1c8aa93c5bf2a4d5dee125934eac07580c189570d8c6a5c32ac5d58b2ba15de60929777856a0c5a396c72d05954b861ef84ed25c15b4e1eb96d28e3f1c7c1465597841e15129b2d3652b2d5dd633887cb0f9a1fe43f694beadcb0ce415581752dc94af631a844b25791c5e19e87c884c7167414894730e2e098abb9c2911dfd1e860f794730f420b32b9ec3492665534e2da973c897b194c25e477b867e173412594d2897b18d422584bd0d8a1deabb8c2912ad55dbe296864f0ce618d43fe87fb273a1e44b8687ccaedb4b6c3cd576ba866162c970534f8b9e0f5c9a7570f87b65c3abb4c58d04f152fea5f9324aecf1f9c95992db2b095d962d98278adef14bcb7b57638b8a151a3f4c327049216b43f45761a7621a1abafc3290d0d5d7631a844b097a194c79387cc8adb0c8c2b6575b8b3a1ed2bacc33d2aad5d5ea339324aeab184c9f082dcaea707843165751ae9e04e40e1574f8b2e0f8c1f2963d00655d36059809309c95d2e331862cae3b5c7495b574982f2435aba3c041007e0b8aba2c6350ec64b72b4fc15b2d3d4ad62e292b4ae87173439157418c3e1a72b9fc5ab2aad5cf62768690ae771734999555faabe1f9ab9cc7470ff65612a6ac57729a95cde05b828c8adb15b43e4573587921352b99c615096d5cc625884af08b20eaab97c52f07b65bdab64c3512d91527e03b8043007a01c4b28949eae5b062c7ce572b874e456ab94c42d254955f632a957cadeb17542a752bd8ca652f495e47758eea48d29f3c4c10c6a5bd49f3939d0c061f7c33357278cc612b29f3c63506fa4f9cb7a572581d2031ab13c5c32c4d5b9e22596e6ae47195462a546d8a5e51b2b90c7350fe55c7eb3b80b2ae3b4d2cb8dc58f0c594d2e157934aae334f4c3165717805600c41f187e4ae2b05fc7da571386fa48d2b88c3d70f691a2e2d585cf0d155c3e2e787b4adc705ccb71570d8cce118cae84afb90ee2bea387c05100a6155213bc59704ed0846108870f0de15c2632a9708ae170f641f95709854e11922a2c5bd0ca21512b83c6632b315c162b883f2ae07194433446af8e221aba9d5c02f00624eaab80c42b24695bfe1f283e327a600cc0fe82dcadfb043c23656fb88d61ee63c087b8adf3115c31656f78b8e4d3a95ec63525790c3e26d8579061d5bbe2e096eeadeb0df4ae856f3804e048295ec65325791f1e3e385e0a74f168c0f795650a7a18149d356f18b3a1772b77c42b0bb9559eab385dcaddb1d1c26d85750f991ce62a887390aa95bae09484b6ac4f1674b139674ad030abcb4056e98baa19842a856e7897a11b2b72c6770f121e3c3e6874d0aee0c4a232c63508c95b8e22683db09b55a061269680adc3160c2cb827aadbf) (q (ReplayFast.packedGroup 6 0x1e243c787cd0e9a15dc1884575863e2d222b4c9fd0d0215a422484610aea138427c83df1a2a15a22bac4c10aea118426589fd0d0215a4225844d09e6278419492849b87078c10f49fd8ad2112c2ba844d1b9e1a7c6dd84610892132c26086a113fa362c27c49fd89ca37341ef8d5f087a5ca22b4c6350caa0aac6e18dcf13fa15a49fc932493fb18d433b944f0f9a1fb4baf93250b3e1a844fe4dc3a79214b46e785750d3e3d8c6e153c98caa19dc15586350f96549a7b1cdcf279214b443b834f0a0e2ae26e7c5750c6a0bec7b1844b13da373cbaf83290fce4b6c9d48bae9b9f3d8c2258dcf0aea0bec3518dd49ec715d431a846105f6195415586772a563d8c26595872ebe0ca4bae87ecab0f18d4a278a029ec73d8ca9582fb29a7140c6c44f638d46373e7b1844b0aea0bec26089ed2b0e308c32a8dcf29a6580c69a958b1b89580e352958189da4af62da84089ec74af423084c10aea132c7b1852d05f634ec6fa8431087a3d5a7b1c4c10aea118426586a51ec613b4296952b05f6560295ec67705564af4a95558189f6376aa95c57505f6195415586770c6a1304a5e8dc4a9c30ce418954d3889a112c6de4e57a7f2508a3b8cab90a1635d22bac7711cae15d23b8c69f0ee152fe04e8b22a8572b2c2858d889adf0df46b7523586fa1fbc3b98d6e8ee315d43b88e5788c25d9a3b8c6a30ee21a92489c07d28551e2e55d850b1aed1dc62ba878b0ee2195417d84c12b0e4b844898c012b1630d2489c5750ee2195417d86471cae48d42d084310f0e244aa35c0b307ca4ada489c91312225e646f752359cae15d417d92e11a75395e2ba87710caa0bec26092e10b3a562c96e87df0f3e5ce468d4c3f866e2f3a3b8c2fb0ee237d23bac3d70ee91dc617d85750f161304ac38c3f0c8e534c6a0837d0b4e5d143b88d831adf10a491a4bb38b3a2ad696e95812e711e2e2ba846105f65d9c32a92e10982282c4de958b14051e1e2de94e08aeb1e1c35085750c6a118455a8e5709e61e2c6b78bb9155e0cdc0e7816f22ae0d748c1478b9cae2ad42ba87870c6a5584a5f878b066e2ee45d9977f2ebd1e2e31a8655055651ac12593fb0f163772a35c63517720ca4a359526a97f37845da94af86525d7c738d3732751395e34f87869adf0ca4baf87e725b650dc9d48a2e956b15d44f985750f0e1954155869f13ee5c344f7478b8652167c97145758f0e1a8422687870c6a19541558175156a15d434f878b2a552ad632a8635089a05d42608787092a118415586770d3e13ccb0194af1ade2ad42978f631272503c26a814502ce058472b94bf1ce1580e32a87870c6a11340ba869f0f1624fa3c3c2fb0f0e27e431a96030d4637a4194975f0fce4b6c9d48bbaa86f0aac19c9436ac070bec3c38de305f61e1cbb78ddaab0f18d432a82f92c06561c335576f89820bec3c386552ea3167496e87df0f3e35b4b9cc5c1085a1772b88c5bd0bb95c2619b8b568f0f195417d82ab0c6a5b9c0b987872a4d5bc627e8d82adcf13f44e7457582e6113433b975f0fda1f9c2ba87ccacd71e44984471f841e1c7c9dc53f9a7f24c22ad6d781284555861a78876a7f71954acb8d71a7f64c2255ad44f0f9a1fb4992859f156935be31a8655089a19dc155944f069e21dc6b8852f09fa35ba6b8c44d289e1f343f684fd264a167c6b8552b89fa2a3a3c5c65505560d3c43b863527921e2ca93c7d926115386ad69308a95f195417c8323295e19aa0bac33902e94ea615593a8a9ab13f46bb54bd8a5a52f496e54bf81fa5382185c24b06154d862d09360a65f170421696f097fb5584bd6436d86da0e3a467c42d265d1ffe21685e08adf10c42d085e085f70bec2b793c30ade0bec19d86550ffe19dc15587fb119e18cc32a852d0f9a11245fe8d8b87be139a467cbfd07be1fec3bf856f05f619541558a0117861dec0bb8181255e233c95b96e71b852ff63fd8655055619dc6c5852d0c661f342248bfc9b1715bc17d8d2497fb0bec2b78bfd05f615bc69285090ffa2e5cb8484329a4b14246ba4bfd8a1234623ffd79b266515bebd387ff065215bc284894a8adf5e9c19183290c620cec32a82ab17fa3494a5f97b5053a16cc6c5856f0a121434282859707ca09e44e0881712621f8cba854bf85560cec32a86311a4a0f7c2b7cd150add362e28489729a4b5e9c1948c0789fe305a3ebc7d90fae1acc95994be97fb18c419d9526971f176435248f78c921224246838b2f6123ce318952691e316acb8844338a5a169c21948cf9b4a275419497a68fff0c9cbd344338cee173412587b485f713fc17d436b8c6e59aa17ec1fd05350bee19d8b8f2bd61ff49ce82fd2a8211843ff836b2aa25744218803b119e0bea1b5c7ff17f90bf627f833b1a4a57ac3fc8745180e1ffc4e988f111e654ac59288f72a1213c41f38d9505f70cecaf587fd273a1fec32a82ab0cee14b4319956b29865544ae887cd01ca0bf417d843306d6500247bc33b2bd61fec3c888f69a4b13fc60387ff1a431a8c6cb4c078ffe301c5c74c178a12270a603c33b05565dbc27f8bfd8a12358a5c7c6a309fe1ffc2848d6691ef3654b3a8c148fff1ffc26fc4eb2562160c26f47ffa58e0cec69295eb0ffa1eb45c786a30caa0aaca6a8bfd0c8e1ffc25f88f72aa210b42188d0e91ef23dc47a8d8b173a565cbcc8d9e8fff) (ReplayFast.packedGroup 6 0x33b46d1c2fb1925368617d8ca498ef0bec63b4d9fa88e343a6bbccbf05f631926b9cccd05f631ca6b7c349068a24b26a5c6150c1e12b269bc32515fd349617d899499f7508c54e4cf18a1235720b7c16f0a0a13fc28486470c9235a4bb38d5c99ab14242868a8c998b14244e54c7b89fe27d21edc5a52a9d05be0b783db177b379c5d8c4fd1b0d0f6e0b783db1a862e761ef861509cd0f6e324816f1b6605d41ed85a528061fbc3b98d6f1b0d15ce193857296eb48ec82e828124392c9e5b3833b16f52a1e125970e8eeb0df42d3877482df1a840b743db82de191c1ed86a11c151dd6214877487b7191c1ed460585e60e5cb75416f82de1a4c50d4423a6aa321a1edc5091b090c462ce837d0c0a500a0b7c3db164e05d454385a50846183c6bf8b7502de2ef4665416f82ea16945ba862f02de141c6ae943310ee16ec188416f82de272a5bac62f066a0d346658b952822272a1edcb2707b62a32593ca8707b6142c560817515f316942359422952f2874a148a6c950f0f6c3238d850c8e142c5634605a6825c0228bd42302e9108e1ed8ac907df142c6c343db82ea191c1ed8e0b1c0a0d3c2ce8d8510ee2f446ff97390f821eac9dc8cac87b70f6c211864902ea145c1f7860513ab13f46bf4605869e05d42d294230fde4e743cf8604910703fc3b8c14f263918160ba86470c9218bc307869d0afa162c2dd853b0bba0ddc2138cfa8a2f16946cc8ddf1ad2553c235c42d0b8256821f7c1750b4a19241f78d991a6e35a491a954e87df19241f784fd1aa10fbe22681750c5e145c1be94230fde1fb43b9877f07de1484235451789fa345a211c3db1bce19246d9817528461fbc2118d0b0fce1e146c396e3141d108e0ba85a50ce214b430b834b062a2f4c122970f1b0d0f6e50d86150c1e2a1a188d4230fce4b6c3f7879f0f5a16945ca89cb1af64edc12583290622177c302827f27c905d62118c9b08462f0421189d51bb205d432c865d1bf237acab08ab70a2e35ca0bac423110633d412583370ee219246d189d51bb2113415586710c5e4cac0ba8df9156e0d3c3508d731be2173c1ed859f0d8e14bc43b8dea93ab108c4418cf505561dc431789d51bf2196419d959b13fd27562118bc10846185430789d5156e2a1e1a78a55ad5e1a724eac423110633d412583370ee218bc9d889fe9107108c3b886171782151c55b834313aa37e41a688831ae65a9cbc549d58846185c2a38ab70a3e35ca441d41f16720cc44ff47f58cb215ca211c4230c9231ec5ce87710c5e1fd46d382fb26aa33543fc86b313aa2a5c1a5941f1105275632484230fea369c28f8d4a9107518c59347f58c1e33cc21186490d4236843fa8a97069e108c3248c7b173a1dc431788772f06367a3fac64908462e7466a824b18f61a846d087710b3e18bc3fa832913a9108e44192b90845220e3b884230c9e220c3178a549107108c1a4833f068a108c2848617150e151c626478b878a08ec2b244239106108c3c58a690a1633123c5c883084615a45ba850b18d5108e21195610f15220e3c595ab08451e2e441969d06961e2a39cd37d03fe1ce2441d69d0fa3185c18b46958b9a092c19f83290d2a549a211cbb111061dc42118cf108462ec4441862f09821f44b4e87710b921944626833f26661fe4359952713191f4610787d12d39286e32386a48847185c2a38423143614345594a1b8ee2185c2a388830846193c3178a1b066a29563eb930888df00dc01d846e94371dc4317941f1436295457c83492619286e1a286830b5a143450d44238c2e108c2a3c34b062d108e5d888830ee2280c55d8c9f068637bc21196cf1679108e10785c90ca214bc33885ad048e52143f787210f5a1ed41468547084635da678cdef19e2193c2e6833f26661fe4359952713f52ec66f68bb1060e34926f6cbb10ad213043b8862f1b4a325a5d8c4c10ee218bc5d88da519ee2dda5d8cbb119ef183c679c34d177b5e549894bb18d4233ca5baca690ad22952441cbbd178a13fc5d888831102185c5b185692b8a2dd23e8c65127fa1f425decbbd0c5e1dc42608cf71b4b19442cf95b69a4b1a846798569193133de3508bbe8a8b167c2a295a526492f0e1e695ec8ee3191c3b886471a4a37ec6fb86491b4a33dc43b8ded0d4237cc5e193fb193933de1a88cf69a4b191c692575f81ca052cb2b4cf7993a15a467b569d993e15a467c559f8b82170c5cc4d01934215a44c54cff853a5d9267ec3cf2d39331e351843c96ef2ddc6808509198d2dde3508b768f970a9c32187ca99f713cc2084b7799f62ddc2cf869f19fd2dde34f8cff198e10b467e8b770c62567a5bbd75f19f6170c5bb575f96ee17343508d00aa2b078c10b46ef8dde1c34a8a575d811202f2baac18122cd5d1627e8c10a93f0f7ca4f572f804e01e408f57298a424952b86c5e92ced5c160788412adeb5c142ee5603ad2e4e569cc94229e0b4e5478255e781fa1d3aac5c3d90f691c061118700ab0f0f74bc8554b8c525d52a95c6752e5d549e31d975ea5d319f497454c9811a5322a56c06b295951ce0be954aa8cb19f4a32453f8c7e14faa27c6572ec54fe62d49472a7930784af3538980f615925fecbfd2c554cb62db92b09ec70c841928aea9b9f4ea49c495969a2b092c99693a893fb0ce451c478f879a10fa0bac44d02e91e2633096f48aef))))) (q (q (q (ReplayFast.packedGroup 6 0x142c664416f82ea05bc129842f02de094c260818d02ea191c0e883070ad231cc3ba86a12ac214644ec8bb28eeb15a42858a5c87b714b43ba41d1831a191c30781d119e6314a0e8c16f04a6063432383db03a21ed255ac6551ae24ee21edc16f0caa094c26083db031a05d4323859d0b862ad496e87df0f3e177c14892b914370d34a0f8b2093b3194432a8ca491f715a452c43db87b6063447d86a116c923ee0c6825302de183c2b48cf30d422de23f8cbb509fa2e4a324c64919111ed63508519995215a468243db84a605bc0ba864707b613042ce8b690a322e5a324c56919c9146632a8ab487b705bc0ba842f04a70f6c129818d0c921a8463e43db84a607440c6864907b614640ba85a50c5e0aac3da824b066e145c129818d0c921a844ec47b584a6063432486a1173d145e19492e287b71a8466b42538c9205d40e8851915f232fc317864902ea05bc28c8af90b4a063412994230fde1fb49ce87ad0f3e1e44ae892c50fe217742188b8307b6348cb31923484a7094c324864702ea05bc28c851715f21694338852d0b7213cca1187ef273a1e7cae883770fe21774213841107aa1ed41258b8884a718bc32481750a322be41298b888fe3170c5c44721adc2105228bc51902ea1694390846b0a2e1462390c51902de05d42d286490e420f9c5c48d9f0862170cad047218a3206340ba8649173a2e0c1ed8d232b5a316237cd3732765171e29688b90f7a5bba28cc6490c8e354c323864903a2336c0c6816f02ea142c54e8ba30496173c1a786a110ee36bc6d4859d2e72194428c87bd17661f6c2a1952b097236441cb97071b3514663d587c12e72354a145c6530732171cac442538d2a2c620e8ccf7031b074432485191902192428c81d1174a05bc0ba86490a32191c0e88db5268234ac4ef8a1b272a4ecc3f687910c5e195433482f50fde4e74b4b81eb0fce4b6c3d687210c2e184c9d493b919ba36ac2e882db1a52043c594824704a6151c0c68a9f051e0d0c1458d5484a7091c0ba86490a32191c0e88db513be286c9ca93b30fde1694338852d1b3a5c3c6aa418d8c2e192428c81d10c8e36d49a08d2b143605d4317816f13be4e549d987ef273a184cb4b81eb0ba234a459487f10df21fb43c888fb0c1e151c9ae92e9153e094c96281cf2656364c0c683a704ba004a9cac32906623374594829d2cfe4d5e0f59602a683192428c81d1268210a46aa52c58ca64b129a0c1750c5e192428c864703a236d49e887ef0ee616949a092d91aa94d06324864726820f9c9ab84f9272a17cc2fb92a8a72b492c2f89250a6af026c0b781750c5e192428c864703a236d49e887ef273a5eb40f5828f04ba09cc594534182ea192428c864703a236d46d894230fde16943cf96ef1aa94cfe2b4832716014cae2e8915aa63b061c80552d7878a0eaa91ac6510b92150a45cc6772ef51cfe0ef825683a3146432381d1285605bc0ba842f8c5e10ba337c4fd0a022a42237c6512b6110be26085a52a9e1fbc3f6939d0efe1e44b4b93090cde07ac30182f52f1e11b217fc5a5272a14ea0e8c175246a16940b7954f0fde4e74b4b862f09821fb43c8866f0efe199c301846d02a2195429d837b045611bc3f886b70a320ae417f873f18ea22e44cb86c3085e074429452358a32191c65886470a3205bc30b85690a8e343272bc569192937ae2b48c749a8b5bc46f14d29853a542c99b4d0f89fa31d253accab0ad2341a52bc9ed1497140c4e748d99a1a15a465847d186c20b6a27bc50b1ad90f6e32484f707b6558453a43db89ee05d43e8816f09820f6c3f6879111b2195496e48d9aac2292a27bc64909ee142c68744f78a1613dc0b78cb30ad2315a3e8c4f702de191c3248d29197615a463044f78c8e13dc30785191a8a17549ab8a7d0a16346227bc5192b562364b678b170fa229fc32486471a7226f427b833102e245ea46cc5192b56235c46c95c08d2b170c148933e8a33143434a8518949f0bec633469582de295c5278deb05f614244c2869516b937ae30b817514ae151ca1187e7256637ac9aa8509188d37de2848cc89bd7185c2a38da18a122dba52bc6170a8e191c52b85091999295e0b7864705f6142463948359b422dda28cc16f0a320bec2848a4c8a3337ac52b85190c1e572c19a8345106a292496b93132eee0acc2c6972b14a2146c5264df3867e28da6f5c6470a122a3c0b78a4f0a12193c0ba85a52a9e1f9c95993330b9a28a2551c5050a122a0a52bca4f02de295c6f5864f15464d4cb3587fa9bd7293c0b781750c8e37aa551c505154537ae3278dea94af293c0b7864f02ea191c52b8deb9cae29741a28a3694af191c52b8deb157d295e0ba8deb14ae37cc5194deb82de193c31786150c1e37aa6f8cc6905f6330a28cd23502ea37c428a85191bee508c986c7e7256629349aa8a289bef191c5474df1a46a191c6f8979d155d37c691a816f0c9e05d46fb8a531be22d826fbc175246a37dc6f98a2e9bef147c6fb8b8ca46b05bc91a82fb09fe142463452b98c8e333291ac7d12447142427f8cc29bf74acc9aa47d186961f4267dc20f2445293e284850d02ea191c32486171bf6293c2a38649197d293e67d87e7256628ac9aa8a4e9bf714240b782fb0c9231926fbc1751be75b949aa4df1adca37b62e6973c9bd74d149a983970ff612b43c894149bb3) (ReplayFast.packedGroup 6 0x391c3a88e679cce1ea664f8ab50b2218a42bf86130f514b8e9d18bea9ccf4d5c64f4e4782b6327c5e78cb126ae50ea5e7c15b156a18a42bf85350a72184c14c86a31602156c79e835b06ba50ec34894731e6a3bfc75d820305be097c0418f591c56545cb0447a984ea0b74580940517d51bee04695e485ef0924971428d837e0432129cbc503de2b4a0adc28d179e3c546fe8ab51e061ea430d86270c52184c17b8e6702b6094c16f945f0206063c0dd81bf26863a045c18e9f1c6a021c0aa80d5017a2dfc5dd86d302e61bec0e9415b82b62d5a17bcab51e0614d429c82ed05ed056e29a853902b60bde10f8ed482b72ad478182f7057214e41768e672c1e56fc03f815b040a391ab07c2b9156a3c0c0818e472c023cd2adfc13b031e06ec0df8e811d3e38d406a8f7d0da61bec0e9811f2c691ea602780510f514e5e9cb832f064234329cbca11064626aa2bad3971a1a15d4621543b956a50eaa39cab50a6a14e414c86a3040e156ca1dcf3d06b6513a5e7c28d17972f2c4b68bcf064a2b4a5e7c6290b220c6c5bf4bcb8c52164414c831b167f2f545bf832912d90e6614c8535051e0a745e28bd5179e16945e596c12d2d0a361468399167e37f467c95ad1a1937f62c8862906352cfe14685350b2218a418d8b768f53399c1768ed48df31644314943a873314d429c821f05321a8c2ad8ee31e7a083c1ad8b3f2ee637f2146cab50c5214d4309828d0df20a643518b3f2b7e37f42ad82dd0522561477f428d84960aac18385350a72087c55a85c9041e1cec9dc8ee31da23b5c3d487af06b60d741a987450d723b3c74a8ed5031e0c4c14680e1020251cc04686fb0da61bac05f960f07324b5c76d46f9855614d46f78e032cde1be418555bf8a6a37bc59f95bf187159be29a8329140d57f619b95df96ee083c5bf4ab58c5216441ac831506c2566c55a8ee31e6a3bfc79e827f16fe0c247494db5ab8a255a46cc8d91b69574629b95fcab3714d429c95dea74b14d429b83aaa67f5c245fc4f2399622fac1918c54956b14d412085910c52156c2b093a52a9e02041e883050d460d8c1ac83152cde57447918ab5267e566c0f596031bf25a2eb4e8da6a67f2d1c587933f1651574635186270a6a184c24782d52b365742b37d5c51e452ad629a8e031962382c5ea8ab51b6959ae6318d2b1a8615a465e55d196922cf459f8ad32b5a2c02ae5d5c51692255c1948b0eab8b57146868331135557161938325142156fe9fc976d2cdd56c61e895a5847e1d0aac2c53927c94e5eac29396ab3716442bf829d04e95616196832717f1553e29a824129f954aead4838ea75f4ebc721552787a21d0aa83c2310431513e2bf859104ea513c77f549980fa01ec3a14ecb9df63b2c12e8e28a90b0ddc247544f8c2618a416e8f111d9a3cd415e825b15d550ae202838ea82b14d429b84a50759504624093eaa80b0cb49d14f239e463a7a5e5c5c30b7a2f2aa01c23504314ff630d86270c52188430981bb27b54b5e29a853725ad4fae1e486bea7cb08dc10153d98b1e189c2bf85370c260f1c1e48417091a0e4a782cea51c463a1c06d814f1e094ede15f82c123f54ec61e6844484c7091c13153a5879e1d0a9cac16f2e8e4f629bcc0db029e06140e95373879a13529aec3cd26f14d363788130904f209c19588a2a6830cb4198880aa5d3130433544cf889e133a960c5ab0c624ae6ad093d0a51b18c46d252358cc6115c6fb51c980de01ac2694fd98baa19843874fc7ad165a4a703c32f13b10b3619794532e420b32702c0412d2101861e1806129e137ee7e38fd91b3f08cc10b4657855a151a0bac1750cae367a6fbc04f00a612da6cfcd9f1bee14245454df78a1a367e562850b1b05247e30f96a88caf195c0ba8d9f0696247a6cfc6571b3e5724ae38ddf8a1223826cfc34b0cad35fe9f580be8caf05d46fb8d068c0b195c1079355068a1ff43fd87ad0e6e1814a2741759afe0d3c0ba834d1aff35fc6cf4dcba596192a6d7c5212391367e6d58d9f0a16140c5524d9f9516141c6ad4d7f9a0636ac67085031991340eb64861f0c56295248fcd07123e2474ae34bcd815e02d42d99676842b0bb410a4ac180a6541a4eac0e929de0d9a48cc919068e0d1451a491996ce0d2452d4917922e2f346818d9f1581245e5e68d0313aa377c48c89172b8d34fe2db8690979b2f3470385091afd30ee31f96fa979b27546ef8919122e1a7c7028daf1b962c64ac88dab187634fc19a973f179936be2818d7e9b574adc2c594329b3f142c6bf4ac186962b026b8d321095d0a262e482889a530c9c124833f0b9a17ea362c675089a190c3624d238b5a5df267bc5ad06621a1266dd4550191335e2db9592997f04448794ca98b42170c14887c704cd31661e083ac973b05bc33e858f07ca5c625c1c67d2e36139a58cc16f0cfa115c331971c8fef14b4bad46898a5a16949a693b28ad71f9c34443f78c0e17f430086090fed0fc61fb856b07e11d0e29a85608bff37ec3f345fb8e8617ec2ff92c08bf74ccc2fd874295f30cecadf49d98b3e1a123dac6592b090a2619b93a9041e4e94144478b84820c123bac23b04051aae10182dc8c8f526409245558b56501228cc67d2df110be26084bb1ba5094e0b78041007e0b820e8d3e10aaa1e2c2a8418d8a4a4a3202cc6e30d560164089417594d6)) (q (ReplayFast.packedGroup 6 0x355e0ad861b0c4e14d499084b72722355a17fc63905fd398e7318499093639aa731cf51093e39ba728c12f1ca23adc40796209ca3574475b4e4782d6076271cc3bf2749388e07781d8994f189c29b8613079654acb394c59884210947a64b3fa9ca027a4a6c5f72a311c9e14195e48df3059cb4646e7ade602b21d6c47d09e50e662f8855a86bf101ca8142398c261a42097cf470472186c31386290c262e0c0978e2301e6101c11ec0b5053213d2097c239025e3944146809b1d0e08e40978e510c36189c2c8857f1e8a148c1af8ea5047a12c41b28f191dde09e40c1825f12990d7e24a84991e7e0d5629a853718b10a361e68f5884733d040978e510c36189c31486130a4a14847528f45170608e211ec163007e013c08193d5037203a40ec42398b1e15fc23e954309e613c40138299082a5104056412f847a04bcb0c85350a72087c1468eef04723c241ae8f3706aa043c31486131db209fc17482df16950a361b2823d2c3204ba11ec2391e12043c116822b1dde2ad4762412f847a3d0411c8f0902a20a3473480fd06aa044c372812f0e0a0e62097c0fd008e3d0411c8f0902a200dc29a85370dbe1b9437586c3076239dc1da8f3f075a125409782ed28063b62146c35f0dca08e478481511d0e03fc146811286bf08f47a0870506be0e6607286f91dde541c76c435f806e08f47a0835f04723c240a886c300923b6411c8f0907320b9476282c110190e6608786290a6a184c97382e086bf0ec41de83b5167e3d1211ec239047a3a1c07f82391e1205441aa81130dc21bf41af8ea5194e3bbc07096b286bf0d941cc8ec51d0e03fc11c8f0902a20d5408986e50d9e3bbc3738e2304ba0d7a373c6e72a06101c7a346e787323b1474380ff04723c240a8835502261b943828259294e3b64a018f4a87333a1c07f82391e1205441aa81130dce1d040878ab505ca3bbc76c92f905d20d7479b435f8116037404f435584723c24146c2bf1e3108f608786290c260b7a11cc23d1d4a0d549c28e870472388c0bf828d06be3bba146c0dd07323b0a11ece87029e08f211cce87051a0d7c7778239047b3c6407f83550dc2060408982b9058a57cc762423982d208f4079803d06aa1c0c0a981471e8a39a41e692fb26163b6411c8ec51e32096c3a9428d9d0e03fc1aa86e11d4a58640a78113057257cc76282c51e3108f61aa8703021e00dc31386290a7214dc393959b1db2012437c823d1dde08941b18ea5029e391c79b8e63050238e40268e67007a039c0478033051a0322733c3632b363b6411e8eef044a012439380371c460e647824e639cc61c9c9f74e47844a012413f8e6327dd0e6629c825904ba5334762423d9cce08f471c8ebd1c4602241aa87032b363b6437c80490e4e3d049c28037029e0e640c28ec5020e088c36086d71d7e067c7234ebf885202fa75ec539294a3b141aa86e11e320b1474380ff0302044c0a78e66847b0d54381959b1db21be4370804d047a3b141af8ea5029e3af401e808f268603ec78c82c5030e044a75ed59b1db20d5438186f9047a3b147118ebd1e3108f611e8355270a14e410194a504b2388c78c818b1d863a1a75ec2610ea51be67a0853901ca036406f8eef1c72388ca5286f91e323b1412c87528e4f0ec43934355ab360d52733c35f1d491c9e29a8e6686ab1c9c79b8ebd06aa3bba75ec7271e6e3afc0708ebc9d7f3b6411287271e6e3b6402480370a6a3afc35e83b12cf63d2a75fc14f1d7b0d5c7524e67acf639da723c3551e6d1c9e76c872704fe0d8477747279db21c9c1b08eef044a391c7a080e5052a398e29a85d90ab63d2a723c53525d63d2a653c7a91e952f2e07c85f708892cfea0a8f3e956b18a430982df260d1ea629a87508f330ec4ad28e768df3023caec4399ab0a3c6412c8189013d094e06a80e11c5d056e29c8b3f0732081c37c815b0a6a087c3d48ebd0f320c1c19b8253267d1ea629c8b3f0732081c37c815b156a0ba475f8bcb0a6a1be40ad83350b2218a418a95fc8f3314d429c821f167e0e6410386f902b60cd42c886291d7a0c5499f8ca703de2c3a1cccb3f0df2056c19a8ab50c5214d429c9427043e4cfc3d48b7f2bbe3b441758e630f320e6475e82bd1da91ea60ad86f9066e2cfc19a8629284e4cfc3d48bd50646329c9d987ed0f220dac5e94ca799f20cdc5e24bcb84a62d5a59fc5350a72087c2c8815b066a4c4c37c8b3f05d20bac7318ca707321e645e58ed48f333b3c37c815b066a2ad419b8343050629c471681b906cd0e660f587a90df2056c29a9585053a0e6419b8d0d16ee33e468386390f312cfe29a8539043e2ad4768859102b60cd498986f92bfa1ea459f8f02994f184c55a862905b91ea614c86f902b62ad429a87a90d46156caa58bcf9e220ba477147a98a720a6410386f902b62ad429a86a30ab63c441748ee32a0e513a37ccab50c52184c3d48ca705322c04ac286f905ba2f3c62a831f17d5329e65887a90df231546538cab053a2c04ac28327179d329e3d486f90a6a329c5b585c9193e32c42d2828f156a18a430985df0f821efc3b186b32d2e4ecc0f582dd1e452f3e64f8ab50c52184c16e92e28f5314d47238cb10f522f3c77f815b1dc609fc5b547a9a5ce1ea2723cbcf05321a8c5808cab1dfe0a445b54bcf8a6a399cb1c8cb082b7056c5e78cb10a6a) (q (ReplayFast.packedGroup 6 0x267e6928a0c91fb0b0486d48f789fa266a460c4f91b1613ca446c42508424a6211cc57f04712056203880f8c52184c30d8627170613d2365cefb01ae38f217fc61b0c4e12cc1e0960684a7058c0ec412f81b604bc12996330a2238aa129c2532b2a0bfa129c0d504a604bc2888e3e8d7f14d429b91268a230f3c2884253811e094a1c9c3690735094e06880ca84230844095412f81c2038c12986bf1dea023c1068efa8183223409786cb101e50441c983e727d6118406088151c52036c747951f29061e82446c0c10a4a04bc3658e6f101e3d7240ac12f0d9650444078e588f4305ecb5046e382f203fc3a746cb818204bc36595d12c3d1b2e3718f69073314d41cc40a58d9602923c1c24126cd1b8eb0280c08db719043d046bf81c2036c70c46ab8096012476d45f582aa3c2a10cc22104321e0a17fc0e31c75030617f80c11ed10ede0418202820f262417d899e8183394406082ff025e0d8c1b2861300861644314857f0a7214dc08384852c461afcb0a827901061aaa083c6290c260b7c0839645076e3972083c5910afe14e41028207287a041c13c43b79e6a3bfc2c8857f04ea3b34ae1825b1c56062c4a140c185fe030471f42ff818204bc1db82ff0a6e59cc2428e3c85ff04bc0608e51076e17d41e595a51c5e553c71885372ce6189c309848d1cfa0d7471b94031c5a09fc1748b6905fe2d8a2fac80f1c790ede09783cb0a6e0e3c72880430b1e15fc07483b70bea1b6c4078417020e590a36dc12f1ca20edc2fa83cb0a6e0e3cb39861b0b0e189c309848d09d21b6ca1e81bd0372399a36dc12f07961d0a2fac0e9009a0f2cad28537071e59cc2c785910afe058c2429367082e570c11d8274876f3944074812f0796537a11ec241261d041e29c8537009a023c01986270c5206e408640c1825e08f40608107025e0edc35f83c70a6a4c8429b96730be90ede29a812f26420edc62c45f59ec2107c7aa4443902a209417d8810876f04bc1db86272ba2184c2468443078e05ac29a93210c3612dc269455f8b520c9c991451381125792221c3c701ee39bcae8804f016e010c9ea950f0272144a1dbc12f1cde02dc02183b7009e040c9ea43b7825e504429a93212ba2398c2c7862709ca186c25984fd13c1041e29a9321084a3aa2060c23d018204bc29a9321025e041c1e585350ac208fc11a8ef11db60a044af41079c723d52060c23d025e110c06081071ec20edc29b83c7071e0f9ca73818f0abd0ede7378e2a8717051caf343578e221b6a083c3cb020e034c06b838b1cde144470c41078a6e0f2c1c783e706ae1b3436b81070716574407b8e6f0a2238641db80c3031e144a1dbc2812806385a1c5c53707960e2c1c743578a6e0f2c1c783e7008a0d5c0c794e7076e0e2e712840b0716205cb33823f046a257c77a82811db9157eae880f70a250d5e1ab895e876f39bc2f886e30a6e59cc23083cb0a6a157c9f982210476386c70a8039289a0edc70794111c4d144e1c581d886af0f2ca0183571dba0a04ad28ef486af500c1e58e6f0a220d5c01a8e1705023862288c5350a210d5e28980f72806011476782831dae0d5c768822d076e391c76f451381ee011414082870a2617d4776888d06ae3b92446c227076e391c77c43b7876e532a289c3cb0a6a4db41ae8eec818314d429b8eaf078e39bc1c78e1307ce022406980a10d921b4c0608ebb28063a541408e970a2317d49b64443847a110c0978eb70a6e271475d83cb1cfa0bfc4e64443847a04bc44680ef08860e2c1cb861b0b0e163c31384e5138614444e084b703b213fc0dd869d02b514462c7862709ca270c30d85871cd21444289815b126206ec34e44438a6e203cb11840b194e26b4213844308622722446c23d0b1e02dc213812f102e010c2bf93d5111a230420b8392918304bc1cb8587016e205c02193d5111a186c31386130c52203c4608e8d170612b44e189c1035a1444498815b27fa1a72460c12f101e0e5c30d8627095a12644e0488d872e186c3139411020612cc73189c08d632fbc607832715b50e4e31385370c260e4c1c783c9091908f6097823d1cf21ac475b85372c46390c0c08e9e8d6339e470981831d3d08f6097823d0d62223424286bf2c8202dc3bb92ca911b2234460818102fe387a460ce0f03063932446ce11025e1ac44468e4103163a02446c537090a59cc74946b1816e010c29a93210d6201bc1e583c927b24f5407d810301060d9410c962511ee3a3a221c5870afe110a358c38b0c4e163c27280b7008615fc29b838f082e03dc3589411088a0764350888d2616355a446c61b0c4e18a4310861300da4f549ed81392c251ac62bf858f0a6e0e3c20b80f70d7e0e2c29a93210c4e011405b80430c261234460806d04424f5407d810311ee3a347088e891cbe0edc01a80d3029a1ac4375888d2c6d23de0228f531c523d94739803501a60edc0d2814d27d258da460c6270afe163c29b838f082e03dc1c5853526421394021930b010a581c7478f531eca39cc24e8dfd11fa05cc460438b8086189c29b808100fe01ac03c816b0d7e0e3c47b86270c260e2c24681632d12047a11ec12f1cde14dc11e94112c463d742908f64847b08f47478e5903023cba11ec6290c26186c3138b83025e03bc205823c9cdf14dc1e3942a9cd70d7434e4e699ea6127c7394e678d3a) (ReplayFast.packedGroup 6 0x1fa61f582bb0c661fa4403829129522152403c07500e60c1401e8041113e21940f782f923d6097c7dc47e987d60aec9aa87fb0f220d14327956b113e0be49f847a78f360bec15d83450ef609a42db96df2c7a0a3c12787a72ad623123cdc2690f361fa42db8da48fd30aec2e6877b0c9e01d41f580770aca1fa403882a3100e22b401e80410c6616748f495831faa48f415e8e24900f0fac45747e987d622bc14796df05760a4442b479b80ea0fac03b85650c9e1dec15d803f00821e9c3cd828f05225b7c431885910aa18cc19f85cb29860af43e8c2bf21651e9e32783eb0576231c44f85cb0642207a3cdc64f0ef60aec3cd88c51136172c190881a8f3701d41f580770aca193c15d85cd007e18cc2ce956b0bbe560c19f87c111221d8c233853c8ef70fac15d85cd007e01042af8ed105b60bd43bd864f0f3622bc45688570c66167414895828f370fac15d834505f6231c42c977111891dee768855f0576173443388b111923a54bc4426984d239ba2fdc5b9082915ce16282c11fad0fae35182690bf615cc45183eb0ef607bc487477b84d21a8c2fd857300e6010403a83051c2e47aa2fdc2690d460fac01f8041124217ec451816f259e3a322fdc2690572209a2e5c2a90ef515ce15d83eb048e17341348ed11166200446543eb84d200f402086a30f7621a215dc3eb0575157e01f80410fa25b7a1f5c16f007e0104967887110ea0bec44342bb84d2222415d86a311090aee437826911122204339807300e201d403b85bf0b3a0aec43e83eb03de214c2db88070abe01c403b807500e6201c2db8e6310fe220429695412c7a21e4122824f0af621d22afc3212c7a093c43a43eb8abe1764134888900e200fc01e8041008601dc1f5954110f215cc7c090ad07da111c85745739102190415f9565110d0fae2ec804100ea01dc2b291fc857721bc440859d0b7e1764320803f007a010403a807707d6214c139828f110e159415d864f2b06119e15e88fc87d722040f782bb910216742ec86410a5a19cc01f8041008601d403b88870aca193cab2853d216648043cd8467057509de13b8414859300f4020824f2ba509a613485d90d024d6a134cddf0ae6172c134886f10a639cc44042698b9615cc134886310aa3aa49d987e725664d5442b42698ae609a444d92c30fce4acc9aa88ac84d301cc038807500ee4d0412385cd059219cc039807100ea01dc9d986890fde4e74134809d07d64aec4054269a7661f9c95993550fde1c6416482470b5609a40f7888e8ae7172c76885fb0ae6214a2fdc5cb05923b442d585cd0f4e218c4628247064e17ea3d3ced1120e18e43f487a70662204a3d3c6390fd24ecc3f392b326aa22a22e5c03d00821eea2afc64f110d119622884e68593119401e80410592157c73e85cb10f2224c42d885d067e1e9a42ec8d10b4a21e401e80412aae1e9e3d388ba8b97172c42f885d11f221822e5c5cb112e23e447a833f117a00f402087a6912f00f4020887d067e1e9c45f45cb8b96169446e45cb8b96225c44a8515113223e6274949e8b9718f447c94170b9523e632788f89cfb157c16488d3113e21942dc890b0b4a39f44428345115d39f64429557118e3696127963c8abf0b24483855e90c314544304907807a01043dd8ecf10ad157e1648ecf115d0b26232855f059123d643d851510fd17ee19f85fa8abf23d4768855f0ae7220443a88710c7215ca2afc5ad0d261734123855f255e22f49dd88c3864e17ea45ec8bd0a2a230a2afc8d10abe22ea47ac87d11ea18e476887e9117d0b262328ec31cfa23e46d292c3054e0be419687ed0fce1cc495982c926aa07bc44048f991f2241c46a4da58d26225c6d288929cfb18c431e88a088cb119476145cbae764ccc2e5887a88cb1194442891705f64d5446387fb1da21cc444f9775103d119632c86731cfa221c17d8875110e18ec039803d0082010c03a87a710a63b44182886f25860cb417c87ed08ca5142768c03f008205bc9674e7d9da24d543fc86b31cfa18eca318ece9da34d543fc8745068a1964a3887f90d664b0c01e80411da223243d388669da31fec3c8863b05f24ba2767c16f007e00f40208ecf05f64b3c42c87bb118d3b3e01e8041122e1eec43345738cb215ca762d2c327324aea1c5c04707153b0e28488aa9d7b05bcba344658e620be41538465059611a47834ea9865e2012752c32b10453a5619288229d1b232c17d88b29d13123c22884f49d0f0be415382c89cfb142444a4e7383de580a46ec50911b9241e038803d008601dc4728515120e13a41ef9651082539be28488e89b4b4abc6d24e69a1a20b1492d4e6388a200fc02186451cc5399e0f796709cc713ac2484e5f8d42246a728d0a11f6605fc8aa4e4d8352403a720d195058a46c271fc62b092138ee307861d092138e6315848e9c6f4544a4691109c63428cb8a91569c5f3e0c84d817b211138b633194c49c4b098442a4e1f8ca24c2270dc5a50b5a218a70cc6312b71385e45988a305f2248217bc5ad05ed2cfe04480d3167e5d72708c6332b11369645284ff11310efe2608da486db20f428d883a80af0efc1b6405580aa002400380050006015c162818b00b25632707c0950b3137f607683c12ca60eaa6c5c2810525355e0d58f7c994f01ec03f960b01593166a4d816f2d092d8e23a84830c59)))) (q (q (ReplayFast.packedGroup 6 0xfb42af40bf8366051c07e849f017e586a3f4c331065a25fa3e6c3292ec117fe2ff93d08f670ca4a1b47a18c86525a3cdc193202d1dee332870e8e5708943958d8a8ed3233445a82fb12451d360c0939285c305bc170471b8e36130425d8aa68e372a4c25f8a9a8833106420b83c701da1112047c08f0fc51b6628484fd15611b1e00b8cfc8c1b4b2c26944d982ce2d8c62c439b889a19642df833b0c1a1b1c3a684d9062502fe36c8769017e003c1cd46bb86d20ecc1c146958cfe0ab4ade466d8c6218ec6cc45df879a25322afc0db0f4114ee1dc929a88c7059c23a8c588893194c25f92dc87d71e441b542f1ad3604c216ec28305024882164d04f208a09fc83342c7854e0be42ef426982de0b7205dc16f05620b8a03bc14d025901d6620945d1a1501ce2db807184e609e40ef820480830d64a13403fa05a467414091a6807b05fcb2c401b80760fb41dc9400802f005c00d82a51d79006e05d801b0c7209a401f88b710e200f442b86950d4222ba01ec813007900fe01f80bb00e20c9c0204071808200fc01e80bb0652204c40240438afa163413d4041807e006c05d93b30fce4b6c02087ed0f2200f417a86392cb9010644393a9116100fe01f80bb2846006a01fc017058e22a44648655007a0bd405d801b0c721694296867102de00fc02187ef0fda4e743c887cd089214ec33684630972123c45f403d802e00fc02082da80370b1c462801704d201cc038803f007a006c020807500ee2204164937b2dbe085c45682db0f760a3c19b82f52cfa242cb7485c305e22422164c863059202ec1938881115a4ea43a687f30d0a18c448642c99c3602ea163ced1002d09de7fe90b5050e4302133c247064a099c35d93a88177157c13489271cbe157c44480bb051e0a44b6f88688177176403a80770aca157c44485c304d2249c00b801b00ea3b4446582171166092c19b96e9276a245200bc77b00e201dc22280bb04ee22142e7890b008600f400b877b11a6157c48d8671110a1e6cb0181ef10ca0b242dc88c7082a0c8c12583d50d1109de05d807100ee1dec22280170f36157c01e8041008617041638921110e235431e859f085a4c943f7879f121a178438d828f04ee219a163c2c70abe16742cf890e858f1e6c31b80bb0abe0a14b9c87c10f220dac459428588d64c9205dc77b0f36157c47488e111ca18f42cf93250fda1e441b588aa802f1e6c3bd855f002e23a443d88e10c7a16ac2e184312571005e3bd8017110a10ac2e0855f11124b044434017802e0a1200ec425248d005e21480710ef601d400e82a300ee0f9c220801701961e6c01e82c70522208c12e80bb1ef10b1e2d7824700e21dec03a801d0546173c1eb807707ce11043cd855f007e010477b90c323c63bcc16382c50f665b4c3df87ef0bc21a1448d4285803a1dec2af8865100e21a205dc03f007a006c0208f871f7e3f3c16082811bf5007605d8285066a108403880770ef60f9c22087e9002e032c01e801d008621dc1d583eb07da10747bb428590361dec05d855f123616ac3cd9557118e10843f4801700e2032c1a6803d008641841f68f7481771dec40d879b00e201dc1f38441002e032c01f88230176401c16290588177206c411877b0abe246c2d5879b0c7a19c4038807707ce110405d8845103e0a14413934f0fce4c92413c79b007e394c1628f20903f1dec2af891b0b5601c403b83e708821fa43cd9557118e0d4440f832f24dd208e3bd855f123616ac3cd863d0ce2173c038807707ce11043f4801701960104763903b017621149e887ef0fce23c445c8285118e0d448ff481b80e201dc3bd83e708821fa400b80cb0abe0104215880710363b1c764903b0176212c411834f23fd208e2d08283050a4d849a787bc90371e6c01f803d0082206c13990d506c20af4866481b8f360b141609255102700f4020836104e5201e2d0879b0c7a4c9421585a10b9e56823f4c79b0ef6157c134807100ee249c48e88ed0c7a167c222842d0fd2235c23593d08fd3157c13489270b3e222c2e1803d0082010c99387ef0f3e1784147829110d609de2dc82768f93165c20a47a78b3e5d6232ec3372aad0bc632e82f08f371e6c418850b11291e6e13488a50ef6227c4378071003601d403b8445112a10b4ab0821b113a158c913820f111d1dee134877b0d4224923bdc03d00821eec134877b0d4221ac2af8269124e0cb40398071008201d403b88b7060a0be48f581ef26f51dee13486a11149171e2ce85c68513092c14445df8c8251a22afc69f0abd15ee08884c121e5157e1348911124a18cc351891d0b3a222c2e1807500ee159401f855f114a15ec43596df051e0d842ef87c10ec614f4233c4671cd115ee038804100ea096414881ef054647a22afc2691222249431986a3123a167444585c3007e01042af82db10d60bd445b82910caa560a1f5c88d20da107483542bb8cea15ea134c2690f4e1e6c3bd88a10b6e58f412788c905760c8441142bb857609a43d3879b0b6e58f412788c9067e24341f589170b3a5b7c147877b114217343e495590e911e9e3cd886705760fac3d3879b0522245a3d3c77b0f3622843cd886707d61e6c486807100ea0a8c02081ef1d4a47823cdc77b07d60aec0398071007a010403a879b060a1e9c15187e91216218c44d829105f248a48ef82611f91) (ReplayFast.packedGroup 6 0x20146a08a0b06560b1c399877326d6360a131c6410a5a044c33a8263089a0e5426082f90caa55f21cac69f1761098e03a81ef02261a7c6d982f90caa1a8c1f441138d3e343a03ac69f168e1a7c580869f167a1a7c03a86a3168501d6b3a87df0f3e4cbc5914041a7f21e9439a82c7192900fe26f81130d4601d415c869f04c6093c2db87b70c8e1a4430b942700820d741ad934725a207ac17294d7007e280c5058a0f132e0be432a8804807f00fc08890092146431485d81cf050228e201fcdb319022a7c5d282f9039e00fa131c6a300ea1a7c13189df1b4e36c45948db30656209c17c8c8084c71a7c08986a300ea098c436889284c74b1c13184a3072a280a251c1110656027486c88cd1fc5098e4de8d3b1a822e1c195826287d320146d8411389d61a7c08984ed00ea1a8c6d983e919020be43db8a9f19022e941a189df039e34ac6d8843109460d641ae843d2365128e5d28a9f1a5636c421894551aaa033c21e948087d334ac6d8843113be2ca41958ba50597091c654411389da1a7c0898d3b00ea13ac1f482cb0a52044427682b90d3e1a8c48b84310946191c321832b168e1edc56481cf17a60d0c35a843d21bd1ad61ae843d213d190e21e90d48947091412784a28a531a7c65744a3968e128c5e942cb87d2044c26080750d3e1a8c35a8df50caa0be415381110c861684218866b0fbe1f643f087730f3e1cbc35b82cb0a520624b7a46b58d3e327a251c32b19510fa634f882b1165044e276869f022626f434f86a3072b282c9f38a0e822713b434f811318c6350c32a84c1072a1a8c6a043959766346a089c075022213b427582b90d3e0c1c1be8113049e1edc32386a311da073c47a8917086210f4873909f25960e52132d5670945044e03a86b50d461a7c27588f080eb137c474869f0e3210c42d083e918322e9408989df0b8601d40f5826516511c663518571860e05d21f4c4df0d3e23a421885a107d231045e98a0f0226170c03a81eb168e099604e824705221f1c13243e98d3e23a49f38a0300ea23a434f843109820fa44538aeb0ae214a40e788c9148d15c63ca877326d630421f4c8e909be1a7c9f3843109821a8c32b811303d623c404e83e90f2a14a40e78aba87d316843b987190f3e0fcc2b883e9178901d634f80752d9e30d203ac4df0d3e01d4b678c1880eb23a4351830700ea23d69f3817480eb093c34f830700e923c65948b3d16864f9c5a348ed95762a7c56493e7158923a634f815b11d223b42288cd70d4655042759593162e35046008eeb0b36195c4258d3b27c20d641ae835b137a29fc5c3864d1a86318c42981cf0b860a44319958328be466c176910a91db1a7c9638c011a5605bc32b82ad0d4629fc5c38d4118c6350c9fd8d3d28ca141c69a48e98d3e23a49638c0102270ab4134811306b25dda474c69f2a8213ac6008eeb055a0d6413447258b6a16dc39295030d1e4a02392c68f1fc51c2627595088ddf0204a1c42938476090417040598b4210c4b884009af661232003c5c50b7e5182000c25b0001001699f833b068a2d32000c0d704520a0c14980010e49000e0048007000a000c0c280592b1909b613482af042d0846079826d2cee1c2205ec1ab167d00362c1858b080259dc3f1400b844a1bbc36b80bd0016003410848e582ce1204b5140c38842030a3e6c3c12679182e155817306250c36305830c8eaf05cc3e646af80921abc3ab48e1ac2a52547c448dd83ae075404248d785225ad246ac6752b15234e1ee837491a3047c0168200919b02cc05a802728f10b3631e82cc8f731e84321844b0f7111061e38440919703c415148c9869622b2435c1a702960bac435969b25f11d4e3a982c50e0a1b9400d48c7843a087c04180310755005e00b935c918b005c58c48bf802e2e7245ec017158122ee00b8fc6916f005cb9548b5802e5e62459c0172b8122c600b9364915f005cb7f43a7802e0e9a456c0172b8d22ae00b934a9153005c98548a5802e4f4a451c01726ed0e3600b838c9143005c96f489f802e557244ec0172839226e00b93d69133005c9ea4897802e4ca244ac0172671124e00b84929127005c9564891802e4d22447c01726b1223600b93428fcb005c3f2488b802e4bea444c01725f9221e00b92f08067005c0194085802e0212442c25f04b63db2440c25f04b63efa43fcb0516420ca44a5487d964e0d1419f8c5090f7189cbd780c090f319ecba548758dee5992438c6270c3a188c30a978490df005c1e6937490d7052c095486981d6275202cc03700b11c7e3318cf28b93172438f47138b861c4a306c16b0c19219e0b38c5890cb0ab49ca46898ce21a22431c62b123d21862d3971290bf1674b77428b8c660a2a36dc675150d16a62d486da88c7188c231485d8c7a381a2a2c6310a89006e0a3801a8e9b03fc3a6439387660e4a02ac26100a91d5e111875690b70d4468148598b7e567a42bc0d32eb921562d8958690a705bca1a484b82de490a171c16f05c50b7e0b782de908b0a74b3f43e98af20fa2389c5a30e251e1e32887869063162cbcb48278c6e4e9a411c5bd2769207e0b795a69037190ca45456d8c7a15b2409c5832e9d201e33a970e900b18ccab247f38c6e52a21bfc03b2cb5044e0b795688143005c1e8823f2705006e07e8112801f0fb41bf86cd0142000c007801a8abf)) (q (ReplayFast.packedGroup 6 0x31ee27f803e98b310b462b4c358d3e305c4fc4c2d8302060c7bf4c1b9f5e38ba60cd0ff22a206648124193832606ac0ca81a7201d064e71b819303224052005c281001530060cb8be597ca06b47264be5a03606cc87b49bf9f9242f40bf9166817b45b491f920902fe0a1c05e4781a1d6439c3c090b8817f109405f499385f6282a1cdc569137d0e564e393b912bd07463fd86a303a20e544c882fb122d0e560e886a303d61eac1cd83948b3713f44e5439b8ff6074417d89930ffa166c4a985a3049219dc15289ff0a5a2f944dc92bd2b0213bc1cd4be58a5a16fcb6989ca932707443fd87ab2bd62be44c9439b93b627d431f839a8b371eac3fd81eb0d46166c0e8498d89fe27822cdc39505f627fc17d891715f21ff42db859b1372560463d459ba73a14fc4ed959318f50e564c8898d132657ac319859d277907460e8869f132d07460e8869f141d07465f2868f0b6e187c351857d03a216d42cd87fb0ad20b4c34f862b0c2e282c4ef83951406281c24886330b7a0ddc1324be58ff615a434f89df2b26268eb7389f88ff70ab44d189a90ff61a8c4d247fb855a26044d38655134626a43d5869f13561fec5f24b3b871200ca4d1c2ad13460ab43d58981167626acb728be58cb25cec4ae4b3b855a2cec4cd834f0a1624ba59dc95d055a187c4c088770d3a2ddc2e9820f134a15144d347ab855a0cd43d58981167626944ae834513561a7c4d48877134e2ddc5cec20f0a891fee3fe87fb0f3e1e44abd9309133255044ce4b3b8f560ab435089ab167314244cd47ab9672187c19a86a10c561a7c59d8b9d10ee1a742dd8be5130a264c4c8898f0c62167c32897390f821eacad94be5866e558c4b3895f12d225942cf97870f825ce25cecbb3066e2e725d9c9850a0626225d8c89108292e764af850312c10a162cf828496c713ec5acc50313852cfe2cf8e18967b26144c4850f1315258eadd89629677265419b896a96732ce419d833712d92ce64cb8b378a12261219cc339132d2cbe597833d0672256a597c92b066e24b2363c891266d05a60b480f70d8d230e12488c28f6b4b6c95982ab06761ed2595c5ad1a512c9ea2d93549643113c263848e802f013400b40bf81a602fa58dc1df04012c6620f94c90dba0e72562c03729e52b0607983c729fd2aae1e794de954703f4b3c4aa1aa8e4ffa549c16b09992a1e52c82f9122d2a1603f9792923b407c8a5819921f5246e48e85988e6b00a448d47338e661cd24fec1e50435275619b8996929b04a49df81910332409a493c92709fe14145954927966a13ec5974925866e0cfc63147358e6a2c3a491c0eb0109248696b84b2923f0cfcaa9491d83ce095c48dc027056d24560288235010924463cf8058921f078410348a79102229a486c5c30b8216f45c8490b89fe141460d4909985a13ec61142678522099a483c4310852272247ec34512b923e65fa833b17c923d6216897291e300145eb48ed80fa020c15148e9868a313a464d47d117f10c42168cb2914f47dc12e8fde910b09747f0486d910a40e412e8f7285770c9415d451d90da143428e486d9556141427f8aa08e6b2b3c1a28aec8e671ccc39a4827807600e401a8fbc900b1f1c62a834914911fd65bf8a27068e2d623f0c33b13f91f1e19f8337067a297a3d2c50d15451e8e9c8938c8f2b142427f850d15091e061d9872a8ec7032c0e142bb849216bc15d473596020cdc5694733867e0cec566471d8c7a0c8c3fa47198642172a389d1f524a60b0486946c5855e080a35bc6b7167a142458d46b78d421a7c59d8b390c625d5c3f7879f28ce2cdcb9c8b1a8d6b115c43c464787c622fa321d3212e4d1226316848906ee030224bc6530f561e44a368543092e199a020c32b161d00fe020834b0c8e00fc34f86428083515c02046478c8e010601f869f00825d1461646478cae191a337c4291b05191e34f866f0d46191c020803f0d3e379c69c8c2d1bc6195415685a117761adca848ddb0d6a2cd235bc03f0d3e010461686a31bc6168421882ad0d1e1adc2c6831a8d6f0ab455895a31776170c1a1815b25fe2cd414885e10f7a1c74a3f8d6c8d6b19ac3e088d68c8f191c34f86b509fa2a4235ac5010c8d19ae31987630f2214f433481eb05ea09a2323d5410d3e00fc6f38d9d0caa13043518de32ea2376a321cc950a02297a320c431085a346a2f1c24f25a114a6655843118c5128ea2a803287d3187c18b4395941610c44de41efa4aa49bc174921882270be432a866a80eb168421885e280831a7c020803f29aa376a020c0410d3e00fc5de404180821a7c03a81130d4632aa089c11303d61a7c4cb86410b3a14f43d187630f021f040f78c812a82318c5b5843104c7170c2ee41ef8d3e00fc64a8641089a04440f74075808201d40f5811283df1304236411383de4d1a03ac65505f22014020811300e907be1ad92d282271a7c35196f080eb195417c807503d600fc34f86a303dd01d601f869f108a4d1c6f1828f2c4e2eea020c03f0d3e01d40898ddb1bce27e4195804083df20146f1411380ea1a7c08982a703de37e417c86550d3e280c195839504c61a8c6fa439594060ae46d381110d8a392cafd8f0084c71a7caa08d3b08620b2c5e241ef822619d403a869f0a5a098caa086a303de350c507891707b20cac04e871317a507be32a82f903de) (q (ReplayFast.packedGroup 6 0xecc94e46cf8d9e41dc0a590989e0b10c45774bfb885a2fea781c5d90ab63b5276cc221043a369276aced9245e3b6476a4ef98bb258fa755c0e11d553bde75580e501ba3ec277ac525255139560cb819d2209003e98291af23a23edc88c8e55001d3b7e6008ede9c8b067489b46af9d5247622edc5db1d51076e72290c6807345648d29037239e466488c91d123a60404046828703b60bbc01c83690d5d14ee1da853a95472a8c8394ef38c2621ea778d24d254643c48c891d901c23b6402586cf0dc52ae655c925d227e0bb490f4c97993a325c9468c9a95732ae489782e922412ae617582ef24212ace17582ef2425067e55c8ab7251a2aca0c9c19f032538fe30b8e3e9d3317642ad88bf17023aa419e91cf034241a2746ce9920652c5601b803b21cd1d4e2ad821f0ea52b667468be48bb7176c45f8b81052210c458a975915b13bbe2ec855b117e436c849830921c93bb629b93aa9dd723b454284d29dcb068482f4edf834240a2746c1971d193b3e0238ece9da3068480647538342411c8059019207a1d4c82f4e8d833a440271bc0471da1064e71b8193203606c487b4e6d9cda3a3276ec19721f53a560a78e949cdb03947364ed9845208b476c91f2801f46e4230838b001e052c84c847d236d003e230838b0bb2003c21e909f08fa475a76bced724993b5676c8ed4921f243c1038edb8a7218b276cc2e51b493b5e1dc92449dab08ac8f44ed18096012488f4ecf809201148084ec9a60e08dcba982049c83390415f82c1232d3b1e1b3834f29ad3b0e9be82da9d7b010c34e4c198112592a367c151029e051c886411987720e0a04fc15502321b943678ff3013e02248394923809a248a0cfc1931832067c0cd900c9d6b1f845b54eb183fe0c0c16d4eab9d56036c0718fce9d573eac06f91aa9d173a2c81580d31f553aa6218842d14e53a9e0fd82e09d4b48ac175923e9d3306cc8894e9582aa052483c40e7809a039c042491d98022472746d4b729664132745c0db01aa3dc2588d0b5050e3ff21d3c3a706e9158e2188b10852705bc14992ef0ac539f684f907f0332401a737c59706e9242e866890b20fd39b606b90329cd3158c7ec80849cc719ec09f86992a8d398633292e68007053c08c86e5006e03841c586c3226e3e6412f800283a7053c0e94e5fa552149c9554cc380a2330a72ac0e101ca4762722c0e1210242cc87490ed029208a41bf4df581ae03747b54373a8260ea41b984909987229401981dd05c52a8e0cc819f2285242e84786f121bd21ae13f82831ff5111e07984468f8b058409f476baa2e57e41e6848e8de30404435443782a254e408c40b98cf219f405c890b1d6237d475c84f309ea118423e847907ce391475383b91546398466186f10a0213f421b46f1998602e44858eb11d7237d433e867909e611f47228aa31cc211e475383b909ea0f9c2308e550a1a142421bc7c52cc61bc4755876b00a60f0c9c7867b0cf2132435285d9092610dc0728e989cab19f433d867f0cf227e46778de906523a82551caa3198712549c74aa38172242c7588eb91bea19f433c84f308f23a9c27a83e708c2330c27e8aa2998702e44858eb11bea19f433d8cc31b7a1294755841d1ad9330e05c890b1d623ae46fa867d0cf213cc23c8ea709ea0f9c23085091547598c75584a5271d242e33e867b0cf2242c0a785230a4a330c7ad84f309ea118423c83e71e863a2c0bc80ff2a3e54d436f8f4f0dd638bc5518e6d094a278427f89ec9c5f141427d89f8921719f433c85230a4a330c7ad83ad1ca9242648589089c37134c26a849508c21f14a4780189c2f05842694cc38a4a3d7a05cd38f1c2e02e424a8cc30cfa19e479894bb1e56129478f841d09ea13cc1f3846108f2598c78d4e178cf619e435286251c5e188c30c8df71c2e0d9470d836305be19ec2ca85890b0219fc33c85f91cbe599c11d82750aea19f433f8e529cbf189416f867d0cf616542c0867f0cf209e42ba8e5389fe1424726cdf11ad138be05c836528be386c70b86230c3237dc1b1867b0c4a16242c0867903ae57a40428269047638ba70dc67b0b12160433c8e1b1c5f17e43524e1b8c4618641e883c5095902e605c86190c4612dc25883c31c2e19f433d85950b2616242c0867906ca386c27984f5117a11e420a86a50bf2156470283ab00561f7205cc6190c4612dc25883c31c2e1254661836506ba0d8c71780b90902135205cce751e1e3cec77e8f49008e052c11681b505d6039405c934c9c5f188c30c84b106ca12dc1e18e171bee19ec2c985890b02184433c86a509aa17e424893210ab20214ae780569c4b0f9c23096a49c3719f42c985810cf213cc27a84792881385e311861902ba05ac25844f78a0213da661c67d0cf619fc33c8cc309fa14246778de91c2e27e2661c67d0cfe386c27f8c6919860cec1ae8f389c3719ec33f8ccf0cf236244e78e1786523c92703c495072537ee2bf858f082937d62908eb48727107c56886dd0725377e7d9818322a90b4e0b782d30c5902c613780b09b4f369c916822923e1369e115822d23cd36966d28da7044a48526d3d22f1b4b089c116920c9b170afc16291ec9a7b544435d499f933e26a2695c0e72b8609343ee4d29856a218a3e7cc1b03121f3a5c4cd4d18ca3544acb8b889a07245c67ec431085a345a654c6650965) (ReplayFast.packedGroup 6 0x734a128365038e510c0e3819313fa00e42928e3a839b1b0c1378edb06ce2294037950e80230dc40ef84ef000610042dc86c30bb211ec23e84710ed611e423082590cf654f497f827104d60934008861f0d32198417196cd0bb20dc4361847b28ea077c27784e9000611f4238876b09720d9c0e6819f1e123c1c3c98c30833f07c421a8f41185e4a3461940118bb21b0ca3a94b109721a741ae83591cc60d3c76382db042e5ba47678da51e9214ec0088edf033e10d477840118d9e42947208e6d002110d62ce82db03e210d47a086330caa199c3ef87d90f5a1acc61887da83e3119c3e88f0a83bf000c1b886f7015e024c23884e703bd000e001887706e21bdc23c85d903e216e41ad8f51276210520f8c371000621dc238869f09ea0d6c7a884e683bf1a7c27a40438f9e306c616972d2105000e1b8847908fa176437b800306c20d6c357804305be187c34e93b10835010e35785b900060dc436184790086013c0b08f1b10de1c82021d4cf0d5e16e41b886c300060d6c2fd81df0dee11c423d847d04b212e43c08a010086574c122824d051e19ec2ec8f6d0f9e031c3a9892d03e224ac41189389403533c2dc835b0cf63b2434b8f6d0f9e4f740c9828a8f03000c1b894cf0d5e16e423c85d92a3a077c238847b08fa12e43c096e1178610523c0c5b90d3e19ec0f58ec90d2e3db49ee87808d5f0dc4001835b06c21a7c238847d09ea1abc16f861f14a91abe1b8869f09ea11c435796e109cd278e7c68fe5030a436a357c3710bb221d4a8e86c300060d6c2fd81df0dee11f425c8f1b1eda033474c928303261abc5d9828a8bf7093ca1393130c3e53ec75e400383be0dc437b869f08f21764a8e847108f611f433d84b91ec209cc7a781eb0bf60d3c73180030b72031c3c087cf13c6280472a9603158d1e065f2819f2c0645648e390a5030224fa001c5d906e25474230847d08e211e434f81df0bf60d6413992e71b4a1b0c33d847b0d323b6c15c8f611cc61b3c1a786f71dee096443a8eab1e92033429d8e370d7a1b847c48ee5017e4a0c3c08bb300053b967a58ee51d513e267c490a48bf73d441b3816d09a60f342fd84e709e92ece0c381891f0d077e1b886c30d3e1764a8e847d09720d94b09836306ba09cc7a781eb0d3a4b9c30f864d284e0b7c1028f1b03be09e42dc892f15724a0c5f08bb31f330c841978c52925f17646818adf1a251b0e041951a83e32cbc49740118d861af43728703022e004407e81f1220d3e26a9f91188e9f4c0c74d874f1c853e1611f89229f0306247d34f7fa38a3ed40c19156814b029498b4f7da22e47340d391569ef3278c500960314190b7616e82c89daf430c0c0916c817b02f486140bf9dae430c8268fcf248e02fc894427b8afe164413d4f779f62060c8a94e3b85b63c1c55c8a3a967f047caf480270ec5280656f86530ca227924f1ca0113c62cfc4ff4e3182de552270cd6e91c620ea264bcf4b15722cf21b8c3710906059cb4784810cf638ec37c96bf09a6503c7a1860d06c60d7470c95950df234fc2ec84b904e6104c7b081eb09b2193464b4e1982ce5a3c0e54c97992e2b7c68192a8992f325c6898e189edb0d3c0e24f618afe164413c44d982ce4c54a7b84d89c770dc40b383650df25afc7a14373a3ba3fdc0c4928886e3176437b93b11ec238eca07940d09a60dcca0983a900fe05bc015803106e208147af82729c77176437b93b12a3a38ec0b58f429c771764a8e8f610dee4ec426983c91c763db4aca8f4f0d3a3bd40de860c9edb134c1e48e3b1c7e17647b086f727623db4306836306ba0b7c0e5869d1e3650927b6c5d91ed93d867b0835b10ed3dce2ec86f727623db6a8e8f4287c30f840654f6b9e964aa27b0c6f70bb254741b293b11e853bd61a884131e963bd48ec4f5f818a02ba7add0d502f245da145c939126e24cc498828b12793b960d0931d1dc93d462c194449e9f15f4bb44e318062085a1a8ce312dae06240c38f8a83930d440e44e95a38e42940c58fb68d9f3a543674f4d84a2032a7a5c5d9120e10b44d64f4987860eba7a3c47f08253d160bf8fb09cc705847314f439dea477279fc1df040d2b7e2ce8adb8c66563c96e450f95be2b842878ada95c72b7c35b8ae715c60a2c56d4e199e864a425f3d1e124520b0485f443597ce2fa470c8bdc871736941c58da515723cfa1c5cbfb086a08241c54f43a4ce0bac8a34b5b88622d6a7a0c42d18192d465a98b4f0a1e2d42752cea522513bb6895925305de483a138c27125ed1e063c0900688e711cc776838e8717119c859838b22352f865f08bd917ae2f6c2e38b4a9e7f10dc87892672a6e4a0a79ccb4506462c2a21bd0c3246e48ac15f84369e6f0cdc39d40bda09a02f47e74f2bad0e4cc41214001a14a46bc8cc91cf238e40dc16280009e4b00cc44783749e3f2e04930922f0506414a784cf092522464418492829e370584269808329da081261bd595038d1f6e6078c370fb6308278cc5251c83390484a9099057a426a618d327284618c46184f079e323c1c86a82c123ed1d3e0a8874e9e333c1c15f82bd215d1f463e891f29e17119c8fe49d98b3e56844ec46e3829e1b8a4ecc63d13b13c266728ccd0a1e33b2783d1ef219a0b1492a46af9d1a1aba77bc037007600d47c24edb840a53ec76d4eab9d563bda29dc53b2546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be686c90cf057a42c2362ca270fc22892358c0f72cc916762ce85a30d6d1a5ebbb9457023d176e41182088a7740247bd817f204d078e01481e30fb9143e969941b0631136626c8197033a440a26cd1570352445a269cf9d03523e42241d6112a650dce1b992a088eb03dc9d8443789ea119427c4395a51a2a221c5c395130909ae1358e8a86e71094838418586e6423c0c2915286e70dcc0c2817b1f0d0dce7a2909e807300e4b6a428b85162f9a16ec8a505c50b2606f80e501b23dc2149d1912052107c8c5428b8d2e42f415e90a684d703846fa421983163e8a0f8c17f03023f8a0efc6c505b222920edc5b904f1003e925800f01ae41c2007c00f2495073611686fe833f07c44a6879b277d04f616e82c90ed6490204fd0ef1fe205fc8c7400fa28a499491290710013052c29d40038b0a1f22000c4cb0002059c001940f09a5000e00081672d1e000c00495c3001e11f47b9400f8c1a0d3c0e540018012000c37b80ad005600a4b4c95290bb2000c00486f7015a02d40159699013e103c7758027001e04f4306847900520f9c36195c308c219ec25c951d0406073414580010d3659dcb1a8eba8003064c00081db02f2061c8be400f8012000c37b80ad004e570c007409f8bb2002400186f729b602b401386c32b8651d41c5800f801e0d3c0b5813f0395003e3e281c28013000c0cf800908fa1b0c007887706b2208a007c19f03be1764a6d800f001211e4a21841b0d861bdc23e860d000612e4a8e882306b21a7430f82e3040600a4064804304d500262ec800f086e0dcc30f861d033e05bc00482930cc2077ca21860d0972086404f4437890211d21b9c00f033e000c2ec816f0cf61bdc361883127621a743e883590d89003e007816709a6503cb5f86f703be5a7c23e860d097203340e6809e843339548ee40bf9efe02fc7f1817b22f502fe0be8f80813f0dcc145400f833e000c007940f0d86134c0b68822801f176443a81df0c1a1bdca8e848308e2003c34f835909ea510c0218f4b086e027c9e584e6813f2a8c8ec400f84321764a8e86f71e9221d40ef860d033e0ae4230800328863bac0668eab0a1e3d2c21b800f017e4a0c8098e7d1fe6097c04f448384321764a8e887503be183477a42198dee176443a81df0c1a11e4a2183511e9610dc0668ad883bf08640ef848108fa11d637c84128433077c0b3847d0bb221d4b5f821906c60dcc7b54219869e176400186b103be0d3c0b384d3076201bc37b86c3117a5afc3c4847d0902176443a819f02de0ae4001836504325a3c2418269055e27f445d8e371b4a4a5c928914924d211d4175975e89071b0c23e867b097207ac101853909b2193449792a888eb4894925928f04fe2e9a0efc19f00061b0c0ef834f104605b4241861f08ea0b8a241c34f0cf61a740e285871c6111d6101802d2a4207120efc6c300060d8c411419f833e059cb5f848108fa1be420981df071718347a141df833e059c37b8b3f033e000c0b386c311a25afc23e88510bb221d423a8483023e0414977802d2bd20d8c1ae821b192e1e4c9028bfb24d20af4944419f8006067c1c585db2886077a2edc6c32d99077e2ec85db0086077a2edc6c328e9077e2ec86f727621b0c25c820903be0a2c72a85da8717067c2ec86f727621b0c1c58003069e1f3c0b080612d7e134c3c483c90412104c274813f005a0c14021821b167a23d4948922705d2499a47acf1911e91f3e1a7819f0389176e8ec8e4111e9143e4f18e94833f176437b93b10d861a7c1c58003097205aca87836306ca5afc1e4940f08260824274819f1e0e2d44287829124990e2e3e783590f9e0e2c37b85d910ea000c34f834f06b60d34a2180cd0bb6010c21b90131cfa3a3472282bf12fa25c419389428bb73aa42ed891c8f9f1b0cb6685d90716000c358ceeb06cd10de499850312610e2e36186f70bb221d4001867b097205aca87860d06c60d741b296bf117a503c34f838b03723c6c3e7843708f611c427a84e7027e08742c795470c9a24e47838be115c607bc45386b1003b0074826443790a210dc7a5896324963c1c1488942886f1e4c5fd8f1f276e3bba1c5d50f281e0ec436184b9071611c427a846109ce162c34e82091e06193449c8f0715c6229c75292371dae10da49ccbfb08ce24ba1c5c6c308c208741c58ff721ea062c944418582f206147d1492d84aa032a43dc57f0b1e1042411c6c505bd1f6e4488b3b1e491f4643d8f468f9f5ddc09f44a385665ddc25146c58d8a0b6a3c9d18f2502060c7f847818de248ea3b5c28724151d4e0c091568e43229416f46cfabba0712357d2e713fa09a234bcbe7058a0afc8ef45fb85be0b6c31482708a770bb400544358d3607121b8c2af05c109ae0e6828a843300ec01a8fee83e3253488140038006132a0efd40f1c321e220e6cedf17c900e60ce8edc80230d6434e400386e21b0c37b85d908f611f4238800308f212e40ef80a90b7213bc00885350b225474a98803906c60d8477c82752c6a07ac7bc4039ac52186c2c886290cf60b7c76d87dd2c8a0d941ad95072b2a0864b178e5d1d763c4479e814f025e2f3cb2b401183be16e41b8847108f619ec008858d0d2e18b401c8361279209d201cc3710006077c200847108f200442ea8f4906ea1764a8e86972b2a19ec23d862d0d3602a4361847d0ed6) (ReplayFast.packedGroup 6 0x2d721fbc32907ed363e93e849b226931de63b8d8e98b734c417d8c5a9f1b0cec32c8f8c9ae735cc6c24f9185f631ba7c6c2ab065215ae3da85670ad512f608884bc9f130cbc1948bee861f0cbc1948bf2861b05cc186830e91af565c3bc88d685cf5c0c1738496913b4c4c44e884a9f0f046c0864f838ef217727c0c7a31eff0d2c7bed5c911593dee1a5941e8aef19dc2bb44898c361222270d5e9091d104646084e087ff02d405683fb2a7a0ffc2d8809308211a2e297868a87ef0fdc3454f798c6256d4a434f7387f236923cbc34b0f2d3a7eb1a8e9e9ee3187caa44f6d8c4e186c7b64f6fa55e02bc04984649edb18a45c1400981ae0022233c46724e93dae06581ca9e8f45d4869817f1fb9119e8be925b247a44f48fe84670de13d167eb90c902fe45c27a0c67d0b06162c1ef96c29e63453c0d4910e9e473b248a881b521ed3c7e81781ad229d3c6e6a384c11ab91d3601b942d0e993c663098627290a03026fdc0c106ee37ea785c5db059e0822784c037006a3e0a244c6130c52189c2444f039aa212fc6a34d278c52561417141b19a4e06c22b9cf830ae63eea77cc5f70881347666c84bf19a106c668e84c11a61069e0d39067228206948c141a78362409c0d390169def43bc93282bf25013aa668184c1097e36342168d4688533aa42144a25944a28d277ac23b0bb506ae04681ab0e4d3bc62c1858b0bf13bbea9d831904aa1f6a775d4132602593a772c3cb122920161a188049dbf101c05c953c9dbb3d3ca634ed18b0a16342fc4ec9835206bc88840b1816209bc01495229a4f12fc25d8d269d8f07e40f444e389c63afe7b285231d6d3af645582de9d73087c09e4eb58bde0d9a755c4bb13d13a3674689da9d1705347454e8d897e27421fdc0f307f6540a745c1592219221674691f9110a48e26b7c28304fe410a5fac7ab05bd0feea0d83fa8f271e4c75c44e389c61e8a052c0db014925564d4897d063e25524a8c9a514120c9c4a84b2f81023aaa483cf4b120d0d061a3834113012576597895c95cb2b94584832b17e929d653a8916820f041c4f4495d92ba35bc7454eab80f21112753c32119993a8e7918f991d460cfc5a54ea5a72e2fe41948c429d473e645eb4c3d987a25e4504832313493a6603e93889d2b19043374e5f9cbe4772746ce8d1fa209848f24e8d84be096c7e042658b7a09923faceb50fe9322e6738d93191615a46e94e8b92820d0c4cb44e39126138c7204e85ae1a5762271c4e310a219f471d84e10c2a1874b4287531cfb2f842848a2a9cf714244e04e6d878e0f041ba41fb83f609a2652c5691949236646c8e0a9cc70cc456b4e5b864e253272ac327065a25c2692c9a91a4a28326f9d293251e149c8e64c3b987629bc1a48b7c98770d046f94b5592d62d545be444b889630ea217c42f1b26391625f84bb1b65390672085230a4a4a92720d1db0a42475a21cc43b0872021271dc08129c536c612680329b4b179c6d24a7594ea36c2718cac914e2297c2b48a9e9bb30c0c7184a2b9bb2283a512ca2b144a15a4513431d8b2218a418e4e3797aa4e1c68649939326245a718c2af1d4d264e4d28993132138be05487da9c33438c8c1817f1fd534966928a10920f241c4db4d418cca4caa337c66f1a813846708887d90fa09fc1418f6e90fb21f47ba4e1190d605fc5c3cb8704fe0a0c80e4b87a04a0a048b0486b90d642dc1409002924b2e1c4928cbc9bb337644ef4df5869607126ecc9ab0ad2265a6d2c5ed0b3106c60d581b12205066e1e883cd0bf106567be8195033606448c14195a20606548a04c979bca37646f44c33879a4cf2618c0c107663d5219ec33d0ad930be61785010a16359a617caad09fa2a2a53ccce9176a4ea464746dba766169436d87ee8a270a0c289481b854e206a214ca7908522a2a616cce90676323a00fc4c70992007a60dc58b0afa105c20d847909e530062cf92332ad92f9e0d6903097cb065c74947e18fc20d143fa4b19876a2c622c0c5810b2610525f0c9cf1396266c17d8984979f0f940654bc386d20ecc1cf4bb398022f940ce8ed0974f5d9c2794b51a56e13d259fd5c303952cf623c973496771bf49bc4ae3815e024c95b498d931a39ec0d78ea295b30a445874aa396c213fc5b5491b8c4a246a49acaa312691c8e31887229547140428689f88db31b643ca8a9094ab1944708476ba87e1daa3f0c3370fc1030e06c80c291af168c46b4223844653a20a3c1472a7d120e07784829403058c711400d8b260032231c61d08c5231691a88c481ab035475f472b80921caa31ac63329790efe31a83be93c716f496048b78cca22da457c16f115d22d60b788b4931b065c0d18e848f9f396c3e78eb892c70d241a087f492a7065c0d0902689ef1e5427b494d92a6251c17d89449273027c210853a926703dc222492f8c1e5cca48ec0ed276123d647a850909fe2e3247acbbb09fa2e62468c8d1139e13fc4e148d189fa14244fc48bb85d60ba4891487d85023f1229ed5670a7921d612e87328fa321f43e88d0b066e32ba3e8c87d17a5110e221882a8f9f05e474847c9abba070a3e2d52103851e6e3cd8e2f13d91e6e717898c8ea71e6c3a990a302fa42423a9c79b030e1d4a3cdd0d9238a05e48bd41d185b6074416f47939e6205f4748476ba6fa087c157826883cf5a1c15b81e704e9)) (q (ReplayFast.packedGroup 6 0x2de45cf856916c922165c28b65178e2efc17c8bfc8f730d3c6d547a1abd21d4a3bfc44f2f525c9a161c34f05860714af48c3700851caeaf495f109611bd609b8061167a3c92344d00102f2408a339d3df024a526ca5646038a4614848e042c3869e016416195610d3e36ac331869d0b1a0c6423f860309fa19267c48c0e8c070c3c615447f88fe13f46058c0d17de2d3c5ed8dcf181111fe5ef8bf3184a309c5a98dcf185111ce322954108e50b0e1ae80590cc621dc34e858d0b161a7c1b183650586013c09c95e903724adc18c8b5508fe13cc92c927321b248ec82e917b02220a0cb0b82f916bd11fe02c88770cc61a742c6831916aa075c33d864924b2180c23a84c711ba088423f8ef724e648ec82e917b1a060a0c0d582f916b511fe2c3858d2a265adc339847e8c93016422786630d3a163418c858b256e075c2c384f50c9211d423d8c1b10f219ce39a96870fb9192602c86630d3a162c95b84f5089e21dc2c6831916aa5c9c99088c70ab61924041950d0756106c92d802b0ce65aec93f9219162a416491b927704b205641dd86888c93016443b855b089e5c9c331869d0b1a0c645aa85870cf623741d883c124b6192478582590ce649fc90c8b1520b248dc0ac868981ae1caa339c521250d192678385210c83435c16091f885870d8c02c869f0cc61a742c6831903ae016439688770cc62d543209615058613cc22b8e2d096e190ea2588bc85874964939913b21b20bac08882c318ca31f41428c7e8c83198c43b844f2cd212c41e183ab00563daa301c44f0c86122a300d5d7209115ee5fd8bfe891b05fc86c43fd891a0ff4247400ba0a244ac005920e89db1bd485f40718b7201c225ed1c10a42470a236d72924ad117e140919e80b311b402c436b89fa36da089cdb909fa357202cc05902261a7c3d1411380b21a7c089836b1ba6044c1b58cf082270dac02c86010226304c6018509007e2f72089c0590d3e1804265836b00b212f46a38d5b0226330478d83210c0649fc2188d1109da117c2bd4603965e10f49ef84ed0af512f630084cb06d6016425e8603085a13b422f857b1b1912f630084cb06d6016425e84ed08be1e5c2bd8cd118ee364a25ec601087a12f4284842e897b0dac265927f064212f43db850919cd12f625e918c8c0710b4a44460189be01622fecc1517e615a45ef4249849219dcb7b456389fa309a25ec183030205f447091d486d7140c1b5446d8d4601621b5c0590d3e0dac23692af0f4511b602c836b0d461e8c66b84eb08a25d34282846c892f3ebc659446d887a346c6c18b230c8202747f8436b86d6125c23687a2892f304460685fd17dd11b602c846d09da117c24b84cb197e12f222fc12508be4b2225ec5051aa911b62368058892f12ec781446d88da141468d446d8d4610f4265846d1b0636b448b8d4f199219cc1908f27097911b62188505199e3914190927e86d70164282803e82270d2c02c977909960acc3db9455258e081c35180b3087a010c1b183651e0e3aa444285631639016623680590226300c6108c1f050a1a8460e411380b2044c2818c0e8227140c02c846d02261a846054113aac230247b18c0c80b311b402c8113092e0dac27e8dba86d70d3c35088771b9a37246e8885b191219241b592af0fbe2444699449788da01640898497069e1a8443b8dc7190a514c3f68791122e0be4b158dbe892f0cbc2e0842d13b1044e6af8d5d065e521c3f6879106d6319a02cc50308da044c02c84fb1ad501661a7885b0d4221dc6668d811afa361433b82a90a5e19442de86370f72125c6a987c1255e016468c411388da18f4a2987ed0f22044c3508fba8227514c3f687910c02514c3f6877f0f420d3c43b8113255e3544781928d1a99044e1a7887728a61fb43c8863d0c0612fc089928d18d9180ea2987ef0f3e345c02c8d7a8c0313ec6b484491ac511b6236860118061424611460188da140c2828c1088db3e642368d5f0a123752236cf991f0211b42848601198111b66b084fd1b7a1a249578dd328a61fb43c8877f0c7a10bc6c9811108da180c31d46899ac2339c69a83d7175e0cbc2e7824b0d1237127ccc50529a614147cc4fbb922e12fc0898c6e9f33140c31e94530fda1e446c384bf022631d2600c2911801233e2e088ce8a2f0cdc12582ab0a2d3d8e25f928c96ab0cbc61e832116aa3e646848fbb16ed2fc631b811297bb2fc42b48bdc9b2336446744e638652398a621c6a31a0d01067b1804097a32f445be47198e32334a5fbcb55065e0ca45a64ae9961a2ba45fb4b0d86560c841978b0c8fd3310c3f4832f15d5126624c849f22713efe059972f01693ef60e295e900853eee31b96ca983f18c431e8c1e9f7318c49934c4398860cac5a44bed86620cbc57044db997a32dc5f68c450fe62db215dc3d905760c9426d47198e322e6a7dac3252f113ece2b48c6e96272c4c17d8aee963f2c7c17d8af09caf395c6f34fb19b320bec63c4d9185f6323a303c6072d8d17f617d8bda89b717f426d46499ba219246c84da3a70238da574c321064a2ba2527cde51b4637a231dc6310ccd057e0af95488c1318ec3188cd88c03293c6ae4577a7722dda26dc6070c0218242bb84da97a32da417d8bd09f5f345c17d8c569f57193cb9d4f9d8ad22daa25ec2a9097937ae6c38deb1aa92e665cc8b9505f6) (q (ReplayFast.packedGroup 6 0x578c2eb8599049a3022220d41b0b3a5aec0148207024e175c23f96450b310e16601838509fa17f21c2cc4109fe30a215bc50909fe37c2154ca75085a090e6f58cce83cb0d740e582c300b21a94347868d002e02f40eb84f1167e02a406540bd8cf2113caa087e3292a00a4013809101264b4c14c82b7178d0266ad784ae80e7000c20a8315112a187c3158df680e30aa447a401786ba0d941b180592b92005c09c81e509e201c4a9d87b70632128c18b88951e7e163412a8459116e4cc42ad824311ba0e14736800280e30794278801703720d74ae4805902722264af482c30d4a1a3433c836506c6075403995212896192c59e854b094201841e6841b0c5a01c42a7933118462b9429e80bd0b4d01ce02c80170586079427881b90d4a1a34347835d06ca01cc1fc8403013211022cecb070b3a0c94575459d95ae2b74573856915a90266ae48139113219e496882d9049a079c04c889b2bc6234a220c017037257a41ae836506c60b0c2208ae50a7a5b6463f859d06562e8c567459d95c20a445a64441802e0b0c0dc835d2bd20d947a3873309da3d1c61188f526fa0aa6141886c817b26fc2d4407386ba005caf482c303ca307c03981b906ca0d8c29e82a904e64df45ed82770179079600b81b906ba572402c8139113257a416186a50d1a1a3c33c836506c6113caa084412a421ac423c80610c5a079418c8e6f0945079615b968703ce07942b18c2288830b0c352954100b2113c00b95e90d1a0d742478441062e015c988456389b63b5c783888115c1136e5b4857a8883075c16186a52a82005caf4868d00b2113c247844103720d741b28c1f04320964139937d0a5202f661080bc843314f4039c59d0a42169a00bc35d2b920b0c35281d703aa016410c84f1002e128c18b8b5f08b2187c97a84b6802f07540eb836306ba0864b0a84f103960b0c352836509b6512c00b854b00e6176c020846716d2158a26dc059095e4bd460f84db15ca01045b485a9885a300a2ced0e1030246021f0c3e1082914f6154873289b74b44ad7800285530c9419588f084330d740e581d7043224b418c421985861a941ae81d706ca072c10c8f4d25a1086615482c30d4a0d74ae48059098e2374aa086b12be212e41b18365008215ec5b48f470af62da42768e95119214f419d823b185a15cc7824041969e086426d80408a7b340c2bd8e9516d2193c2338c2d03d6167456d8d128a53172c2bd44db969e0cac10c42a980b20d941ae82c30d4a072caa0844f016e1a3425784b1072e1f3430f864d0cca0c5c65f810f2baa00bc016855b05524b441398245043e07ac26d92750a7a14a42d3d17f03063f9a29ec00726661ff43fc87ad0e8a14f419085a705f6182c61445a78f862f8a29ed34516ed14a62ad85290a7a169c1908b5719f630e22d3cb770b922dfa29ec52124e1136e016821f06c60d94161855b06ba1f442d48007110a2ae494184db16960cfc5eb44db8c6e0c8426d8c4d189e169c29e4885910a001447c843117b12216016821f17ba0c8426d843111d222125eec01317ba0be47764bdd9546148413f921a8b530b0c2d48ab9250631541908bea8b5324942948431187e341a154c059089e12c433284af05861a942ad95410f9a0d8c1ae82070756020c10d8cd10b5215ec1548b6924e916a61ae836315724a0c5ee84ff17bd0aa6681857b11920bec5b482a9185a344c2d48f04985b13fc6164cd19d2a2ae464f8c6317d6399c5804cbf80b2113c25886652f5212ba63fc321064a2b8263bc733183e0cc45744c65884210748254c2b82a205548504bf987724a7a5f9c3bb25392efe5df923895d72fcc5fc4ae195d613fc5704c27a37645d40bc90d2984b12540c781c300c214941c94bf389fe2fca25ec4bd0a4e5302611c4ed1843384447a4099839604e404c8032983f2d3c2908c1da2f23f840bf90d698270ef41dc927898230124022903e981f5d248bc4bdb8fa200142fe84fd17b53026019889b11a5301658a85638ac6300a485cbeb0a122f6a10cc219169d158e216856284333b5c48581810431300e60884ff18092ffe94888a70e652ff616186a497f73a0c750817b1c412fbe07692f497bb0c841958aec963b495489b9237163a41622e5cd031d2a172c4644bc78b3218b433285d68b97193c19085cb05f62e065c08b648017494c776800b09861f42583c32b00830c8402084ff160d2efe92b913920b6002490d4baf82f63f823f8d0fd204600248af42bf86421fc415f8baf05f2312c27e8c46975f421c0be9098857f061c15f96d096d30c841958b688fe3245c2168cca84ef0c843f88ba305164df413b82bf2ea92e8e5d1937d170e06044354ba397460a0c15ecd8b21560af48654ba397460afc15e8ff8974740840c08ffe973f41548998009242d2c46141903e937f0cac1908b6904e64df43f88e112db226fc15f8b108fe31fc42168b6e96d32b942168b0496bf550418c83170006187c3158b3d2b5e12ca5a7d17721aa05fc7ef45738ae609748544b15962a2d3a5adc181212d2d565aa8f7702fa06247d14b559fbe45dc0bd91c08727453c81791bd072646fa0f1c1dd03c52d4e3209256840308ec1004b4f9eb6470258ec00924312c5658a817d030e423a58ad1530302427a161c6a1058527669db90d88ac7158c605491197462da42b48b7c91c3) (ReplayFast.packedGroup 6 0x10ee0ac815121ad0e4e09c804f089e56a4590952111ba3cac316438f80460e161ae826a85ff00dc01d900521ba06ac846429b81ae039482c412582a2049214ac02306ba57a4135d5950395049e26187d12259008e01195e9038a0a6c01195f12bd2016400b86a3174e113c09385f10bd609ac27a872b095e19941e287d484d757a422781c32be257a439584af0cca07ba093c359004657a414d95f1071e005c351834b03ba02f40938059174e121c242844f1daa09ac27a92b7097a070a135c0bd07262fec2ec85b10552179c21d83f905fe0e146d2891b0c5a19946e1964d104e09ac76786c1238e1ca48b48297052a21b41408fc302f6457a1c9c3bb24f50e3e14d80170d4601641c784f51ea24ada1c7c017053601643518ba7004612141c785f1002e16cc7a88414871f005c01180590d462e9c242829b002e0aa421d95e919fe09443b1429b830a008a0f2c603298107860f19406830b57a4b8b40238086061402c92b707ca0f8cac88017004617ac3518ba7089e079423997172c5a11ec09c952100662e0c0f0829a830b061402141f984fe2a8a0c2c017004617c402c86a309ea06145d3844f0bca17ac23c847b080207e41e884c90156245405487b72b2a13240e1804f0272133c04281e7049a3b1a0fcc0170d460164ae181c706962c540ee8e9f1236070c74f8495031e04e40309521072618b472781791d05061600b80230be207940c285250a4239420f2c02303ca1edc00b85f10919079600b85f10d46570c0e3834b03ba0792011c043002e1a8c02c84b309220e3c00b86a300b213cc27a84c9098e101c20080a901563b4406587dd004602140fc81c3099f04e437a44918922010a25ec3e507423bc2248c0170d46016424884b388ae4adc4608f6f01e63bc2248c38f0f6e005c35184f5080e005c246c6a305860afc0f2c60303c90e3e021838f002e1a8c02c95c308e6071c27984f5069611e42038b1503ba30921c7c38f008511d609c88b6871f01641c78473ab2251aa1c7c0170d46016427984f5089e101cad48ed10c2e2c5418d81dd03ca149c8e343859e7e243c30d8da4857f3a942848098855316c4778841480af1fa49e184ff17d9005e00b805900ae4c6210cc50918dd015e02b821904ef0d6c1b28fbc843309dc00b8059256e564402b82c31efe07541b1835d1ea20864af886a509d6152ca2585db087a14a45ff8ed7169d086600b8059256e015c13b8f5106ba3dfcac8843d05861a9427596150432307a13bc05704ee57c4021427780b2005cac8843d00ae082615f8b54824b052c83d410d800a242a02bc01700b2015c077809fa56e163c7a040999f123a9c324405780b2005c16186a525c25a5402b95e90385015e00b805905861a949708f7f087a14a458a4017824a005c0b1811f06ba075c01395e91ed5010622d82b50219005e04c8017024a0b0c352835d06ca0d8c0eb805908ea027c104844f098e550499692b10c8a02d42c28491071e015c0189669040e187c18a80410ac65ac44ec857a8413027c092809908ea005c16186a506ba0d941b181d703aa016426a854b28960f0c49786911a7e16d405a82090f2e158c233409f824a026423a801705861a9433c836300b204e40dc80612a4212843cb809f098e19142398490813f0e1477b81bf0551026602c801705861a94267809f00b209dc04c409f80b2005c16186a5024a075c246835d091609dc23f86911a7e16142da80b50632027c26d8c1e84ef016400b82c30d4a04940eb848d06ba0d941b181b90f2e0e1413b8ef6891b10f497a85b51a961a4213bc2770a424a1223fc60f0c2a12c2223cfe3091a45ea1b9d259219e06048b94125802e0b0c02c812508fe02fc1b9949b088e1a921b9c0f32bd24bd4597811f004e116c0568373096511fe00b875286e7183c69f86a4824b005c09280bf0ea657a41ad95950381049600b80bf002e0b0c3a986a5088e04949ef802f005a009c040807f00f202bc1b980ac888f55049968fbe86e734fc1028446837f06fc1b94447aa1652820dfc41d084241ba00bc2c300b2005c0df86a50d1a111c02c80432bd257c40e18bef095d111e2038447041a57e427886ef004e047c59042a9855213fc72641bf837e005c0218b552be20afe25e85250a42377a0dfc017037e0d6c61b41bf97fa005c29e81bf06b205b40e396952a82512c18241bf8a7a005c23f83672e2e57c400b82c300b204dc0df8b3d162a301415f8c248a7b005cb8b853d06b2005c23f82c32bd22c5460282bf097915062ed820700f600a4056453d802e30da262c521235911fe1a5836729de143a16bc2d717e64a9a220d42705450ef65ad914a85af0ef45fc41efa6420f8420a807d2799079660791c283bb2ba45868e62824f055c74540bda3862ebc8bc401785860d94352868f002e02f4203844729a20834a81808304ea00a410240bd802e0d740eb850f002e0164161835d0d4a1a3c34680bd09e2100420581270cf20d941b181d7092a079402781390372110429a85410cca11fc05481e72bc618b444d84a1049a09d41c281dd03de09dc76b8ba311e907be26281ef09820b5a0f7c53d09fe0aa40f78c808a7b36743278718898b1f44869927124d61314936447f824e5aec01487350c5a081c2508385160e11b678385210c8211b2220c04f0cf2110414c80a903ce)))) (q (q (ReplayFast.packedGroup 6 0x89c77140a79ec207fcb168085014e22322a0c25b04be385229ec0c106ee03fc371874e8a53053c0aa8e488a27541c35540dd825e3a5c06e8e1289db14e4a6644e1825e3abc0728e96897712ec2fa8eb289b70f3416144cf8c36189c490418983123aca261d37f1b464e2a25ec5050a12236a25dc15902ae3a6a0c4ce2703123ca2259ce9f2c6a39e40c08e4288e711cc8be44918d4613e2206ca8d081a2932246c0f3080e2f3223fc325066229ba239cfa903124562236c86d0e65119e037806d0e850dc69be8371042d10fe68e84bb0982338a142c631050910ee14f8438881b298c17d8a90880305bc7b842578e7e0dc412b43f988fa132a1c9c15507250bc617892f8871f0ee4b2b432b865629120bdc38f05d60ba47c990f902f644221c7c38f05da3f148d0817b22c10ef60c18fb6803f007cbd243938296056488a438fa2223e5c0bd90fe870b0e1432a865915910e1652d864f14bd0dceafb93af1c250c3e197833114250c16040808306090bfe344902e85af2a1c5204235846a5452164c32f065228f2161c4072be904ce09983bd02fa061c8424133a35204cc85f42bf80f601fcb0642a989ea38bc27940bd817a377c0c4817d1f490a6e2798f192a7909f6077978c84ef28947188345067e29220a6c14d0c01093645e84b0843b395c6774201849e506a005c00b1dda44cc176921683f3113c23f9449095d079e28484ff1ad1078656c8b7e83570a04832419b97322dba092c5d104fa516202ccb7511e9008e0148216802f008c3954005802e001414e836506b6071cae1827680173bb417582e92239001600b86a30016016498c8004822f2dac2848b5c821b2acc45d913080e7496491d905d1fc608b4289407197a22f52002c00b0586016408b81d706ba001418c858d00e601c40dc812680e30c6412a8f6a800b043408b835d06c6002c00b85d9031e061400295e903723864206853b045a06ac39380891f4d0016005811706c604340c2835d002e0b0c0028071024a3f8c939937d0f7621d48fd4185a4b245cc0c18fda824b0014038913b24e6487417581f880e33a9427f8070821b002c09295e9022e0d8c1b981b906ba005c2ec82c3000a0afc086937d024f04f447a4125870a045a002d241000a48ea08bc00b022e1e840e241178016024c0c28752821b41748bd92731b4e06aa049c35d017d01c61878c9680af115c25784b10cca1f52011c44f0ce5007e011801f1f59008e0be81891f3d007e0c1914c8017005c02c86a3004607540eb800b003e13d427c845700ae17942f58235122a3b94443819b2b3212bc30784e080af005c351801f09ea016401181d700164adc778843f0106155c10e401f8016008c00b8059003e179411a827d0439007e00f80170046002c02c86a300ae0b943dd9591037257a41ae82c30126179c03981dd24ea01c427640938b623b442fc83191836077460f407180e21cca02bc059002e1a8c5d3800b0046075c0ea8057046a245444384c7095d015e011836300b2005c3518ba700160b9400f87bb06ba075c0ea80570bce01cc0ee81cb0196009c08f846680e754ecbbb8319043e095445b40579da20aa418c848503ba119a005c057003e008c1ae8363002e1a8c1618059001613d47bf80732bd24adc7a881dd1dea13b47a387330ae60432039c05906ba004e0eb92b7179e072a005c059002e008c02b85e504fa17ac2f8801f06ba1a8c16181e10016013c09c95e903722e9cac8801303ba308a009c07326423bba005c059002e1a8c5d3844f0046007c02b85f10bca09f40f085eb06ba0d8c0eb81d50bb20b0c0c7824d03ce002c08b83e080172c74049873300161214a7e957f09da3d14110886d03561fc2005c2c901263b3c00584ed1e8a3c24708822d024a1fc49f781ab0772415a005c09305923b3caf895d5177e304c0168013024e08040a6800b104e08b49f7427d8cca155c387855911b909360f081dd03cf0c5c18c861f00062cf4bd541e18f7633fcb0e8002829b09fc5884117967a35c202bc01700b25b6c01186a3174e113c08b85e70bda015c0dc8dfd095e12dc30c861b18660fe470783a080af045c02c80170d462e9cb6d802306ba075c02b84f5256e072cb41843f2a5e57a41e38b210c1e566202bc059003e008c1ae82c32b220534af48c23002e1a8c16180570f6e0afa0a6c7770045045e02c80170d462e9c011801f06ba0b0c76e8ef11da24adc18c84f503ba0aa4242847918ee3d1a049d253173e48c2002c7d1000a3a8a00fc02303ae005c3518059003e2b8c27a401f802e008c0eb80590d46024c08b838f0bca06e4af4840b0bd62e9c227835d0a1e176416182bf03c25aeca0d814d003e088476f8e811e2a38d40d58ee883c3016416180170d46008c5d381d706ba143c04981170bca0e3c02781392bd210040f082bf0372102cac885eb06c602a40f3888d053609f437a823b049a07a214dc1e1089e123c308827111ea11b40868295a42e48c4106c28120a9053678c848f0c2259da002c2f90009049e0ac814d024d024e106840701262d4208bc29500b2005c3518ba7089e118401181d706ba143c1b185d905863bc495b84f50b62102c2fc85890b0e1744aca838f1db20e4c307847b095a0b5c46382bf1822496c91e82ff053610ec35e93ef25da1b845c3886b04b203fc08b854108d9) (ReplayFast.packedGroup 6 0xffe00883fe8a8b004444e454380223b7a169c01105a515060088e8487f700441fd453d8022369229cc0112d8514de008971e8a6b0044aa44271802209c2295c0110d8d14a60088aa08a33004435a421180220842006c0110019144e008887888c7004423145118022219a276c011179913860088518899f00449ee44bb8022212a259c0112d090b3e00882ce824700440914489802251ea233c0112a8d10ae008954c873f0044a9e40c78022031a1ccc01126290dfe008859886f716b42d58b1684f309e44ed42e585ca245a1b4c369073d0dce4c182fb13710d5619d88fc857705cc15d432b86520cc4585430f861e0cac50f430f800a0c3a19cc1712dba33b217bc33105ed0c7672a89470646250a17bc329142d0b9e684832516890b966c88de2855320d4701429b9be235b214cc631264e1fb43c886710b7a0b9c2a2428d9a7210ac6b6427b99865a0213cc98705f62672130c0c9176508e62de85428343068417f422b8d26258a113cf31032e067487e415b82b63c8c0ce90fe8347068c79142078f8e29220efc1df035e068c0db901a83bf077c5f3915083bf065c0d0902483630ce44d54189aabe207a0adc1971d91054e07c8ef8825f063c40240dd85565382060c1591855029e0ef82de80ab0d2c34b4049805234aa00bc5ad11850046008801708ce3da200bc0111ed2004400b80dd1de601242c886290afe14d42ad94992b620f44a938e472cf608ec11c831d0d42056c1cc80a71e5e09e41348ecb03ba253200bc01100aa3da406083770022005a02ac0111ed200447b286210912030402a8e29025e3964b2084cf02a606c2097c01100aa38a4060812f02a70fb41cc8f5c825f00447b280c108d201547148621091226bc0bf8e8e80ab14d42ad85d9018200447b283bb0c421224024803b292a5a542418259053a38f43658e591df601140a992ed045a0d8c786404980aa00440c48ef302ce3da40088eb7025e030401d85352b62156ca4c83d12a4e3bec2ec967b122a088411d8f0d1dc20554024820725da4fbc76595950a9d081e00880c107660ee47a986bf1eb9062602a80dda8960044a938f6880ab004475f4017873221ea008c0170022119c1b1836506ba13b200bc01108ce186c3138df7239209ea008c0dd06ca081c11580dd0022186c314805505325614130836106be12ec134801706aa541c2898c31044e3aec09780c100760d6c79e81a30dfe148c0c4405581ba186c2c382610bee0152103c7a901bb037414c82e5045614e434f82070406020c29b861b0c4e14d41d584ad0f45081e3148591051a037414c8011040e0d7418a869f02b60d8c172861b1e6a09a400b8556851b08ac103827b9ece3aea130d6210457004430d862707f23d641e193a1096d081eb1d80dd8022186c2c3861301ba081c1468f6d06ba1a741154207840e09ea06ec207002216442bf853904c209e414d820301063d6406e86a11d765434b0f40dd80220a6cb1882610a7215fc06082070b2209e410180831eb212ec11080dd0b0e1a942fc82e509ea13cc1f3846105510b963098f6c85531afc1bf8f5485370984008861b0b0e18a475d829b0d3a0d6413495f11ecd0a6e2bf80110b0e1a942fc828d1ecd09861038011073237ec27c847d2c4108ae90387a2840f186c2c3857f102a081c1308011040e03bc0b18a010c4e230431486130c362e0c29c836306ba15643ba96011c0a046c1544207802218a430986270c362e0c1d688152c4100460088365002208ac14c86290a720d8c16f82072c763bfc79a8ecd1cba3a4c12d818105c908ae00885910afe08ac13c829b05ee3bfc79a85410c520bdc171859105ca07741ae8314853708ac1cc827b9bf6203a115c0110c36161c2bf8815045609862fc8e6b0d4908ae00880ef0c36189c314861306c60b7cb008b8311823c6414d80051c8d0046008822b06f60dcc13082992b0a349c1b09645128615ec79a426184560dcc008837b0c5212cc55a82df2c8a09ec4bb894312fa3cd4130960289670d84008437bab621444b10422b802214e4a5287a90c520b8c060837706f60d7c259879906c25914406822a86f7004414c829d0c36161c02ad4310d4900462c8857f0a52004413c837301ba0bdc75d8eff1e6a150435b854101823b3472e8e2b294608a402a814f158a0dec36842e5a946250a008c5290a560bdc14c88150afe161c2fc862900220b7c17286130c36189c06083770c423b6c04185350a6e0d9c352834f29ae0eac72e962f1cee138476a84b31182118429e8e92802314a430d85870afe14ac17b8299102a17e400886a48a5714a475d812f09663cd472e8e9317ca528c4414529873214d42ad85291bf61a8c4074529873214d4294823b0ac20f44b1045298a6a156c30d86270c52184c5c184b30d460a6e2c8862929320c6c2bf8275016a0b8c2c3852b0c4214d414d95012c8a250c4be897712ea25c44b983270db62562115cf351d763c447668e5d1d2604bc294822b0e9915ee766826184c238aa2b9c0f9079a228a2b1c16301de5254aa086e689db14d429c821f10e50bde3148539040e13b416f42bf8372517a0f6c32705ed029e060837710f605ac2c785910afe03bc7af80b503da0afc01380a704e915662c886290afe09a413a95e9167d155e4848927063e337a2a7cefb1dc20a0471e42279e22)) (q (ReplayFast.packedGroup 6 0x1d8c2868a948ec70d2c002941f17364da45924567865231e432c833b05561ed42b387e72ab51d3e31b864f1a4516162c6858501da031a308c9310c2214244a046118d3e24fc350893b127a167c3189325126e1fbc3cf86a112764cbc498404d809a18422fec04d0bf9128e02684a28e9b013475e4573809a15ca21dc04d087505a602681688e97013446e4545809a15123a1c04d11251cfe0268e2e89c701342714439809a10e2390c04d0e41029e02680a685bb013416e4735809a3c92395c04d0fb514ae026852a8e4f01343c14719809a21ba050c04d014108f6026823c8c8f0134323470f809a22b237fc04d11691bd602688b28ddf013440946e7809a22c2371c04d115d1a0e02688aa8acb01344524553809a599a1c6c04d0719146602688a0898b013443244bd809a227a249c04d26cd110e026889a86db013444b4293809a124a100c04d11210726026888e832701343f24033809a00ca042c04d01090636292924880df148c0c6406d809a121408d8bb080d70804a924069a51e14948e6405382de19ec3318519091213ca028c69f2ac20d3c002805100a62e5c6398d850d72235c50d8ccc80a70144029859f00da4a3425f80690cc601aa036cb9518e21b6c665406b8b3e243431883bf264a1fbc3f687ad0f222e24227846e80a7001442d871f00a601a65c58d5d173a319a029cf6309f635a2028c0051afa2e44636859f0db62ddc42d871f1aca13ec6ac404f898a46aa026c04d0d3e014a026c04f009a014403489030a0623aa034cfd9009a1bbc480804d1fb21bbc28188e680a7013425e89050a0623ba028c1930d49013e026819311fe140c471404d8dce1a0c1b68193088601ac0348053009a013c036806f0aa648d47348051038620fc41c817305261b8a028c06b00d201b40c9806f0aa639a47ec86e7092a013402781c90d060db40c98051009a013c4238843105e20dc1079227234a44948239165085a591a2a9c36d0dea01ac036806900de213c41b855310862c9c41745538326014c028806d00de15942a946f58e1e1b9e03580690dce0762368d5a12cbd1a0e0c9806900de11121b6c18f009a013c5d9806900d607620c9c19306ba01ac03481932b9207620c9c70f0d421bd4221806b00d20134027806d00de1b440c983351766213c41b884926a618c417d87f90d0620e435985ad28a620b4b67883283271c3c026804f032620dc035806d00d201bc350884f00a6212417d883906da34a437f83150b2e11943ca46d18dea1c3c350806b00d20134027806d00de1c640c9884f108620dc2e8877b0cb22124420883d0b4a1b4238cc6f50e1e1a840358069009a013c036806f066a2ecc1c2884f108621242e8877b0c6220f43eb92c48e1f013c02681c28dff01ac029804f00de135425746f58d461a8422186f50dfe195c00246ff9252213428f88ea8deb1a8c350876912511bbe377828511b51bbe25f8503251a237a13bc277025d1b8e027804d176620ea221c6e310521bbc34f84428ddf1bbc40186e31052209401f806b00d201b403786570d46202c41088110fe6174a377c6e310521bd401f46e38dde200c371882b0deb147c40b46ef8dc620ac27f88191efe110a373c35d2b911b8e37186a110411b8e40488251fb220745ce88108dc317043ff44c58a4a1312343ce710d0d1b6e1948e712ab51b663fd84888d730aac19b824b0b86565c107873b0f5e04a435c97370395196e2cf86310cb64c9c3f787ad0db22624acb89e48b3b0cc42ce46d98d961b4625f85ca8d9727d427d89e88d8f130475546c195aa0c9c5f446bf92f60014521850b18191ade0d781a9226508ae115812e8d6b03a412946b1a9ba12c2314c629094e510a355c693171d1a76a2f813b0d2f0ac416f41238206048c09f41159a7a0452348c2d52bb51a36aa294b489430bb40a494b88247129c25081228d130f3c48a4673929a255a27bc4f70db1192e292852324c519262e18f832b2d191652d820f1469190650889eb0a36273218ec1dd063918b647089168c53119c98d4627850a2932300c2310c01188623381428c3719dc68a46138b425bba308c4570c8e4ada2c8c9b10c2234cc30d80050cae32d419485911a6a0d3c30986a110ee1a1c6978d311a5a1fbc2cf85bd251a1e7c29085dc8c3729dc2858d108c27184469986311a61184634f8d350b2326c42868a77000a195c2c8460f868a1964ba1459198b632d2067d4210b22033a303c52d0f61174eaba82998ba6181c350869f069e25a443b82988ba7198c307869d12be174c4b3869f12d20a144b5460f869e181e495850b12bd07f615781fc865749548bb92370de244da173c32b05cd180e0c18fec8c034df4136435786ae215a2fec2511b610c7618e89548beb056ca0481de8b9718c4adb45c9834625b44ea89aa83470d544c0833f12b504be3fa87c7025e29c20adc1a302b516d66498de50ad233b22d4c5ff18f109de115827683fb07f413445a7abba0b7a2cec5c3180116667d88cd28b23025c1bf437386e626622c7cb131605161e5d28f9d16fd0e6e4c2839b13350a664b5896712c2259414c895a893312646c7457f94de2b1c54e856914b915ee22797268ab315a4580417182e205cc537448d8f3a1d243a588d50f1a181a008c0110919155e008972488030044200454f80223dca0afc01102bd) (q (ReplayFast.packedGroup 6 0x12945e18f1c8097030c0ae803d1e2e14bca49849500961d9c5e18f1d094a3c9c290939b1e41012e0618e7f01fe00f478b803b0a6614c4296875b02923c9c2528f1d00960ecc3548381011a022c1f38e33011e3872061c0c31d3a14942918f211e4e0f3470b40c381863a7401e8f170a6214bc2968495027204dc2918f2729e23c741d983690ece1d6c1c1846101af152c79940c39d3a030c2918f268187517c72585251e42055401e8f1700b614b40b083cd2636510c25280fb1e3a153408a403d81ae3c8401e80bb8a4a3a7201ece7f0186517c72581511dce38340ae9493285e00bc01680271e6602ec1188f010e421c14aff86e51d8200f47118e1c8463009c016802f1c96383405d8f010e4208b40a795ff1d8102ee22d878b01760b3c332961c8187035c79080c30a423c9a0e9c4952825030e0618e9d01ae149479040c3831e035c79081511dce14cc298852f037606e473f8f131c662c641418045011a3c7406194f10daa03ec08186a9006e392a06bc0d71e4e058459e8f2c82f34fd4796415982aa074a06bc0d702a7148c74e40d7878e0544773815d115203dc06b942f28be054c78087271e65054e72580270a5e14b4799823b0d123b0476982c10e020a040648e3281af39fc110815d02a23b9c299852f037606e47898e3301ae0a0c6ab86d70e1a084c7698ee51e6505460a88f2d0806054a0aac1791cfd054679081511d3a05542938f2682af504c78e415582a23a74790805b0a6614c40b083c91e6608fc7c284931c6603c40228e1d006a02240aa813f2bba03ec72580430666118426841558a6212542528f1d18321b743af415181ea05740a88085047e3cca0a8c3cb1e6505261dd8148829f14cc29682c103e90526298852d08d20e0a0a2c3cd0999048e07180e11e423b9c11887188143089477380a11e65018e298852d07061aec1d88f1d094a543a02dc05b1d3a0524732814f1c96040c0aa8f0102ae3c9c03181451c1a14c4297852d2bba048ca78849508c2120478e96611e2d016e02d80630a6239fc1b18f0102b205440a58f271c963994a2f95dd031e06e424a84a51c663c74212868c8af707d4760453fa0fa06cc801448ba26606cc82a4487890e06b40d49014890f40940d990fe82fb14fc0be818721150e6622784b1096e131c1d54311889e121ca2f83990d610a66330834d0a8908e611c8783171d098e744848a8473098c3ca87750f061d8c131831107ce176421e8239141a168427e89f50ba636ac1a6834f134e231430897590d7d08e622785a1047212e42bd852f0ca25bbc3e087bd0f2218ec333862f0c6e144c4be87fb11720a622bdca05288e1fbc3cf885f13f508e622786630b4215ec258839704722814a2387e70a1613f430885d313e21ddc42d852316ee3d5c45c42398ca208e23bbca0513e2511c42d87770fce2ddc75688b88eeb176413185030ee908e62d082390ef25bba188c78307ce13e43c38783141a1e1c13189db062227fa3c3c78304c61d8c2d0878d0f2e1e1c27e879513e11e66ab086108f1b1d8c13187830f1a1e5e4ee89e313ae1e5643b850b069e18423c6c76307ce176421e84c1254a4c6426547838d3e1dee3b482630f061dec9f3850913bd1e0e26f88d08ef714245014769998a283a131c9cb0f062f843c189cf0c9e1da413189cd0ec616843c6894b0cda174c2f0c2910bc21ef49598f7f0ef51e363c189cf0ec61edc4e2895d2aa11e0e131869f13991da613189cd0b7e1da2131c9cb0ec6511c3f7879f0b42098c2e9477b9bda18423bbc1bb1b551da634f89ce8ec70f9c7a54107820e27b43b186a113cd1d8e3bb89e9020e27b43b4876313811da64f5859f069e270421684fd13c221dc3b489e50b221e1c95789d08eef1a7c08389ec8eeb1d8c4f3842d13d21da61a7869f10ee27ac4f189e48ec7142c308474f871217f20f0c1e11a0d1ab61e095f486671ab419946e189fa2c8a363c1cb038a03a4065466d807e1e5463d8547055a001461a464b800a27ca303c17519d116a643b8b768b3336845bf85a90b3236845bf459996f6181c5bc859916e20efc5bb9561144e142c5b745998c9616645b9464b8c964abc5b6464b96f6181c5bc843113c62ddc5b7850916fe55842858a268c0f36843508b7e8b531a7c5be459989fa2dba2b3c0a9097915563638e8c8a7f45440c0909c87e3170c12586068693192c8da852123650d1e1be939d0ee614fc96683f0868731e41a38d9d0692366c3508d971736167c1a18cd30db6274a1a4c69f1b3a0d1e2cc834393a60d0c0b7855506920d1c2788d3e869336645cd85550d46365c63c83491b3a0d14af587fd0f3e2c942d182910dc235222aac3491b3a2e6c63c83451b32366c3368fab0aaa1fe459286b319ed0d261a1834d28ad0d0e1a48343007e366a1a1cc15065e1a041a48d9d000a0d3454a8b9b18f20d0c27992728aab366c5cd83470b52347a1a4c005152a2e6c1a485cd182a366432793330ff21acc3b18d9b0e9e15542b347639736366460a86a31b2e1fcc63c4567964a347c1a3cc79068e366c2b38c1513a613cc002832f152a1d8c2868d9c8ec72a541a6927306862e6a2b3d4290ace36721a3c24f0b7200fc6ca8d99068e507c351833528ee365a1a3cd991b2a00fc12785b913a6001454a834728ee34822b3cd9b09e6274c2b38cd318f2) (ReplayFast.packedGroup 6 0x38cc0048f171866100c796402f802a399400c801b1c9603f40178e1d007a3c740698425006d00f60048f1702f2008201bc047011206cc01e402f80123c5c03180091e2e012c010401b80123c5c00d848102ce035a00dc02100123c5c793801b1e5a5924017953302a500660048f17006e392c00c80091e2e008401a8e1d00971014a6c8f3280433c8405d80091e2e017c79383c91e420054732804700b614cc298816b1cfe04040108e1d006a037c04586a90d4e1b7c364804b1c6603a4042822100ba1af472583b52d8a53ac7128f1c809700547328101034a012a02ec5310a6600547328e7f0202008470e8035008e022c354870b00123c5c02f8f27079201ec110805d1e6500860048f1700be3c9c796847908160082031c4791e59017e2908f20809703640048f17002a3994023805b0a6614c4354803d0dda107c09681d31e3900f629985311afd00ee0048f17002a399424a849d02ad006e0048f170033121479640098a6214b400c80091e4e0eec0a483810706392c1f3846100363c841f68e1d0906149c74e401b8032002479385310a5a0eec1c083e7070611847968cc709f1002600c85310a5a006c79083cd00763a74004838107060f9c23093e309223cb2004c01b1e420f3401d8e9d02d603dc04282210012392c1d9803d1e663c7438581691c0a1c0c780814f1d8100ee02280091c96006c7908155079a0054732803b1e0205b470d403b9e5a017c70e803b07ce3ccc06d80091c96055400a8e6501fa016c3b880a505720b0412c957f1d8100ee06d801b1e42005473280091c9603f401d804b07663c743e68e3306f22cea02fc01b09b63c82025c155002a3994023805b039a177c773401b8a6214b400c83b907020fb470e81191e5a0f9c230801b1d3a008607784f1013e132a00dc5310a5a00641dc838107da38740048e4b0232118401d83e7002a399407e80470a6614c4b4a8e330332244c05780870d521b5406a40099e66059c004801b1e4214b4298801900960e0a00dc01b1e3a14b4298801900120e0c230838107ce059c00a8e6507da38742418e9d1cfe5a540c88e331c0e578200dc52d0a620064004838308c2059c70694f50a2100261e881670a6614b403283b907663c8478e85191dce002474e803d01ee1c2c0428e050e063b040fa81f30572096412e8ca71c39002600a8e65033a002471980ed155500260b385191dce0f4400a8e65003608f448a8f0100123b4a00dc5330a5e03cc70e93631da60a041ab8212803300ec00a8e650ec21d643ad87110da61bf400c8e9d00360ec4032805f07760ee41d98f271e423ccc78e80211dce018c725805d01da03cc7198e1d0332215c14093631da5018e00a8e65008e14cc29880fd02b21a9c0c78199010e042c719405d802a3994299852f02ce08f448a8f01042a3b4a010c01b1e660ee4af78f208037006474e87590dd6005473280211e4e011400d8e4b02ce017407080e302463b9c7908ed31cfe15cc2508f0080bb006c725803b0eaa008479380151cca011c02d806700ba3b9c116822504523c047698f331d82222416a94ee80bb0054732804700b61d5401d806704420084793801b1c96059c38c8f2100ba38cc49183d11e6501760108f270036392c0b380191d3a1d7436687590eca00ec02e8f1d011a03c470e855f1cfd0176298852f00b9006e00c8e9d00423c9c3ad86fd0036018a02ec41f0739006e00c8e9d0eaa1ba43b08707002a399402e80e101b6038c7738e1d1e4205542b9801b1e020ae4796814f080e02c4760406382b2011600a8e65032239fa010c153003300ec00c846100423c9c2348e4b2c2a011473f40218ec21c4401e875d0d9a1d543ac803b002a3994023805b0a6614c40318f210042034407a80e901de019c7738e331c3a02841168229014602247698f011d820964353869101fa392a010c0631e4205ac3b08711007a1d643b2803b002a399404680211e3902363aa80151cca011c02d83c3117a088403380d901ca38cc7738f851e65018e0b58019009711849b9403d802a399429783bb07720ecc7938f211e663c740b580f70d1205a47028ed31e02088c76040198eaa1ba43ac803b002a399402385330a6200f472580fd0032051c35382b9000a39fc725817f011a3874a6b8e32807b1d64375803b002a3994023805b0a6614c40b1803d01f61a9c73f808d011638cc70e80e929ae063c0de812d02563c4c24f82eb05de126c78e8f011da63c9c11988bc807b00f479395431e59011615c87590dd61d8438380151cca011c02d85330a6214b408086a7011a022c7198e1d2b86535c12c818f037a07dc0958f131d820bac16a8f00807b1d6437580151cca126c0b180151cca016c2908f2127360d8c0c7835d1e0204c41758f12802b383429985310a5a00f478b80c3002a392c08195dd00963c74a7884ab09523c9c1dd804507061d8438385211e420f04aea88a905720b4c110857a808b00547258103008a030a025c0c3002a392caee8495020600f478b852f0a5a2f0c3b3875b0d7601162309532802b030c73f815d007a3c5c01d85330a6203fc025818f037238cc022808d0d4e1aa43ac86d502923c9c0318461002a2a4c0a283c31e422b4478e4015807a3c5c298803b018639fc07f804b037238cc0228533011a1a9c3ac81491e4e00543b6852f092a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a420f3c1e7177908867298d0f1929020e2278083098e5e844fe421581aa00140ea81018202169a108c2110ba503560dd81d50ba6084c46881d503760d942e9821303ae3df410a8f6f09be4abc23283d51ea22f8469280d50a12173c1bd80091356186c4cb42159efa39f2109c6a110ee1a7c1088f7d1b56041c28189c9139a271c7b189ca84231a845b18877042250cc2c68319042613f44c289c9138e266c35c89ca842726844fa898b13e61ae44f84211827e5ddc08341f7a3063fac0c1927283eb07dc64c81f50d42327a0fbc1f5193e1a7c64e8c9b050a31aa0fac50918d507ce2928521214107c62f285eb06fd07be12a803283d308cc117826882cf059c271407780ee264a0e9c239137906c61a081b0839b04e437741bd889e144a0dac2730e4208120d9c005029d06965fa814e8333108420e9062832352fc68d418b890e06d40db81af201905f681381b3220505ee5c3916a82f34edc8f882c524b1044608882cc82d3093c1ae8318825b093cbb2812d0bc61a92096cf4f069a5d04a134105820a0c5a08ec5b10829023e10e8342803f0d9414e801f0bee02e409680be803f023c00f8365008503ce26484c70525023e150829d28365ae42f48542803f1a8c0b4801f06ca57c414e81230bee079200fc6a302f20614047969f0bee1a8c0b48365053a02e41b0835b025a007ca2b860101e5023e1b286a302d205e40c2829d053e0a845d3811d023611dc14997a102fa13d421d80b928be0d841ad812d011e4b9418b801f01e707940bd80f282fb047414997a102361a8c14e82a106ca3dbc27380250d06517c2cb83e500664b9425781e92a5e0b540f2834906b60c5c0bd80e282f31a8c0bc817c830b11f41fc9767075905f62fb8365054205f41ad81c7038a59042428185086e160c2c584ce830b16c41f0417d853a04b20bcc6a306ca0a742c98623086e2304242811d08761604ae1835b038d05c635084f682d30d940b4835b03bd05a60c792be80df01bc6d791ca82b305646b384fb1ab50566281836a82ab0dcc4de4037806e3cea022c0452325054e0aa92af02a6055e61a89f682a7305c4fc867b13ea253c3188b5913c2113c33181530fde1f9c9ce92db02ae05640a793f913dd056622784bb0912268415287ab2aed055e193832d134212ec0a74153a5864fb40a783270db1014e274815300a627e435084e900a6253c27789f713ea18c4a3187ef0f3e27cc4e1932f13dd014e029815302ae05a40ac8957141e18c4a3187ef0f5a174c4cb8a4b13da1a549dc8a0680a7055c18381690ff6056427484ef0d42014c14c834d0a8a193427d86cb0cb6279a0b4c159029e055496187ef273a13f49fc89c482b313bc27e89cc82af13bc0ab8a0d09de055c0a98a11135226540ac86a1069e55842e98a090d7228120acc5010c21055e47b8155064e166c2e986310d0e13f44c2415589fa252a0a9c4e9180d054619d82ab0cb215aa0a7c973029e14244bf414f8d3e1a844be86bf12f20a144b94149937608e450441479bde2ddc70185a50c72145a0a2c45d06e904c62618e3681c7037c071412f82fa309a07ecdfd01f904b62f7854080bf017c4a8412b805e14ea091c005061d046631b8e86822b063c115410f800a0b22086c3dd2ae1042e2ca85848203189420040ff805e24e207ed59503dd03ee10883fa81e303ec34080f1065a0c8c57640fb95fe314c18f8be881eb0cb44a240f394ba29241938a1481e31b045eb40e393022654193894481c326044b783231329037e06f83291a6d037e576833118a5036e2cc832900e10366371846481af113c26383a51951019603282e705f614246668331160903566da80d38a122f82068c2a91bfd030e3f0812e80b7043402d40bba8360ffa058c6171c71029618b82b5285d028e15e87128143122c29f818b1eea06cc7cb408f8c56187c1268862811b05bc33e842b0e99022ea2f8697285d0226097822b18761f841948a48810f349472d8db480ef08e41b9406788fe287a032d5c5161e0ca45a440638d6e45d40da90fc80bf017c19483251681017e58483311a09017609d814108b60424289404b8b6a0d0a023c5c30b7a2f2201bce91006e3bf2017d595005d00f6677803b89fa333a01bce750de23c3a01ac339007500be05f805d005e00dc0de82bf2306440c01a82eb009500d6031805d000a00dc0b180e9005e0afc0de804b2206011c15c8fa7006a052c02f849f093646248c9803d117a23948c78221230e037c1c7405fa206460c0c7805e80c701740028037005e0afc88181bd2306063c24a804b05d6017e15c82f5029604c4379874125f24d448b7860122c5017601b86b5017d012e1b19172807b0f045f78eeb0f9900be05f835d017e0d8c01b804b017e0afc15c8365030a00f401781830f0249ca02dd221021a4504176925e809702fc01b80050d6901167fa8183250900f67cd8183227500ee0b88aae806f00dc22381f103063e2a01bd0911f4e043c04d818b088d00be7cd8fd31f4e3fac3788fda80430ac4134401b931e265c4a285c5002d00662538488802b1764a8640099e5a008400a80451d3a03dc0048f17078e541200ac0151cca006c72580fd005e3c9c01d80770dda14c429980151cca006c72580fd0032011c35480091e2e00841e38ac11c3a02247968e3308064cf2017c021005e) (ReplayFast.packedGroup 6 0xc4c5d08bc1048a0d1a092c7fd0ee610c42d081830a0a14241f983d5256e357206bc0830d7e195c06a809f0d46245c04785bf01ae10c4092855d024e142458f41278b7e0c94165880116cd04962df8c511616166432c82912e764cec2b740d79972317c7da858e81ab1a7c04186bf011e246432b87d0815f010c2038b14813f020c35f95810cda394c047c69f01061afc04795811779023e34f803f1a16020c35f86a3122e023c0b98de709be350c33b8caf055637e46d984310b4218fc1be82651c021bfc6d98dd3085e197c225408f8d3e350c0478caf1bce0f6401f8d0b0cee1a8c48b809f17a6092c3ce87490fee37e204fc69f0d46245c2e08d86811f1a7c01f8d0b195e1a8c48b8d430cee020c35f8bd30b86092c1338b470e1236cc6fc83db1b0d015634f805481070ae4002869f00aa335456440558a1a0fba01bc9b3047227ca009c35d002600140d9803700aa234437392e10105015601b8013000a0d7402a86a300ee1b9c336405586ba004c01b8055000a06cc041c5d317c234942e485090ada26aa02ac0050dce234201bc35d00ca1b1c3508037087a198c34f835d10ee004c0d9800506c601940ea802b0052009c1cc811f09f23bdc10f8f4b00b6264201bc013000a174c1ae80650d8e198c1ae94330d3e21dc350806506ca075c01580290732564427988312b2a3ae2009c36306ba01940ea81d7002619ec43b8663006e0e6401586c6806f05bc25982df0c5612dc32184b08027004c01b86571ca6090c27e808e806f00dc26f866d006e0154aa086a30cf201941b281d70b6e020c05780910a7209d40ff85d701ae1d2a041c5b706ca5064a84816f06c64b447a8827304a207fc3a580830236121425e83a30e69020e59083870369015601b954100aa137c0eb80b5024a035404f82b906c60d7424a806506ca063c04e8083064a00f2041cfdd1f2a3f5c0418fca824b00dc26f8e5281ab346c27e8d3880ab00dcaa086a306c607540e8805500ef264c03b81d2806f1a941b1835d00ca07540eb81cb006e0b6c16f861f0c5612c425b937d0786049426a9653073100de1ae80650396004c0938037089e046c25894dd01a9052e15781fa806f05bc15c836306ba0d9427980370855049e0eb836500ca0d741b181cb0026049c04a86c6824f1994ab786a5024e12bc0659595005600a4bb283b70755049e0c280d5805e2342009c35d00ca004a041c2eb02960bc2032c0d5037601940ea8083024e36ac10841278b923dfc4684083837206ec1b2808300ca001432b8363024e1a7c0b488f5027e053418481aa824f06ec1b180050cae03540dc8365010601940d186a11b56078c2cc821d024e0ca48b8915f05d22d9c5b2828516b9078e09f814d061208920d5c1ab068a00f20d1c0050cae06e40dd836501060354032813106c604e43e886a5024a068c06d94870fde1dcc0f181e92ece03640cd87330a124dac49241e989ea2a8c90e82e924b1078eac888f48347001432b8131029a04f41948331174e2ddc39980d903560d14ad68cf882d31d3426f9640827f2e1c8ae8287203d03560ea813f01aa00140dd85d300ca0754bbb82130b9103560ea83630201020e0dd81d5010621dc3b580050426174a041d37d00ca0d940eb808302d209cca1281e31b3e035435286790b6e14e4aa0964105b600140d140d5843e4df4a8594250b6609d4128819308ea1e8a041c065037606e41b281d503ae4df406a8233111654b410b8083006200a4b2082dc81ab4df406a964105b600144688f7d0347068c51540d5a6fa07a406a826c83d300140d995e911a2174c1458f7d1ede0a0c23640d58cae07a43418e53044223d419b803c813f1b8459a406586c60192041d43f29f2131c22797a080cb035400281d5020206e40dd836501060354002865700ca013404f86a110ee1a7c10a821d052a088c112c225045213f4675828519d108a60288cc8844b33b427e8ccc844705cc1948de51bc2377435c8c92843b16640b98bb7171a2ed41428bb8842b45ac5c391750b320ca4093cbb909fa2e5a04fc005009a027c8b58b8711e9027e0028657009a027c093820d841a488c677420d89fe00ea0d5cc4b09fe3152093c0050cae049c0b98329044208346f486a305ca08741a19541087a0a3490f81ab247d083617d81e6824f16640b98b6117760bec5db409fa0aa48c490b828111e901960dc81bb06ca020c06a80050cae198c332806500525a04b5d809f0446089410681270d46156c8c2860324e9049e0c786a501b617648ba86fb20a9019606a80050c3e0b7cb2086630272020c0dd81b906ca037c09380d5000a187c16f96410cc604e404181bb03720d940328215044748c48b581831f99085606f88f5041b027c5c3828110fa060c82a40df804a11941f28032813f458490b81831f89019606a80050c3e0b7cb2084ab0cca55bc3318619027206e40dd83650106195c0eb809f001a085435184f50e7e037c110820d00ca485a106c22111ea019410640dfa462019406f421581aa001416f86a50ac6175c138408381aa001410a80831cc255ba041c0d5000a020cb208ec2810708540dd80d5000a4df413482af0106129411193a105b5088e002876b22b621dc995857d08121a92041c1d503ae085406a800526fa09a4041891503764a548c2927503064a5c7f685210586)) (q (ReplayFast.packedGroup 6 0xec6ba4109807636a2076c03b1aa500fe2698197007d033601d8a1114063b144ab402783be056c0c780ed004e05bc02e8079019903b60ef818f10d20332013c1df031e535c0ad945f008603b4075936f19b6009c0d8813b263602045e5806e81db077c0c794d702b6517c021898d06ce4fdc013810901920c5c43480ed036205bc314806e839b00ec27a416782c6059a0ddc03b171d05e60bc86f88373291c1968a20833f00bc0cf41b5836a2c042848af0836b1a8457e8af1036a06e427e8af683732b3401d894515fe167c42d8aed2ab61f9c0dc8af3255e2bbc1eb867104965bdc1a78afa837300ec230850315ea13f4bb38af6836b2bc42858a14835700ec6ff8ca516ed06364d682391391013e0278523031906a611b94fa815f02bc3a941a389ba191a0cec1610a6906662fe941a830f06648328425251505ee15981ef062904fe09f817a82ef35746a38cc10ad2319a0b9c14d14b105a6016802703250076632801c829b29ac2b48a98825f33a42b48342824f1a045c74083865e184202ac1271592184452d814d14da0d349698611025e015456386bf10ba1fbc3cf80831439053602a8ac70b3e0532097c055158e18440938ac914b6167c0978a6d029b1b6c51a412f80aa2b1c0979429069a33cc50e8a3510ee198c2ce8abd0ed600042908645243504be1988329152d049e02a86aa824b09bc46540d78066110c1d340d59f66332205acfe70a423fa2059d0e10a42437a04fc59f0da102760d481ad202d023e01d86a480eb00ec27a805309e500f60f28b1503e6061c0c0852122a900ee03a803b000a00f201dc03b011e1a4c04e850908190276286803a80eb01d4047c6f50cd901d603a84df00ea027402a803b0d46560404781750a12027c5bb8e1f0fbe1e7cabd8496813f00ec03a809d0a0a142437f8cc0813b015401d86a32b02023c17d8509013a315c01d805505f64f9c0fa409d80aa3e4401d408f8a1235da03bc91f2aaa0d14624407580aa0adc01d403d80ea00f4963866c807b01dc03a95410076015401e84ff1a0101de96380758d4601d44db8077011e252203bc07700ea26dc2d180550076174c2e6864f0cda241c2f0408f8b6e01d401d869300aa05544c1824f06aa51dc4da407b886607d203bc03b0d261a8c03b40758d4600ec349877b2f6900f613c803b807a1a7c3518a0b0d3e00f43bd803a807f06747c7403d8d4600ec34f803f007a027403a8d07064a01ec347809f011e378c0b98fa0811f01d403d803f0d3e023a04fc03f0d3e341c01d825907ce19e429b85bb0576023c6f1407b807a00fc34f80751a0e0c9412c803b07ce01eca81866f250101ee01e803f0d3e01d46838325007602747f14075807a096401d83e7013a10c403a809f087a3fc490180b5016601ec0148202813f00ec1f3843d0d1e00ec218803d00ea096434f83e7007e19e404f80d501ae02d4059853700f600a4092820323c504962dd82590522078415d8bba81af00ec218803d013a096434f803f01ad035604f803b086200f404e82590d3e0f9c01f84eb01aa035e7ef8fcf064a078204fc03b086200f412c83e706ca5ae45aa4075807610c401e809d04b20f9c03a809f01ae13ac06a81251f9e0d945aa412580760f9c21e40d781ae10f47f840d7aa065ae4925409f80ea00ec218803d0522096c04f40d5a92a540c4668b14813f00ec01e809d0d3e00fc02a87252b26161a03ac03f00761a7c01e8075086202741f3825b04b2027c05a95031d324a0a03ac431013a16bc03a87bf0ede1c54b8583f319de15e4b76409f83d6096c4538fe51d324bca01ec09f01aa035c66b803b0d3e00fc02a85a1007a376c67c81f5178a05cc12585c3091900f621885a1007a315464a8b6b0cea0f641f8403d8862168442c85dd0f7e1d1401e8125177613f40cd41258b8e092c19b860b0535035e01d809f0d3e00fc02a968b27ce33745d285c71aa9035634f803f00aa2c3c06a85591651035634f84df166a1a7c370409f8d3e2d0c34f803f0b6e29d4ac98d44811f13ac53a403b8d3e00ec04f8d3a80775504047803f197a00ec9638cee807700fc01d409f807e035434f8cbd188600fc9638cef0cea015406b954119ba13042269723013d035e67789ab000a140453840d58d3e035401f80d71a72137cb3540d781aa13f468d40d5aa82023a04fc633261218d456f87d9054a07ac3be96fd05c5023e963808f007e13f4121408f9cae0d0a02ac69f00aa1da2041c5a3146a233c54640558d3e079c06a809f011e015404186bf0d46245c34f80d714f6049450e85bf070a4cd43fe879f0ade0a4451a412588621c2454d8385266a1ff43b98ab710c22a3206bc0d5013e1a8c48b808f01061afc32b80d70b6e1c240928127025e31442cc814d26a904be35f82fd122e05a4282812f190d05a60938af9029b1ff43cf957a825f004c95b81cd0389049e282859100260714b20812e824b020c35f80d7013e023c1ae835906b604942828591256e05a4b8b8f50824b020c35f80d70e12195c04786a3122e10c40928c510b3233649aa87fd0ee633d44308cca824b1a8c48b85a101061afc06b80d5011e04945b385050496321c09392b50dfe328a093c3d718e1049621887090b6e16fc57c82ab0ffa1fe49ce87730e8a049c0928801061609142bc8ba107ea2f02093c2ab02ee) (q (ReplayFast.packedGroup 6 0x114c9e082050e563bc40fdc9071e0d003e02d836506c61834002800f2a1e132c36183c9078607ec238810d05be208c15881bc84570d8c3a6400f80b618340eb816b0f1e003ca8784cb0d865afc1b18005079207ec0e681d706ca023c7688f6f19fe208a0fdce3f05bd003e350860d00ca00141a781d70f1e063c02d836506c6132c3618371001e07ec065809708c9003e0e6802f001d07a608a86c483c308f401ac0350f5a1a841108287050207a401a879f0d42088414385c310ee0d341778259048a4abcabc81e083d308acacb8270806b1d24308823f045e00d414c828705024ea419088c503d100d61178035050d08fe11f824504b313f40b8423f8fbe096411f834d10ee09c470f822a84b30bdc22884bb03d24abc0f086a104420a1c2e1834d10ee09c414c8171045618dc23787790c2500d601a879d05010956318833682e309640b885d904ba0a2c12a825b151a4abc539842913c656ac544425b8516049c0b8425589ee05c4132828b264e1fbc3d6825d069a293412a8a291512565c546425982e2096c12c8a9084b705c4540825d069a293412a8a2915124fec546417184b605c4545425b856e0afc5408a8b04ca0a2c12d8a3f0d422a44308832f255e29cc2d58a4d0c1e28a212dc44f04ba05bc1568513149a2a44132825d14524d543fc86b304b50afe54586a115224c34145826504ba51bc12d8083147d0ade54586a10f4a2a42132c2b7051509765148a4d0516097413282b78c622a32132ca630d0e0a2a12eca63064e0a2a12dc28b28c65b3c50c425994520a2c526834511e62a3212ac5d5067508e60ae8100811b023442881a308c9041e15e82fb01e10386070810682fb05f481381af20cd05f60db81ad2305027604e817c841f254c8ab81ad206906f62dc94190ace00ca0abc15704f103860de80e10a0a283a0dec0e10292292c17d8b3681c31a840de85031392167c4e586310ca612fc07095b50d0906f628182548293269c4cd8b3913561a8412e8285134903860de80e1029203740a788c5037a083c281810681c303840de820f255e18c42cf89ef2b3a4cba107c0e113864abc1cd41bd89fa0e6c06e814f0c624c9c3f388f709fa4b6c3f687910fde1eb40b789c50892041c0de82a50ba60e2c3e98798829334041a140e1847203842ec818d0c624c9c3f7879f265e26d2070c5d90291037606e83231336037419180e116ee083c28482be841f1e544cd40dd8bb2097410782eb057e0d3c30882670ba615a41f5824b04b61d1c06e82b7255e0522107c0e104b221dc18440e18572099415c86370fd6174c10780e084cb0be4070415782ae184428f825482af0d1c12e834b06ae099437381570a2a09521abc51b04a90d1e17d8266865b044c2818050863f0cb418f826e8683140c089427382de18a2089c9e906ae0d1c139835710b6044a139c27319c60ca45d583410fce4b6c9d48c8686af2a9c2858d5c868f09cc6e9834719c60ca40a88c86868f001413983470ff21acca4e96cf16590d1e6e9842317550d0613994231b810cee350833390ee50cc19b833305310ce655684fb15490a6614c850305150cde02a891686670ccc552828515050cce25f8503072a2a2a193c3290c2105ce0b9891685ef0d341f44253869a509a0e8c3450b31058e1588f86827b04f465e8509196504f609e8a610a1632ca09ec59903a231143508cb71192167c65c95610c922dda02dc6f700b6058c00086a1027a279a0b1d61300b6118c1b2816307f25afc0478ef109ca1e6a09ec5031391016e1ae82531c8d003e007805b027a2e02129c4cb08fa00bc0fdc065039506c60d884ff03f50646285850d0321019e17b806682db18447238253183e1d340ee408587a205b4042431d878a152213dc24d2b5207320c2c029005a09ea01dc03b0309034601d80d0808f00ec02340db8076036a091c03b02450c4e01d95ca84c700ec13140878076021a071c03b01c5012e01d804a806b00ec01a40f1807603c2070c03b01c1051e01d8146829300ec0a440678076019a044c03b01110c3e01d8436861700ec320430980763492173c03b05cd0bf601d831c85e300ec6b942ef807615fa176c03b192d0bae01d899e85d300ec5fb42e58076244204cc03b013101c601d807085c700ec5d342dd8076293a0eec03b03b90b4e01d87e8859f00ec2084131807604c2166c03b11b10b2e01d8c3c80bf00ec02f42c980763ce2162c03b10fd0b0601d88c0857f00ec9cb42bd807615d215dc03b2ecd0ade01d96dc856b00ec9e342a98076314a14dc03b19110a6601d8aa8852b00ec5d6429180763332146c03b1abd0a2e01d8a8e850f00ec51b42818076297213cc03b141909ce01d8dd084e300ec563426f80763422136c03b19c9099e01d899484cb00ec4f5425d807626a212dc03b13b9096601d8a0484ab00ec4e6424f80762822126c03b09e5091601d8aae847f00ec54e423d80762b2a11dc03b142108ce01d8c72846300ec658422f807629ba115c03b157d08a601d8cac844b00ec7054223807635f2110c03b1585087e01d8b96843b00ec6e442178076343210ac03b1b99084e01d8d80842300ec6c441ff807638220fdc03b169107ce01d8d6a83df00ec6f041e9807629120f3c03b09f1078e01d8d1883c300ec53e41d3807631820e8c03b197506c601d8b32832f) (ReplayFast.packedGroup 6 0x3d3c1b684c7095a03f40e68086803700ac0108029286615f435081c72b2a36ac01a836701d6006c15188ed088a010c00280bf029601b40e6403580425ab40e386a1005200ac33d88771b5650cc2be858b2b2a198c01b816f09120b44021877f00ea247401a4037800a21a41828075088a00d620b8066805700840e29641004200a4a19858b0afa1a840e395952d5a010c01a841900cd00a601081c72d5a00a4aca81e880531b3c010c6a1004e0cecb568021004e162c0b98465185d0086013869303c2008401381710d2607842cf846a80430954349932703c1006e00b835b06ca007c029885b0566128cbbb802b00d2006c0e6824d00ea080439584530712094c29580290c2e175420d8f49086a577413d401b86b6014cbbb84a30566005c01b8201003603e4a8680290c56110200dc35b00a60accbbb80370402128c015801f05ee01cc1b78389097600840a7801b00d60c540d4809c803701e4b2a8361003501ceb8280c4806f014c00f885b002e00dc0c6406986b6014cbbb84a30566007c42d801706ca50cc38f84590e5a0d842c5814f023e00a40348e4127820db426a952300e607ea034c1cd049a01d4034836c80a70d6c00f801701c250cc2c58053061e019e0c680e12ed600de27e803680a7007c1ad80e106c2005c396943300a6022400d80672d5620c2044c01f06b600d4029c0e106ca0d6ca19857d0e5a21dc331844f0112014c1b684c7095a03f40e3408981c2113c1b28751010e131c5e58f42810f005c1b28e41095a03e497a407380565764029838900d22f2c2094069889e0e8c086402186b65ddc00b977902423dec542401f802e023a00dc021029e4f7c0bc40178bee0d6c00f86a100360d9400b81e700e60a7403481c506c259040d285c902f20acc9f240178bee007c1ad86a100e6174c00d829d010e02240518137052621542518149002e28aa051c07306b60d940e2409d86c205e2044c08700360b8a043c07306b6007c350801b053a0a7c15083650aaa0384265867f094600ac1ee83190a8e195caec80cb023a2c6c30b861f029e5de40e0837702be03340518b5306160d5407a4073803e0d6c3088365004d01160d5810880370d6c1b2801b003e009c308401b86b601141b2801b02d60a4a00dc08700360d6c1b283051d6a17a4039867f099d01ce1ad836500360c14ae680450d4203cc14e8072810f0d6c1b281c680e707940378073057a041c0e880f0808b021c00f80e1053a0d6c18b804526be014c0444045803e03841ad83170c3e185c043801b053a0acca9186a10cfe0a7c1b296cd033a01146fa895c81130d6c00f80e1062e0c642cb8087061e4d7a043c01f01c20d6c082801f06b6006c07082b3263e17cc350829d023e02040b38075090a515401983e3028a0c5c30f939f075d006e00f835b0036515c070401b80360d6ca2b401b803e174c07985f30bd21a842fb8361053a0a7c1ad828f0292022404e82df06e22fd418480870c3e154400d81510512281a04ec0f306ca121472f4089829205bca0580532d7205542e4808725a901ce039831f0d7d01ce16486be80cf08dc092402186c20b6c0108121010209a4312956f0a2259041ad836500ce02fc3d58bcb1be5019e1b2835b032a56540e08611003e57b41b28e40808b028c16d814e806b093417182c1071a0382014ce6d2bd9008e00980e0803b4b2ca1e802302ba22a40ec855301d20d7400e964102fa184407f817080470d749658365003a008c9b886a110ee372c0148611005e00d402288770cc65cc2022c3370e360ce49499075249e4a341418a32805352440d34023803a00a40119319126900a600e836306ca372c04785d900522804077850f04ee49cc8718181230500a6017809d03ee0114039871b29560c5c044402381c21c3c28e401d85c6093437a80e105821854311861d0856016c0f383df02d200941b2801d01ee03bc0118c1f03ba0d8c046401d85c6093437a80e105821854311861d085614a402d81e707be05a4012862b25960d94bc682df003a0b0c01182fd183a018c38d40238bfa076a00ec2c10c561854311861d08565e3416f82e30a5209340f383df00521bd402d8169004a50f49658365003a019c2dc80c8803b038420781990752007417e80ad0046033a00ec27526fa033c04c82e9030e00746b7827f0506148482040cf8932018c0058a5081930f7c01292cb07221052033d78d0dea0322014c6f50c46187430a85290c560d9407494d700525e349d6806705be3d3c064c2fd00c605b2014c6f50c46535c07493ad0c3a1854294943d2f1a1ad431585b9019200a410182e105fa05b4063c35d00c5019e31180c68007535c113804328be1ad4103800302b64afc067812328ae019a001c35b040e033c0c180030215060e17e834d0409033ea6b8f511e9e0c3c2dc80ce8217081c35a94d728be042c0e6830f1ea2137432380670d32064401f410b8d6a535c1ac8207007602f4a2f810b00ce073c01f81830a424eb48a9410ba9ae3d440fe81db0b72042c04a806d03260932001d4d70dea0ab412681cd063612149d68002840f1ad4a6b80be840b0b4c286812283d3010c07040c38186081c0f44017867e17344a68017061105ae09b81c480b70d8c02d800f01c2214c1b2816b2a1e132c361860d2d1a5afc1a583c3029e128cbbb82b30056)))) (q (q (ReplayFast.packedGroup 6 0x7412684d8801b003437a8020801b0034273845710e100860068465003a00245d984e708ae19f400180e0801b003433e80090dea0084070802500062eca012c0210dea06240114021804a0f9400686f5004615940b78033013e002446284e10376005c066831d095e020409a809900410036019809f07ca009433e8009287a0d9400e92cb2d7a1bd44288023034600342b280a100ae2314ade84ab28be0204016821b022a0d4c0c380b50166066c5f0817f027d02861f296bd292600241ae818a80670f94050803300121bdc30682608067031c15d84c72632028401d83e5004a19f42b2802b118a56f4019822b013e00245d981bb257e03346ec8560814319f437a82730045027e9e7809e8103517c0a1813b26360aec04080a1018f1bd401140a187be05bcab98262813f0f7c71d80092736077c5d9809986b21bd434e802280f303a400480790282062a04bc6f525a60d2c01b84f68117025c1d0401b869e006a036c03503ae0754036801700463ac416f874b0c560ac40458f51019e12f41e2849306e9022e01a806504d501de3e884c100ee10ba01ac023001200d413e94d70116026201ac06d0046005c7a780c90b2a155c04f800900d20d8c1ae80350116028204fc0090d6a517c04cc06906ba00d424340638b7a027a02ac15b038a0022011c0630046002404c82272bd2031c02a80f529ae0682063c05500c6010c01180632bd20264113800880c70264011800900c606b40db835d22e9018e04c80230012018c0ae80c680c70264031902301d2008c0ec4063813201540118009035e0d7403190552bd259b47a3409980aa026401180f78a16002207ac055004600241138f1f2bd203cea6b804281bb142c63440bf8a02002202ac149029e008c02a80bf00120cf42e940bf80d20c2202ac14f0292008c004805504f2174c06e87170e8e0fac13340838a1a002202ac14f0292008c00487a70ba5008e01180050366052419180e100ce0c22011c055000a0d3c011801a80ab00141848005029201540d9871d166d01560d9863d000a05244cb86870ba5014e3028b768013020c01b800901ea014c308810f00d203cc02a80f51f721fb43c8862700aa59d405f40f381ea00dc51d8a3d0d0e288a05fc0f50b3e00dc534865d1461020e00480f30106297c07a80f3148e288496187ed0e6206e455d82c71591020e0798a5f0012291c04180f50c7a03cc308832f017e03e453840bf837602fa041c00901e6297c27b81eb148e0a9c07a863d01ee4c943f6873101e6297c0048a4701ea2b24041811881ef03d42d58a7f255e18440888a9e801303cc07b80fd14e21bd407a80f301ee03f45388a3915621844b678a210b5a0cc4123949d00121fbc403817081ff0bd433440fd81ea03cc07b8ac90c62297c308832901f31a1c51c40f780d203e407b803701ea167c0b886110a06299452886db145903e607b803701ea167c12c88c514ce28bc30886db14a503de09380f583c203ce2848170800f07c400340f1823a001a00bc017000d0046008800681df153c00340eb8bb22fba06ac5d9126502ee05d8006819f3b7400340cd9de2001a065c53d000d032667f8006818b10e400340c39a82001a05fc845000d02b627680068147531c003409d8f76001a047c5f1000d02262f68006810f179c00340858bca001a039c5d1000d01b62d9800680d716c400340698d42001a02fc5f9000d014e318863d0d7d00de1a696ac806b0454061402b88aa058a014c241010900860c785f4800f001c04780670041001e00384d7185d008600384d702b1001e014800701c200d40158021000e014c67086db175100d6015802100a600d428186db199100a62b88036804300dc2b88029005616ac00389170c62014c09e80e1295e0082014c029255e00de0038db70a06359a014c029000e36342818d4e800f017c61780370052017c1a18053005601a46f1865900d62cc42d6806d0d2a27cc0038bb50662245c1a2872280db017c325406b806e017c7bd864a80d300dc014805f0686113c33184bb0c95019e1a78013003500de02f8ce9006e00ac19489f2806f017c01b87e725b627cc02f8ce900560ca453c405f80a6023c98c87b9122e195415d85710cc619f4188802b1b56245c957843d00ce17541ae835900be079425c8f7880bf0b2c02f873905b5019e957843d004a198c6d5867d07322314165806706ba0792033c47b0c51014e6478a59005231f402992af1efe00acab089170c6200ac4c88c5d189e31bc5b2868b1941014e10c8caa806f00ac9d98dd6806b140c5c94029806a00a4642802900a600dc647402980a600d40478029122e11842b481751b6e04bc38f864a80a700a4047834f10ee245c260802b0ce2113427e8d790a5e19440298c0b18de1f2c3ec8bf080a7023c01484d702b2198c27e834f122e131406a403780521ee40474035922e00d42b4849502ea056201ac50318dd00a60478917005200d428088fb0c0d00a61838028806b245c52c8461005613040a6834d066616349898a4105ae2fc430887d9065e1cbc40d402b805607bc27e8212805700ac110850b042500ae127802b006a198c0268004806b07fc28482128057084c2818214805305d46174021970a18b45d492af09f62ed200dc877004207140e380292866198c09b8dab2b2a15f4015844f0036) (q (ReplayFast.packedGroup 6 0x56b416c820101ae051a00ac0050cae0004005800d0c6252bc03494870fde1eb410686570dfe15da006c00100d2001432b800d04623154318824b0eae32549578c7507ee318a006c001000a01a432b864f2e761ff43fc86b3001a0aa427f82dd255e4adc0e983d500f50036a1181f48017001432b800100d2036c03885990016521c3f687e70e6e1e1496d830d022e18c432a82fb05560bcc5dd81ed0416037cb408ad280172f4c7c68b668013002c0048a0100ca0d7401781ca8017002caee8003005e070a005c00b0012000400180052632003408d802f0386071c00b865706b21e4c00a87c52ade3904043808901f50056227816f09120054256940b1c8210143564015855e000426384a501864cc400a8e53041a0164afa8329037e084200ac73f041a015402c400dac820072005c00100d10026005945f0012067c1ae804a801700bc0058093038d002e009802f2bba024c0e5400180020d7400d400183760004013800b1b560cb2005c0010376009c6d580410225000600d803f003600ac1b28363037600dc01182b9000208e400584bf24ae44e493892390de245e2005c01b037600ac1b18037004608e4006800906ca0ae40058015085a014200ac32b24dd002e11c842701aa0f041e780150f1200cc357800a80670a6c0318c82805706ec01b805d005603dc019850300ce09b40dd806710ee087435c8294806706ec0338503053500ae0dd8037008a06ec01b802b052200cc01c8877255e088c0f185a10c92087a02ec1bb006e0ca41428c47037600dc2cc8b9d0b51016e27e821080570a4401581f28037000c00d81ba803b00bc00e4057877a471a02ac325065206c2003c753000e02ba027c1cd049a09ec05481c8806300c40c2404b805e069a00ec1c30039006600c80030026016a00cc003000e19f47bf803b0096079c0118f6f0d065c5c00c86f68097010c0164047805a000c3a68004803f00b41628331064a0a42003c00309d20aec0238039084e012c003801f009d001e2138039008e0a3c02581e51efe00b400284e9037601ac003805f00e61dac02e806f06b20d2402a852100ae039403a4007807206ec213804701ca012c0f28f7f005a001427483df0cfa001c11a805d00de0d641a4805500ae0ca421f8075845a06ec15c802d06520cc430482970e521cf497c83010caa18ec2e587d70b4a33e202ec07702620ca42cc827f0a4a468a02bc2b5059901561c996410181012e27484ca808f00e4274803f000600b40028657008e140c2848c8a808f090c282817680430084167404584660ca4623403f8026000a01cc03f2b2201a401f8037255e10b40bb8039008100fe034843118b201a4218842d03c633f47dc87e725b600dc45f802d0f660144004403980a200b601f802d007100fe01f80471cf60112023c505008900fe01f84ff008900fe023801300960d2c373898b008a19641a5803f002e27d41aa83670c621f5c07f404b808a1a4c06940478106011601f80691346295c507804b008a011c27489bd288e1fbc3b9939d0b5600fc02a867314065eb40f5809d01364b644e74055809605240118a0f008a011c27489bd288e1f9c2d586ff256e281c1ea8249139d012e5078045008e13a44de94470fda16ac228809712ae280c739814f055a12ec326866a808f295c02281e707be12d45154045a6321d0c07040418a0e002201fc1bb005b00dc0708067005900e60ab823a805700ac0138039017e113c33195610446011c10f803f2cd212c41cb84b914aa065a01fc12904660aac79b403989f60a32019c0ed0ad208ca015c0330a0200aa019c02b004e0024ab0803309fa3ee43f787ad171215a41df8c6c8067558401b834f008a0b9435c84fd046500ae01383430ad200ac00495610686009c2608033251a3232019c037009500ae01383430ad20372013c003004e35a40338340804f019c27d8112804b022c1d080950195008630e808d004500360c78003801a00e412681cd005a009c0198021004600ac001802528be03cc0b7846727ee188409d93c500fe0e240534039805a000c015945f00120d44a6b820e805b0084011816f004a000c0138467006600aca2f800d001200b472093ad041d00b6070802302de07341268075089e123c24485b904f60ff420187ab005a01bc34d8352804f0084011816f0056002430f861d004e00fc10780390c3a00cc010802302de00ac001945f001a09ec021403f8006009c010802b28be535c021861d0c3e008c0b7803981c2144c1a940278056009c00440338042008c0b78003004a18a2010c037004100ae001802b06ba0292015c00d0006057401184f702de0172012c67b0043003427b400380060d94a1e801d0042008c015800d00120d741b1818b01d21ad472382df05b64d7c05881cd071206f42ed4003803a0084011802b001a002402a802506b600cc0048bb329ae00e400185b91ea23d3c9d6802c806700cc0048bb3001a1864311867b017203ac25b851c8067003403484f6800700245d994d7007e089c001825f02a500b620a874f06fd00960e684d8804319fc0108097001213640048bb3001a000c03a402180420d7400e800900aa062c07486b51c8e01040fc94ab02f5008633f800d001200841ad80251766535c001812d00ea1362012c35d00430024013818b00f2336a00ec00d0012) (ReplayFast.packedGroup 4 0x1d2c1b1835d00da0b7c390862b1cd90026001800d06c60074002800d05a20594004800106060d640e296412bba013424481cd018a02e200ec005001a0b4416a8165001200ec00086190c3a0b0408d8485002e0c0c00e8359038a071caee84ab2b7a007cb3d808500fa082400080ad0176012439f401f800203341e9830f01ce03c200ec00d000218641ac8025038d00360068001002601a43d1800d06ba01940028657004211941f286c6802b019400a401b8626142400f401586ba2cfa006c00d2b2a002401d8015000202f42908b55011e015c2394015801200ec29180bc801b000403480050cae070c0e381292c82040c19a800b001a00541148caf18a22cac27f81b501b2324200ac0150036342c9aa87f90d66508c67a401b8db63e342d28df8802b089413785cd09fe092c40082dd01b20b9a006c7c9038604a4b208103038e0cd400580050cae0004034800d002a006c17d82ab003a016c176401d8002001403486570dfe1cec068401b800a195c000800b001a195403482172e761ff43d6801b0dfe4ee4068401b800a195c000806905da13f417840158f92070cb208103038e0cd40028657000204a4005800d00d218c4a5780150bfe04f4ac8820c802b002400286570002002c242800d0c6252bc0348015062607f406c8cf9039a))) (q (ReplayFast.packedGroup 3 0x400b400b801a0074a2e800100d2002400580030026003c00a806506ba0d8c0e582df008e02dc312812b039a03bc00d8c1e802b000c00a800b8002005c001800d003a5174004875300860d7cae18069162a071c0e1803d066a04a400c816106b209340e6810105be0b6c2388543094e04e49f082a500e6002c00f80e306260154029401f801204cc17f852508bd00760028002801b0034008c0090002000c034801306c6011c3d1400d8006001432b800d0012010cae18091038e0d6412b400d8002005c2cb858d0b2a002404b8023001a1d4c02180110bf60c3c01e80a3015600a2006c0231d62165c0008251006a) (q (ReplayFast.packedGroup 2 0x2c00680150a86076a001c0010b26002418787ce80030004005800d000a000c0048015039a0324023969506b2071a002c0130b16002c0018005002a003c0b7800d0012076c01880070152102cb8b9595009e09340e3806102c21cd41ac8139020100560048752802700243a9800b001a003c1cf81da801f) (ReplayFast.packedGroup 0 0x2d0022000c0008589001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34178 : (runProg 6 (evenMask 217) (s34178,get4 s34178 0) p34178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h52 h64 h77 h78 h87 h91 h94 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34178 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R Z6891 u94 94),(R u1 Z4 1)⟩,⟨Z911,(R (R Z4892 u78 78) u114 114),(R Z7544 u52 52),Z911⟩,⟨Z1959,Z5362,Z1959,Z1959⟩,⟨(R u57 Z2920 57),(R Z5867 u124 124),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4230 u87 87) u114 114),(R Z7051 u52 52),(R u68 Z172 68)⟩,⟨Z1135,(R Z5002 u103 103),(R (R Z7755 u46 46) u94 94),Z1135⟩,⟨Z2177,(R Z5472 u91 91),Z2177,Z2177⟩,⟨Z3158,(R (R Z6254 u77 77) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z398 1),(R Z4612 u124 124),(R Z7182 u77 77),(R u1 Z398 1)⟩,⟨(R Z1420 u32 32),(R Z5101 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z5580,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3488,(R Z6493 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z658,(R (R Z4799 u78 78) u91 91),(R Z7365 u77 77),Z658⟩,⟨Z1735,(R (R Z5247 u87 87) u103 103),Z1735,Z1735⟩,⟨(R u117 Z2739 117),(R Z5748 u103 103),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3713,Z6734,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4036 u78 78),(R Z6921 u77 77),(R u65 Z25 65)⟩,⟨Z970,Z4920,(R Z7601 u46 46),Z970⟩,⟨(R u47 Z1986 47),Z5388,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2939 121),(R Z5992 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z250,(R Z4302 u124 124),Z7077,Z250⟩,⟨(R u96 Z1228 96),Z5021,(R Z7819 u46 46),(R u96 Z1228 96)⟩,⟨Z2219,(R Z5499 u91 91),Z2219,Z2219⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6312 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4722 u124 124),Z7221,(R Z488 u78 78)⟩,⟨Z1506,(R Z5146 u103 103),Z1506,Z1506⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z5666 u114 114),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3540,(R Z6545 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u47 Z714 47),(R Z4818 u78 78),Z7414,(R u47 Z714 47)⟩,⟨Z1790,(R (R Z5274 u87 87) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2756 53),(R Z5775 u114 114),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R (R Z6769 u77 77) u94 94),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4100 u114 114),Z6965,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z4948,(R Z7656 u46 46),(R u68 Z1016 68)⟩,⟨(R Z2079 u103 103),(R Z5416 u124 124),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2955 57),(R Z6106 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z304,Z4388,Z7109,Z304⟩,⟨Z1302,(R Z5051 u124 124),Z1302,Z1302⟩,⟨(R u48 Z2254 48),(R Z5533 u103 103),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3353,(R Z6361 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R Z544 u91 91),(R Z4750 u78 78),(R Z7261 u46 46),(R Z544 u91 91)⟩,⟨Z1569,Z5188,Z1569,Z1569⟩,⟨Z2613,Z5704,Z2613,Z2613⟩,⟨Z3586,Z6606,Z3586,Z3586⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4850 u78 78) u103 103),(R Z7447 u94 94),(R Z752 u77 77)⟩,⟨(R u68 Z1851 68),(R (R (R Z5300 u87 87) u114 114) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),(R (R Z5804 u114 114) u124 124),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3828,Z6801,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4158,Z7001,(R u4 Z155 4)⟩,⟨Z1093,Z4967,(R Z7703 u52 52),Z1093⟩,⟨Z2136,(R Z5452 u91 91),Z2136,Z2136⟩,⟨(R u121 Z3036 121),Z6176,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4538 u103 103),Z7140,(R u4 Z351 4)⟩,⟨Z1338,Z5080,Z1338,Z1338⟩,⟨(R (R Z2344 u77 77) u111 111),Z5555,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3413,(R Z6434 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4775 u78 78) u87 87),(R Z7323 u77 77),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5214 u87 87) u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z5724 u103 103),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3639,(R Z6666 u52 52),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z845 65),(R Z4868 u78 78),(R Z7502 u94 94),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),(R (R Z5321 u91 91) u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2883 u64 64),Z5833,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3863,(R Z6843 u94 94),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3984 u78 78) u87 87),(R Z6897 u46 46),(R u1 Z11 1)⟩,⟨(R Z916 u114 114),(R Z4899 u78 78),Z7572,(R Z916 u114 114)⟩,⟨Z1966,(R Z5368 u103 103),Z1966,Z1966⟩,⟨(R u57 Z2927 57),Z5871,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4246 u87 87),(R (R Z7058 u77 77) u94 94),(R u1 Z176 1)⟩,⟨Z1151,(R Z5007 u103 103),(R (R (R Z7764 u46 46) u52 52) u94 94),Z1151⟩,⟨Z2183,(R Z5479 u91 91),Z2183,Z2183⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6266 u77 77),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4674 u114 114),Z7189,(R u65 Z427 65)⟩,⟨Z1450,Z5111,Z1450,Z1450⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z5584 u124 124),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3498,Z6502,Z3498,Z3498⟩⟩,⟨⟨Z666,(R (R Z4804 u78 78) u91 91),(R (R Z7379 u46 46) u77 77),Z666⟩,⟨Z1743,(R (R Z5258 u87 87) u103 103),Z1743,Z1743⟩,⟨(R u117 Z2743 117),(R Z5752 u103 103),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3737,Z6743,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4044 u78 78),(R (R Z6930 u52 52) u77 77),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R (R Z4926 u87 87) u103 103),(R Z7633 u94 94),(R u4 Z982 4)⟩,⟨(R u48 Z2032 48),(R Z5394 u124 124),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2943 121),(R Z6014 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z264,(R Z4314 u91 91),(R Z7085 u94 94),Z264⟩,⟨(R u57 Z1242 57),Z5027,(R (R Z7838 u46 46) u52 52),(R u57 Z1242 57)⟩,⟨Z2230,(R Z5504 u91 91),Z2230,Z2230⟩,⟨Z3319,Z6322,Z3319,Z3319⟩⟩,⟨⟨Z493,Z4732,Z7232,Z493⟩,⟨Z1510,Z5156,Z1510,Z1510⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z5670,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3547,(R Z6550 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u47 Z718 47),(R Z4824 u78 78),(R Z7424 u94 94),(R u47 Z718 47)⟩,⟨(R Z1813 u103 103),(R Z5281 u87 87),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2760 53),Z5781,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3786,(R (R Z6777 u52 52) u77 77),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4112 u124 124),(R Z6972 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4952 u91 91),Z7673,(R u53 Z1032 53)⟩,⟨Z2083,(R Z5421 u91 91),Z2083,Z2083⟩,⟨(R u121 Z2982 121),Z6126,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4410 u124 124),(R Z7118 u94 94),(R Z329 u103 103)⟩,⟨Z1310,(R Z5055 u124 124),Z1310,Z1310⟩,⟨Z2272,(R Z5538 u103 103),Z2272,Z2272⟩,⟨Z3372,Z6379,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z551 4),(R Z4756 u78 78),(R (R Z7288 u46 46) u52 52),(R u4 Z551 4)⟩,⟨Z1573,Z5192,Z1573,Z1573⟩,⟨Z2647,(R Z5709 u103 103),Z2647,Z2647⟩,⟨Z3594,(R Z6616 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4855 u78 78) u103 103),Z7455,(R Z756 u111 111)⟩,⟨(R u68 Z1859 68),(R Z5305 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),Z5809,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3833,Z6818,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4182,(R Z7007 u52 52),(R u68 Z160 68)⟩,⟨Z1101,(R Z4973 u114 114),(R (R Z7728 u46 46) u52 52),Z1101⟩,⟨Z2151,(R (R Z5456 u91 91) u103 103),Z2151,Z2151⟩,⟨(R (R Z3074 u52 52) u64 64),Z6202,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4546 u103 103),(R Z7150 u52 52),(R u68 Z365 68)⟩,⟨Z1346,Z5086,Z1346,Z1346⟩,⟨Z2379,Z5562,Z2379,Z2379⟩,⟨Z3420,(R Z6454 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4781 u78 78) u87 87) u124 124),(R (R Z7333 u77 77) u94 94),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),(R (R Z5220 u87 87) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),(R (R Z5729 u103 103) u124 124),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3645,(R (R Z6694 u46 46) u52 52),Z3645,Z3645⟩⟩,⟨⟨Z859,(R (R Z4873 u78 78) u124 124),(R Z7510 u52 52),Z859⟩,⟨Z1928,(R Z5325 u91 91),Z1928,Z1928⟩,⟨(R u128 Z2894 128),Z5837,(R u128 Z2894 128),(R u128 Z2894 128)⟩,⟨Z3874,Z6851,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3992 u78 78) u91 91),Z6904,(R u1 Z15 1)⟩,⟨Z938,(R Z4903 u78 78),Z7582,Z938⟩,⟨Z1971,(R Z5372 u103 103),Z1971,Z1971⟩,⟨(R u121 Z2931 121),(R Z5966 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4258,(R (R Z7064 u46 46) u77 77),(R u65 Z207 65)⟩,⟨Z1186,(R Z5011 u103 103),(R Z7785 u52 52),Z1186⟩,⟨Z2187,(R (R Z5485 u91 91) u124 124),Z2187,Z2187⟩,⟨(R Z3209 u94 94),(R (R Z6280 u46 46) u77 77),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z459,(R Z4690 u114 114),Z7193,Z459⟩,⟨Z1472,(R Z5127 u103 103),Z1472,Z1472⟩,⟨(R u47 Z2413 47),(R Z5654 u103 103),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3505,(R Z6526 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z706,(R (R Z4809 u78 78) u91 91),(R (R Z7386 u52 52) u77 77),Z706⟩,⟨(R Z1762 u114 114),(R (R Z5263 u87 87) u103 103),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2748 117),Z5759,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,Z6749,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4058,Z6937,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z4931 u87 87) u114 114),(R Z7643 u94 94),(R u68 Z1002 68)⟩,⟨(R u48 Z2044 48),(R (R Z5405 u114 114) u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2947 57),Z6058,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z277,(R (R Z4358 u91 91) u124 124),(R Z7091 u46 46),Z277⟩,⟨(R u121 Z1271 121),Z5035,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),(R Z5508 u91 91),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3327,Z6328,Z3327,Z3327⟩⟩,⟨⟨Z518,(R (R Z4740 u78 78) u103 103),(R Z7244 u46 46),Z518⟩,⟨Z1520,Z5168,Z1520,Z1520⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5677 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3566,(R (R Z6556 u46 46) u94 94),Z3566,Z3566⟩⟩,⟨⟨Z722,(R Z4840 u78 78),(R Z7434 u94 94),Z722⟩,⟨Z1818,(R (R Z5286 u87 87) u114 114),Z1818,Z1818⟩,⟨(R u117 Z2782 117),Z5785,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3801,Z6787,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4120,(R Z6982 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4957 u91 91),(R (R Z7683 u46 46) u52 52),(R u117 Z1059 117)⟩,⟨(R u121 Z2115 121),(R (R Z5428 u91 91) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3001 57),Z6138,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z334,(R Z4490 u114 114),(R Z7126 u52 52),Z334⟩,⟨Z1317,(R (R Z5070 u87 87) u124 124),Z1317,Z1317⟩,⟨(R Z2292 u124 124),Z5542,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3378,Z6406,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z560 4),(R Z4764 u78 78),(R Z7298 u77 77),(R u4 Z560 4)⟩,⟨Z1595,(R Z5199 u87 87),Z1595,Z1595⟩,⟨Z2661,(R (R Z5714 u103 103) u124 124),Z2661,Z2661⟩,⟨Z3602,Z6634,Z3602,Z3602⟩⟩,⟨⟨(R u48 Z773 48),(R Z4859 u78 78),(R Z7466 u52 52),(R u48 Z773 48)⟩,⟨(R u68 Z1864 68),(R (R Z5310 u87 87) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2833 117),(R Z5814 u124 124),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3840,Z6824,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4194 u87 87) u91 91),(R Z7023 u46 46),(R u68 Z164 68)⟩,⟨Z1121,Z4978,(R Z7736 u94 94),Z1121⟩,⟨Z2163,(R (R (R Z5461 u91 91) u103 103) u124 124),Z2163,Z2163⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6217 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4557,(R Z7161 u52 52),(R u68 Z372 68)⟩,⟨Z1363,(R (R Z5091 u91 91) u103 103),Z1363,Z1363⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z5572 u114 114),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3427,Z6466,Z3427,Z3427⟩⟩,⟨⟨Z603,(R Z4785 u78 78),(R (R Z7343 u77 77) u94 94),Z603⟩,⟨(R u65 Z1698 65),(R Z5225 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),(R (R Z5739 u103 103) u114 114),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3674,Z6719,Z3674,Z3674⟩⟩,⟨⟨Z885,(R Z4878 u78 78),(R Z7518 u46 46),Z885⟩,⟨(R Z1946 u46 46),Z5331,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u128 Z2902 128),(R (R Z5857 u114 114) u124 124),(R u128 Z2902 128),(R u128 Z2902 128)⟩,⟨Z3878,(R Z6870 u46 46),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4020 u78 78),(R Z6915 u52 52),(R u65 Z21 65)⟩,⟨(R Z966 u87 87),(R Z4910 u103 103),(R Z7591 u94 94),(R Z966 u87 87)⟩,⟨Z1975,Z5381,Z1975,Z1975⟩,⟨(R u121 Z2935 121),Z5982,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z225 u77 77),Z4282,Z7071,(R Z225 u77 77)⟩,⟨(R u96 Z1219 96),Z5017,Z7797,(R u96 Z1219 96)⟩,⟨(R u47 Z2194 47),(R (R Z5495 u91 91) u114 114),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u128 Z3244 128),Z6304,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z466,(R Z4712 u124 124),(R Z7200 u52 52),Z466⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z5138 u103 103),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R u47 Z2417 47),(R Z5661 u103 103),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3531,(R Z6538 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z710,(R Z4814 u78 78),(R Z7409 u52 52),Z710⟩,⟨Z1782,(R (R Z5267 u87 87) u103 103),Z1782,Z1782⟩,⟨(R u117 Z2752 117),(R Z5765 u124 124),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,Z6758,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4068,(R Z6949 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4936 u87 87),(R Z7647 u94 94),(R u68 Z1010 68)⟩,⟨Z2068,Z5411,Z2068,Z2068⟩,⟨(R u57 Z2951 57),Z6070,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z290,(R Z4367 u91 91),Z7101,Z290⟩,⟨Z1288,(R Z5045 u114 114),Z1288,Z1288⟩,⟨Z2242,(R Z5529 u124 124),Z2242,Z2242⟩,⟨Z3339,(R Z6336 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z532,(R Z4746 u78 78),(R Z7252 u94 94),Z532⟩,⟨Z1565,(R (R Z5180 u114 114) u124 124),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5686,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,Z6580,Z3577,Z3577⟩⟩,⟨⟨Z736,(R (R Z4846 u78 78) u124 124),(R Z7442 u52 52),Z736⟩,⟨(R u4 Z1831 4),(R Z5290 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2789 117),(R Z5793 u124 124),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3809,Z6795,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4134,(R Z6995 u94 94),(R u4 Z145 4)⟩,⟨Z1076,(R Z4962 u91 91),(R (R Z7693 u46 46) u94 94),Z1076⟩,⟨(R u121 Z2123 121),(R Z5444 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R Z6154 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4512,(R (R Z7133 u46 46) u94 94),(R u4 Z341 4)⟩,⟨Z1330,Z5076,Z1330,Z1330⟩,⟨(R u47 Z2310 47),(R Z5548 u124 124),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3386,Z6418,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4768 u78 78) u87 87),(R (R Z7305 u52 52) u77 77),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5208 u87 87) u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2699,(R Z5720 u103 103),Z2699,Z2699⟩,⟨Z3632,Z6654,Z3632,Z3632⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4864 u78 78),(R Z7477 u52 52),(R (R Z806 u78 78) u112 112)⟩,⟨(R u53 Z1879 53),(R Z5315 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2859,(R (R Z5825 u114 114) u124 124),Z2859,Z2859⟩,⟨Z3859,Z6833,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4206 u87 87),Z7042,(R u68 Z168 68)⟩,⟨(R Z1126 u94 94),Z4998,(R Z7743 u94 94),(R Z1126 u94 94)⟩,⟨Z2173,(R Z5465 u91 91),Z2173,Z2173⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6234 u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4578 u124 124),(R Z7175 u77 77),(R u68 Z379 68)⟩,⟨Z1398,(R (R Z5096 u91 91) u114 114),Z1398,Z1398⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z5576 u114 114),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3456,Z6474,Z3456,Z3456⟩⟩,⟨⟨Z653,(R Z4795 u78 78),(R (R Z7357 u77 77) u94 94),Z653⟩,⟨Z1723,(R Z5231 u87 87),Z1723,Z1723⟩,⟨(R u53 Z2735 53),(R Z5743 u103 103),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3692,Z6725,Z3692,Z3692⟩⟩,⟨⟨Z891,(R Z4882 u78 78),(R Z7526 u94 94),Z891⟩,⟨Z1952,Z5339,Z1952,Z1952⟩,⟨Z2908,(R (R Z5861 u114 114) u124 124),Z2908,Z2908⟩,⟨Z3882,Z6887,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3976 u78 78),Z6892,(R u1 Z8 1)⟩,⟨(R Z913 u114 114),(R (R Z4893 u78 78) u114 114),(R Z7553 u46 46),(R Z913 u114 114)⟩,⟨Z1961,(R Z5364 u103 103),Z1961,Z1961⟩,⟨(R u57 Z2921 57),Z5868,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4232 u87 87) u114 114),(R Z7053 u77 77),(R u68 Z173 68)⟩,⟨Z1137,(R Z5003 u103 103),(R (R Z7757 u52 52) u94 94),Z1137⟩,⟨Z2178,(R Z5476 u91 91),Z2178,Z2178⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6256 u77 77) u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4616,(R (R Z7184 u46 46) u77 77),(R u65 Z415 65)⟩,⟨(R u96 Z1431 96),Z5103,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u48 (R u47 Z2406 47) 48),(R Z5581 u124 124),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3489,(R Z6494 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z660,(R (R Z4801 u78 78) u91 91),(R (R Z7366 u46 46) u77 77),Z660⟩,⟨Z1736,(R Z5248 u87 87),Z1736,Z1736⟩,⟨(R u117 Z2740 117),(R Z5749 u103 103),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3729,(R Z6738 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4038 u78 78) u124 124),(R (R Z6922 u77 77) u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z4921 u87 87),(R Z7603 u52 52),(R u4 Z973 4)⟩,⟨Z1990,Z5389,Z1990,Z1990⟩,⟨(R u121 Z2940 121),Z5998,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z251,Z4306,(R Z7078 u46 46),Z251⟩,⟨(R Z1231 u87 87),Z5024,(R Z7821 u52 52),(R Z1231 u87 87)⟩,⟨Z2223,(R (R Z5500 u91 91) u124 124),Z2223,Z2223⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6316,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z490,(R Z4724 u124 124),(R Z7223 u46 46),Z490⟩,⟨Z1507,(R Z5147 u103 103),Z1507,Z1507⟩,⟨(R u48 (R u47 Z2461 47) 48),Z5667,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3543,(R Z6546 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4820 u78 78) u114 114),Z7418,(R u47 Z715 47)⟩,⟨Z1793,(R Z5275 u87 87),Z1793,Z1793⟩,⟨(R u53 Z2757 53),(R (R Z5776 u114 114) u124 124),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3782,(R Z6773 u77 77),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4104,Z6966,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,(R Z4949 u124 124),Z7662,Z1018⟩,⟨(R (R Z2080 u103 103) u112 112),Z5417,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2956 57),Z6110,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z306,Z4390,Z7112,Z306⟩,⟨Z1304,Z5052,Z1304,Z1304⟩,⟨(R u48 Z2261 48),(R Z5534 u103 103),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3355,(R Z6362 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R Z545 u91 91),(R Z4752 u78 78),(R Z7263 u52 52),(R Z545 u91 91)⟩,⟨Z1570,Z5189,Z1570,Z1570⟩,⟨(R Z2634 u52 52),(R Z5706 u124 124),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3589,Z6608,Z3589,Z3589⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4851 u78 78) u103 103),(R Z7448 u94 94),(R (R Z753 u77 77) u111 111)⟩,⟨(R u68 Z1853 68),(R (R Z5301 u87 87) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2810 53),(R Z5805 u114 114),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3829,(R Z6808 u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4166 u114 114),Z7002,(R u4 Z156 4)⟩,⟨Z1098,(R Z4968 u103 103),Z7718,Z1098⟩,⟨Z2138,(R Z5453 u91 91),Z2138,Z2138⟩,⟨(R u121 Z3037 121),Z6182,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4540 u103 103),(R Z7141 u46 46),(R u4 Z352 4)⟩,⟨(R Z1339 u94 94),Z5083,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z5556 u124 124),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3415,(R Z6442 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4776 u78 78) u87 87),(R (R Z7328 u46 46) u77 77),(R u68 Z583 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5216 u87 87) u91 91) u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2717 u124 124),(R (R Z5726 u103 103) u114 114),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3641,(R Z6673 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4870 u78 78) u114 114),Z7506,(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R Z5322 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2885 u52 52) u64 64),Z5834,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩,⟨Z3866,(R (R Z6844 u46 46) u94 94),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3986 u78 78),(R Z6899 u52 52),(R u1 Z12 1)⟩,⟨Z917,(R Z4900 u78 78),(R Z7574 u46 46),Z917⟩,⟨Z1968,(R Z5369 u103 103),Z1968,Z1968⟩,⟨(R u57 Z2928 57),(R Z5872 u124 124),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4250 u87 87),(R Z7059 u77 77),(R u1 Z180 1)⟩,⟨Z1153,(R Z5008 u103 103),Z7776,Z1153⟩,⟨Z2184,(R Z5480 u91 91),Z2184,Z2184⟩,⟨(R Z3183 u46 46),(R Z6272 u77 77),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4678 u114 114),Z7190,(R u65 Z428 65)⟩,⟨Z1469,(R Z5112 u124 124),Z1469,Z1469⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z5585 u124 124),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3500,Z6514,Z3500,Z3500⟩⟩,⟨⟨Z669,(R (R Z4805 u78 78) u91 91),(R (R Z7381 u52 52) u77 77),Z669⟩,⟨Z1749,(R (R Z5259 u87 87) u103 103),Z1749,Z1749⟩,⟨(R u117 Z2744 117),(R Z5755 u114 114),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,(R Z6744 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4048 u78 78),Z6934,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R Z4927 u87 87),Z7637,(R u4 Z984 4)⟩,⟨Z2033,Z5395,Z2033,Z2033⟩,⟨(R u121 Z2944 121),(R Z6022 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z270,(R (R Z4326 u91 91) u103 103),Z7086,Z270⟩,⟨(R u57 Z1248 57),Z5028,(R (R Z7844 u46 46) u52 52),(R u57 Z1248 57)⟩,⟨Z2235,(R Z5505 u91 91),Z2235,Z2235⟩,⟨Z3321,Z6324,Z3321,Z3321⟩⟩,⟨⟨Z514,(R (R Z4734 u78 78) u87 87),(R Z7238 u94 94),Z514⟩,⟨Z1517,Z5157,Z1517,Z1517⟩,⟨Z2507,Z5671,Z2507,Z2507⟩,⟨Z3550,(R Z6552 u94 94),Z3550,Z3550⟩⟩,⟨⟨Z719,(R Z4825 u78 78),Z7428,Z719⟩,⟨(R Z1814 u103 103),(R (R Z5282 u87 87) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2761 53),Z5782,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3787,Z6781,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4114,Z6975,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4954 u91 91),(R Z7674 u46 46),(R u53 Z1038 53)⟩,⟨(R u57 Z2086 57),(R Z5423 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z6129 u94 94),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4414,Z7119,(R (R Z330 u87 87) u103 103)⟩,⟨Z1311,Z5056,Z1311,Z1311⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z5539 u103 103) u124 124),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3373,(R Z6386 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4757 u78 78) u103 103),(R Z7295 u77 77),(R u4 Z554 4)⟩,⟨(R u96 Z1582 96),(R (R Z5193 u87 87) u91 91),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2648,(R (R Z5711 u103 103) u114 114),Z2648,Z2648⟩,⟨Z3595,(R Z6622 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R (R Z4856 u78 78) u103 103) u124 124),Z7456,(R (R Z757 u77 77) u111 111)⟩,⟨(R u68 Z1860 68),(R Z5306 u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z5811 u124 124),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3835,(R Z6819 u94 94),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4186,Z7009,(R u68 Z161 68)⟩,⟨Z1105,Z4975,(R Z7733 u94 94),Z1105⟩,⟨(R Z2157 u46 46),(R (R (R Z5458 u91 91) u103 103) u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3075 u64 64),Z6206,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4548 u103 103),Z7152,(R u68 Z366 68)⟩,⟨Z1347,Z5087,Z1347,Z1347⟩,⟨Z2380,(R Z5563 u124 124),Z2380,Z2380⟩,⟨Z3422,(R Z6456 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4782 u78 78) u87 87),(R Z7334 u77 77),(R u68 Z590 68)⟩,⟨(R u1 Z1668 1),(R (R Z5221 u87 87) u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2724 53),(R Z5730 u103 103),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3647,Z6716,Z3647,Z3647⟩⟩,⟨⟨Z864,(R Z4874 u78 78),(R Z7512 u94 94),Z864⟩,⟨Z1931,(R Z5326 u91 91),Z1931,Z1931⟩,⟨(R u128 Z2896 128),(R (R Z5854 u114 114) u124 124),(R u128 Z2896 128),(R u128 Z2896 128)⟩,⟨Z3875,(R Z6852 u46 46),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3994 u78 78),Z6906,(R u1 Z17 1)⟩,⟨Z940,Z4905,(R Z7584 u46 46),Z940⟩,⟨Z1972,Z5373,Z1972,Z1972⟩,⟨(R u121 Z2932 121),Z5970,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4266,(R (R Z7066 u52 52) u77 77),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),Z5012,(R Z7787 u46 46),(R Z1203 u32 32)⟩,⟨Z2188,(R Z5486 u91 91),Z2188,Z2188⟩,⟨Z3211,(R (R Z6286 u52 52) u77 77),Z3211,Z3211⟩⟩,⟨⟨Z461,(R Z4692 u114 114),Z7196,Z461⟩,⟨Z1473,(R Z5135 u124 124),Z1473,Z1473⟩,⟨(R u47 Z2414 47),(R (R Z5657 u103 103) u114 114),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3527,(R Z6533 u94 94),Z3527,Z3527⟩⟩,⟨⟨Z707,(R (R (R Z4810 u78 78) u91 91) u124 124),(R (R Z7388 u46 46) u77 77),Z707⟩,⟨(R Z1763 u114 114),(R (R Z5264 u87 87) u103 103),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2749 117),Z5760,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3759,Z6751,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4060,Z6940,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4932 u87 87),(R Z7644 u94 94),(R u68 Z1004 68)⟩,⟨(R u48 Z2047 48),(R Z5406 u114 114),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2948 57),(R Z6061 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4362 u91 91),(R Z7093 u52 52),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),(R Z5042 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R Z5521 u103 103),Z2239,Z2239⟩,⟨Z3331,Z6330,Z3331,Z3331⟩⟩,⟨⟨Z520,(R Z4742 u78 78),(R Z7248 u94 94),Z520⟩,⟨(R Z1526 u32 32),Z5170,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5678,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3568,(R (R Z6561 u52 52) u94 94),Z3568,Z3568⟩⟩,⟨⟨(R u47 Z723 47),(R Z4841 u78 78),Z7438,(R u47 Z723 47)⟩,⟨(R u4 Z1822 4),(R Z5287 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2783 117),(R Z5787 u124 124),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3803,Z6788,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4122 u87 87),(R Z6990 u52 52),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4958 u91 91),(R Z7688 u94 94),(R u117 Z1067 117)⟩,⟨(R u121 Z2117 121),(R Z5429 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3002 57),Z6145,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4498,(R Z7128 u94 94),(R u4 Z335 4)⟩,⟨Z1322,(R Z5072 u87 87),Z1322,Z1322⟩,⟨(R (R Z2293 u112 112) u124 124),Z5543,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3382,(R Z6409 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4765 u78 78) u124 124),(R Z7301 u77 77),(R u4 Z561 4)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5200 u87 87),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2663,(R Z5715 u103 103),Z2663,Z2663⟩,⟨Z3603,(R Z6638 u46 46),Z3603,Z3603⟩⟩,⟨⟨(R Z779 u32 32),(R Z4860 u78 78),(R Z7472 u52 52),(R Z779 u32 32)⟩,⟨Z1865,(R (R Z5311 u87 87) u124 124),Z1865,Z1865⟩,⟨(R u117 Z2834 117),(R Z5815 u124 124),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3841,(R Z6825 u46 46),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4195 u87 87) u91 91),(R Z7025 u52 52),(R u68 Z165 68)⟩,⟨(R Z1123 u94 94),(R Z4991 u103 103),(R (R Z7737 u46 46) u94 94),(R Z1123 u94 94)⟩,⟨Z2164,(R (R Z5462 u91 91) u103 103),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4559,(R Z7163 u46 46),(R u68 Z373 68)⟩,⟨Z1367,(R Z5092 u91 91),Z1367,Z1367⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z5573 u114 114),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3428,Z6469,Z3428,Z3428⟩⟩,⟨⟨Z609,(R (R Z4788 u78 78) u103 103),(R (R Z7349 u46 46) u77 77),Z609⟩,⟨(R u65 Z1700 65),(R Z5227 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3675,(R Z6721 u94 94),Z3675,Z3675⟩⟩,⟨⟨Z887,(R Z4879 u78 78),(R Z7520 u52 52),Z887⟩,⟨(R Z1948 u46 46),Z5332,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 Z2903 128),(R Z5858 u114 114),(R u128 Z2903 128),(R u128 Z2903 128)⟩,⟨Z3879,(R Z6872 u52 52),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4026 u78 78) u114 114),(R Z6917 u77 77),(R u65 Z22 65)⟩,⟨(R Z967 u91 91),(R Z4915 u114 114),(R Z7592 u94 94),(R Z967 u91 91)⟩,⟨Z1976,Z5382,Z1976,Z1976⟩,⟨(R u121 Z2936 121),Z5986,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z228,(R Z4290 u114 114),(R Z7072 u94 94),Z228⟩,⟨(R u96 Z1222 96),(R Z5018 u124 124),(R Z7801 u52 52),(R u96 Z1222 96)⟩,⟨(R u47 Z2196 47),(R (R (R Z5496 u91 91) u114 114) u124 124),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u128 Z3246 128),Z6306,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z476,Z4714,(R Z7213 u52 52),Z476⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z5142 u103 103) u114 114),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u47 Z2418 47),(R Z5662 u103 103),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3534,(R Z6540 u94 94),Z3534,Z3534⟩⟩,⟨⟨Z711,(R (R Z4815 u78 78) u103 103),Z7411,Z711⟩,⟨Z1787,(R Z5269 u87 87),Z1787,Z1787⟩,⟨Z2753,Z5766,Z2753,Z2753⟩,⟨Z3775,(R Z6760 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4080 u103 103),Z6953,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4937 u91 91),(R (R Z7648 u46 46) u94 94),(R u68 Z1012 68)⟩,⟨Z2072,(R Z5412 u124 124),Z2072,Z2072⟩,⟨(R u57 Z2952 57),Z6078,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z301,Z4374,(R Z7103 u46 46),Z301⟩,⟨Z1291,(R Z5046 u114 114),Z1291,Z1291⟩,⟨(R u48 Z2243 48),Z5530,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3341,(R Z6342 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z540 u91 91),(R Z4747 u78 78),(R (R Z7253 u46 46) u94 94),(R Z540 u91 91)⟩,⟨Z1566,(R Z5181 u114 114),Z1566,Z1566⟩,⟨(R Z2581 u52 52),(R Z5697 u114 114),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3579,(R Z6588 u46 46),Z3579,Z3579⟩⟩,⟨⟨Z737,(R Z4847 u78 78),(R Z7444 u94 94),Z737⟩,⟨(R u4 Z1833 4),(R Z5291 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,Z5794,Z2806,Z2806⟩,⟨Z3823,(R Z6796 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4142,(R Z6996 u94 94),(R u4 Z152 4)⟩,⟨Z1087,(R (R Z4963 u91 91) u124 124),(R (R Z7695 u52 52) u94 94),Z1087⟩,⟨(R u121 Z2125 121),(R Z5445 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z6156 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4520 u103 103),(R (R Z7135 u52 52) u94 94),(R u4 Z345 4)⟩,⟨(R Z1335 u94 94),(R Z5077 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2320 u46 46),Z5549,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3388,Z6422,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4769 u78 78) u87 87) u91 91),(R (R Z7310 u77 77) u94 94),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5210 u87 87) u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z5721 u103 103),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3633,Z6656,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4865 u78 78) u124 124),(R Z7479 u46 46),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),(R (R Z5316 u91 91) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2875,(R Z5827 u114 114),Z2875,Z2875⟩,⟨Z3860,(R Z6835 u46 46),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4210 u87 87) u103 103),(R Z7043 u94 94),(R u68 Z169 68)⟩,⟨(R Z1127 u94 94),(R Z4999 u124 124),(R (R Z7746 u52 52) u94 94),(R Z1127 u94 94)⟩,⟨Z2174,(R (R Z5467 u91 91) u114 114),Z2174,Z2174⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6236 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z387,Z4586,(R Z7176 u77 77),Z387⟩,⟨Z1403,(R Z5097 u91 91),Z1403,Z1403⟩,⟨(R u48 (R u47 Z2402 47) 48),Z5577,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3469,(R Z6478 u46 46),Z3469,Z3469⟩⟩,⟨⟨Z654,(R (R Z4796 u78 78) u124 124),(R (R (R Z7358 u46 46) u77 77) u94 94),Z654⟩,⟨Z1726,(R (R Z5232 u87 87) u124 124),Z1726,Z1726⟩,⟨(R u53 Z2736 53),(R (R Z5744 u103 103) u124 124),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3707,(R Z6727 u46 46),Z3707,Z3707⟩⟩,⟨⟨Z892,(R (R Z4889 u78 78) u114 114),(R (R Z7527 u46 46) u94 94),Z892⟩,⟨Z1954,(R Z5352 u103 103),Z1954,Z1954⟩,⟨(R u57 Z2914 57),(R Z5862 u114 114),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3883,Z6888,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3978 u78 78),Z6893,(R u1 Z9 1)⟩,⟨(R Z914 u114 114),(R Z4896 u78 78),(R (R Z7562 u46 46) u52 52),(R Z914 u114 114)⟩,⟨Z1963,(R Z5365 u103 103),Z1963,Z1963⟩,⟨(R u57 Z2922 57),(R Z5869 u124 124),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4238 u87 87),(R Z7056 u77 77),(R u68 Z174 68)⟩,⟨Z1143,(R Z5004 u103 103),(R (R Z7759 u46 46) u94 94),Z1143⟩,⟨Z2180,(R Z5477 u91 91),Z2180,Z2180⟩,⟨(R Z3180 u64 64),(R Z6260 u77 77),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4620,(R (R Z7186 u52 52) u77 77),(R u65 Z421 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5104 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z5582,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3493,Z6498,Z3493,Z3493⟩⟩,⟨⟨Z663,(R (R (R Z4802 u78 78) u91 91) u103 103),(R (R Z7368 u52 52) u77 77),Z663⟩,⟨Z1739,(R Z5254 u87 87),Z1739,Z1739⟩,⟨(R u117 Z2741 117),(R (R Z5750 u103 103) u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3733,Z6740,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4040 u78 78) u124 124),(R Z6923 u77 77),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R (R Z4922 u87 87) u91 91),(R Z7619 u46 46),(R u4 Z976 4)⟩,⟨(R u47 Z1995 47),Z5392,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2941 121),Z6006,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z254,Z4310,(R Z7080 u52 52),Z254⟩,⟨Z1235,Z5025,(R Z7833 u46 46),Z1235⟩,⟨Z2224,(R Z5501 u91 91),Z2224,Z2224⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z6318,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4726 u124 124),(R Z7225 u52 52),(R Z491 u78 78)⟩,⟨Z1508,Z5149,Z1508,Z1508⟩,⟨(R u48 (R u47 Z2463 47) 48),Z5668,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3545,(R Z6548 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z716,(R Z4822 u78 78),(R Z7421 u52 52),Z716⟩,⟨Z1799,(R Z5276 u87 87),Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R Z5777 u114 114),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3783,(R Z6774 u77 77),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4106,(R Z6967 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4950,(R Z7665 u52 52),Z1023⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5419 u91 91),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2978 121),Z6112,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z307,(R Z4398 u114 114),(R Z7114 u46 46),Z307⟩,⟨Z1305,Z5053,Z1305,Z1305⟩,⟨Z2266,(R (R Z5536 u103 103) u114 114),Z2266,Z2266⟩,⟨Z3357,Z6370,Z3357,Z3357⟩⟩,⟨⟨Z546,(R (R Z4753 u78 78) u91 91),(R Z7279 u46 46),Z546⟩,⟨Z1571,(R Z5190 u124 124),Z1571,Z1571⟩,⟨(R Z2635 u52 52),Z5707,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3591,Z6610,Z3591,Z3591⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R (R Z4853 u78 78) u103 103) u114 114),(R (R Z7449 u46 46) u94 94),(R (R Z754 u77 77) u111 111)⟩,⟨(R u68 Z1854 68),(R (R Z5302 u87 87) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),(R Z5806 u114 114),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3830,Z6809,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4174,Z7003,(R u4 Z157 4)⟩,⟨Z1099,Z4970,(R Z7719 u46 46),Z1099⟩,⟨Z2140,(R (R Z5454 u91 91) u103 103),Z2140,Z2140⟩,⟨(R u121 Z3039 121),(R Z6193 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4542 u103 103) u124 124),(R Z7143 u52 52),(R u4 Z353 4)⟩,⟨(R Z1340 u94 94),Z5084,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2346 u77 77),Z5557,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3417,Z6450,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4779 u78 78) u87 87),(R (R Z7330 u52 52) u77 77),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5218 u87 87) u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z5727 u103 103),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3642,(R Z6674 u46 46),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R Z4871 u78 78),Z7507,(R u65 Z851 65)⟩,⟨(R u117 Z1917 117),(R Z5323 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u128 Z2890 128),(R Z5835 u124 124),(R u128 Z2890 128),(R u128 Z2890 128)⟩,⟨Z3868,(R (R Z6846 u52 52) u94 94),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3987 u78 78),(R Z6901 u77 77),(R u1 Z13 1)⟩,⟨Z926,(R (R Z4901 u78 78) u124 124),(R Z7576 u52 52),Z926⟩,⟨Z1969,(R (R Z5370 u103 103) u124 124),Z1969,Z1969⟩,⟨(R u57 Z2929 57),(R Z5914 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4251 u87 87),(R Z7060 u77 77),(R u1 Z186 1)⟩,⟨Z1155,(R (R Z5009 u103 103) u124 124),Z7782,Z1155⟩,⟨Z2185,(R Z5483 u91 91),Z2185,Z2185⟩,⟨(R u128 Z3196 128),(R Z6274 u77 77),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4682 u114 114) u124 124),Z7191,(R Z436 u77 77)⟩,⟨Z1470,Z5113,Z1470,Z1470⟩,⟨(R u48 (R u47 Z2411 47) 48),Z5586,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3501,(R Z6518 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4807 u78 78) u91 91) u114 114),(R Z7383 u77 77),(R Z678 u46 46)⟩,⟨Z1760,(R (R Z5260 u87 87) u103 103),Z1760,Z1760⟩,⟨(R u117 Z2745 117),Z5757,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,(R Z6746 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4052,Z6935,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z4928 u87 87),(R Z7639 u46 46),(R u4 Z987 4)⟩,⟨(R u48 Z2038 48),Z5396,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2945 121),Z6050,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4346 u91 91) u114 114),Z7087,(R Z275 u78 78)⟩,⟨(R u121 Z1268 121),Z5032,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u111 111),(R (R Z5506 u91 91) u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3323,Z6325,Z3323,Z3323⟩⟩,⟨⟨Z515,(R (R Z4736 u78 78) u91 91),Z7239,Z515⟩,⟨Z1518,(R Z5162 u124 124),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5675,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3563,(R (R Z6553 u46 46) u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4838 u78 78) u103 103),Z7429,(R u47 Z720 47)⟩,⟨Z1815,(R Z5283 u87 87),Z1815,Z1815⟩,⟨(R u53 Z2762 53),(R Z5783 u124 124),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3789,Z6782,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4116,Z6976,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4955 u91 91) u103 103),(R Z7676 u52 52),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),(R (R Z5425 u91 91) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,(R Z6130 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z4416,Z7122,(R (R Z332 u87 87) u103 103)⟩,⟨Z1313,(R (R Z5058 u87 87) u91 91),Z1313,Z1313⟩,⟨(R Z2290 u112 112),(R Z5540 u103 103),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3375,(R Z6394 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z555 4),(R Z4759 u78 78),(R Z7296 u77 77),(R u4 Z555 4)⟩,⟨(R u96 Z1583 96),(R Z5194 u87 87),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2649,(R Z5712 u103 103),Z2649,Z2649⟩,⟨Z3596,Z6630,Z3596,Z3596⟩⟩,⟨⟨Z758,(R (R Z4857 u78 78) u103 103),(R Z7457 u46 46),Z758⟩,⟨(R u68 Z1862 68),(R (R Z5307 u87 87) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),Z5812,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3837,Z6820,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4188,Z7010,(R u68 Z162 68)⟩,⟨Z1108,(R Z4976 u124 124),(R Z7734 u94 94),Z1108⟩,⟨(R Z2159 u46 46),(R (R Z5459 u91 91) u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3076 u52 52),Z6212,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4550 u103 103),(R Z7156 u52 52),(R u68 Z367 68)⟩,⟨Z1349,(R Z5088 u91 91),Z1349,Z1349⟩,⟨Z2382,Z5564,Z2382,Z2382⟩,⟨Z3424,Z6458,Z3424,Z3424⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4783 u78 78) u87 87),(R Z7337 u77 77),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R Z5223 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),(R Z5731 u103 103),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3651,Z6717,Z3651,Z3651⟩⟩,⟨⟨Z879,(R Z4875 u78 78),Z7513,Z879⟩,⟨Z1937,Z5328,Z1937,Z1937⟩,⟨(R u128 Z2899 128),(R Z5855 u114 114),(R u128 Z2899 128),(R u128 Z2899 128)⟩,⟨Z3876,(R Z6854 u52 52),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3996 u78 78),Z6908,(R u1 Z18 1)⟩,⟨Z941,(R Z4906 u91 91),(R Z7586 u52 52),Z941⟩,⟨Z1973,Z5374,Z1973,Z1973⟩,⟨(R u121 Z2933 121),Z5974,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4270 u103 103),Z7068,(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),Z5013,(R Z7789 u52 52),(R Z1207 u32 32)⟩,⟨Z2189,(R Z5487 u91 91),Z2189,Z2189⟩,⟨(R Z3233 u64 64),Z6298,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z462,Z4702,Z7197,Z462⟩,⟨(R Z1495 u94 94),Z5136,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u47 Z2415 47),(R Z5659 u103 103),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3528,(R Z6534 u94 94),Z3528,Z3528⟩⟩,⟨⟨Z708,(R (R Z4811 u78 78) u91 91),Z7400,Z708⟩,⟨(R Z1764 u114 114),(R (R (R Z5265 u87 87) u103 103) u124 124),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2750 117),(R Z5762 u114 114),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3761,(R Z6754 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4062 u91 91),(R Z6942 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4934 u87 87) u124 124),(R Z7645 u94 94),(R u68 Z1006 68)⟩,⟨(R u48 Z2050 48),(R Z5407 u114 114),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2949 57),(R Z6062 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4364 u91 91),Z7095,(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5043 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),Z5523,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3333,Z6332,Z3333,Z3333⟩⟩,⟨⟨Z523,(R Z4743 u78 78),(R Z7250 u94 94),Z523⟩,⟨Z1553,Z5171,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5679,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,(R (R Z6562 u52 52) u94 94),Z3570,Z3570⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4843 u78 78) u114 114),Z7439,(R u47 Z724 47)⟩,⟨(R u4 Z1825 4),(R Z5288 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2787 117),Z5788,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3806,(R Z6789 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4126,(R Z6992 u94 94),(R u4 Z143 4)⟩,⟨(R u117 Z1069 117),(R (R Z4960 u91 91) u114 114),(R Z7691 u94 94),(R u117 Z1069 117)⟩,⟨(R u121 Z2119 121),(R Z5430 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3003 57),Z6148,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4502 u124 124),(R Z7131 u94 94),(R u4 Z339 4)⟩,⟨Z1328,(R Z5073 u91 91),Z1328,Z1328⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5545 u114 114),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3384,(R Z6410 u94 94),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z563 4),(R Z4766 u78 78),(R Z7302 u77 77),(R u4 Z563 4)⟩,⟨(R u96 Z1637 96),(R Z5206 u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2665,(R Z5716 u103 103),Z2665,Z2665⟩,⟨Z3613,(R Z6646 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4862 u78 78) u114 114),Z7474,(R u96 Z790 96)⟩,⟨Z1871,(R Z5312 u87 87),Z1871,Z1871⟩,⟨(R u117 Z2843 117),Z5816,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3854,(R Z6827 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4198 u87 87),(R Z7027 u46 46),(R u68 Z166 68)⟩,⟨(R Z1124 u94 94),Z4992,(R (R Z7739 u52 52) u94 94),(R Z1124 u94 94)⟩,⟨Z2166,(R (R Z5463 u91 91) u103 103),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6220 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4566 u114 114),(R (R Z7168 u46 46) u52 52),(R u68 Z377 68)⟩,⟨Z1394,(R Z5093 u91 91),Z1394,Z1394⟩,⟨(R (R Z2398 u78 78) u112 112),(R (R Z5574 u114 114) u124 124),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3430,Z6470,Z3430,Z3430⟩⟩,⟨⟨Z615,(R Z4791 u78 78),(R (R Z7353 u77 77) u94 94),Z615⟩,⟨Z1706,(R (R Z5229 u87 87) u114 114),Z1706,Z1706⟩,⟨(R u53 Z2731 53),(R (R Z5741 u103 103) u114 114),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3677,Z6722,Z3677,Z3677⟩⟩,⟨⟨Z888,(R (R Z4880 u78 78) u124 124),(R Z7522 u94 94),Z888⟩,⟨(R Z1949 u46 46),Z5336,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2904,(R Z5859 u114 114),Z2904,Z2904⟩,⟨Z3880,(R Z6874 u46 46),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u78 78),(R Z6919 u77 77),(R u65 Z23 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4918 u124 124),(R (R Z7593 u46 46) u94 94),(R (R Z968 u87 87) u91 91)⟩,⟨(R u47 Z1982 47),Z5386,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2937 121),(R Z5989 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z248,Z4294,Z7073,Z248⟩,⟨(R u96 Z1223 96),Z5019,(R Z7806 u52 52),(R u96 Z1223 96)⟩,⟨Z2198,(R (R Z5497 u91 91) u114 114),Z2198,Z2198⟩,⟨(R Z3263 u111 111),(R Z6309 u94 94),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z482,Z4718,(R Z7217 u94 94),Z482⟩,⟨(R Z1499 u77 77),(R Z5144 u103 103),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u47 Z2419 47),Z5663,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3536,(R Z6541 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u47 Z712 47),(R Z4816 u78 78),Z7412,(R u47 Z712 47)⟩,⟨Z1788,(R (R Z5271 u87 87) u114 114),Z1788,Z1788⟩,⟨(R u53 Z2754 53),Z5767,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R Z6764 u77 77),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4088,(R Z6957 u52 52),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z4938,(R (R Z7650 u52 52) u94 94),(R u68 Z1013 68)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5413,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2953 57),(R Z6086 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z302,(R Z4378 u103 103),Z7107,Z302⟩,⟨Z1299,(R Z5048 u124 124),Z1299,Z1299⟩,⟨Z2245,Z5531,Z2245,Z2245⟩,⟨Z3351,Z6350,Z3351,Z3351⟩⟩,⟨⟨Z541,(R (R Z4748 u78 78) u124 124),(R (R Z7255 u52 52) u94 94),Z541⟩,⟨Z1567,(R Z5182 u114 114),Z1567,Z1567⟩,⟨(R Z2582 u52 52),Z5701,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3583,(R Z6594 u52 52),Z3583,Z3583⟩⟩,⟨⟨Z739,(R Z4848 u78 78),(R Z7445 u94 94),Z739⟩,⟨(R u4 Z1836 4),(R (R Z5298 u87 87) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2807 53),Z5795,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3826,Z6798,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4146 u103 103),(R (R Z6997 u46 46) u94 94),(R u4 Z153 4)⟩,⟨Z1088,(R Z4964 u91 91),Z7699,Z1088⟩,⟨(R u121 Z2126 121),(R Z5450 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),(R Z6162 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4530 u103 103) u114 114),Z7137,(R u4 Z346 4)⟩,⟨(R Z1336 u94 94),Z5078,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2326,Z5550,Z2326,Z2326⟩,⟨Z3390,Z6426,Z3390,Z3390⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4770 u78 78) u87 87),(R Z7320 u77 77),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2714 u114 114) u124 124),(R (R Z5722 u103 103) u124 124),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3635,(R Z6658 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z840 65),(R Z4866 u78 78),(R (R Z7484 u46 46) u52 52),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z5318 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2880 u52 52) u64 64),Z5830,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,⟨Z3861,(R Z6839 u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4214 u87 87),Z7044,(R u68 Z170 68)⟩,⟨(R Z1128 u94 94),Z5000,(R Z7749 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,(R Z5469 u91 91),Z2175,Z2175⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6250 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4592,(R (R Z7178 u77 77) u94 94),(R u1 Z389 1)⟩,⟨Z1404,(R Z5098 u91 91),Z1404,Z1404⟩,⟨(R u48 (R u47 Z2403 47) 48),(R Z5578 u124 124),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3470,(R Z6480 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z655,(R Z4797 u78 78),(R (R (R Z7360 u52 52) u77 77) u94 94),Z655⟩,⟨Z1729,(R Z5233 u87 87),Z1729,Z1729⟩,⟨(R u117 Z2737 117),(R Z5745 u103 103),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3708,(R Z6732 u77 77),Z3708,Z3708⟩⟩,⟨⟨Z895,(R (R Z4890 u78 78) u114 114),(R (R Z7529 u52 52) u94 94),Z895⟩,⟨Z1955,Z5353,Z1955,Z1955⟩,⟨(R u57 Z2916 57),Z5865,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3884,Z6889,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3982 u78 78) u87 87),Z6895,(R u1 Z10 1)⟩,⟨(R Z915 u114 114),(R Z4897 u78 78),(R Z7568 u94 94),(R Z915 u114 114)⟩,⟨Z1965,(R (R Z5367 u103 103) u114 114),Z1965,Z1965⟩,⟨(R u57 Z2926 57),(R Z5870 u124 124),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z175,(R (R Z4242 u87 87) u124 124),(R Z7057 u77 77),Z175⟩,⟨Z1146,(R (R Z5006 u103 103) u114 114),(R (R Z7761 u52 52) u94 94),Z1146⟩,⟨Z2181,(R (R Z5478 u91 91) u124 124),Z2181,Z2181⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6262 u77 77),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4638 u124 124),Z7188,(R u65 Z422 65)⟩,⟨Z1447,Z5107,Z1447,Z1447⟩,⟨(R u48 (R u47 Z2408 47) 48),Z5583,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3495,Z6501,Z3495,Z3495⟩⟩,⟨⟨Z664,(R (R Z4803 u78 78) u91 91),(R (R Z7373 u46 46) u77 77),Z664⟩,⟨Z1740,(R Z5257 u87 87),Z1740,Z1740⟩,⟨(R u117 Z2742 117),(R (R Z5751 u103 103) u124 124),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3735,Z6742,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4042 u78 78),(R (R Z6928 u46 46) u77 77),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z4923 u87 87),(R Z7621 u52 52),(R u4 Z978 4)⟩,⟨Z2030,Z5393,Z2030,Z2030⟩,⟨(R u121 Z2942 121),Z6010,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z257,Z4312,Z7083,Z257⟩,⟨(R u57 Z1239 57),(R Z5026 u124 124),(R Z7835 u52 52),(R u57 Z1239 57)⟩,⟨Z2225,(R Z5502 u91 91),Z2225,Z2225⟩,⟨Z3317,Z6320,Z3317,Z3317⟩⟩,⟨⟨(R Z492 u78 78),Z4730,(R Z7228 u94 94),(R Z492 u78 78)⟩,⟨Z1509,(R Z5151 u114 114),Z1509,Z1509⟩,⟨(R u48 Z2472 48),(R Z5669 u124 124),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3546,(R Z6549 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z717,(R (R Z4823 u78 78) u124 124),Z7423,Z717⟩,⟨Z1805,(R Z5277 u87 87),Z1805,Z1805⟩,⟨(R u53 Z2759 53),(R Z5778 u114 114),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3784,(R (R Z6775 u46 46) u77 77),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4108,(R Z6969 u52 52),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4951,Z7667,(R u53 Z1027 53)⟩,⟨(R Z2082 u112 112),(R (R Z5420 u91 91) u103 103),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2979 121),Z6114,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z328 u87 87),Z4406,(R Z7116 u52 52),(R Z328 u87 87)⟩,⟨Z1308,(R Z5054 u124 124),Z1308,Z1308⟩,⟨Z2270,(R Z5537 u103 103),Z2270,Z2270⟩,⟨Z3359,Z6377,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z548 4),(R Z4754 u78 78),(R Z7281 u52 52),(R u4 Z548 4)⟩,⟨Z1572,(R Z5191 u124 124),Z1572,Z1572⟩,⟨Z2639,(R Z5708 u103 103),Z2639,Z2639⟩,⟨Z3593,(R Z6614 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R Z4854 u78 78) u103 103),(R (R Z7451 u52 52) u94 94),(R (R Z755 u77 77) u111 111)⟩,⟨(R u68 Z1857 68),(R Z5303 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),Z5807,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3832,Z6812,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4178 u124 124),(R Z7005 u46 46),(R u4 Z158 4)⟩,⟨Z1100,Z4971,(R Z7721 u52 52),Z1100⟩,⟨Z2145,(R (R Z5455 u91 91) u103 103),Z2145,Z2145⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z6194 u94 94),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4544 u103 103) u124 124),Z7146,(R u68 Z361 68)⟩,⟨Z1343,(R Z5085 u124 124),Z1343,Z1343⟩,⟨(R (R Z2347 u77 77) u111 111),Z5558,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3418,(R Z6453 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4780 u78 78) u87 87),(R Z7332 u77 77),(R u68 Z587 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5219 u87 87) u91 91) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u53 Z2721 53),(R Z5728 u103 103),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3644,(R Z6682 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R Z4872 u78 78),(R Z7508 u46 46),(R u65 Z854 65)⟩,⟨Z1924,(R (R Z5324 u91 91) u124 124),Z1924,Z1924⟩,⟨(R u128 Z2893 128),(R Z5836 u124 124),(R u128 Z2893 128),(R u128 Z2893 128)⟩,⟨Z3873,Z6850,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3988 u78 78),Z6902,(R u1 Z14 1)⟩,⟨Z935,(R (R Z4902 u78 78) u124 124),(R Z7578 u94 94),Z935⟩,⟨Z1970,(R Z5371 u103 103),Z1970,Z1970⟩,⟨(R u121 Z2930 121),Z5958,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4254 u91 91),(R Z7062 u77 77),(R u65 Z202 65)⟩,⟨Z1182,(R Z5010 u103 103),(R Z7783 u46 46),Z1182⟩,⟨Z2186,(R Z5484 u91 91),Z2186,Z2186⟩,⟨(R u128 Z3198 128),(R (R Z6278 u46 46) u77 77),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z440,(R Z4686 u114 114),(R Z7192 u94 94),Z440⟩,⟨Z1471,Z5114,Z1471,Z1471⟩,⟨(R u47 Z2412 47),(R Z5653 u103 103),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3503,(R Z6520 u46 46),Z3503,Z3503⟩⟩,⟨⟨Z705,(R (R Z4808 u78 78) u91 91),(R (R Z7384 u46 46) u77 77),Z705⟩,⟨(R Z1761 u114 114),(R (R (R Z5262 u87 87) u103 103) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2747 117),(R Z5758 u124 124),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,(R Z6748 u77 77),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4056 u87 87),(R Z6936 u94 94),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4929 u87 87),(R Z7641 u52 52),(R u68 Z999 68)⟩,⟨(R u48 Z2039 48),(R Z5403 u114 114),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,Z6054,Z2946,Z2946⟩⟩,⟨⟨(R Z276 u78 78),(R Z4354 u91 91),Z7089,(R Z276 u78 78)⟩,⟨(R u121 Z1270 121),Z5034,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),(R (R Z5507 u91 91) u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3325,Z6326,Z3325,Z3325⟩⟩,⟨⟨Z517,(R Z4737 u78 78),Z7242,Z517⟩,⟨Z1519,Z5164,Z1519,Z1519⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5676,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3564,(R (R Z6554 u46 46) u94 94),Z3564,Z3564⟩⟩,⟨⟨(R u47 Z721 47),(R Z4839 u78 78),(R Z7432 u52 52),(R u47 Z721 47)⟩,⟨(R Z1816 u103 103),(R Z5284 u87 87),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2763 53),Z5784,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3792,(R Z6783 u94 94),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4118,(R Z6978 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4956 u91 91),(R Z7678 u46 46),(R u117 Z1058 117)⟩,⟨(R u121 Z2112 121),(R Z5427 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3000 57),(R Z6132 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z4483,(R Z7124 u46 46),(R (R Z333 u87 87) u103 103)⟩,⟨Z1316,(R Z5059 u87 87),Z1316,Z1316⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5541 u103 103),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3376,Z6402,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z557 4),(R Z4760 u78 78),(R (R Z7297 u77 77) u94 94),(R u4 Z557 4)⟩,⟨(R u96 Z1589 96),(R (R Z5197 u87 87) u103 103),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2660,(R Z5713 u103 103),Z2660,Z2660⟩,⟨Z3599,Z6632,Z3599,Z3599⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z4858 u78 78) u103 103),(R Z7459 u52 52),(R u48 Z762 48)⟩,⟨(R u68 Z1863 68),(R Z5309 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),Z5813,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3839,Z6823,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4190 u87 87),(R Z7018 u46 46),(R u68 Z163 68)⟩,⟨Z1114,Z4977,(R Z7735 u94 94),Z1114⟩,⟨(R Z2162 u46 46),(R (R Z5460 u91 91) u103 103),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3078 u52 52) u64 64),Z6214,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4552 u103 103),(R Z7159 u46 46),(R u68 Z371 68)⟩,⟨Z1358,(R Z5090 u91 91),Z1358,Z1358⟩,⟨Z2391,Z5565,Z2391,Z2391⟩,⟨Z3425,Z6462,Z3425,Z3425⟩⟩,⟨⟨Z602,(R (R Z4784 u78 78) u91 91),(R (R Z7339 u46 46) u77 77),Z602⟩,⟨(R u65 Z1694 65),(R (R Z5224 u87 87) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),(R (R Z5738 u103 103) u114 114),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3672,Z6718,Z3672,Z3672⟩⟩,⟨⟨Z882,(R (R Z4877 u78 78) u114 114),Z7516,Z882⟩,⟨(R Z1945 u46 46),(R Z5329 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 Z2900 128),(R Z5856 u114 114),(R u128 Z2900 128),(R u128 Z2900 128)⟩,⟨Z3877,(R Z6861 u52 52),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4008 u78 78) u103 103),(R Z6913 u46 46),(R u65 Z20 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4907,(R Z7588 u94 94),(R (R Z964 u87 87) u91 91)⟩,⟨Z1974,(R Z5376 u114 114),Z1974,Z1974⟩,⟨(R u121 Z2934 121),Z5978,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4274,Z7070,(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R Z5015 u114 114),(R (R Z7792 u46 46) u52 52),(R Z1208 u32 32)⟩,⟨Z2191,(R (R Z5494 u91 91) u114 114),Z2191,Z2191⟩,⟨(R u128 Z3242 128),Z6302,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z464,(R Z4710 u124 124),(R Z7198 u46 46),Z464⟩,⟨(R (R Z1496 u77 77) u94 94),Z5137,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u47 Z2416 47),(R (R Z5660 u103 103) u124 124),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3530,(R Z6537 u94 94),Z3530,Z3530⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4812 u78 78) u91 91),(R Z7401 u94 94),(R u47 Z709 47)⟩,⟨Z1765,(R (R Z5266 u87 87) u103 103),Z1765,Z1765⟩,⟨(R u117 Z2751 117),Z5764,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3762,Z6755,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4064 u91 91),(R Z6944 u52 52),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4935 u87 87),(R Z7646 u94 94),(R u68 Z1008 68)⟩,⟨Z2053,Z5410,Z2053,Z2053⟩,⟨(R u57 Z2950 57),Z6066,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z281,(R Z4366 u91 91),Z7098,Z281⟩,⟨(R Z1282 u91 91),(R (R Z5044 u114 114) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2241 u111 111),Z5528,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3337,(R Z6334 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z526,(R (R Z4745 u78 78) u114 114),(R Z7251 u94 94),Z526⟩,⟨Z1564,(R Z5179 u114 114),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5684 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,Z6570,Z3575,Z3575⟩⟩,⟨⟨(R u47 Z725 47),(R Z4845 u78 78),(R Z7440 u46 46),(R u47 Z725 47)⟩,⟨(R u4 Z1827 4),(R (R Z5289 u87 87) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2788 117),Z5792,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3808,(R Z6791 u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4130 u91 91),(R Z6993 u94 94),(R u4 Z144 4)⟩,⟨(R Z1070 u87 87),(R Z4961 u91 91),(R Z7692 u94 94),(R Z1070 u87 87)⟩,⟨(R u121 Z2121 121),(R (R Z5443 u91 91) u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),(R Z6153 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4510,(R Z7132 u94 94),(R u4 Z340 4)⟩,⟨Z1329,Z5074,Z1329,Z1329⟩,⟨Z2295,Z5547,Z2295,Z2295⟩,⟨Z3385,Z6414,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z564 4),(R Z4767 u78 78),(R (R Z7303 u46 46) u77 77),(R u4 Z564 4)⟩,⟨(R u96 Z1638 96),(R Z5207 u87 87),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2698,(R Z5717 u103 103),Z2698,Z2698⟩,⟨Z3620,Z6653,Z3620,Z3620⟩⟩,⟨⟨(R u96 Z792 96),(R Z4863 u78 78),(R Z7475 u46 46),(R u96 Z792 96)⟩,⟨(R u53 Z1874 53),(R Z5313 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z5824 u114 114),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3858,(R Z6829 u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4199 u87 87),Z7038,(R u68 Z167 68)⟩,⟨Z1125,Z4993,(R Z7742 u94 94),Z1125⟩,⟨Z2169,(R Z5464 u91 91),Z2169,Z2169⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6226 u52 52),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4568 u114 114),(R Z7173 u77 77),(R u68 Z378 68)⟩,⟨Z1397,(R Z5094 u91 91),Z1397,Z1397⟩,⟨(R Z2399 u78 78),(R Z5575 u114 114),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3445,Z6471,Z3445,Z3445⟩⟩,⟨⟨Z621,(R (R Z4793 u78 78) u114 114),(R (R Z7356 u77 77) u94 94),Z621⟩,⟨Z1712,(R Z5230 u87 87),Z1712,Z1712⟩,⟨(R u53 Z2732 53),(R (R Z5742 u103 103) u114 114),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3690,Z6724,Z3690,Z3690⟩⟩,⟨⟨Z889,(R Z4881 u78 78),(R Z7525 u94 94),Z889⟩,⟨(R Z1950 u46 46),Z5338,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u128 Z2905 128),(R (R Z5860 u114 114) u124 124),(R u128 Z2905 128),(R u128 Z2905 128)⟩,⟨Z3881,(R (R Z6879 u46 46) u52 52),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4034 u78 78),(R Z6920 u77 77),(R u65 Z24 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4919,Z7599,(R (R Z969 u87 87) u91 91)⟩,⟨Z1984,(R Z5387 u124 124),Z1984,Z1984⟩,⟨(R u121 Z2938 121),(R Z5990 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z249,Z4298,Z7076,Z249⟩,⟨(R u96 Z1226 96),Z5020,(R Z7810 u52 52),(R u96 Z1226 96)⟩,⟨(R u47 Z2207 47),(R (R Z5498 u91 91) u114 114),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6310 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4720,Z7220,(R Z487 u78 78)⟩,⟨Z1505,(R (R Z5145 u103 103) u124 124),Z1505,Z1505⟩,⟨(R u47 Z2421 47),Z5664,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3539,(R Z6544 u94 94),Z3539,Z3539⟩⟩,⟨⟨Z713,(R Z4817 u78 78),(R Z7413 u94 94),Z713⟩,⟨Z1789,(R Z5273 u87 87),Z1789,Z1789⟩,⟨(R u53 Z2755 53),(R Z5774 u114 114),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R Z6768 u77 77),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4092,(R Z6961 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4941 u103 103),Z7654,(R u68 Z1015 68)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5414,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2954 57),(R Z6094 u52 52),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z303,Z4382,(R Z7108 u94 94),Z303⟩,⟨Z1300,Z5049,Z1300,Z1300⟩,⟨(R u48 Z2248 48),(R Z5532 u103 103),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,Z6358,Z3352,Z3352⟩⟩,⟨⟨(R Z543 u91 91),(R Z4749 u78 78),Z7259,(R Z543 u91 91)⟩,⟨Z1568,Z5186,Z1568,Z1568⟩,⟨Z2585,(R Z5702 u124 124),Z2585,Z2585⟩,⟨Z3585,Z6602,Z3585,Z3585⟩⟩,⟨⟨Z748,(R (R Z4849 u78 78) u103 103),(R Z7446 u94 94),Z748⟩,⟨(R u68 Z1848 68),(R (R Z5299 u87 87) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),(R Z5803 u114 114),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3827,Z6800,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4150,(R (R Z6999 u52 52) u94 94),(R u4 Z154 4)⟩,⟨Z1090,(R Z4965 u91 91),(R Z7701 u46 46),Z1090⟩,⟨(R u121 Z2128 121),(R (R Z5451 u91 91) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),(R Z6170 u77 77),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4536 u103 103),Z7139,(R u4 Z347 4)⟩,⟨(R Z1337 u94 94),Z5079,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2342 u111 111),Z5551,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3412,Z6430,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4773 u78 78) u87 87) u103 103),(R (R Z7322 u77 77) u94 94),(R u68 Z580 68)⟩,⟨(R u96 Z1649 96),(R (R Z5212 u87 87) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2715 u114 114),(R Z5723 u103 103),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3637,(R Z6660 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z843 65),(R Z4867 u78 78),Z7501,(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R Z5319 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z5832 u124 124),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,⟨Z3862,(R Z6842 u94 94),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4222 u87 87),Z7047,(R u68 Z171 68)⟩,⟨Z1134,Z5001,(R Z7754 u94 94),Z1134⟩,⟨Z2176,(R Z5471 u91 91),Z2176,Z2176⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6253 u77 77) u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4608,(R Z7179 u77 77),(R u1 Z392 1)⟩,⟨(R Z1415 u32 32),(R Z5100 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 (R u47 Z2404 47) 48),Z5579,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3472,(R Z6486 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z657,(R Z4798 u78 78),(R Z7364 u77 77),Z657⟩,⟨Z1734,(R Z5234 u87 87),Z1734,Z1734⟩,⟨(R u117 Z2738 117),(R (R Z5747 u103 103) u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3710,Z6733,Z3710,Z3710⟩⟩,⟨⟨Z901,(R (R (R Z4891 u78 78) u114 114) u124 124),Z7533,Z901⟩,⟨Z1957,Z5359,Z1957,Z1957⟩,⟨(R u57 Z2918 57),(R Z5866 u124 124),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3885,Z6890,Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34178 ok34178)
